#![feature(rustc_private)]
#![feature(deref_patterns)]
#![feature(split_array)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![deny(warnings)]

/***
 * Todo @Nima:
 * 1- Is it really necessary to register queries? read mir pretty printer.
 * The mir pretty printer uses optimized_mir/promoted_mir which are lower level generated mir
 * 2- Possible alternative way to get mir: tcx.mir_keys() and then convert the LocalDefId to DefId and
 * just call tcx.optimized_mir(def_id). These all should happen in the same place compiler may call
 * mir::pretty::write_mir_pretty(...)
 */

/***
 * This program is written based on "rust/src/test/run-make-fulldeps/obtain-borrowck"
 * This program implements a rustc driver that retrieves MIR bodies with
 * borrowck information. This cannot be done in a straightforward way because
 * `get_body_with_borrowck_facts`–the function for retrieving a MIR body with
 * borrowck facts–can panic if the body is stolen before it is invoked.
 * Therefore, the driver overrides `mir_borrowck` query (this is done in the
 * `config` callback), which retrieves the body that is about to be borrow
 * checked and stores it in a thread local `MIR_BODIES`. Then, `after_analysis`
 * callback triggers borrow checking of all MIR bodies by retrieving
 * `optimized_mir` and pulls out the MIR bodies with the borrowck information
 * from the thread local storage.
 */

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_borrowck;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_expand;
extern crate rustc_hir;
extern crate rustc_hir_pretty;
extern crate rustc_index;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_lexer;
extern crate rustc_lint_defs;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_parse;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod array_to_slice;
mod callee_bounds;
mod cfg_removed;
mod clause_lifetimes;
mod comparison_text;
mod constant_structs;
mod exposed_macros;
mod fn_ptrs;
mod hir_utils;
mod identity;
mod inlined;
mod named_closures;
mod may_dangle;
mod merged_types;
mod preprocessor;
mod rewrite_check;
mod same_paths;
mod trait_args;
mod transmutes;
mod two_phase;
mod unverified_code;
mod verifast_names;

use rustc_borrowck::consumers::BodyWithBorrowckFacts;
use rustc_driver::Compilation;
use rustc_hir::def_id::LocalDefId;
use rustc_interface::interface::Compiler;
use rustc_interface::Config;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt};
use rustc_session::Session;
use rustc_span::{BytePos, Span};
use std::cell::RefCell;
use std::collections::HashMap;
use std::thread_local;
use tracing::{debug, error, info, trace, Level};

#[derive(PartialEq)]
enum PreprocessMode {
    DoNotPreprocess,
    PreprocessReadOnly,
    Preprocess
}

pub fn run_compiler() -> std::process::ExitCode {
    rustc_driver::catch_with_exit_code(move || {
        let mut rustc_args: Vec<_> = std::env::args().collect();
        // Overflow checks are turned off in `CompilerCalls::config`, after the setting of the build is read (ch16 G-A).
        // We must pass -Zpolonius so that the borrowck information is computed.
        //rustc_args.push("-Zpolonius".to_owned());
        // To have MIR dump annotated with lifetimes
        //rustc_args.push("-Zverbose_internals".to_owned());
        let mut preprocess_mode = PreprocessMode::Preprocess;
        if let Some(index) = rustc_args.iter().position(|arg| arg == "--vf-rust-mir-exporter:preprocess-readonly") {
            preprocess_mode = PreprocessMode::PreprocessReadOnly;
            rustc_args.remove(index);
        }
        if let Some(index) = rustc_args.iter().position(|arg| arg == "--vf-rust-mir-exporter:no-preprocess") {
            preprocess_mode = PreprocessMode::DoNotPreprocess;
            rustc_args.remove(index);
        }
        // Only the refinement checker asks for another mode.
        identity::FOR_REFINEMENT_CHECKER.store(preprocess_mode != PreprocessMode::Preprocess, std::sync::atomic::Ordering::Relaxed);
        {
            // Find the index of the '--vf-rust-mir-exporter:no-default-args' argument.
            if let Some(index) = rustc_args
                .iter()
                .position(|arg| arg == "--vf-rust-mir-exporter:no-default-args") {
                // Remove the argument.
                rustc_args.remove(index);
            } else {
                // To also compile crates without a main function
                // Todo @Nima: Should it not be passed from VeriFast?
                rustc_args.push("--crate-type=lib".to_owned());
                rustc_args.push("--error-format=json".to_owned());
            }
        }

        // Todo @Nima: Find the correct sysroot by yourself. for now we get it as an argument.
        // See filesearch::get_or_default_sysroot()

        let mut callbacks = CompilerCalls {
            source_files: Box::leak(Box::new(std::sync::Mutex::new(SourceFiles::new()))),
            preprocess_mode,
        };
        // Call the Rust compiler with our callbacks.
        trace!("Calling the Rust Compiler with args: {:?}", rustc_args);
        rustc_driver::run_compiler(&rustc_args, &mut callbacks)
    })
}

struct SourceFile {
    path: Box<std::path::Path>,
    directives: Vec<Box<preprocessor::GhostRange>>,
    ghost_ranges: Vec<Box<preprocessor::GhostRange>>,
    helper_text: preprocessor::HelperText,
}

/// The files of the sysroot's library directory for the target (where core, alloc, std, .. are), with symbolic links
/// resolved. Read once: the exporter runs one compiler session.
fn sysroot_lib_files<'tcx>(tcx: TyCtxt<'tcx>) -> &'static std::collections::HashSet<std::path::PathBuf> {
    static FILES: std::sync::OnceLock<std::collections::HashSet<std::path::PathBuf>> = std::sync::OnceLock::new();
    FILES.get_or_init(|| match std::fs::read_dir(&*tcx.sess.target_tlib_path.dir) {
        Ok(entries) => entries
            .filter_map(|entry| entry.ok())
            .filter_map(|entry| entry.path().canonicalize().ok())
            .collect(),
        Err(_) => std::collections::HashSet::new(),
    })
}

/// Whether a crate is one of the compiler's own library crates (core, alloc, std, ..): each file rustc loaded it from is
/// a file of the sysroot's library directory for the target. Both sides are compared with symbolic links resolved, not by
/// path text: some toolchains (e.g. Nix) install that directory's libraries as links to files elsewhere. A crate built
/// from other sources is another file, so it is not a sysroot crate, whatever its name or the path it is loaded by.
fn is_sysroot_crate<'tcx>(tcx: TyCtxt<'tcx>, cnum: rustc_hir::def_id::CrateNum) -> bool {
    if cnum == rustc_hir::def_id::LOCAL_CRATE {
        return false;
    }
    let sysroot_lib_files = sysroot_lib_files(tcx);
    let mut paths = tcx.used_crate_source(cnum).paths().peekable();
    paths.peek().is_some() && paths.all(|path| path.canonicalize().is_ok_and(|path| sysroot_lib_files.contains(&path)))
}

/// The helper items that the preprocessor added to the source files, and the uses of them that it added.
#[derive(Default)]
struct Helpers {
    items: Vec<(BytePos, BytePos)>,
    uses: Vec<(BytePos, BytePos)>,
    uses_before_end: Vec<BytePos>, // The starts of the uses that a `;` or a closing brace follows
    binder_tag_ends: Vec<BytePos>, // The ends of the ghost-tail tags of ghost commands with a binder `|x|`
    errors: Vec<(Span, &'static str)>,
}

impl Helpers {
    /// The uses of helpers that do not have the meaning that VeriFast gives them, with what is wrong.
    fn rewrite_errors<'tcx>(&self, tcx: TyCtxt<'tcx>) -> Vec<(Span, &'static str)> {
        let mut visitor = rewrite_check::RewriteVisitor { tcx, helpers: self, errors: self.errors.clone() };
        tcx.hir_walk_toplevel_module(&mut visitor);
        visitor.errors
    }

    /// Whether the preprocessor added the item (or part of an item) at `span`.
    fn is_item(&self, span: Span) -> bool {
        self.items.iter().any(|(lo, hi)| *lo <= span.lo() && span.hi() <= *hi)
    }

    /// Whether the preprocessor added the use of a helper in the expression at `span`: the expression starts with it or, if
    /// it is a method call, ends with it.
    fn is_use(&self, span: Span) -> bool {
        self.uses
            .iter()
            .any(|(lo, hi)| (*lo <= span.lo() && span.lo() < *hi) || (*lo < span.hi() && span.hi() <= *hi))
    }

    /// Soundness: VeriFast does not verify the preprocessor's helpers, and knows the calls of them by their names. So refuse
    /// - other items with such names,
    /// - uses of helpers that the preprocessor did not add: without VeriFast, the name there means something else,
    /// - uses of other fns with a name that VeriFast takes for that of a ghost-tail method (e.g. of another crate).
    fn reserved_names<'tcx>(&self, tcx: TyCtxt<'tcx>, bodies: &Vec<(mir::Body<'tcx>, Span)>) -> Vec<Span> {
        use rustc_hir::def::DefKind;
        let is_reserved = |name: &str| preprocessor::HELPER_NAME_PREFIXES.iter().any(|prefix| name.starts_with(prefix));
        let mut spans = Vec::new();
        for def_id in tcx.iter_local_def_id() {
            match tcx.def_kind(def_id) {
                DefKind::Field | DefKind::TyParam | DefKind::ConstParam | DefKind::LifetimeParam | DefKind::Use => continue,
                _ => {}
            }
            let span = tcx.def_span(def_id);
            if tcx.opt_item_name(def_id.to_def_id()).is_some_and(|name| is_reserved(name.as_str())) && !self.is_item(span) {
                spans.push(span);
            }
        }
        for (body, _) in bodies {
            if !self.is_item(body.span) {
                let mut visitor = HelperUseVisitor { tcx, helpers: self, spans: &mut spans };
                mir::visit::Visitor::visit_body(&mut visitor, body);
            }
        }
        spans
    }
}

/// Collects the uses of fns that are refused (see `Helpers::reserved_names`) in a body.
struct HelperUseVisitor<'tcx, 'b> {
    tcx: TyCtxt<'tcx>,
    helpers: &'b Helpers,
    spans: &'b mut Vec<Span>,
}

impl<'tcx, 'b> mir::visit::Visitor<'tcx> for HelperUseVisitor<'tcx, 'b> {
    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, _location: mir::Location) {
        if let ty::FnDef(def_id, _) = constant.const_.ty().kind() {
            let is_helper = def_id.is_local() && self.helpers.is_item(self.tcx.def_span(*def_id));
            let is_refused = if is_helper {
                !self.helpers.is_use(constant.span)
            } else {
                self.tcx.def_path_str(*def_id).contains(preprocessor::VF_GHOST_TAIL_PREFIX)
            };
            if is_refused {
                self.spans.push(constant.span);
            }
        }
    }
}

struct SourceFiles {
    source_files: Vec<SourceFile>,
}

impl SourceFiles {
    fn new() -> SourceFiles {
        SourceFiles {
            source_files: Vec::new(),
        }
    }

    fn push(&mut self, source_file: SourceFile) {
        self.source_files.push(source_file);
    }

    fn export_data(
        &mut self,
        all_directives: &mut Vec<Box<preprocessor::GhostRange>>,
        all_ghost_ranges: &mut Vec<Box<preprocessor::GhostRange>>,
        files_with_ghost_ranges: &mut Vec<std::sync::Arc<rustc_span::SourceFile>>,
        sm: &rustc_span::source_map::SourceMap,
    ) -> Helpers {
        let mut helpers = Helpers::default();
        let mut source_files = core::mem::replace(&mut self.source_files, Vec::new());
        for mut source_file in source_files.drain(..) {
            let filename = rustc_span::FileName::Real(sm.path_mapping().to_real_filename(sm.working_dir(), &*source_file.path));
            let rustc_source_file = sm.get_source_file(&filename).unwrap();
            let start_pos = rustc_source_file.start_pos;
            if !source_file.ghost_ranges.is_empty() {
                files_with_ghost_ranges.push(rustc_source_file.clone());
            }
            for mut directive in source_file.directives.drain(..) {
                directive.set_span(start_pos);
                all_directives.push(directive);
            }
            for mut ghost_range in source_file.ghost_ranges.drain(..) {
                ghost_range.set_span(start_pos);
                all_ghost_ranges.push(ghost_range);
            }
            let end_pos = rustc_source_file.end_position();
            helpers.items.push((end_pos - BytePos(source_file.helper_text.items_len), end_pos));
            let range = |u: &preprocessor::HelperUse| {
                let start = start_pos + BytePos(u.start);
                (start, start + BytePos(u.len))
            };
            helpers.uses.extend(source_file.helper_text.uses.iter().map(range));
            helpers
                .uses_before_end
                .extend(source_file.helper_text.uses.iter().filter(|u| u.is_before_end).map(|u| range(u).0));
            helpers.binder_tag_ends.extend(source_file.helper_text.binder_tag_ends.iter().map(|end| start_pos + BytePos(*end)));
            for (u, message) in &source_file.helper_text.errors {
                let (lo, hi) = range(u);
                helpers.errors.push((Span::with_root_ctxt(lo, hi), *message));
            }
        }
        helpers
    }
}

/// The files that rustc has read for this crate, and whether as text (Rust code).
static READ_FILES: std::sync::Mutex<Vec<(std::path::PathBuf, bool)>> = std::sync::Mutex::new(Vec::new());

fn record_read_file(path: &std::path::Path, is_text: bool) {
    // See the remark on dependencies' source files in `FileLoader::read_file`.
    if !path.to_string_lossy().contains("toolchains") {
        let mut read_files = READ_FILES.lock().unwrap();
        let file = (path.to_path_buf(), is_text);
        if !read_files.contains(&file) {
            read_files.push(file);
        }
    }
}

/// Reads the files as they are.
struct RecordingFileLoader;

impl rustc_span::source_map::FileLoader for RecordingFileLoader {
    fn current_directory(&self) -> std::io::Result<std::path::PathBuf> {
        std::env::current_dir()
    }

    fn file_exists(&self, path: &std::path::Path) -> bool {
        path.exists()
    }

    fn read_file(&self, path: &std::path::Path) -> std::io::Result<String> {
        let contents = std::fs::read_to_string(path)?;
        record_read_file(path, true);
        Ok(contents)
    }

    fn read_binary_file(&self, path: &std::path::Path) -> std::io::Result<std::sync::Arc<[u8]>> {
        let contents = std::fs::read(path)?;
        record_read_file(path, false);
        Ok(std::sync::Arc::from(contents))
    }
}

/// See `ReadFile.tokenBounds`.
/// SOUNDNESS (G422, G423): rustc_lexer does not know the edition, and in older editions rustc reads some of its tokens otherwise. A string
/// that ends elsewhere for the two can make a `/*` hide code from the refinement checker's comparison of the text. So such tokens are
/// refused: c and cr strings and raw lifetimes before edition 2021, and `#"` and `##` before edition 2024. Frontmatter is refused in every
/// edition: rustc_lexer reads it only if asked to, and then a `/*` in it hides nothing.
fn token_bounds(contents: &str, edition: rustc_span::edition::Edition) -> Result<String, String> {
    use rustc_lexer::{LiteralKind, TokenKind};
    use std::fmt::Write;
    // rustc leaves out a byte order mark.
    let mut pos = if contents.starts_with('\u{feff}') { '\u{feff}'.len_utf8() } else { 0 };
    pos += rustc_lexer::strip_shebang(&contents[pos..]).unwrap_or(0);
    let mut result = String::from(" "); // Not empty, also if there are no tokens
    for token in rustc_lexer::tokenize(&contents[pos..], rustc_lexer::FrontmatterAllowed::Yes) {
        let end = pos + token.len as usize;
        let refused = match token.kind {
            TokenKind::Frontmatter { .. } => Some("frontmatter"),
            TokenKind::Literal { kind: LiteralKind::CStr { .. } | LiteralKind::RawCStr { .. }, .. } if !edition.at_least_rust_2021() =>
                Some("a c or cr string before edition 2021"),
            TokenKind::RawLifetime if !edition.at_least_rust_2021() => Some("a raw lifetime before edition 2021"),
            TokenKind::GuardedStrPrefix if !edition.at_least_rust_2024() => Some("`#\"` or `##` before edition 2024"),
            _ => None,
        };
        if let Some(what) = refused {
            return Err(format!("VeriFast does not support {what} (at byte {pos}): its comparison of the text might not read it as rustc does"));
        }
        let is_trivia = matches!(
            token.kind,
            TokenKind::Whitespace
                | TokenKind::LineComment { doc_style: None }
                | TokenKind::BlockComment { doc_style: None, .. }
        );
        if !is_trivia && end > pos {
            write!(result, "{pos} {end} ").unwrap();
        }
        pos = end;
    }
    Ok(result)
}

struct FileLoader {
    read_only: bool,
    source_files: &'static std::sync::Mutex<SourceFiles>,
}

impl rustc_span::source_map::FileLoader for FileLoader {
    fn current_directory(&self) -> std::io::Result<std::path::PathBuf> {
        std::env::current_dir()
    }

    fn file_exists(&self, path: &std::path::Path) -> bool {
        path.exists()
    }

    fn read_file(&self, path: &std::path::Path) -> std::io::Result<String> {
        trace!("FileLoader::read_file({:?})", path);
        let contents = std::fs::read_to_string(&path)?;
        record_read_file(path, true);
        // Apparently, if the Rust library sources are installed, rustc reads them.
        // For now, this nasty hack skips those files. TODO: Find a way to keep rustc from reading dependencies' source files.
        if path.to_string_lossy().contains("toolchains") {
            Ok(contents)
        } else {
            let mut directives = Vec::new();
            let mut ghost_ranges = Vec::new();
            let mut helper_text = preprocessor::HelperText::default();
            let preprocessed_contents = preprocessor::preprocess(
                contents.as_str(),
                self.read_only,
                &mut directives,
                &mut ghost_ranges,
                &mut helper_text,
            );
            if self.read_only {
                assert_eq!(preprocessed_contents, contents);
            }
            self.source_files.lock().unwrap().push(SourceFile {
                path: path.into(),
                directives,
                ghost_ranges,
                helper_text,
            });
            Ok(preprocessed_contents)
        }
    }

    fn read_binary_file(&self, path: &std::path::Path) -> std::io::Result<std::sync::Arc<[u8]>> {
        trace!("FileLoader::read_binary_file({:?})", path);
        let contents = std::fs::read(path)?;
        record_read_file(path, false);
        Ok(std::sync::Arc::from(contents))
    }
}

struct CompilerCalls {
    source_files: &'static std::sync::Mutex<SourceFiles>,
    preprocess_mode: PreprocessMode,
}

/// Whether the build that is verified has overflow checks (ch16 G-A; set in `CompilerCalls::config`).
static BUILD_OVERFLOW_CHECKS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

impl rustc_driver::Callbacks for CompilerCalls {
    // In this callback we override the mir_borrowck query.
    fn config(&mut self, config: &mut Config) {
        // ch16 G-A. The MIR is built without overflow checks, so that `a + b` is MIR's `Add`, whose overflow VeriFast refuses
        // (as it was with `-Coverflow_checks=off`, which this replaces). A fn with `#[rustc_inherit_overflow_checks]` still
        // gets `AddWithOverflow` and an overflow `Assert`; whether the build executes that assert is the setting the
        // build asks for, as rustc decides it (`Session::overflow_checks`: -C overflow-checks, else -C debug-assertions).
        let build_overflow_checks = config.opts.cg.overflow_checks.unwrap_or(config.opts.debug_assertions);
        BUILD_OVERFLOW_CHECKS.store(build_overflow_checks, std::sync::atomic::Ordering::Relaxed);
        config.opts.cg.overflow_checks = Some(false);
        // `cfg(overflow_checks)` is that of the build, not that of the MIR: rustc sets it from the session's setting,
        // which is now off, so it is added here as a `--cfg` when the build has overflow checks.
        if config.crate_cfg.iter().any(|cfg| cfg.contains("overflow_checks")) {
            rustc_session::EarlyDiagCtxt::new(config.opts.error_format).early_fatal(
                "a `--cfg` that names `overflow_checks` is not supported: that cfg follows -C overflow-checks",
            );
        }
        if build_overflow_checks {
            config.crate_cfg.push("overflow_checks".to_owned());
            // rustc buffers the lint `explicit_builtin_cfgs_in_flags` for each `--cfg` that sets a builtin cfg, in the
            // order of the `--cfg`s; ours is the last one and no other names this cfg, so its lint is the last one.
            let earlier = config.psess_created.take();
            config.psess_created = Some(Box::new(move |psess: &mut rustc_session::parse::ParseSess| {
                if let Some(earlier) = earlier {
                    earlier(psess);
                }
                let lint_id = rustc_lint_defs::LintId::of(rustc_lint_defs::builtin::EXPLICIT_BUILTIN_CFGS_IN_FLAGS);
                psess.buffered_lints.with_lock(|lints| {
                    let index = lints.iter().rposition(|lint| lint.lint_id == lint_id);
                    match index {
                        Some(index) => {
                            lints.remove(index);
                        }
                        None => panic!("the lint of the added `--cfg overflow_checks` was not found"),
                    }
                });
            }));
        }
        match &config.file_loader {
            None => {}
            Some(loader) => todo!(),
        }
        if self.preprocess_mode != PreprocessMode::DoNotPreprocess {
            config.file_loader = Some(Box::from(FileLoader {
                read_only: self.preprocess_mode == PreprocessMode::PreprocessReadOnly,
                source_files: self.source_files,
            }));
        } else {
            config.file_loader = Some(Box::from(RecordingFileLoader));
        }

        // assert!(config.override_queries.is_none());
        // config.override_queries = Some(override_queries);
    }

    // In this callback we trigger borrow checking of all functions and obtain
    // the result.
    fn after_analysis<'tcx>(
        &mut self,
        compiler: &Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        compiler.sess.psess.dcx().abort_if_errors();
        /*** Collecting Annotations */
        // TODO: Get comments from preprocessor

        /*** Collecting MIR bodies */
        trace!("Collecting MIR bodies");
        let mut directives = Vec::new();
        let mut ghost_ranges = Vec::new();
        let mut files_with_ghost_ranges = Vec::new();
        let mut helpers = self.source_files.lock().unwrap().export_data(
            &mut directives,
            &mut ghost_ranges,
            &mut files_with_ghost_ranges,
            tcx.sess.source_map(),
        );
        // The ghost ranges in code that `#[cfg]` removes belong to no compiled item: they are dropped here, before anything
        // else sees them (see cfg_removed).
        cfg_removed::drop_removed_ghost_ranges(tcx, &files_with_ghost_ranges, &mut ghost_ranges, &mut helpers.errors);
        // Collect definition ids of bodies.
        let mut visitor = HirVisitor {
            tcx,
            helpers: &helpers,
            structs: Vec::new(),
            ty_aliases: Vec::new(),
            trait_impls: Vec::new(),
            bodies: Vec::new(),
        };
        tcx.hir_visit_all_item_likes_in_crate(&mut visitor);

        may_dangle::analyze(tcx, visitor.bodies.iter().map(|(def_id, _)| *def_id));

        let mut bodies = Vec::new();
        // Those that rustc has already optimized, such as async blocks. They are not exported, except as a text for the refinement checker.
        let mut stolen_bodies = Vec::new();
        let mut seen = std::collections::HashSet::new();
        // Trigger borrow checking of all bodies.
        for (def_id, span) in visitor.bodies {
            // The visitor can find a body more than once.
            if !seen.insert(def_id) {
                continue;
            }
            //let _ = tcx.optimized_mir(def_id);
            let body = tcx.mir_drops_elaborated_and_const_checked(def_id);
            if body.is_stolen() {
                trace!("Skipping body for {}; it's already been stolen", tcx.def_path_str(def_id));
                stolen_bodies.push(def_id);
            } else {
                bodies.push((
                    body.steal(),
                    span,
                ))
            }
        }

        inlined::analyze(tcx, &bodies);

        // See what bodies were borrow checked.
        // let bodies_and_facts = get_bodies(tcx);

        // let bodies: Vec<_> = bodies_and_facts
        //     .iter()
        //     .map(|(def_path, body)| {
        //         assert!(body.input_facts.as_ref().unwrap().cfg_edge.len() > 0);
        //         debug!("We have body for {}", def_path);
        //         &body.body
        //     })
        //     .collect();

        let mut vf_mir_capnp_builder = vf_mir_builder::VfMirCapnpBuilder::new(tcx);
        vf_mir_capnp_builder.set_reserved_names(helpers.reserved_names(tcx, &bodies));
        let mut errors = helpers.rewrite_errors(tcx);
        errors.extend(exposed_macros::exposed_macros(tcx));
        // Part C: each `on_unwind { .. }` belongs to the one call whose span ends where the range's preceding token ends. If no
        // call or more than one call ends there, it is an ordinary error here (reported before any body is verified), and the
        // range is attached to no call (see encode_fn_call_data and encode_body).
        for gr in ghost_ranges.iter_mut() {
            if gr.kind != preprocessor::GhostRangeKind::OnUnwind {
                continue;
            }
            let (Some(pos), Some(span)) = (gr.end_of_preceding_token_pos(), gr.span()) else { continue };
            let calls_ending_here = bodies
                .iter()
                .flat_map(|(body, _)| body.basic_blocks.iter())
                .filter(|bb| matches!(&bb.terminator().kind, mir::TerminatorKind::Call { fn_span, .. } if fn_span.hi() == pos))
                .count();
            let message = match calls_ending_here {
                1 => continue,
                0 => "on_unwind is not directly after a call: write it right after the call's closing parenthesis (or, for the call on the next line, as //@ on_unwind { .. } on a line of its own)",
                _ => "on_unwind is not supported here: more than one call ends at this point (for example an overloaded operator, a `?`, or a `for` loop), so which call it is for is not clear. Put the call in a statement of its own, such as `let r = f(..) /*@ on_unwind { .. } @*/;`",
            };
            gr.on_unwind_refused = true;
            errors.push((span, message));
        }
        vf_mir_capnp_builder.set_rewrite_errors(errors);
        vf_mir_capnp_builder.set_unverified_code(unverified_code::find_unverified_code(tcx, |span| helpers.is_item(span)));

        trace!("Ghost Ranges:\n{:#?}", ghost_ranges);
        for gr in &ghost_ranges {
            debug!("{:?}", gr.span());
        }
        vf_mir_capnp_builder.add_comments(&mut ghost_ranges);
        vf_mir_capnp_builder.set_directives(std::mem::replace(&mut directives, Vec::new()));
        vf_mir_capnp_builder.set_structs(visitor.structs);
        vf_mir_capnp_builder.set_ty_aliases(visitor.ty_aliases);
        vf_mir_capnp_builder.set_trait_impls(visitor.trait_impls);
        vf_mir_capnp_builder.add_bodies(bodies);
        vf_mir_capnp_builder.set_stolen_bodies(stolen_bodies);
        let msg_cpn = vf_mir_capnp_builder.build(compiler);
        capnp::serialize::write_message(&mut ::std::io::stdout(), msg_cpn.borrow_inner())
            .unwrap();
        Compilation::Stop
    }
}

// fn override_queries(_session: &Session, local: &mut rustc_middle::util::Providers) {
//     local.queries.mir_borrowck = mir_borrowck;
// }

// Since mir_borrowck does not have access to any other state, we need to use a
// thread-local for storing the obtained MIR bodies.
//
// Note: We are using 'static lifetime here, which is in general unsound.
// Unfortunately, that is the only lifetime allowed here. Our use is safe
// because we cast it back to `'tcx` before using.
// thread_local! {
//     pub static MIR_BODIES:
//         RefCell<HashMap<LocalDefId, BodyWithBorrowckFacts<'static>>> =
//         RefCell::new(HashMap::new());
// }

// fn mir_borrowck<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> rustc_middle::query::queries::mir_borrowck::ProvidedValue<'tcx> {
//     let body_with_facts = rustc_borrowck::consumers::get_body_with_borrowck_facts(
//         tcx,
//         def_id,
//         rustc_borrowck::consumers::ConsumerOptions::PoloniusOutputFacts
//     );
//     // SAFETY: The reader casts the 'static lifetime to 'tcx before using it.
//     let body_with_facts: BodyWithBorrowckFacts<'static> =
//         unsafe { std::mem::transmute(body_with_facts) };
//     MIR_BODIES.with(|state| {
//         let mut map = state.borrow_mut();
//         assert!(map.insert(def_id, body_with_facts).is_none());
//     });
//     let mut providers = rustc_middle::util::Providers::default();
//     rustc_borrowck::provide(&mut providers);
//     let original_mir_borrowck = providers.mir_borrowck;
//     original_mir_borrowck(tcx, def_id)
// }

thread_local! {
    /// See unique_path.
    static UNIQUE_FN_PATHS: RefCell<Option<HashMap<rustc_hir::def_id::DefId, String>>> = const { RefCell::new(None) };
}

/// The path of a fn or closure, unique in the crate. rustc gives the fns of different impls the same path if the impls' self
/// types are printed in the same way: with specialization (`impl<T> Tr for T` and `impl<T: Special> Tr for T`), and for
/// `impl<T> Tr for T` and `impl Tr for T` where the latter's T is a struct. The same then goes for the fns and closures
/// inside them. All but the first fn with the same path, in source order, get a suffix `#n`, which no path in Rust code has,
/// and the path of a closure is made from the unique path of what it is in.
/// The path of a trait's own fn is never changed: calls through the trait, and the specs of the trait, use it.
///
/// SOUNDNESS (G278): for a closure of another crate, the result is not a path but rustc's own identity of the closure: the crate's
/// stable id, which differs between two versions of a crate, and the definition path with its disambiguators, which differs between two
/// items with the same printed path. `extern ` keeps it apart from the paths of this crate. VeriFast uses it only to tell closures apart.
/// The path of a fn of another crate stays as it is: the fn's spec is found by it.
fn unique_path<'tcx>(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::DefId) -> String {
    identity::record(tcx, unique_path_core(tcx, def_id), def_id)
}

fn unique_path_core<'tcx>(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::DefId) -> String {
    use rustc_hir::def::DefKind;
    if !def_id.is_local() {
        if let DefKind::Closure = tcx.def_kind(def_id) {
            return format!(
                "extern {}[{:016x}]{}",
                tcx.crate_name(def_id.krate),
                tcx.stable_crate_id(def_id.krate).as_u64(),
                tcx.def_path(def_id).to_string_no_crate_verbose()
            );
        }
        return tcx.def_path_str(def_id);
    }
    match tcx.def_kind(def_id) {
        DefKind::Closure => {
            let path = tcx.def_path_str(def_id);
            let i = path.rfind("::{closure#").expect("the path of a closure");
            format!("{}{}", unique_path_core(tcx, tcx.parent(def_id)), &path[i..])
        }
        DefKind::Fn | DefKind::AssocFn => UNIQUE_FN_PATHS.with_borrow_mut(|paths| {
            paths
                .get_or_insert_with(|| {
                    let mut fns: Vec<_> = tcx
                        .hir_crate_items(())
                        .definitions()
                        .map(|def_id| def_id.to_def_id())
                        .filter(|def_id| matches!(tcx.def_kind(*def_id), DefKind::Fn | DefKind::AssocFn))
                        .collect();
                    fns.sort_by_key(|def_id| def_id.index);
                    let mut counts: HashMap<String, usize> = HashMap::new();
                    fns.into_iter()
                        .map(|def_id| {
                            let path = tcx.def_path_str(def_id);
                            if tcx.trait_of_assoc(def_id).is_some() {
                                return (def_id, path);
                            }
                            let count = counts.entry(path.clone()).or_insert(0);
                            let n = *count;
                            *count += 1;
                            (def_id, if n == 0 { path } else { format!("{path}#{n}") })
                        })
                        .collect()
                })
                .get(&def_id)
                .cloned()
                .unwrap_or_else(|| tcx.def_path_str(def_id))
        }),
        _ => tcx.def_path_str(def_id),
    }
}

struct TraitImplItemInfo {
    name: String,
    def_id: String,
    is_external_unsafe: bool,
}

struct TraitImplInfo {
    def_id: LocalDefId,
    span: Span,
    is_unsafe: bool,
    is_negative: bool,
    of_trait: rustc_hir::def_id::DefId,
    self_ty: String,
    self_ty_is_struct: bool,
    items: Vec<TraitImplItemInfo>,
}

/// Visitor that collects all body definition ids mentioned in the program.
struct HirVisitor<'tcx, 'b> {
    tcx: TyCtxt<'tcx>,
    helpers: &'b Helpers,
    structs: Vec<LocalDefId>,
    ty_aliases: Vec<LocalDefId>,
    trait_impls: Vec<TraitImplInfo>,
    bodies: Vec<(LocalDefId, Span)>,
}

impl<'tcx, 'b> rustc_hir::intravisit::Visitor<'tcx> for HirVisitor<'tcx, 'b> {

    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx rustc_hir::Item<'tcx>) {
        match &item.kind {
            rustc_hir::ItemKind::Fn{ident, sig, generics, body, has_body} => {
                if self.helpers.is_item(item.span) {
                    // Skip the helper functions that the preprocessor added
                    return;
                }
                self.bodies.push((item.owner_id.def_id, sig.span))
            }
            // We cannot send DefId of a struct to optimize_mir query
            rustc_hir::ItemKind::Struct(..) => self.structs.push(item.owner_id.def_id),
            rustc_hir::ItemKind::Impl(impl_) => {
                if let Some(trait_impl_header) = &impl_.of_trait {
                    if let Some(of_trait) = trait_impl_header.trait_ref.trait_def_id() {
                        // The self type itself, not the way it is written: it can be named through a type alias.
                        let self_ty = self
                            .tcx
                            .impl_trait_ref(item.owner_id.def_id)
                            .skip_binder()
                            .self_ty();
                        let self_struct = self_ty.ty_adt_def().filter(|adt_def| adt_def.is_struct());
                        let trait_is_unsafe =
                            self.tcx.trait_def(of_trait).safety == rustc_hir::Safety::Unsafe;
                        let mut items = Vec::<TraitImplItemInfo>::new();
                        for item_id in impl_.items {
                            let item = self.tcx.hir_impl_item(*item_id);
                            let def_id = item_id.owner_id.to_def_id();
                            let is_fn = matches!(item.kind, rustc_hir::ImplItemKind::Fn(..));
                            items.push(
                                TraitImplItemInfo {
                                    name: item.ident.to_string(),
                                    def_id: unique_path(self.tcx, def_id),
                                    is_external_unsafe: !of_trait.is_local()
                                        && is_fn
                                        && (trait_is_unsafe
                                            || self.tcx.fn_sig(def_id).skip_binder().safety()
                                                == rustc_hir::Safety::Unsafe),
                                }
                            );
                        }
                        // The fns of an impl of a local trait are checked against the trait fns' contracts, so such an
                        // impl must not be left out, whatever its self type is. Nor must one whose fns have contracts in a
                        // .rsspec file that generic code can rely on. Nor must an explicit impl of Send or Sync: the translator
                        // refuses it if the self type is not a struct.
                        let is_send_or_sync = matches!(
                            self.tcx.def_path_str(of_trait).as_str(),
                            "std::marker::Send" | "core::marker::Send" | "std::marker::Sync" | "core::marker::Sync"
                        );
                        if self_struct.is_some()
                            || is_send_or_sync
                            || of_trait.is_local()
                            || items.iter().any(|item| item.is_external_unsafe)
                        {
                            self.trait_impls.push(TraitImplInfo {
                                def_id: item.owner_id.def_id,
                                span: item.span,
                                is_unsafe: trait_impl_header.safety == rustc_hir::Safety::Unsafe,
                                is_negative: match trait_impl_header.polarity {
                                    rustc_hir::ImplPolarity::Negative(_) => true,
                                    _ => false,
                                },
                                of_trait,
                                self_ty: match self_struct {
                                    Some(adt_def) => self.tcx.def_path_str(adt_def.did()),
                                    None => self_ty.to_string(),
                                },
                                self_ty_is_struct: self_struct.is_some(),
                                items,
                            });
                        }
                    }
                }
            }
            rustc_hir::ItemKind::TyAlias(..) => self.ty_aliases.push(item.owner_id.def_id),
            _ => (),
        }
        rustc_hir::intravisit::walk_item(self, item);
    }

    fn visit_trait_item(&mut self, trait_item: &'tcx rustc_hir::TraitItem<'tcx>) {
        if let rustc_hir::TraitItemKind::Fn(fn_sig, trait_fn) = &trait_item.kind {
            if let rustc_hir::TraitFn::Provided(_) = trait_fn {
                self.bodies.push((trait_item.owner_id.def_id, fn_sig.span));
            }
        }
        rustc_hir::intravisit::walk_trait_item(self, trait_item)
    }

    fn visit_impl_item(&mut self, impl_item: &'tcx rustc_hir::ImplItem<'tcx>) {
        if let rustc_hir::ImplItemKind::Fn(fn_sig, _) = impl_item.kind {
            self.bodies.push((impl_item.owner_id.def_id, fn_sig.span));
        }
        rustc_hir::intravisit::walk_impl_item(self, impl_item);
    }

    fn visit_foreign_item(&mut self, foreign_item: &'tcx rustc_hir::ForeignItem<'tcx>) {
        rustc_hir::intravisit::walk_foreign_item(self, foreign_item);
    }

    fn visit_fn(&mut self, fk: rustc_hir::intravisit::FnKind<'tcx>, fd: &'tcx rustc_hir::FnDecl<'tcx>, b: rustc_hir::BodyId, span: Span, id: LocalDefId) {
        match fk {
            rustc_hir::intravisit::FnKind::Closure => {
                trace!("Found closure {:?}", id);
                self.bodies.push((id, span));
            }
            _ => {}
        }
        rustc_hir::intravisit::walk_fn(self, fk, fd, b, id);
    }

}

/// Pull MIR bodies stored in the thread-local.
// fn get_bodies<'tcx>(tcx: TyCtxt<'tcx>) -> Vec<(String, BodyWithBorrowckFacts<'tcx>)> {
//     MIR_BODIES.with(|state| {
//         let mut map = state.borrow_mut();
//         map.drain()
//             .map(|(def_id, body): (LocalDefId, BodyWithBorrowckFacts<'static>)| {
//                 let def_path = tcx.def_path(def_id.to_def_id());
//                 // SAFETY: For soundness we need to ensure that the bodies have
//                 // the same lifetime (`'tcx`), which they had before they were
//                 // stored in the thread local.
//                 let body_tcx: BodyWithBorrowckFacts<'tcx> = unsafe { std::mem::transmute(body) };
//                 (def_path.to_string_no_crate_verbose(), body_tcx)
//             })
//             .collect()
//     })
// }

mod vf_mir_builder {
    mod capnp_utils;
    use crate::preprocessor::GhostRange;
    use crate::preprocessor::GhostRangeKind;
    use crate::vf_mir_capnp::annotation as annot_cpn;
    use crate::vf_mir_capnp::body as body_cpn;
    use crate::vf_mir_capnp::hir as hir_cpn;
    use crate::vf_mir_capnp::ident as ident_cpn;
    use crate::vf_mir_capnp::mutability as mutability_cpn;
    use crate::vf_mir_capnp::clause as clause_cpn;
    use crate::vf_mir_capnp::real_file_name::remapped_data;
use crate::vf_mir_capnp::span_data as span_data_cpn;
    use crate::vf_mir_capnp::symbol as symbol_cpn;
    use crate::vf_mir_capnp::ty as ty_cpn;
    use crate::vf_mir_capnp::unsafety as unsafety_cpn;
    use crate::vf_mir_capnp::vf_mir as vf_mir_cpn;
    use crate::vf_mir_capnp::visibility as visibility_cpn;
    use crate::vf_mir_capnp::variant_def as variant_def_cpn;
    use crate::vf_mir_capnp::operand as operand_cpn;
    use crate::vf_mir_capnp::rvalue as rvalue_cpn;
    use crate::vf_mir_capnp::statement as statement_cpn;
    use crate::vf_mir_capnp::terminator as terminator_cpn;
    use binary_op_data_cpn::bin_op as bin_op_cpn;
use rustc_span::RemapPathScopeComponents;
    use crate::vf_mir_capnp::basic_block as basic_block_cpn;
    use crate::vf_mir_capnp::basic_block_id as basic_block_id_cpn;
    use crate::vf_mir_capnp::const_operand as const_operand_cpn;
    use crate::vf_mir_capnp::mir_const as const_cpn;
    use crate::vf_mir_capnp::const_value as const_value_cpn;
    use crate::vf_mir_capnp::contract as contract_cpn;
    use crate::vf_mir_capnp::local_decl as local_decl_cpn;
    use crate::vf_mir_capnp::local_decl_id as local_decl_id_cpn;
    use crate::vf_mir_capnp::place as place_cpn;
    use crate::vf_mir_capnp::scalar as scalar_cpn;
    use crate::vf_mir_capnp::source_info as source_info_cpn;
    use crate::vf_mir_capnp::var_debug_info as var_debug_info_cpn;
    use crate::vf_mir_capnp::real_file_name as real_file_name_cpn;
    use hir_cpn::generics as hir_generics_cpn;
    use hir_generic_param_cpn::generic_param_kind as hir_generic_param_kind_cpn;
    use hir_generic_param_cpn::param_name as hir_generic_param_name_cpn;
    use hir_generics_cpn::generic_param as hir_generic_param_cpn;
    use crate::vf_mir_capnp::char_pos as char_pos_cpn;
    use crate::vf_mir_capnp::source_file as source_file_cpn;
    use mir::HasLocalDecls;
    use crate::vf_mir_capnp::place_elem as place_element_cpn;
    use ref_data_cpn::borrow_kind as borrow_kind_cpn;
    use rustc_ast::util::comments::Comment;
    use rustc_hir as hir;
    use rustc_interface::interface::Compiler;
    use rustc_span::bug;
    use rustc_middle::mir::interpret::AllocRange;
    use rustc_middle::mir::UnwindAction;
    use rustc_middle::ty;
    use rustc_middle::ty::GenericParamDef;
    use rustc_middle::ty::GenericParamDefKind;
    use rustc_middle::{mir, ty::TyCtxt};
    use rustc_span::Spanned;
    use rustc_span::Span;
    use crate::vf_mir_capnp::aggregate_kind as aggregate_kind_cpn;
    use rvalue_cpn::binary_op_data as binary_op_data_cpn;
    use rvalue_cpn::ref_data as ref_data_cpn;
    use rvalue_cpn::unary_op_data as unary_op_data_cpn;
    use crate::vf_mir_capnp::file_name as file_name_cpn;
    use crate::vf_mir_capnp::loc as loc_cpn;
    use crate::vf_mir_capnp::statement_kind as statement_kind_cpn;
    use std::collections::LinkedList;
    use std::sync::Arc;
    use crate::vf_mir_capnp::terminator_kind as terminator_kind_cpn;
    use terminator_kind_cpn::fn_call_data as fn_call_data_cpn;
    use terminator_kind_cpn::drop_data as drop_data_cpn;
    use crate::vf_mir_capnp::unwind_action as unwind_action_cpn;
    use terminator_kind_cpn::switch_int_data as switch_int_data_cpn;
    use tracing::{debug, trace};
    use crate::vf_mir_capnp::adt_def as adt_def_cpn;
    use crate::vf_mir_capnp::adt_def_id as adt_def_id_cpn;
    use crate::vf_mir_capnp::adt_kind as adt_kind_cpn;
    use ty_kind_cpn::adt_ty as adt_ty_cpn;
    use crate::vf_mir_capnp::ty_const as ty_const_cpn;
    use crate::vf_mir_capnp::const_kind as const_kind_cpn;
    use crate::vf_mir_capnp::val_tree as val_tree_cpn;
    use crate::vf_mir_capnp::scalar_int as scalar_int_cpn;
    use ty_kind_cpn::fn_def_ty as fn_def_ty_cpn;
    use crate::vf_mir_capnp::generic_arg as gen_arg_cpn;
    use crate::vf_mir_capnp::int_ty as int_ty_cpn;
    use ty_kind_cpn::raw_ptr_ty as raw_ptr_ty_cpn;
    use ty_kind_cpn::ref_ty as ref_ty_cpn;
    use crate::vf_mir_capnp::region as region_cpn;
    use crate::vf_mir_capnp::ty_kind as ty_kind_cpn;
    use crate::vf_mir_capnp::u_int_ty as u_int_ty_cpn;
    use unary_op_data_cpn::un_op as un_op_cpn;
    use crate::vf_mir_capnp::var_debug_info_contents as var_debug_info_contents_cpn;
    use variant_def_cpn::field_def as field_def_cpn;

    struct Module {
        name: String,
        header_span: rustc_span::Span,
        body_span: rustc_span::Span,
        submodules: Vec<Box<Module>>,
        ghost_decl_batches: LinkedList<Box<GhostRange>>,
    }

    /// Pushes the body spans (inner spans) of all modules nested, at any depth, in module `mod_id`.
    fn descendant_mod_body_spans<'tcx>(
        tcx: TyCtxt<'tcx>,
        mod_id: rustc_span::def_id::LocalModId,
        spans: &mut Vec<rustc_span::Span>,
    ) {
        struct SpanVisitor<'tcx, 'b> {
            tcx: TyCtxt<'tcx>,
            spans: &'b mut Vec<rustc_span::Span>,
        }
        impl<'tcx, 'b> rustc_hir::intravisit::Visitor<'tcx> for SpanVisitor<'tcx, 'b> {
            fn visit_mod(
                &mut self,
                m: &'tcx rustc_hir::Mod<'tcx>,
                _header_span: rustc_span::Span,
                n: rustc_hir::def_id::LocalModId,
            ) {
                self.spans.push(m.spans.inner_span);
                descendant_mod_body_spans(self.tcx, n, self.spans);
            }
        }
        tcx.hir_visit_item_likes_in_module(mod_id, &mut SpanVisitor { tcx, spans });
    }

    fn collect_submodules<'tcx, 'a>(
        tcx: TyCtxt<'tcx>,
        annots: &'a mut LinkedList<Box<GhostRange>>,
        mod_id: rustc_span::def_id::LocalModId,
    ) -> Vec<Box<Module>> {
        struct ModVisitor<'tcx, 'a> {
            tcx: TyCtxt<'tcx>,
            submodules: Vec<Box<Module>>,
            annots: &'a mut LinkedList<Box<GhostRange>>,
        }
        impl<'tcx, 'a> rustc_hir::intravisit::Visitor<'tcx> for ModVisitor<'tcx, 'a> {
            fn visit_mod(
                &mut self,
                m: &'tcx rustc_hir::Mod<'tcx>,
                header_span: rustc_span::Span,
                n: rustc_hir::def_id::LocalModId,
            ) {
                let name = self.tcx.item_name(n.to_def_id()).as_str().into();
                let mut body_span = m.spans.inner_span;
                if Arc::as_ptr(&self.tcx.sess.source_map().lookup_source_file(header_span.lo())) ==
                    Arc::as_ptr(&self.tcx.sess.source_map().lookup_source_file(body_span.lo())) {
                    body_span = header_span.to(body_span);
                }
                // A module's ghost declarations are those in its body, plus those of its
                // descendant modules, which the recursive call below hands down. A descendant
                // declared as `mod m;` has its body in another file, outside this module's body
                // span, so the descendants' body spans are included explicitly.
                let mut spans = vec![body_span];
                descendant_mod_body_spans(self.tcx, n, &mut spans);
                let mut mod_annots: LinkedList<Box<GhostRange>> = self
                    .annots
                    .extract_if(|annot| {
                        let annot_span = annot.span().unwrap();
                        spans.iter().any(|span| span.contains(annot_span))
                    })
                    .collect();
                let mod_submodules = collect_submodules(
                    self.tcx,
                    &mut mod_annots,
                    n,
                );
                self.submodules.push(Box::new(Module {
                    name,
                    header_span,
                    body_span,
                    submodules: mod_submodules,
                    ghost_decl_batches: mod_annots,
                }));
            }
        }
        let mut visitor = ModVisitor {
            tcx,
            submodules: Vec::new(),
            annots,
        };
        tcx.hir_visit_item_likes_in_module(mod_id, &mut visitor);
        visitor.submodules
    }

    #[derive(Clone, Copy)]
    enum PlaceKind { MutableRef, SharedRef, Other }

    enum EncKind<'tcx, 'a> {
        Body(&'a mir::Body<'tcx>),
        Adt,
        Other,
    }
    struct EncCtx<'tcx, 'a> {
        req_adts: Vec<ty::AdtDef<'tcx>>,
        tcx: TyCtxt<'tcx>,
        mode: EncKind<'tcx, 'a>,
        annots: LinkedList<Box<GhostRange>>,
        mut_annots: Vec<rustc_span::BytePos>,
    }

    impl<'tcx, 'a> EncCtx<'tcx, 'a> {
        pub fn new(
            tcx: TyCtxt<'tcx>,
            mode: EncKind<'tcx, 'a>,
            annots: LinkedList<Box<GhostRange>>,
            mut_annots: Vec<rustc_span::BytePos>,
        ) -> Self {
            Self {
                req_adts: Vec::new(),
                tcx,
                mode,
                annots,
                mut_annots,
            }
        }
        pub fn add_req_adt(&mut self, adt: ty::AdtDef<'tcx>) {
            /* Todo @Nima: It is necessary to encode the dependency between the required definitions.
                Because the order of definitions will matter in most of the analyzers.
            */
            self.req_adts.push(adt);
        }
        pub fn get_req_adts(&self) -> &Vec<ty::AdtDef<'tcx>> {
            &self.req_adts
        }
        pub fn body(&self) -> &'a mir::Body<'tcx> {
            match self.mode {
                EncKind::Body(body) => body,
                _ => bug!(),
            }
        }
    }

    pub struct VfMirCapnpBuilder<'tcx> {
        tcx: TyCtxt<'tcx>,
        directives: Vec<Box<GhostRange>>,
        structs: Vec<rustc_span::def_id::LocalDefId>,
        ty_aliases: Vec<rustc_hir::def_id::LocalDefId>,
        trait_impls: Vec<super::TraitImplInfo>,
        bodies: Vec<(mir::Body<'tcx>, Span)>,
        stolen_bodies: Vec<rustc_hir::def_id::LocalDefId>,
        annots:LinkedList<Box<GhostRange>>,
        reserved_names: Vec<Span>,
        rewrite_errors: Vec<(Span, &'static str)>,
        unverified_code: crate::unverified_code::UnverifiedCode,
    }

    impl<'tcx: 'a, 'a> VfMirCapnpBuilder<'tcx> {
        pub fn new(tcx: TyCtxt<'tcx>) -> VfMirCapnpBuilder<'tcx> {
            VfMirCapnpBuilder {
                tcx,
                directives: Vec::new(),
                structs: Vec::new(),
                ty_aliases: Vec::new(),
                trait_impls: Vec::new(),
                bodies: Vec::new(),
                stolen_bodies: Vec::new(),
                annots:LinkedList::new(),
                reserved_names: Vec::new(),
                rewrite_errors: Vec::new(),
                unverified_code: Default::default(),
            }
        }

        pub(super) fn set_unverified_code(&mut self, unverified_code: crate::unverified_code::UnverifiedCode) {
            self.unverified_code = unverified_code;
        }

        pub(super) fn set_rewrite_errors(&mut self, rewrite_errors: Vec<(Span, &'static str)>) {
            self.rewrite_errors = rewrite_errors;
        }

        pub(super) fn set_reserved_names(&mut self, reserved_names: Vec<Span>) {
            self.reserved_names = reserved_names;
        }

        pub(super) fn set_directives(&mut self, directives: Vec<Box<GhostRange>>) {
            self.directives = directives;
        }

        pub fn add_comments(&mut self, annots: &mut Vec<Box<GhostRange>>) {
            self.annots.extend(
                annots
                    .extract_if(.., |annot| !annot.is_dummy())
                    .collect::<LinkedList<_>>(),
            );
        }

        pub(super) fn set_structs(&mut self, structs: Vec<rustc_span::def_id::LocalDefId>) {
            self.structs = structs;
        }

        pub(super) fn set_ty_aliases(&mut self, ty_aliases: Vec<rustc_span::def_id::LocalDefId>) {
            self.ty_aliases = ty_aliases;
        }

        pub(super) fn set_trait_impls(&mut self, trait_impls: Vec<super::TraitImplInfo>) {
            self.trait_impls = trait_impls;
        }

        pub fn add_bodies(&mut self, bodies: Vec<(mir::Body<'tcx>, Span)>) {
            self.bodies = bodies;
        }

        pub(super) fn set_stolen_bodies(&mut self, stolen_bodies: Vec<rustc_hir::def_id::LocalDefId>) {
            self.stolen_bodies = stolen_bodies;
        }

        pub fn build(
            mut self,
            compiler: &Compiler,
        ) -> ::capnp::message::TypedBuilder<vf_mir_cpn::Owned> {
            let mut msg_cpn = ::capnp::message::TypedBuilder::<vf_mir_cpn::Owned>::new_default();
            let mut vf_mir_cpn = msg_cpn.init_root();
            vf_mir_cpn.set_target_triple(&compiler.sess.target.llvm_target);
            vf_mir_cpn.set_pointer_width(compiler.sess.target.pointer_width.try_into().unwrap());
            let tcx = self.tcx;
            vf_mir_cpn.fill_std_lookalikes(&Self::std_lookalikes(tcx), |span_cpn, span| {
                Self::encode_span_data(tcx, &span.data(), span_cpn);
            });
            vf_mir_cpn.fill_reserved_names(&self.reserved_names, |span_cpn, span| {
                Self::encode_span_data(tcx, &span.data(), span_cpn);
            });
            vf_mir_cpn.fill_unverified_code(&self.unverified_code.errors, |mut error_cpn, (span, message)| {
                error_cpn.set_message(message);
                Self::encode_span_data(tcx, &span.data(), error_cpn.init_span());
            });
            vf_mir_cpn.fill_initializer_adts(&self.unverified_code.adts, |mut adt_cpn, adt| {
                adt_cpn.set_name(&tcx.def_path_str(adt.did));
                adt_cpn.set_own_is_false_by_default(adt.own_is_false_by_default);
                adt_cpn.set_is_fine_if_own_is_true(adt.is_fine_if_own_is_true);
                Self::encode_span_data(tcx, &adt.span.data(), adt_cpn.init_span());
            });
            vf_mir_cpn.fill_constant_structs(&crate::constant_structs::find_constant_structs(tcx), |mut struct_cpn, constant| {
                struct_cpn.set_name(&tcx.def_path_str(constant.def_id));
                struct_cpn.set_is_never_owned(constant.is_never_owned);
                Self::encode_span_data(tcx, &constant.span.data(), struct_cpn.init_span());
            });
            vf_mir_cpn.fill_rewrite_errors(&self.rewrite_errors,|mut error_cpn, (span, message)| {
                error_cpn.set_message(message);
                Self::encode_span_data(tcx, &span.data(), error_cpn.init_span());
            });
            vf_mir_cpn.fill_root_names(&Self::root_names(tcx), |mut root_name_cpn, (name, span)| {
                root_name_cpn.set_name(name.as_str());
                Self::encode_span_data(tcx, &span.data(), root_name_cpn.init_span());
            });
            self.encode_trait_impls(&mut vf_mir_cpn);
            self.encode_concrete_assoc_types(&mut vf_mir_cpn);
            self.encode_routed_projections(&mut vf_mir_cpn);
            self.encode_nested_items(&mut vf_mir_cpn);
            let verifast_names = crate::verifast_names::verifast_names(self.tcx);
            vf_mir_cpn.fill_verifast_names(verifast_names.iter().map(|s| s.as_str()));
            let read_files = super::READ_FILES.lock().unwrap();
            vf_mir_cpn.fill_read_files(&*read_files, |mut read_file_cpn, (path, is_text)| {
                read_file_cpn.set_read_path(&*path.to_string_lossy());
                if *is_text {
                    let contents = std::fs::read_to_string(path).expect("a file that has been read before");
                    match super::token_bounds(&contents, tcx.sess.edition()) {
                        Ok(bounds) => read_file_cpn.set_token_bounds(&bounds),
                        Err(msg) => tcx.dcx().fatal(format!("{}: {msg}", path.display())),
                    }
                }
            });
            drop(read_files);
            self.encode_mir(vf_mir_cpn.reborrow());
            // This comes last: it has the paths that were written above.
            vf_mir_cpn.fill_written_paths(&crate::identity::written_paths(), |mut path_cpn, (path, namespace, identity)| {
                path_cpn.set_path(path);
                path_cpn.set_namespace(namespace);
                path_cpn.set_identity(identity);
            });
            vf_mir_cpn.fill_items(&crate::identity::items(tcx), |mut path_cpn, (path, identity)| {
                path_cpn.set_path(path);
                path_cpn.set_identity(identity);
            });
            vf_mir_cpn.fill_same_name_params(&crate::identity::same_name_params(tcx), |mut path_cpn, (path, name)| {
                path_cpn.set_path(path);
                path_cpn.set_identity(name);
            });
            vf_mir_cpn.fill_linked(crate::identity::linked(tcx).iter().map(|x| x.as_str()));
            vf_mir_cpn.fill_same_paths(&crate::same_paths::find(tcx), |mut error_cpn, (span, message)| {
                error_cpn.set_message(message);
                Self::encode_span_data(tcx, &span.data(), error_cpn.init_span());
            });
            msg_cpn
        }

        fn is_sysroot_crate(tcx: TyCtxt<'tcx>, cnum: rustc_hir::def_id::CrateNum) -> bool {
            super::is_sysroot_crate(tcx, cnum)
        }

        /// Soundness: VeriFast knows the items of the standard library by their paths, which start with `std::` or `core::`.
        /// The things that give another item such a path:
        /// - an item of this crate in (or that is) a root item named `std` or `core`,
        /// - `extern crate x as std`, where x is not a library crate of the compiler (`extern crate alloc as std` is fine),
        /// - a loaded crate that is named std or core, but is not the compiler's.
        /// SOUNDNESS (G283). Also the opposite: what gives the items of the standard library other paths, by which VeriFast does not know them. That
        /// takes `#![no_core]`, with e.g. `extern crate core as k`. Send, Sync and UnsafeCell stand for all items.
        fn std_lookalikes(tcx: TyCtxt<'tcx>) -> Vec<Span> {
            let is_reserved = |name: &str| name == "std" || name == "core";
            let mut spans = Vec::new();
            for def_id in tcx.hir_crate_items(()).definitions() {
                match tcx.def_kind(def_id) {
                    hir::def::DefKind::ExternCrate => {
                        let is_real = tcx
                            .extern_mod_stmt_cnum(def_id)
                            .is_some_and(|cnum| Self::is_sysroot_crate(tcx, cnum));
                        if is_reserved(tcx.item_name(def_id).as_str()) && !is_real {
                            spans.push(tcx.def_span(def_id));
                        }
                    }
                    hir::def::DefKind::Use => {}
                    _ => {
                        let def_id = def_id.to_def_id();
                        if tcx.opt_parent(def_id).is_some_and(|parent| parent.is_crate_root())
                            && tcx.opt_item_name(def_id).is_some_and(|name| is_reserved(name.as_str()))
                        {
                            spans.push(tcx.def_span(def_id));
                        }
                    }
                }
            }
            for cnum in tcx.crates(()) {
                if is_reserved(tcx.crate_name(*cnum).as_str()) && !Self::is_sysroot_crate(tcx, *cnum) {
                    spans.push(tcx.def_span(rustc_hir::def_id::CRATE_DEF_ID));
                }
            }
            let known_items = [
                (tcx.get_diagnostic_item(rustc_span::sym::Send), "marker::Send"),
                (tcx.lang_items().sync_trait(), "marker::Sync"),
                (tcx.lang_items().unsafe_cell_type(), "cell::UnsafeCell"),
            ];
            let has_other_path = known_items.iter().any(|(def_id, name)| {
                def_id.is_some_and(|def_id| {
                    let path = tcx.def_path_str(def_id);
                    path != format!("std::{name}") && path != format!("core::{name}")
                })
            });
            if has_other_path {
                let extern_crate = tcx.hir_crate_items(()).definitions().find(|def_id| {
                    tcx.def_kind(*def_id) == hir::def::DefKind::ExternCrate && !is_reserved(tcx.item_name(*def_id).as_str())
                });
                spans.push(tcx.def_span(extern_crate.unwrap_or(rustc_hir::def_id::CRATE_DEF_ID)));
            }
            spans
        }

        /// Soundness: the specs in an -extern_spec file for a crate `foo` are for the paths that start with `foo::`. The names
        /// whose paths can be those of other items than the items of the one crate that really has that name:
        /// - the names of this crate's root items (a module, but also e.g. an enum or a fn can have items in it),
        /// - `foo` for `extern crate x as foo`, where x is not named foo,
        /// - the names that two or more of the loaded crates have.
        fn root_names(tcx: TyCtxt<'tcx>) -> Vec<(rustc_span::Symbol, Span)> {
            let mut names = Vec::new();
            for def_id in tcx.hir_crate_items(()).definitions() {
                let span = tcx.def_span(def_id);
                match tcx.def_kind(def_id) {
                    hir::def::DefKind::ExternCrate => {
                        let name = tcx.item_name(def_id.to_def_id());
                        if tcx.extern_mod_stmt_cnum(def_id).is_none_or(|cnum| tcx.crate_name(cnum) != name) {
                            names.push((name, span));
                        }
                    }
                    hir::def::DefKind::Use | hir::def::DefKind::Macro(..) => {}
                    _ => {
                        let def_id = def_id.to_def_id();
                        if tcx.opt_parent(def_id).is_some_and(|parent| parent.is_crate_root()) {
                            if let Some(name) = tcx.opt_item_name(def_id) {
                                names.push((name, span));
                            }
                        }
                    }
                }
            }
            let mut crate_names = std::collections::HashSet::new();
            for cnum in tcx.crates(()) {
                let name = tcx.crate_name(*cnum);
                if !crate_names.insert(name) {
                    names.push((name, tcx.def_span(rustc_hir::def_id::CRATE_DEF_ID)));
                }
            }
            names
        }

        /// See `NestedItem.constBlockText`.
        fn const_block_text(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::LocalDefId) -> Option<String> {
            let span = tcx.hir_body_owned_by(def_id).value.span;
            if span.from_expansion() {
                return None;
            }
            let text = tcx.sess.source_map().span_to_snippet(span).ok()?;
            let mut scope = Vec::new();
            let mut item = Some(tcx.typeck_root_def_id(def_id.to_def_id()));
            while let Some(item_def_id) = item {
                let generics = tcx.generics_of(item_def_id);
                for param in &generics.own_params {
                    if !matches!(param.kind, GenericParamDefKind::Lifetime) {
                        scope.push(param.name.to_string());
                    }
                }
                for (clause, _) in tcx.clauses_of(item_def_id).clauses {
                    scope.push(format!("{clause}"));
                }
                item = generics.parent;
            }
            Some(format!("[{}] {}", scope.join(", "), text))
        }

        /// See `NestedItem.fnHeader`.
        fn fn_header(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::DefId) -> String {
            let visibility = match tcx.visibility(def_id) {
                ty::Visibility::Public => "pub".to_string(),
                ty::Visibility::Restricted(module) => format!("pub(in crate::{})", tcx.def_path_str(module)),
            };
            let sig = tcx.fn_sig(def_id).skip_binder();
            let is_method = tcx.opt_associated_item(def_id).is_some_and(|item| item.is_method());
            format!(
                "{visibility} {:?}{}{} {:?} {}",
                sig.abi(),
                if sig.c_variadic() { " variadic" } else { "" },
                if is_method { " method" } else { "" },
                tcx.codegen_fn_attrs(def_id),
                Self::attributes(tcx, def_id.expect_local()).join(" ")
            )
        }

        /// Whether it is a fn outside traits and impls, or one without `self` in an inherent impl. See `NestedItem.isPlainInherentFn`.
        fn is_fn_without_self(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::LocalDefId) -> bool {
            match tcx.def_kind(def_id) {
                rustc_hir::def::DefKind::Fn => true,
                rustc_hir::def::DefKind::AssocFn => {
                    tcx.inherent_impl_of_assoc(def_id.to_def_id()).is_some() && !tcx.associated_item(def_id).is_method()
                }
                _ => false,
            }
        }

        /// For a fn: what `NestedItem.isPlainFn` says, apart from where it is.
        fn is_plain(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::LocalDefId) -> bool {
            let sig = tcx.fn_sig(def_id).skip_binder();
            sig.abi() == rustc_abi::ExternAbi::Rust
                && !sig.c_variadic()
                && !tcx.is_const_fn(def_id.to_def_id())
                && !tcx.asyncness(def_id).is_async()
                && Self::attributes(tcx, def_id).is_empty()
        }

        /// See `NestedItem.fnHeader`. `#[inline]` does not change what a closure does.
        fn closure_header(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::LocalDefId) -> String {
            let mut header = "closure".to_string();
            for attribute in Self::attributes(tcx, def_id) {
                if !attribute.starts_with("#[attr = Inline(") {
                    header = header + " " + &attribute;
                }
            }
            header
        }

        /// The attributes of a fn or closure, without doc comments, lint levels and cfg. The attributes that matter are not only those for code
        /// generation: there is also e.g. #[rustc_intrinsic].
        fn attributes(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::LocalDefId) -> Vec<String> {
            Self::attributes_except(tcx, def_id, |_| false)
        }

        /// See `NestedItem.unusualAttributes`.
        fn unusual_attributes(tcx: TyCtxt<'tcx>, def_id: rustc_hir::def_id::LocalDefId) -> Vec<String> {
            use rustc_hir::attrs::AttributeKind;
            Self::attributes_except(tcx, def_id, |attribute| {
                matches!(
                    attribute,
                    rustc_hir::Attribute::Parsed(
                        AttributeKind::AutomaticallyDerived
                            | AttributeKind::Cold
                            | AttributeKind::Coverage(..)
                            | AttributeKind::Deprecated { .. }
                            | AttributeKind::Doc(..)
                            | AttributeKind::Inline(..)
                            | AttributeKind::MustUse { .. }
                            | AttributeKind::NonExhaustive(..)
                            | AttributeKind::Optimize(..)
                            | AttributeKind::Repr { .. }
                            | AttributeKind::RustcConstStability { .. }
                            | AttributeKind::Stability { .. }
                            | AttributeKind::TrackCaller(..)
                    )
                )
            })
        }

        fn attributes_except(
            tcx: TyCtxt<'tcx>,
            def_id: rustc_hir::def_id::LocalDefId,
            is_left_out: impl Fn(&rustc_hir::Attribute) -> bool,
        ) -> Vec<String> {
            let hir_tcx: &dyn rustc_hir::intravisit::HirTyCtxt<'_> = &tcx;
            tcx.hir_attrs(tcx.local_def_id_to_hir_id(def_id))
                .iter()
                .filter(|attribute| !is_left_out(attribute))
                .filter(|attribute| {
                    // What is left of a #[cfg] or #[cfg_attr]; it includes spans
                    let is_cfg_trace = matches!(
                        attribute,
                        rustc_hir::Attribute::Parsed(
                            rustc_hir::attrs::AttributeKind::CfgTrace(..) | rustc_hir::attrs::AttributeKind::CfgAttrTrace(..)
                        )
                    );
                    attribute.is_doc_comment().is_none() && !is_cfg_trace
                })
                .map(|attribute| rustc_hir_pretty::attribute_to_string(&hir_tcx, attribute).trim().to_string())
                .filter(|text| !["allow", "expect", "warn", "deny", "forbid"].iter().any(|level| text.starts_with(&format!("#[{level}("))))
                .collect()
        }

        /// Exports all fns and closures, and whatever else is declared inside one. This goes by rustc's definitions, not by spans: the
        /// span of an item that comes from a macro can be anywhere. The paths are those of the bodies (`Body.defPath`).
        fn encode_nested_items(&mut self, vf_mir_cpn: &mut vf_mir_cpn::Builder<'_>) {
            use rustc_hir::def::DefKind;
            let tcx = self.tcx;
            let local_def_ids: Vec<_> = tcx.iter_local_def_id().collect();
            let mut nested_items = Vec::new();
            let mut const_bodies = Vec::new();
            let mut body_texts: std::collections::HashMap<rustc_hir::def_id::DefId, String> = self
                .bodies
                .iter()
                .map(|(body, _)| (body.source.def_id(), crate::comparison_text::body_text(tcx, body)))
                .collect();
            for def_id in &self.stolen_bodies {
                body_texts.insert(def_id.to_def_id(), crate::comparison_text::optimized_body_text(tcx, *def_id));
            }
            for def_id in tcx.hir_body_owners() {
                if matches!(tcx.def_kind(def_id), DefKind::Const | DefKind::AssocConst | DefKind::AnonConst | DefKind::Static { .. }) {
                    body_texts.insert(def_id.to_def_id(), crate::comparison_text::const_body_text(tcx, def_id));
                }
            }
            let fns_used_as_values = crate::comparison_text::fns_used_as_values(tcx);
            let fns_whose_text_matters = crate::comparison_text::fns_whose_text_matters(tcx);
            for def_id in local_def_ids {
                let def_kind = tcx.def_kind(def_id);
                if matches!(
                    def_kind,
                    DefKind::LifetimeParam
                        | DefKind::TyParam
                        | DefKind::ConstParam
                        | DefKind::Field
                        | DefKind::Variant
                        | DefKind::Ctor(..)
                        | DefKind::OpaqueTy
                ) {
                    // Part of another definition.
                    continue;
                }
                let has_body = |def_kind| matches!(def_kind, DefKind::Fn | DefKind::AssocFn | DefKind::Closure);
                let mut enclosing_fns = Vec::new();
                let mut ancestor = def_id;
                while let Some(parent) = tcx.opt_local_parent(ancestor) {
                    if has_body(tcx.def_kind(parent)) {
                        enclosing_fns.push(super::unique_path(tcx, parent.to_def_id()));
                    }
                    ancestor = parent;
                }
                if !enclosing_fns.is_empty() || has_body(def_kind) {
                    // `Static { .. }` -> `Static`
                    let is_const_block = def_kind == DefKind::AnonConst
                        && matches!(tcx.hir_node_by_def_id(def_id), rustc_hir::Node::ConstBlock(_));
                    let kind: String = if is_const_block {
                        "ConstBlock".to_string()
                    } else {
                        format!("{def_kind:?}").chars().take_while(|c| c.is_ascii_alphanumeric()).collect()
                    };
                    let const_block_text = if is_const_block {
                        Self::const_block_text(tcx, def_id).unwrap_or_default()
                    } else {
                        String::new()
                    };
                    let fn_header = if matches!(def_kind, DefKind::Fn | DefKind::AssocFn) {
                        Self::fn_header(tcx, def_id.to_def_id())
                    } else if def_kind == DefKind::Closure {
                        Self::closure_header(tcx, def_id)
                    } else {
                        String::new()
                    };
                    // Not recorded: e.g. two consts can be called `_`. If the MIR mentions the item, its path is recorded there.
                    let path = super::unique_path_core(tcx, def_id.to_def_id());
                    nested_items.push((def_id, path, kind, enclosing_fns, const_block_text, fn_header));
                } else if let Some(text) = body_texts.get(&def_id.to_def_id()) {
                    const_bodies.push((crate::identity::identity(tcx, def_id.to_def_id()), text));
                }
            }
            vf_mir_cpn.fill_const_bodies(&const_bodies, |mut const_body_cpn, (path, text)| {
                const_body_cpn.set_const_path(path);
                const_body_cpn.set_const_text(text);
            });
            vf_mir_cpn.fill_nested_items(&nested_items, |mut item_cpn, (def_id, def_path, kind, enclosing_fns, const_block_text, fn_header)| {
                item_cpn.set_body_text(body_texts.get(&def_id.to_def_id()).map_or("", |text| text.as_str()));
                item_cpn.set_text_matters(fns_whose_text_matters.contains(def_id));
                item_cpn.set_used_as_value(fns_used_as_values.contains(&def_id.to_def_id()));
                item_cpn.set_is_plain_fn(tcx.def_kind(*def_id) == DefKind::Fn && Self::is_plain(tcx, *def_id));
                item_cpn.set_is_plain_inherent_fn(Self::is_fn_without_self(tcx, *def_id) && Self::is_plain(tcx, *def_id));
                item_cpn.set_unusual_attributes(&Self::unusual_attributes(tcx, *def_id).join(" "));
                if matches!(tcx.def_kind(*def_id), DefKind::Fn | DefKind::AssocFn) {
                    item_cpn.set_fn_signature(&crate::comparison_text::signature_text(tcx, def_id.to_def_id()));
                }
                item_cpn.set_fn_header(fn_header);
                item_cpn.set_const_block_text(const_block_text);
                item_cpn.set_item_path(def_path);
                item_cpn.set_item_kind(kind);
                item_cpn.fill_enclosing_fns(enclosing_fns.iter().map(|s| s.as_str()));
            });
        }

        fn encode_trait_impls(&mut self, vf_mir_cpn: &mut vf_mir_cpn::Builder<'_>) {
            let tcx = self.tcx;
            let freeze_impls: Vec<Span> = tcx
                .lang_items()
                .freeze_trait()
                .map(|freeze_did| {
                    tcx.all_impls(freeze_did)
                        .filter(|impl_did| impl_did.is_local() && tcx.impl_polarity(*impl_did) != ty::ImplPolarity::Negative)
                        .map(|impl_did| tcx.def_span(impl_did))
                        .collect()
                })
                .unwrap_or_default();
            vf_mir_cpn.fill_explicit_freeze_impls(&freeze_impls, |span_cpn, span| {
                Self::encode_span_data(tcx, &span.data(), span_cpn);
            });

            let mut enc_ctx = EncCtx::new(self.tcx, EncKind::Other, LinkedList::new(), Vec::new());
            vf_mir_cpn.fill_trait_impls(&self.trait_impls, |mut trait_impl_cpn, trait_impl| {
                trace!("Encoding trait impl");
                let trait_ref = self
                    .tcx
                    .impl_trait_ref(trait_impl.def_id)
                    .skip_binder();
                trait_impl_cpn.fill_gen_args(trait_ref.args, |gen_arg_cpn, gen_arg| {
                    Self::encode_gen_arg(enc_ctx.tcx, &mut enc_ctx, gen_arg, gen_arg_cpn);
                });
                Self::encode_span_data(
                    self.tcx,
                    &trait_impl.span.data(),
                    trait_impl_cpn.reborrow().init_span(),
                );
                trait_impl_cpn.set_is_unsafe(trait_impl.is_unsafe);
                trait_impl_cpn.set_is_negative(trait_impl.is_negative);
                trait_impl_cpn.set_is_only_candidate(Self::impl_is_only_candidate(self.tcx, trait_impl.def_id.to_def_id()));
                trait_impl_cpn.fill_generics(
                    &self.tcx.generics_of(trait_impl.def_id).own_params,
                    |generic_param_cpn, generic_param| {
                        Self::encode_generic_param_def(generic_param, generic_param_cpn);
                    },
                );
                if trait_impl.self_ty_is_struct {
                    trait_impl_cpn.fill_clauses(
                        self.tcx.clauses_of(trait_impl.def_id).clauses,
                        |clause_cpn, clause| {
                            Self::encode_clause(&mut enc_ctx, clause, clause_cpn);
                        },
                    );
                }
                trait_impl_cpn.set_of_trait(&self.tcx.def_path_str(trait_impl.of_trait));
                trait_impl_cpn.set_self_ty(&trait_impl.self_ty);
                trait_impl_cpn.set_self_ty_is_struct(trait_impl.self_ty_is_struct);
                trait_impl_cpn.fill_items(&trait_impl.items, |mut item_cpn, item| {
                    item_cpn.set_name(&item.name); 
                    item_cpn.set_def_id(&item.def_id);
                    item_cpn.set_is_external_unsafe(item.is_external_unsafe);
                });
            });
        }

        /// The types that VeriFast might not tell apart from `ty` (G190), as patterns with inference variables, or None if
        /// this is not known. VeriFast drops `UnsafeCell` and `ManuallyDrop` and does not distinguish `*const T` from
        /// `*mut T`. It also drops the parameter types of function pointers and maps closures to `()`; such types are not
        /// handled here (None). `with_wrappers`: whether those with more `UnsafeCell`s and `ManuallyDrop`s are included.
        pub(super) fn vf_lookalikes(
            tcx: TyCtxt<'tcx>,
            infcx: &rustc_infer::infer::InferCtxt<'tcx>,
            ty: ty::Ty<'tcx>,
            with_wrappers: bool,
        ) -> Option<Vec<ty::Ty<'tcx>>> {
            const MAX_COUNT: usize = 500;
            let lookalikes = |ty| Self::vf_lookalikes(tcx, infcx, ty, with_wrappers);
            let of_args = |args: &[ty::GenericArg<'tcx>]| -> Option<Vec<Vec<ty::GenericArg<'tcx>>>> {
                let mut result = vec![Vec::new()];
                for arg in args {
                    let alternatives: Vec<ty::GenericArg<'tcx>> = match arg.as_type() {
                        Some(ty) => lookalikes(ty)?.into_iter().map(|ty| ty.into()).collect(),
                        None => vec![*arg],
                    };
                    if result.len() * alternatives.len() > MAX_COUNT {
                        return None;
                    }
                    result = result
                        .iter()
                        .flat_map(|prefix: &Vec<_>| {
                            alternatives.iter().map(|alternative| {
                                let mut args = prefix.clone();
                                args.push(*alternative);
                                args
                            })
                        })
                        .collect();
                }
                Some(result)
            };
            let mut result: Vec<ty::Ty<'tcx>> = match *ty.kind() {
                ty::TyKind::Infer(_) => return Some(vec![ty]),
                ty::TyKind::Adt(def, args) if def.is_unsafe_cell() || def.is_manually_drop() => {
                    return lookalikes(args.type_at(0));
                }
                ty::TyKind::Bool
                | ty::TyKind::Char
                | ty::TyKind::Int(_)
                | ty::TyKind::Uint(_)
                | ty::TyKind::Float(_)
                | ty::TyKind::Str
                | ty::TyKind::Never => vec![ty],
                ty::TyKind::Slice(elem) => {
                    lookalikes(elem)?.into_iter().map(|elem| ty::Ty::new_slice(tcx, elem)).collect()
                }
                ty::TyKind::Array(elem, len) => lookalikes(elem)?
                    .into_iter()
                    .map(|elem| ty::Ty::new_array_with_const_len(tcx, elem, len))
                    .collect(),
                ty::TyKind::RawPtr(pointee, _) => lookalikes(pointee)?
                    .into_iter()
                    .flat_map(|pointee| [ty::Ty::new_imm_ptr(tcx, pointee), ty::Ty::new_mut_ptr(tcx, pointee)])
                    .collect(),
                ty::TyKind::Ref(region, pointee, mutability) => lookalikes(pointee)?
                    .into_iter()
                    .map(|pointee| ty::Ty::new_ref(tcx, region, pointee, mutability))
                    .collect(),
                // Not if with_wrappers: the check for G190 still takes `()` to be like a closure.
                ty::TyKind::Tuple(elems) if !elems.is_empty() || !with_wrappers => {
                    let elems: Vec<ty::GenericArg<'tcx>> = elems.iter().map(|elem| elem.into()).collect();
                    of_args(&elems)?
                        .into_iter()
                        .map(|elems| {
                            let elems: Vec<ty::Ty<'tcx>> = elems.iter().map(|elem| elem.expect_ty()).collect();
                            ty::Ty::new_tup(tcx, &elems)
                        })
                        .collect()
                }
                ty::TyKind::Adt(def, args) => {
                    of_args(args)?.into_iter().map(|args| ty::Ty::new_adt(tcx, def, tcx.mk_args(&args))).collect()
                }
                _ => return None,
            };
            if with_wrappers {
                for wrapper in [tcx.lang_items().unsafe_cell_type()?, tcx.lang_items().manually_drop()?] {
                    let content = infcx.next_ty_var(rustc_span::DUMMY_SP);
                    result.push(ty::Ty::new_adt(tcx, tcx.adt_def(wrapper), tcx.mk_args(&[content.into()])));
                }
            }
            if result.len() > MAX_COUNT { None } else { Some(result) }
        }

        /// Whether the impl `other` might apply to an instance of the header of the impl `impl_def_id`, or to a trait
        /// reference that VeriFast might not tell apart from one (G190). As for another_impl_might_apply, the where-clauses
        /// of `other` count, those of `impl_def_id` do not, and anything that cannot be decided counts as "might apply".
        fn impl_might_apply_to_lookalike(
            tcx: TyCtxt<'tcx>,
            impl_def_id: rustc_hir::def_id::DefId,
            other: rustc_hir::def_id::DefId,
        ) -> bool {
            use rustc_infer::infer::{DefineOpaqueTypes, TyCtxtInferExt};
            use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;
            use rustc_trait_selection::traits::{Obligation, ObligationCause};

            let infcx = tcx
                .infer_ctxt()
                .with_next_trait_solver(tcx.next_trait_solver_in_coherence())
                .build(ty::TypingMode::Coherence);
            let param_env = ty::ParamEnv::empty();
            let args = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, impl_def_id);
            let header = tcx.impl_trait_ref(impl_def_id).instantiate(tcx, args).skip_norm_wip();
            let mut headers: Vec<Vec<ty::GenericArg<'tcx>>> = vec![Vec::new()];
            for arg in header.args.iter() {
                let alternatives: Vec<ty::GenericArg<'tcx>> = if let Some(ty) = arg.as_type() {
                    let Some(tys) = Self::vf_lookalikes(tcx, &infcx, ty, true) else { return true };
                    tys.into_iter().map(|ty| ty.into()).collect()
                } else if arg.as_const().is_some() {
                    // VeriFast's projection types do not include the trait's const args.
                    vec![infcx.next_const_var(rustc_span::DUMMY_SP).into()]
                } else {
                    vec![arg]
                };
                headers = headers
                    .iter()
                    .flat_map(|prefix| {
                        alternatives.iter().map(|alternative| {
                            let mut args = prefix.clone();
                            args.push(*alternative);
                            args
                        })
                    })
                    .collect();
                if headers.len() > 2000 {
                    return true;
                }
            }
            headers.iter().any(|header_args| {
                infcx.probe(|_| {
                    let header = ty::TraitRef::new_from_args(tcx, header.def_id, tcx.mk_args(header_args));
                    let other_args = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, other);
                    let other_header = tcx.impl_trait_ref(other).instantiate(tcx, other_args).skip_norm_wip();
                    let Ok(unified) = infcx
                        .at(&ObligationCause::dummy(), param_env)
                        .eq(DefineOpaqueTypes::Yes, header, other_header)
                    else {
                        return false;
                    };
                    unified.obligations.iter().all(|o| infcx.predicate_may_hold(o))
                        && tcx.clauses_of(other).instantiate(tcx, other_args).iter().all(|(clause, _)| {
                            infcx.predicate_may_hold(&Obligation::new(
                                tcx,
                                ObligationCause::dummy(),
                                param_env,
                                clause.skip_norm_wip().as_predicate(),
                            ))
                        })
                })
            })
        }

        /// Whether some impl of the trait of `impl_def_id` other than `impl_def_id` itself might apply to an instance
        /// of `impl_def_id`'s header. The other impl's where-clauses count (it does not apply where one of them cannot
        /// hold), but those of `impl_def_id` do not: the answer "no" must hold for EVERY instance of the header. This
        /// is rustc's overlap check (rustc_trait_selection::traits::coherence::overlap) without the first impl's
        /// where-clauses. Anything rustc cannot decide counts as "might apply".
        fn another_impl_might_apply(tcx: TyCtxt<'tcx>, impl_def_id: rustc_hir::def_id::DefId) -> bool {
            use rustc_infer::infer::{DefineOpaqueTypes, TyCtxtInferExt};
            use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;
            use rustc_trait_selection::traits::{Obligation, ObligationCause};

            let trait_def_id = tcx.impl_trait_ref(impl_def_id).skip_binder().def_id;
            tcx.all_impls(trait_def_id).filter(|other| *other != impl_def_id).any(|other| {
                let infcx = tcx
                    .infer_ctxt()
                    .with_next_trait_solver(tcx.next_trait_solver_in_coherence())
                    .build(ty::TypingMode::Coherence);
                let param_env = ty::ParamEnv::empty();
                let args = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, impl_def_id);
                let other_args = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, other);
                let header = tcx.impl_trait_ref(impl_def_id).instantiate(tcx, args).skip_norm_wip();
                let other_header = tcx.impl_trait_ref(other).instantiate(tcx, other_args).skip_norm_wip();
                let Ok(unified) = infcx
                    .at(&ObligationCause::dummy(), param_env)
                    .eq(DefineOpaqueTypes::Yes, header, other_header)
                else {
                    return false;
                };
                unified.obligations.iter().all(|o| infcx.predicate_may_hold(o))
                    && tcx.clauses_of(other).instantiate(tcx, other_args).iter().all(|(clause, _)| {
                        infcx.predicate_may_hold(&Obligation::new(
                            tcx,
                            ObligationCause::dummy(),
                            param_env,
                            clause.skip_norm_wip().as_predicate(),
                        ))
                    })
            })
        }

        /// Whether `impl_def_id` is the impl that applies to every instance of its header that implements the trait (G141).
        /// rustc has checked that the trait is implemented at each call, so some impl applies. It must be this one if
        /// - no other impl in this crate or its dependencies might apply to any instance of the header, and
        /// - no crate that depends on this one can add such an impl. The orphan rule ensures that if the trait has no type
        ///   or const params and the self type is an ADT that is not `#[fundamental]` (as `Box` is), because then neither
        ///   the trait nor the self type can be local to that crate. Otherwise, coherence ensures it only if the impl has no
        ///   where-clauses other than `Sized` and no `default` items (which could be specialized).
        /// The local trait impl item that rustc runs for a call of trait fn `def_id` at `args` (Ch10, `String[idx..]` through
        /// `impl<I: SliceIndex<str>> Index<I> for String`). Only when the args are fully known (no type or const params),
        /// rustc resolves the call to a non-`default` item of a local trait impl, and that impl is not marked
        /// is_only_candidate (those calls are routed already). Sound: it is the fn that runs for these types, so no other
        /// impl, here or in another crate, can apply to this call.
        fn resolved_local_impl_item(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            def_id: rustc_hir::def_id::DefId,
            args: ty::GenericArgsRef<'tcx>,
        ) -> Option<rustc_hir::def_id::DefId> {
            Self::resolved_local_impl_instance(tcx, typing_env, def_id, args).map(|instance| instance.def_id())
        }

        /// As resolved_local_impl_item, with the impl item's own generic args.
        fn resolved_local_impl_instance(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            def_id: rustc_hir::def_id::DefId,
            args: ty::GenericArgsRef<'tcx>,
        ) -> Option<ty::Instance<'tcx>> {
            use ty::TypeVisitableExt;
            tcx.trait_of_assoc(def_id)?;
            if args.has_non_region_param() || args.has_infer() || args.has_escaping_bound_vars() {
                return None;
            }
            let args = tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(args)).ok()?;
            let instance = match ty::Instance::try_resolve(tcx, typing_env, def_id, args) {
                Ok(Some(instance @ ty::Instance { def: ty::InstanceKind::Item(_), .. })) => instance,
                _ => return None,
            };
            let callee = instance.def_id();
            // A closure called through `Fn::call` resolves to the closure itself, which is no impl item (and
            // `defaultness` on it is an ICE).
            if !callee.is_local() || tcx.def_kind(callee) != rustc_hir::def::DefKind::AssocFn {
                return None;
            }
            if tcx.defaultness(callee).is_default() {
                return None;
            }
            let impl_did = tcx.impl_of_assoc(callee)?;
            if !matches!(tcx.def_kind(impl_did), rustc_hir::def::DefKind::Impl { of_trait: true }) {
                return None;
            }
            if Self::impl_is_only_candidate(tcx, impl_did) {
                return None;
            }
            Some(instance)
        }

        /// The projections in the instantiated signatures of the calls that resolved_local_impl_item routes, with rustc's
        /// normalisation of each (Ch10: `&<RangeFrom<usize> as SliceIndex<str>>::Output` in `String::index`'s result is
        /// `&str`, by core's impl). Exported as `routedProjections` and registered as concrete projection equalities.
        ///
        /// SOUNDNESS: a projection is kept only if it is fully concrete (no type, const or lifetime params, no infer or
        /// bound vars, no lifetimes at all, no const args, no nested aliases) and its normal form is too. Then the
        /// equality is rustc's own normalisation in the empty (fully monomorphized) environment, so it holds wherever
        /// the projection occurs, whatever the caller's where-clauses. VeriFast's projection types can also stand for
        /// trait references it does not tell apart from this one (G190, e.g. `*const T` / `*mut T`, `UnsafeCell<T>` /
        /// `T`); so the projection is dropped if any such lookalike trait reference other than itself might implement
        /// the trait (rustc, coherence mode: "might" counts as yes). A lookalike that does not implement the trait has
        /// no such projection in a well-typed program.
        fn routed_projections(&self) -> Vec<(ty::AliasTy<'tcx>, ty::Ty<'tcx>, Span)> {
            use rustc_infer::infer::TyCtxtInferExt;
            use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;
            use rustc_trait_selection::traits::{Obligation, ObligationCause};
            use ty::TypeVisitableExt;
            let tcx = self.tcx;
            let mut result: Vec<(ty::AliasTy<'tcx>, ty::Ty<'tcx>, Span)> = Vec::new();
            for (body, _) in &self.bodies {
                let typing_env = body.typing_env(tcx);
                for bb in body.basic_blocks.iter() {
                    let mir::TerminatorKind::Call { func, fn_span, .. } = &bb.terminator().kind else { continue };
                    let Some((def_id, substs)) = func.const_fn_def() else { continue };
                    let Some(instance) = Self::resolved_local_impl_instance(tcx, typing_env, def_id, substs) else { continue };
                    let sig = tcx.fn_sig(instance.def_id()).instantiate(tcx, instance.args).skip_normalization().skip_binder();
                    for ty in sig.inputs_and_output.iter() {
                        for arg in ty.walk() {
                            let Some(t) = arg.as_type() else { continue };
                            let ty::TyKind::Alias(_, alias) = *t.kind() else { continue };
                            let ty::AliasTyKind::Projection { def_id: assoc_did } = alias.kind else { continue };
                            if alias.args.has_param()
                                || alias.args.has_infer()
                                || alias.args.has_escaping_bound_vars()
                                || alias.args.has_aliases()
                                || alias.args.iter().any(|a| a.as_region().is_some() || a.as_const().is_some())
                                || t.walk().any(|a| a.as_region().is_some())
                            {
                                continue;
                            }
                            let trait_did = tcx.parent(assoc_did);
                            if alias.args.len() != tcx.generics_of(trait_did).count() {
                                continue; // a generic associated type's own args
                            }
                            if result.iter().any(|(a, _, _)| *a == alias) {
                                continue;
                            }
                            let Ok(norm) = tcx.try_normalize_erasing_regions(
                                ty::TypingEnv::fully_monomorphized(),
                                ty::Unnormalized::new(t),
                            ) else {
                                continue;
                            };
                            if norm == t || norm.has_aliases() || norm.has_param() || norm.walk().any(|a| a.as_region().is_some()) {
                                continue;
                            }
                            // G190: no lookalike trait reference other than this one may implement the trait. Judged
                            // against the impls of this crate and its dependencies as they are (not in coherence mode,
                            // which also counts impls a future version of an upstream crate might add: those are not
                            // the crates being verified). A crate that depends on this one cannot add an impl for a
                            // lookalike either (orphan rule): the lookalikes have no params, and their only unknowns
                            // are the contents of the UnsafeCell / ManuallyDrop wrappers, which are not #[fundamental],
                            // so no unknown can make a type of that crate local. The guard below refuses the
                            // projection if that ever changes (an unknown directly under a fundamental type or bare).
                            let infcx = tcx.infer_ctxt().build(ty::TypingMode::non_body_analysis());
                            let mut refs: Vec<Vec<ty::GenericArg<'tcx>>> = vec![Vec::new()];
                            let mut too_many = false;
                            for a in alias.args.iter() {
                                let alternatives: Vec<ty::GenericArg<'tcx>> = match a.as_type() {
                                    Some(ty) => match Self::vf_lookalikes(tcx, &infcx, ty, true) {
                                        Some(tys) => tys.into_iter().map(|ty| ty.into()).collect(),
                                        None => {
                                            too_many = true;
                                            break;
                                        }
                                    },
                                    None => vec![a],
                                };
                                refs = refs
                                    .iter()
                                    .flat_map(|prefix| {
                                        alternatives.iter().map(|alt| {
                                            let mut args = prefix.clone();
                                            args.push(*alt);
                                            args
                                        })
                                    })
                                    .collect();
                                if refs.len() > 2000 {
                                    too_many = true;
                                    break;
                                }
                            }
                            if too_many {
                                continue;
                            }
                            let unknown_could_be_downstream = refs.iter().flatten().any(|arg| {
                                arg.walk().any(|a| match a.as_type().map(|t| *t.kind()) {
                                    Some(ty::TyKind::Infer(_)) => {
                                        // Only as the content of an UnsafeCell or ManuallyDrop wrapper.
                                        !arg.walk().any(|outer| {
                                            outer.as_type().is_some_and(|o| match *o.kind() {
                                                ty::TyKind::Adt(def, args) => {
                                                    (def.is_unsafe_cell() || def.is_manually_drop())
                                                        && args.type_at(0) == a.expect_ty()
                                                }
                                                _ => false,
                                            })
                                        })
                                    }
                                    Some(ty::TyKind::Ref(_, inner, _)) => inner.is_ty_var(),
                                    Some(ty::TyKind::Adt(def, args)) => {
                                        def.is_fundamental() && args.types().any(|t| t.is_ty_var())
                                    }
                                    _ => false,
                                })
                            });
                            if unknown_could_be_downstream {
                                continue;
                            }
                            let lookalike_might_apply = refs.iter().any(|args| {
                                let args = tcx.mk_args(args);
                                args != alias.args
                                    && infcx.probe(|_| {
                                        let trait_ref = ty::TraitRef::new_from_args(tcx, trait_did, args);
                                        infcx.predicate_may_hold(&Obligation::new(
                                            tcx,
                                            ObligationCause::dummy(),
                                            ty::ParamEnv::empty(),
                                            trait_ref,
                                        ))
                                    })
                            });
                            if lookalike_might_apply {
                                continue;
                            }
                            result.push((alias, norm, *fn_span));
                        }
                    }
                }
            }
            result
        }

        fn encode_routed_projections(&mut self, vf_mir_cpn: &mut vf_mir_cpn::Builder<'_>) {
            let mut enc_ctx = EncCtx::new(self.tcx, EncKind::Other, LinkedList::new(), Vec::new());
            let projections = self.routed_projections();
            let tcx = self.tcx;
            vf_mir_cpn.fill_routed_projections(&projections, |mut def_cpn, (alias, norm, span)| {
                Self::encode_span_data(tcx, &span.data(), def_cpn.reborrow().init_span());
                let assoc_did = match alias.kind {
                    ty::AliasTyKind::Projection { def_id } => def_id,
                    _ => unreachable!(),
                };
                def_cpn.set_of_trait(&tcx.def_path_str(tcx.parent(assoc_did)));
                def_cpn.fill_gen_args(alias.args.iter(), |gen_arg_cpn, gen_arg| {
                    Self::encode_gen_arg(tcx, &mut enc_ctx, gen_arg, gen_arg_cpn);
                });
                def_cpn.fill_params(std::iter::empty::<&str>());
                def_cpn.set_name(tcx.item_name(assoc_did).as_str());
                def_cpn.set_foreign_impl_might_apply(false);
                def_cpn.fill_other_impls(&[] as &[()], |_, _| {});
                Self::encode_ty(tcx, &mut enc_ctx, *norm, def_cpn.init_ty());
            });
        }

        fn impl_is_only_candidate(tcx: TyCtxt<'tcx>, impl_def_id: rustc_hir::def_id::DefId) -> bool {
            let trait_ref = tcx.impl_trait_ref(impl_def_id).skip_binder();
            let orphan_rule_applies = trait_ref.args.iter().skip(1).all(|arg| arg.as_region().is_some())
                && match trait_ref.self_ty().kind() {
                    ty::TyKind::Adt(adt, _) => !adt.is_fundamental(),
                    _ => false,
                };
            let coherence_applies = || {
                tcx.clauses_of(impl_def_id).clauses.iter().all(|(clause, _)| match clause.kind().skip_binder() {
                    ty::ClauseKind::Trait(t) => tcx.lang_items().sized_trait() == Some(t.def_id()),
                    _ => false,
                }) && tcx
                    .associated_items(impl_def_id)
                    .in_definition_order()
                    .all(|item| !tcx.defaultness(item.def_id).is_default())
            };
            (orphan_rule_applies || coherence_applies()) && !Self::another_impl_might_apply(tcx, impl_def_id)
        }

        /// Whether the associated types of a GENERIC impl `impl<C..> Trait for T` (G75) can be exported as rules
        /// `<T as Trait>::Assoc == U` that hold for all C.. for which `<T as Trait>::Assoc` is well-formed. Then
        /// `T: Trait` holds, so some impl applies; it must be this one if no other impl can apply to any instance of T.
        /// This does not need the impl's own where-clauses: rustc has checked the types in the program for
        /// well-formedness. Also:
        /// - the trait has no type or const params, so that no impl in another crate can apply to T either (orphan rule);
        /// - T is not a bare type param (a blanket impl), a trait object or an alias, and mentions all the impl's params.
        fn generic_impl_determines_assoc_types(tcx: TyCtxt<'tcx>, impl_def_id: rustc_hir::def_id::DefId) -> bool {
            use ty::TypeVisitableExt;
            let trait_ref = tcx.impl_trait_ref(impl_def_id).skip_binder();
            if trait_ref.args.iter().skip(1).any(|arg| arg.as_region().is_none()) || trait_ref.has_aliases() {
                return false;
            }
            if matches!(trait_ref.self_ty().kind(), ty::TyKind::Param(_) | ty::TyKind::Dynamic(..)) {
                return false;
            }
            let impl_args = ty::GenericArgs::identity_for_item(tcx, impl_def_id);
            let mentioned: Vec<ty::GenericArg<'tcx>> = trait_ref.args.iter().flat_map(|arg| arg.walk()).collect();
            impl_args.iter().all(|param| mentioned.contains(&param)) && !Self::another_impl_might_apply(tcx, impl_def_id)
        }

        /// The associated type definitions of the local crate's trait impls, for associated types whose own generic
        /// parameters (if any) are lifetimes (G61): those of impls without generic parameters, and those of the generic
        /// impls that determine them (G75, see generic_impl_determines_assoc_types).
        fn encode_concrete_assoc_types(&mut self, vf_mir_cpn: &mut vf_mir_cpn::Builder<'_>) {
            let mut enc_ctx = EncCtx::new(self.tcx, EncKind::Other, LinkedList::new(), Vec::new());
            let mut defs = Vec::new();
            for (_trait_def_id, impls) in self.tcx.all_local_trait_impls(()).iter() {
                for impl_def_id in impls {
                    let impl_def_id = impl_def_id.to_def_id();
                    let is_generic = !self.tcx.generics_of(impl_def_id).own_params.is_empty();
                    if is_generic && !Self::generic_impl_determines_assoc_types(self.tcx, impl_def_id) {
                        continue;
                    }
                    for item in self.tcx.associated_items(impl_def_id).in_definition_order() {
                        // A generic associated type is included if its own generic params are lifetimes (G61).
                        // A `default type` of a generic impl can be specialized, so it is not (G75).
                        if item.kind.as_def_kind() == rustc_hir::def::DefKind::AssocTy
                            && self.tcx.generics_of(item.def_id).own_params.iter().all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                            && !(is_generic && self.tcx.defaultness(item.def_id).is_default())
                        {
                            defs.push((impl_def_id, item.def_id, item.name().to_string()));
                        }
                    }
                }
            }
            vf_mir_cpn.fill_concrete_assoc_types(&defs, |mut def_cpn, (impl_def_id, item_def_id, name)| {
                Self::encode_span_data(
                    self.tcx,
                    &self.tcx.def_span(*item_def_id).data(),
                    def_cpn.reborrow().init_span(),
                );
                // The params of a generic impl's rule get names that no Rust param can have (G75): VeriFast looks type
                // params up by name, and the bounds of a fn's own `C` must not be used for the impl's `C`.
                let impl_args_count = self.tcx.generics_of(*impl_def_id).count();
                let mut params: Vec<String> = Vec::new();
                let args = ty::GenericArgs::for_item(self.tcx, *item_def_id, |param, _| {
                    if impl_args_count == 0 {
                        params.push(param.name.to_string());
                        return self.tcx.mk_param_from_def(param);
                    }
                    let fresh_name = format!("{}$impl", param.name);
                    let name = rustc_span::Symbol::intern(&fresh_name);
                    params.push(fresh_name);
                    match param.kind {
                        ty::GenericParamDefKind::Lifetime => {
                            ty::Region::new_early_param(self.tcx, ty::EarlyParamRegion { index: param.index, name }).into()
                        }
                        ty::GenericParamDefKind::Type { .. } => ty::Ty::new_param(self.tcx, param.index, name).into(),
                        ty::GenericParamDefKind::Const { .. } => {
                            ty::Const::new_param(self.tcx, ty::ParamConst::new(param.index, name)).into()
                        }
                    }
                });
                let trait_ref = self.tcx.impl_trait_ref(*impl_def_id).instantiate(self.tcx, args).skip_normalization();
                def_cpn.set_of_trait(&self.tcx.def_path_str(trait_ref.def_id));
                // The associated type's own lifetime params follow the trait's args, as in a projection type
                // `<T as Trait<..>>::Assoc<'p..>`. They follow the impl's params in `args`.
                let gen_args: Vec<ty::GenericArg<'tcx>> = trait_ref.args.iter().chain(args.iter().skip(impl_args_count)).collect();
                def_cpn.fill_gen_args(gen_args.iter().copied(), |gen_arg_cpn, gen_arg| {
                    Self::encode_gen_arg(enc_ctx.tcx, &mut enc_ctx, gen_arg, gen_arg_cpn);
                });
                def_cpn.fill_params(params.iter().map(|s| s.as_str()));
                def_cpn.set_name(name.as_str());
                // The other impls of the trait, for the check that VeriFast tells their headers apart from this one (G190)
                let (local_impls, foreign_impls): (Vec<_>, Vec<_>) = self
                    .tcx
                    .all_impls(trait_ref.def_id)
                    .filter(|other| other != impl_def_id && self.tcx.impl_polarity(*other) != ty::ImplPolarity::Negative)
                    .partition(|other| other.is_local());
                def_cpn.set_foreign_impl_might_apply(
                    foreign_impls.iter().any(|other| Self::impl_might_apply_to_lookalike(self.tcx, *impl_def_id, *other)),
                );
                def_cpn.fill_other_impls(&local_impls, |mut other_cpn, other| {
                    other_cpn.set_might_apply(Self::impl_might_apply_to_lookalike(self.tcx, *impl_def_id, *other));
                    let other_header = self.tcx.impl_trait_ref(*other).skip_binder();
                    other_cpn.fill_gen_args(other_header.args, |gen_arg_cpn, gen_arg| {
                        Self::encode_gen_arg(enc_ctx.tcx, &mut enc_ctx, gen_arg, gen_arg_cpn);
                    });
                });
                let ty = self.tcx.type_of(*item_def_id).instantiate(self.tcx, args).skip_normalization();
                Self::encode_ty(enc_ctx.tcx, &mut enc_ctx, ty, def_cpn.init_ty());
            });
        }

        fn encode_traits(
            &mut self,
            req_adt_defs: &mut Vec<ty::AdtDef<'tcx>>,
            mut vf_mir_cpn: vf_mir_cpn::Builder<'_>,
        ) {
            let mut enc_ctx = EncCtx::new(self.tcx, EncKind::Adt, LinkedList::new(), Vec::new());
            let mut traits_cpn = vf_mir_cpn.reborrow().init_traits();
            for trait_def_id in self.tcx.all_traits_including_private() {
                if trait_def_id.krate != rustc_hir::def_id::LOCAL_CRATE {
                    break; // We assume that the local crate's traits come first.
                }
                let mut traits_cons_cpn = traits_cpn.init_cons();
                let mut trait_cpn = traits_cons_cpn.reborrow().init_h();
                let name = crate::identity::recorded_path(self.tcx, trait_def_id);
                trait_cpn.set_name(&name);
                trait_cpn.set_is_unsafe(self.tcx.trait_def(trait_def_id).safety == hir::Safety::Unsafe);
                // The clauses include `Self: Tr` for the trait Tr itself, which says nothing about its own bounds.
                trait_cpn.set_self_is_freeze(
                    Self::param_trait_bounds(self.tcx.clauses_of(trait_def_id).clauses).iter().any(
                        |(param, bound_did)| {
                            param.index == 0
                                && *bound_did != trait_def_id
                                && Self::trait_implies_freeze(self.tcx, *bound_did)
                        },
                    ),
                );
                Self::encode_visibility(
                    self.tcx.visibility(trait_def_id),
                    trait_cpn.reborrow().init_visibility(),
                );
                let mut required_fns_cpn = trait_cpn.reborrow().init_required_fns();
                for item in self
                    .tcx
                    .associated_items(trait_def_id)
                    .in_definition_order()
                {
                    if item.kind.as_def_kind() == rustc_hir::def::DefKind::AssocFn {
                        let hir_item = self.tcx.hir_expect_trait_item(item.def_id.expect_local());
                        match &hir_item.kind {
                            hir::TraitItemKind::Fn(fn_sig, trait_fn) => {
                                if let hir::TraitFn::Required(arg_names) = trait_fn {
                                    let polysig = self.tcx.fn_sig(item.def_id);
                                    let sig0 = polysig.skip_binder();
                                    let sig = sig0.skip_binder();
                                    let mut required_fns_cons_cpn = required_fns_cpn.init_cons();
                                    let mut required_fn_cpn =
                                        required_fns_cons_cpn.reborrow().init_h();
                                    required_fn_cpn.set_name(&item.name().to_string());
                                    Self::encode_span_data(
                                        self.tcx,
                                        &hir_item.ident.span.data(),
                                        required_fn_cpn.reborrow().init_name_span(),
                                    );
                                    Self::encode_span_data(
                                        self.tcx,
                                        &hir_item.span.data(),
                                        required_fn_cpn.reborrow().init_span(),
                                    );
                                    // Its keywords, its name and the trait itself can each come from a macro.
                                    required_fn_cpn.set_is_from_expansion(
                                        hir_item.span.from_expansion()
                                            || hir_item.ident.span.from_expansion()
                                            || fn_sig.span.from_expansion()
                                            || self.tcx.def_span(trait_def_id).from_expansion(),
                                    );
                                    Self::encode_unsafety(
                                        match fn_sig.header.safety {
                                            hir::HeaderSafety::SafeTargetFeatures => todo!(),
                                            hir::HeaderSafety::Normal(safety) => safety,
                                        },
                                        required_fn_cpn.reborrow().init_unsafety(),
                                    );
                                    // The trait's own lifetime parameters (e.g. `'a` in `Searcher<'a>`), which a call's
                                    // generic arguments list after `Self`, then the function's own. An elided lifetime
                                    // (`&mut self`) is named as encode_region names it in the function's types.
                                    let trait_lifetime_params: Vec<String> = self
                                        .tcx
                                        .generics_of(trait_def_id)
                                        .own_params
                                        .iter()
                                        .filter(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                                        .map(|p| p.name.to_string())
                                        .collect();
                                    let fn_lifetime_params: Vec<String> =
                                        sig0.bound_vars().iter().map(|bound_var| match bound_var {
                                            ty::BoundVariableKind::Ty(bound_ty_kind) => todo!(),
                                            ty::BoundVariableKind::Region(bound_region_kind) => {
                                                match bound_region_kind {
                                                    ty::BoundRegionKind::Anon => todo!(),
                                                    ty::BoundRegionKind::Named(def_id) => {
                                                        let symbol = self.tcx.item_name(def_id);
                                                        if symbol.as_str() == "'_" {
                                                            Self::anonymous_late_bound_lifetime_name(def_id.index.as_usize())
                                                        } else {
                                                            symbol.to_string()
                                                        }
                                                    }
                                                    ty::BoundRegionKind::NamedForPrinting(name) => name.to_string(),
                                                    ty::BoundRegionKind::ClosureEnv => todo!(),
                                                }
                                            }
                                            ty::BoundVariableKind::Const => todo!(),
                                        }).collect();
                                    required_fn_cpn.fill_lifetime_params(
                                        trait_lifetime_params.iter().chain(fn_lifetime_params.iter()).map(|s| s.as_str()).collect::<Vec<_>>().into_iter(),
                                    );
                                    let generic_params: Vec<String> = self
                                        .tcx
                                        .generics_of(trait_def_id)
                                        .own_params
                                        .iter()
                                        .filter(|p| p.index != 0) // `Self`
                                        .chain(self.tcx.generics_of(item.def_id).own_params.iter())
                                        .map(|p| {
                                            if p.name.as_str() == "'_" {
                                                Self::anonymous_early_bound_lifetime_name(p.index)
                                            } else {
                                                p.name.to_string()
                                            }
                                        })
                                        .chain(fn_lifetime_params.iter().cloned())
                                        .collect();
                                    required_fn_cpn.fill_generic_params(generic_params.iter().map(|s| s.as_str()));
                                    let sized_did = self.tcx.lang_items().sized_trait();
                                    let sized_params: Vec<String> = self
                                        .tcx
                                        .clauses_of(trait_def_id)
                                        .clauses
                                        .iter()
                                        .chain(self.tcx.clauses_of(item.def_id).clauses.iter())
                                        .filter_map(|(clause, _)| {
                                            let trait_clause = clause.as_trait_clause()?.no_bound_vars()?;
                                            match trait_clause.self_ty().kind() {
                                                ty::Param(p) if p.index != 0 && Some(trait_clause.def_id()) == sized_did => {
                                                    Some(p.name.to_string())
                                                }
                                                _ => None,
                                            }
                                        })
                                        .collect();
                                    required_fn_cpn.fill_sized_params(sized_params.iter().map(|s| s.as_str()));
                                    required_fn_cpn.fill_inputs(
                                        sig.inputs(),
                                        |input_cpn, input| {
                                            Self::encode_ty(
                                                self.tcx,
                                                &mut enc_ctx,
                                                *input,
                                                input_cpn,
                                            );
                                        },
                                    );
                                    Self::encode_ty(
                                        self.tcx,
                                        &mut enc_ctx,
                                        sig.output(),
                                        required_fn_cpn.reborrow().init_output(),
                                    );
                                    required_fn_cpn
                                        .fill_arg_names(arg_names.iter().map(|n| n.as_ref().map(|i| i.as_str()).unwrap_or("_")));
                                    let contract: Vec<Box<GhostRange>> = self
                                        .annots
                                        .extract_if(|annot| {
                                            annot.end_of_preceding_token_pos()
                                                == Some(hir_item.span.hi())
                                        })
                                        .collect();
                                    required_fn_cpn.fill_contract(&contract, |annot_cpn, annot| {
                                        Self::encode_annotation(self.tcx, annot, annot_cpn);
                                    });
                                    required_fns_cpn = required_fns_cons_cpn.init_t();
                                }
                            }
                            _ => {}
                        }
                    }
                }
                let assoc_types: Vec<(String, u32, bool)> = self
                    .tcx
                    .associated_items(trait_def_id)
                    .in_definition_order()
                    .filter(|item| item.kind.as_def_kind() == rustc_hir::def::DefKind::AssocTy)
                    .map(|item| {
                        let nb_args = ty::GenericArgs::identity_for_item(self.tcx, item.def_id)
                            .iter()
                            .filter(|arg| !matches!(arg.kind(), ty::GenericArgKind::Const(_)))
                            .count()
                            - 1; // Self
                        // An associated type is Sized unless it is declared `?Sized`: its item bounds
                        // (which include the implicit `Sized` bound) then contain `Self::A: Sized`.
                        // SOUNDNESS (G409): they can also be about other types. `type A: ?Sized + Tr<B: Sized>` gives
                        // `<Self::A as Tr>::B: Sized`, which says nothing about A.
                        let sized_did = self.tcx.lang_items().sized_trait();
                        let identity_args = ty::GenericArgs::identity_for_item(self.tcx, item.def_id);
                        let is_sized = self.tcx.item_bounds(item.def_id).skip_binder().iter().any(|clause| {
                            clause.as_trait_clause().and_then(|tc| tc.no_bound_vars()).is_some_and(|tc| {
                                Some(tc.def_id()) == sized_did
                                    && matches!(tc.self_ty().kind(), ty::Alias(_, alias)
                                        if matches!(alias.kind, ty::AliasTyKind::Projection { def_id } if def_id == item.def_id)
                                            && alias.args == identity_args)
                            })
                        });
                        (item.name().to_string(), nb_args as u32, is_sized)
                    })
                    .collect();
                trait_cpn.fill_assoc_types(&assoc_types, |mut assoc_type_cpn, (name, nb_args, is_sized)| {
                    assoc_type_cpn.set_name(name.as_str());
                    assoc_type_cpn.set_nb_args(*nb_args);
                    assoc_type_cpn.set_is_sized(*is_sized);
                });
                traits_cpn = traits_cons_cpn.init_t();
            }
            req_adt_defs.extend(enc_ctx.get_req_adts());
        }

        fn encode_module(
            tcx: TyCtxt<'tcx>,
            mut module_cpn: crate::vf_mir_capnp::module::Builder<'_>,
            module: &Box<Module>,
        ) {
            module_cpn.set_name(&module.name);
            Self::encode_span_data(
                tcx,
                &module.header_span.data(),
                module_cpn.reborrow().init_header_span(),
            );
            Self::encode_span_data(
                tcx,
                &module.body_span.data(),
                module_cpn.reborrow().init_body_span(),
            );
            module_cpn
                .reborrow()
                .fill_submodules(&module.submodules, |module_cpn, module| {
                    Self::encode_module(tcx, module_cpn, module);
                });
            module_cpn.reborrow().fill_ghost_decl_batches(
                &module.ghost_decl_batches,
                |annot_cpn, annot| {
                    Self::encode_annotation(tcx, annot, annot_cpn);
                },
            );
        }

        fn encode_mir(&mut self, mut vf_mir_cpn: vf_mir_cpn::Builder<'_>) {
            let mut req_adt_defs = Vec::new();

            for struct_did in &self.structs {
                req_adt_defs.push(self.tcx.adt_def(struct_did.to_def_id()));
            }

            vf_mir_cpn.fill_ty_aliases(&self.ty_aliases, |mut ty_alias_cpn, ty_alias| {
                let alias_def = self.tcx.type_of(ty_alias.to_def_id());
                ty_alias_cpn.set_def_id(&self.tcx.def_path_str(ty_alias.to_def_id()));
                Self::encode_span_data(
                    self.tcx,
                    &self.tcx.def_span(ty_alias.to_def_id()).data(),
                    ty_alias_cpn.reborrow().init_span(),
                );
                let mut enc_ctx = EncCtx::new(self.tcx, EncKind::Adt, LinkedList::new(), Vec::new());
                ty_alias_cpn.fill_generics(
                    &self.tcx.generics_of(ty_alias.to_def_id()).own_params,
                    |generic_param_cpn, generic_param| {
                        Self::encode_generic_param_def(generic_param, generic_param_cpn);
                    },
                );
                Self::encode_ty(self.tcx, &mut enc_ctx, alias_def.instantiate_identity().skip_normalization(), ty_alias_cpn.reborrow().init_ty());
            });

            // Encode traits (consumes annotations)
            self.encode_traits(&mut req_adt_defs, vf_mir_cpn.reborrow());

            vf_mir_cpn.fill_bodies(&self.bodies, |mut body_cpn, (body, span)| {
                Self::encode_span_data(
                    self.tcx,
                    &span.data(),
                    body_cpn.reborrow().init_fn_sig_span(),
                );
                let body_span = body.span.data();
                // The annotations of a function nested in this one are that function's. So are those of a closure
                // inside this one whose body is encoded too (a verified closure): its ghost tags are in its own MIR body,
                // so its ghost commands must be too. (Before, the function around it took them, and translating the
                // closure body failed: "No ghost command (left) on line N for a ghost tag".) A closure whose body is not
                // encoded is not in `self.bodies`, so nothing changes for it.
                let nested_fn_spans: Vec<_> = self
                    .bodies
                    .iter()
                    .filter(|(other, _)| {
                        let other_span = other.span.data();
                        matches!(
                            self.tcx.def_kind(other.source.def_id()),
                            hir::def::DefKind::Fn | hir::def::DefKind::AssocFn | hir::def::DefKind::Closure
                        ) && body_span.contains(other_span)
                            && (other_span.lo, other_span.hi) != (body_span.lo, body_span.hi)
                    })
                    .map(|(other, _)| other.span.data())
                    .collect();
                let in_body = |annot: &Box<GhostRange>| {
                    let annot_span = annot
                        .span()
                        .expect("Dummy annot found during serialization")
                        .data();
                    body_span.contains(annot_span)
                        && !nested_fn_spans.iter().any(|nested| nested.contains(annot_span))
                };
                // Every instance of a function defined inside a macro has the same body span (inside
                // the macro definition), so each instance gets its own copy of the annotations there;
                // they are removed once all bodies are encoded. Other bodies take their annotations.
                let mut annots = if body.span.from_expansion() {
                    self.annots.iter().filter(|annot| in_body(annot)).cloned().collect::<LinkedList<_>>()
                } else {
                    self.annots.extract_if(|annot| in_body(annot)).collect::<LinkedList<_>>()
                };
                let mut_annots = annots.extract_if(|annot| {
                    annot.kind == GhostRangeKind::Mut
                }).map(|annot| {
                    trace!("Found mut annotation: {:?}", annot);
                    annot.span().unwrap().data().hi
                }).collect::<Vec<_>>();
                let mut enc_ctx = EncCtx::new(self.tcx, EncKind::Body(body), annots, mut_annots);
                Self::encode_body(&mut enc_ctx, body_cpn);
                req_adt_defs.extend(enc_ctx.get_req_adts());
            });
            // Drop the annotations that the macro-expanded bodies above copied.
            let macro_body_spans: Vec<_> = self
                .bodies
                .iter()
                .filter(|(body, _)| body.span.from_expansion())
                .map(|(body, _)| body.span.data())
                .collect();
            let _ = self
                .annots
                .extract_if(|annot| {
                    let annot_span = annot.span().expect("Dummy annot found during serialization").data();
                    macro_body_spans.iter().any(|body_span| body_span.contains(annot_span))
                })
                .count();

            // Encode directives
            vf_mir_cpn.fill_directives(&self.directives, |directive_cpn, directive| {
                Self::encode_annotation(self.tcx, directive, directive_cpn);
            });

            // Encode modules
            let modules = collect_submodules(
                self.tcx,
                &mut self.annots,
                rustc_hir::def_id::CRATE_MOD_ID,
            );
            vf_mir_cpn.fill_modules(&modules, |module_cpn, module| {
                Self::encode_module(self.tcx, module_cpn, module);
            });

            // Encode Ghost Declarations
            let ghost_decl_batches = self
                .annots
                .extract_if(|annot| {
                    let annot_span = annot
                        .span()
                        .expect("Dummy annotation found during serialization");
                    if let Some((body, span)) = self
                        .bodies
                        .iter()
                        .find(|(body, span)| body.span.overlaps(annot_span))
                    {
                        panic!(
                            "Overlapping Ghost Declaration Block at {:?} and Function at {:?}",
                            annot_span, body.span
                        )
                    }
                    true
                })
                .collect::<LinkedList<_>>();
            vf_mir_cpn.fill_ghost_decl_batches(ghost_decl_batches, |gh_decl_b_cpn, gh_decl_b| {
                Self::encode_annotation(self.tcx, &gh_decl_b, gh_decl_b_cpn);
            });

            // Encode Required Definitions
            let mut adt_defs_cpn = vf_mir_cpn.init_adt_defs();
            let mut encoded_adt_defs = Vec::new();
            while !req_adt_defs.is_empty() {
                let it = req_adt_defs.into_iter();
                req_adt_defs = Vec::new();
                for adt_def in it {
                    if adt_def.is_unsafe_cell()
                        || adt_def.is_manually_drop()
                        || !adt_def.did().is_local()
                    {
                        continue;
                    }
                    match encoded_adt_defs
                        .iter()
                        .find(|&&enc_adt_def| enc_adt_def == adt_def)
                    {
                        Option::None => {
                            let mut adt_defs_cons_cpn = adt_defs_cpn.init_cons();
                            let adt_def_cpn = adt_defs_cons_cpn.reborrow().init_h();
                            let mut enc_ctx =
                                EncCtx::new(self.tcx, EncKind::Adt, LinkedList::new(), Vec::new());
                            Self::encode_adt_def(self.tcx, &mut enc_ctx, &adt_def, adt_def_cpn);
                            req_adt_defs.extend(enc_ctx.get_req_adts());
                            encoded_adt_defs.push(adt_def);
                            adt_defs_cpn = adt_defs_cons_cpn.init_t();
                        }
                        Option::Some(_) => (), //skip
                    }
                }
            }
            adt_defs_cpn.set_nil(());
        }

        fn encode_adt_def_id(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            adt_did: hir::def_id::DefId,
            mut adt_did_cpn: adt_def_id_cpn::Builder<'_>,
        ) {
            adt_did_cpn.set_name(&crate::identity::recorded_path(enc_ctx.tcx, adt_did));
        }

        fn encode_adt_def(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            adt_def: &ty::AdtDef<'tcx>,
            mut adt_def_cpn: adt_def_cpn::Builder<'_>,
        ) {
            debug!("Encoding ADT definition {:?}", adt_def);
            let id_cpn = adt_def_cpn.reborrow().init_id();
            Self::encode_adt_def_id(enc_ctx, adt_def.did(), id_cpn);
            let mut variant_index = 0;
            adt_def_cpn.fill_variants(adt_def.variants(), |variant_cpn, variant| {
                Self::encode_variant_def(tcx, enc_ctx, variant_index, variant, variant_cpn);
                variant_index += 1;
            });
            let kind_cpn = adt_def_cpn.reborrow().init_kind();
            Self::encode_adt_kind(adt_def.adt_kind(), kind_cpn);
            let span_cpn = adt_def_cpn.reborrow().init_span();
            let span = tcx.def_span(adt_def.did());
            Self::encode_span_data(tcx, &span.data(), span_cpn);
            if adt_def.did().is_local() {
                if let rustc_hir::Node::Item(item) = tcx.hir_node_by_def_id(adt_def.did().expect_local()) {
                    let def_span = item.span.data();
                    Self::encode_span_data(tcx, &def_span, adt_def_cpn.reborrow().init_def_span());
                }
            }
            let vis_cpn = adt_def_cpn.reborrow().init_vis();
            let vis = tcx.visibility(adt_def.did());
            Self::encode_visibility(vis, vis_cpn);
            let is_local = adt_def.did().is_local();
            adt_def_cpn.set_is_local(is_local);
            debug!(
                "Adt def {:?} Visibility:{:?} Local:{}",
                adt_def, vis, is_local
            );
            let hir_gens_cpn = adt_def_cpn.reborrow().init_hir_generics();
            let hir_gens = tcx
                .hir_get_generics(adt_def.did().expect_local())
                .expect(&format!("Failed to get HIR generics data"));
            Self::encode_hir_generics(enc_ctx, hir_gens, hir_gens_cpn);

            let variances = tcx.variances_of(adt_def.did());
            let mut variances_cpn = adt_def_cpn.reborrow().init_variances(variances.len());
            for (i, variance) in variances.iter().enumerate() {
                let variance_cpn = match variance {
                    rustc_middle::ty::Variance::Invariant => crate::vf_mir_capnp::Variance::Invariant,
                    rustc_middle::ty::Variance::Covariant => crate::vf_mir_capnp::Variance::Covariant,
                    rustc_middle::ty::Variance::Contravariant => crate::vf_mir_capnp::Variance::Contravariant,
                    rustc_middle::ty::Variance::Bivariant => crate::vf_mir_capnp::Variance::Bivariant,
                };
                variances_cpn.set(i as u32, variance_cpn);
            }

            let clauses = tcx.clauses_of(adt_def.did()).clauses;
            adt_def_cpn.fill_clauses(clauses, |clause_cpn, clause| {
                Self::encode_clause(enc_ctx, clause, clause_cpn);
            });
            adt_def_cpn.set_implements_drop(adt_def.has_dtor(tcx));
            adt_def_cpn.set_is_repr_c(adt_def.repr().c());
            adt_def_cpn.set_tag_apart_from_fields(Self::enum_tag_apart_from_fields(tcx, adt_def));
            adt_def_cpn.set_c_layout_min_align(Self::struct_c_layout_min_align(adt_def));
            let repr = adt_def.repr();
            adt_def_cpn.set_has_explicit_align(repr.align.is_some() || repr.simd() || repr.scalable());
            adt_def_cpn.set_is_packed(repr.packed());
            adt_def_cpn.set_implements_copy(crate::constant_structs::implements_copy(tcx, *adt_def));
            adt_def_cpn.set_is_freeze(Self::is_adt_freeze(tcx, adt_def));
            let typing_env = ty::TypingEnv::post_analysis(tcx, adt_def.did());
            let adt_ty = tcx.type_of(adt_def.did()).instantiate_identity().skip_normalization();
            adt_def_cpn.set_is_cells_only(
                Self::may_have_unsafe_cell_field(tcx, typing_env, adt_ty) && !Self::ref_initialized_needs_memory(tcx, typing_env, adt_ty),
            );
            adt_def_cpn.set_share_memory_from_fields(
                adt_ty.is_sized(tcx, typing_env) && !Self::adt_contains_itself(tcx, typing_env, adt_def, adt_ty, &mut std::collections::HashSet::new()),
            );
        }

        /// Whether `ty` has a part, not behind a pointer, that is a value of the type that `adt_def` defines, with whatever type arguments. rustc allows this
        /// if it goes through an associated type and nothing needs the size (see MAX_TYPES_SEEN). If in doubt, this is true.
        fn adt_contains_itself(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            adt_def: &ty::AdtDef<'tcx>,
            ty: ty::Ty<'tcx>,
            seen: &mut std::collections::HashSet<ty::Ty<'tcx>>,
        ) -> bool {
            if seen.len() >= Self::MAX_TYPES_SEEN {
                return true;
            }
            if !seen.insert(ty) {
                return false;
            }
            match ty.kind() {
                ty::TyKind::Adt(def, args) => def.all_fields().any(|field| {
                    let field_ty = field.ty(tcx, args);
                    let field_ty = tcx.try_normalize_erasing_regions(typing_env, field_ty).unwrap_or(field_ty.skip_norm_wip());
                    field_ty.ty_adt_def().is_some_and(|field_def| field_def.did() == adt_def.did())
                        || Self::adt_contains_itself(tcx, typing_env, adt_def, field_ty, seen)
                }),
                ty::TyKind::Array(elem_ty, _) => {
                    elem_ty.ty_adt_def().is_some_and(|elem_def| elem_def.did() == adt_def.did())
                        || Self::adt_contains_itself(tcx, typing_env, adt_def, *elem_ty, seen)
                }
                ty::TyKind::Tuple(tys) => tys.iter().any(|ty| {
                    ty.ty_adt_def().is_some_and(|def| def.did() == adt_def.did()) || Self::adt_contains_itself(tcx, typing_env, adt_def, ty, seen)
                }),
                _ => false,
            }
        }

        /// Whether the evidence for a reference to a `ty` (ref_initialized) can only be made with a fraction of some of its memory. If in doubt, this is false.
        /// - An UnsafeCell: no. The lemma close_ref_initialized_S asks for nothing for it (G258).
        /// - A struct, array or tuple: if one of its parts does.
        /// - A type parameter, or a type whose size is not known here: it may have no bytes, or be one of the above.
        /// - Any other type with bytes: yes. Either the memory itself is needed, or a share that nobody can define.
        fn ref_initialized_needs_memory(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: ty::Ty<'tcx>) -> bool {
            Self::ref_initialized_needs_memory_(tcx, typing_env, ty, &mut std::collections::HashSet::new())
        }

        /// `seen`: see MAX_TYPES_SEEN.
        fn ref_initialized_needs_memory_(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            ty: ty::Ty<'tcx>,
            seen: &mut std::collections::HashSet<ty::Ty<'tcx>>,
        ) -> bool {
            if seen.len() >= Self::MAX_TYPES_SEEN || !seen.insert(ty) {
                return false;
            }
            match ty.kind() {
                ty::TyKind::Adt(def, _) if def.is_unsafe_cell() => false,
                ty::TyKind::Adt(def, args) if def.is_manually_drop() => {
                    Self::ref_initialized_needs_memory_(tcx, typing_env, args.type_at(0), seen)
                }
                ty::TyKind::Adt(def, args) if def.is_struct() && (def.did().is_local() || !Self::is_sysroot_crate(tcx, def.did().krate)) => {
                    def.all_fields().any(|field| {
                        let field_ty = field.ty(tcx, args);
                        let field_ty = tcx.try_normalize_erasing_regions(typing_env, field_ty).unwrap_or(field_ty.skip_norm_wip());
                        Self::ref_initialized_needs_memory_(tcx, typing_env, field_ty, seen)
                    })
                }
                ty::TyKind::Array(elem_ty, len) => {
                    use rustc_middle::ty::consts::ConstExt;
                    len.try_to_target_usize(tcx).is_some_and(|len| len != 0)
                        && Self::ref_initialized_needs_memory_(tcx, typing_env, *elem_ty, seen)
                }
                ty::TyKind::Tuple(tys) => tys.iter().any(|ty| Self::ref_initialized_needs_memory_(tcx, typing_env, ty, seen)),
                ty::TyKind::Param(_) | ty::TyKind::Alias(..) => false,
                _ => Self::surely_has_bytes(tcx, typing_env, ty, 0),
            }
        }

        /// Whether a `ty` has bytes, whatever its type parameters are. If in doubt, this is false. rustc does not know the size of a `NonNull<T>` for an
        /// unknown `T: ?Sized`, but it contains a pointer.
        fn surely_has_bytes(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: ty::Ty<'tcx>, depth: usize) -> bool {
            if let Ok(layout) = tcx.layout_of(typing_env.as_query_input(ty)) {
                return layout.size.bytes() != 0;
            }
            match ty.kind() {
                ty::TyKind::RawPtr(..) | ty::TyKind::Ref(..) | ty::TyKind::FnPtr(..) => true,
                ty::TyKind::Pat(ty, _) => Self::surely_has_bytes(tcx, typing_env, *ty, depth),
                ty::TyKind::Adt(def, args) if def.is_struct() && depth < 10 => def.all_fields().any(|field| {
                    let field_ty = field.ty(tcx, args);
                    let field_ty = tcx.try_normalize_erasing_regions(typing_env, field_ty).unwrap_or(field_ty.skip_norm_wip());
                    Self::surely_has_bytes(tcx, typing_env, field_ty, depth + 1)
                }),
                _ => false,
            }
        }

        /// Whether there is no UnsafeCell in the bytes of a type without type parameters. (VeriFast does not distinguish `S<UnsafeCell<T>>` from
        /// `S<T>`, so this says nothing about types with type parameters.)
        fn is_adt_freeze(tcx: TyCtxt<'tcx>, adt_def: &ty::AdtDef<'tcx>) -> bool {
            let Some(freeze_did) = tcx.lang_items().freeze_trait() else { return false };
            // An `unsafe impl Freeze for M {}` is a claim that VeriFast does not check. See trait_implies_freeze.
            tcx.all_impls(freeze_did).all(|impl_did| impl_did.krate == freeze_did.krate)
                && !tcx.generics_of(adt_def.did()).own_params.iter().any(|param| matches!(param.kind, ty::GenericParamDefKind::Type { .. }))
                && tcx
                    .type_of(adt_def.did())
                    .instantiate_identity()
                    .skip_normalization()
                    .is_freeze(tcx, ty::TypingEnv::post_analysis(tcx, adt_def.did()))
        }

        /// For a struct that rustc lays out by the plain `repr(C)` algorithm: the `N` of `repr(C, align(N))`,
        /// or 1 for `repr(C)`. 0 for anything else, in particular `repr(Rust)` and `repr(C, packed)`.
        fn struct_c_layout_min_align(adt_def: &ty::AdtDef<'tcx>) -> u64 {
            let repr = adt_def.repr();
            if !adt_def.is_struct()
                || !repr.c()
                || repr.packed()
                || repr.simd()
                || repr.scalable()
                || repr.transparent()
                || repr.int.is_some()
            {
                return 0;
            }
            repr.align.map_or(1, |align| align.bytes())
        }

        /// Whether, for every instance of this enum, rustc stores the tag in bytes that belong to no
        /// variant field: the enum is not generic (so its layout is known here) and its layout is
        /// `Multiple` with `TagEncoding::Direct` (with a niche encoding, the tag lives inside a
        /// field of one variant), or it has exactly one variant and a `Single` layout (no tag).
        fn enum_tag_apart_from_fields(tcx: TyCtxt<'tcx>, adt_def: &ty::AdtDef<'tcx>) -> bool {
            if !adt_def.is_enum() || tcx.generics_of(adt_def.did()).count() != 0 {
                return false;
            }
            let ty = tcx.type_of(adt_def.did()).skip_binder(); // not generic (checked above)
            let Ok(layout) = tcx.layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(ty)) else {
                return false;
            };
            match &layout.variants {
                rustc_abi::Variants::Multiple { tag_encoding: rustc_abi::TagEncoding::Direct, .. } => true,
                rustc_abi::Variants::Single { .. } => adt_def.variants().len() == 1,
                _ => false,
            }
        }

        fn encode_adt_kind(adt_kind: ty::AdtKind, mut adt_kind_cpn: adt_kind_cpn::Builder<'_>) {
            match adt_kind {
                ty::AdtKind::Struct => adt_kind_cpn.set_struct_kind(()),
                ty::AdtKind::Union => adt_kind_cpn.set_union_kind(()),
                ty::AdtKind::Enum => adt_kind_cpn.set_enum_kind(()),
            }
        }

        fn encode_variant_def(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            variant_index: u32,
            vdef: &ty::VariantDef,
            mut vdef_cpn: variant_def_cpn::Builder<'_>,
        ) {
            vdef_cpn.set_name(vdef.name.as_str());
            Self::encode_span_data(
                tcx,
                &tcx.def_span(vdef.def_id).data(),
                vdef_cpn.reborrow().init_span(),
            );
            vdef_cpn.fill_fields(&vdef.fields, |field_cpn, field| {
                Self::encode_field_def(tcx, enc_ctx, field, field_cpn);
            });
            match vdef.discr {
                ty::VariantDiscr::Explicit(_) => todo!(),
                ty::VariantDiscr::Relative(discr) => {
                    if discr != variant_index {
                        todo!()
                    }
                }
            }
        }

        /// Whether `ty` mentions an alias, such as an associated type, that stands for a type in which a kind of type
        /// that is not listed occurs, or may occur. An alias that rustc can't resolve here may stand for anything. As in
        /// the translator's `ty_has_unlisted_kind`, the type arguments of a struct are looked at, but not its fields: they
        /// count where the struct is defined. (The name is from G284, which also counted UnsafeCell. Since G266 stage 4,
        /// UnsafeCell<T> has a typeid of its own in VeriFast, and counts as any struct.)
        fn alias_may_have_unsafe_cell(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: ty::Ty<'tcx>) -> bool {
            use ty::TypeVisitableExt;
            ty.walk().filter_map(|arg| arg.as_type()).any(|alias| {
                if !matches!(alias.kind(), ty::TyKind::Alias(..)) {
                    return false;
                }
                if alias.has_escaping_bound_vars() {
                    return true;
                }
                let Ok(resolved) = tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(alias)) else {
                    return true;
                };
                resolved.walk().filter_map(|arg| arg.as_type()).any(|part| match part.kind() {
                    ty::TyKind::Adt(..)
                    | ty::TyKind::Bool
                    | ty::TyKind::Char
                    | ty::TyKind::Int(_)
                    | ty::TyKind::Uint(_)
                    | ty::TyKind::Float(_)
                    | ty::TyKind::Param(_)
                    | ty::TyKind::Never
                    | ty::TyKind::Str
                    | ty::TyKind::FnPtr(..)
                    | ty::TyKind::RawPtr(..)
                    | ty::TyKind::Ref(..)
                    | ty::TyKind::Slice(_)
                    | ty::TyKind::Array(..)
                    | ty::TyKind::Tuple(_) => false,
                    _ => true,
                })
            })
        }

        fn encode_field_def(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            fdef: &ty::FieldDef,
            mut fdef_cpn: field_def_cpn::Builder<'_>,
        ) {
            debug!("Encoding field definition {}", fdef.name);
            let name_cpn = fdef_cpn.reborrow().init_name();
            Self::encode_symbol(&fdef.name, name_cpn);
            let ty_cpn = fdef_cpn.reborrow().init_ty();
            let ty = tcx.type_of(fdef.did).instantiate_identity().skip_normalization();
            Self::encode_ty(tcx, enc_ctx, ty, ty_cpn);
            // In the ADT's own generic parameters: a type parameter without a `Copy` bound needs drop.
            let typing_env = ty::TypingEnv::post_analysis(tcx, tcx.parent(fdef.did));
            fdef_cpn.set_needs_drop(ty.needs_drop(tcx, typing_env));
            fdef_cpn.set_alias_may_have_unsafe_cell(Self::alias_may_have_unsafe_cell(tcx, typing_env, ty));
            let vis_cpn = fdef_cpn.reborrow().init_vis();
            Self::encode_visibility(fdef.vis, vis_cpn);
            let span_cpn = fdef_cpn.init_span();
            let span = tcx.def_span(fdef.did);
            Self::encode_span_data(tcx, &span.data(), span_cpn);
        }

        fn encode_visibility(
            vis: ty::Visibility<rustc_hir::def_id::ModId>,
            mut vis_cpn: visibility_cpn::Builder<'_>,
        ) {
            match vis {
                ty::Visibility::Public => vis_cpn.set_public(()),
                ty::Visibility::Restricted(_did) => vis_cpn.set_restricted(()),
            }
        }

        /// The type parameters P with a clause `P: Tr` (no other arguments) in `clauses`, with Tr.
        fn param_trait_bounds(
            clauses: &[(ty::Clause<'tcx>, rustc_span::Span)],
        ) -> Vec<(ty::ParamTy, rustc_hir::def_id::DefId)> {
            clauses
                .iter()
                .filter_map(|(clause, _)| {
                    let trait_clause = clause.as_trait_clause()?.no_bound_vars()?;
                    if trait_clause.polarity != ty::ClausePolarity::Positive
                        || trait_clause.trait_ref.args.len() != 1
                    {
                        return None;
                    }
                    match trait_clause.self_ty().kind() {
                        ty::Param(param) => Some((*param, trait_clause.def_id())),
                        _ => None,
                    }
                })
                .collect()
        }

        /// Whether `T: trait_did` implies `T: Freeze` (the lang item) for every T, as checked by rustc:
        /// - trait_did is the Freeze lang item, or
        /// - trait_did is a trait of this crate that is not `pub` (so no other crate can implement it), it is not an auto
        ///   trait, and its only impl is a positive blanket impl `impl<U: Freeze> Tr for U`, with the bound on U itself.
        fn trait_implies_freeze(tcx: TyCtxt<'tcx>, trait_did: rustc_hir::def_id::DefId) -> bool {
            let Some(freeze_did) = tcx.lang_items().freeze_trait() else { return false };
            // An `unsafe impl Freeze for M {}` is a claim that VeriFast does not check: M can have an UnsafeCell. So there are
            // no facts if any crate but the one that defines Freeze has an explicit impl of it (also a negative one).
            if tcx.all_impls(freeze_did).any(|impl_did| impl_did.krate != freeze_did.krate) {
                return false;
            }
            if trait_did == freeze_did {
                return true;
            }
            if !trait_did.is_local() || tcx.visibility(trait_did).is_public() || tcx.trait_is_auto(trait_did) {
                return false;
            }
            let impls: Vec<_> = tcx.all_impls(trait_did).collect();
            let [impl_did] = impls[..] else { return false };
            if tcx.impl_polarity(impl_did) != ty::ImplPolarity::Positive {
                return false;
            }
            let ty::Param(impl_self) = tcx.type_of(impl_did).skip_binder().kind() else { return false };
            Self::param_trait_bounds(tcx.clauses_of(impl_did).clauses)
                .iter()
                .any(|(param, bound_did)| param == impl_self && *bound_did == freeze_did)
        }

        fn encode_clause(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            clause: &(ty::Clause<'tcx>, rustc_span::Span),
            mut clause_cpn: clause_cpn::Builder<'_>,
        ) {
            let (clause_kind, bound_regions) = crate::clause_lifetimes::open_clause(enc_ctx.tcx, clause.0);
            match clause_kind {
                ty::ClauseKind::RegionOutlives(outlives_clause) => {
                    let mut outlives_cpn = clause_cpn.init_outlives();
                    Self::encode_region(enc_ctx.tcx, outlives_clause.0, outlives_cpn.reborrow().init_region1());
                    Self::encode_region(enc_ctx.tcx, outlives_clause.1, outlives_cpn.reborrow().init_region2());
                }
                ty::ClauseKind::Trait(trait_clause) => {
                    let mut trait_cpn = clause_cpn.init_trait();
                    trait_cpn.fill_bound_regions(bound_regions.into_iter());
                    trait_cpn.set_def_id(&crate::identity::recorded_path(enc_ctx.tcx, trait_clause.trait_ref.def_id));
                    trait_cpn.fill_args(trait_clause.trait_ref.args, |arg_cpn, arg| {
                        Self::encode_gen_arg(enc_ctx.tcx, enc_ctx, arg, arg_cpn);
                    });
                }
                ty::ClauseKind::Projection(projection_clause) => {
                    let mut proj_cpn = clause_cpn.init_projection();
                    proj_cpn.fill_bound_regions(bound_regions.into_iter());
                    let mut proj_term_cpn = proj_cpn.reborrow().init_projection_term();
                    proj_term_cpn.set_def_id(&crate::identity::recorded_path(enc_ctx.tcx, projection_clause.projection_term.expect_projection_def_id()));
                    proj_term_cpn.fill_args(projection_clause.projection_term.args, |arg_cpn, arg| {
                        Self::encode_gen_arg(enc_ctx.tcx, enc_ctx, arg, arg_cpn);
                    });
                    let term_cpn = proj_cpn.reborrow().init_term();
                    match projection_clause.term.kind() {
                        ty::TermKind::Ty(ty) =>
                            Self::encode_ty(enc_ctx.tcx, enc_ctx, ty, term_cpn.init_ty()),
                        ty::TermKind::Const(const_) =>
                            Self::encode_typesystem_constant(enc_ctx.tcx, enc_ctx, &const_, term_cpn.init_const()),
                    }
                }
                ty::ClauseKind::ConstArgHasType(const_, ty) => {
                    let mut cahty_cpn = clause_cpn.init_const_arg_has_type();
                    Self::encode_typesystem_constant(enc_ctx.tcx, enc_ctx, &const_, cahty_cpn.reborrow().init_param());
                    Self::encode_ty(enc_ctx.tcx, enc_ctx, ty, cahty_cpn.init_ty());
                }
                _ => clause_cpn.set_ignored(()),
            }
        }

        fn anonymous_early_bound_lifetime_name(index: u32) -> String {
            format!("'_{}", index)
        }

        fn anonymous_late_bound_lifetime_name(index: usize) -> String {
            format!("'__{}", index)
        }

        fn encode_generic_param_def(
            generic_param: &GenericParamDef,
            mut generic_param_cpn: crate::vf_mir_capnp::generic_param_def::Builder<'_>,
        ) {
            if generic_param.is_anonymous_lifetime() {
                generic_param_cpn.set_name(&Self::anonymous_early_bound_lifetime_name(generic_param.index));
            } else {
                generic_param_cpn.set_name(&crate::identity::type_param_name(generic_param.name, generic_param.index));
            }
            let mut kind_cpn = generic_param_cpn.init_kind();
            match generic_param.kind {
                GenericParamDefKind::Lifetime => kind_cpn.set_lifetime(()),
                GenericParamDefKind::Type { .. } => kind_cpn.set_type(()),
                GenericParamDefKind::Const { .. } => kind_cpn.set_const(()),
            }
        }

        fn encode_body(enc_ctx: &mut EncCtx<'tcx, 'a>, mut body_cpn: body_cpn::Builder<'_>) {
            let tcx = enc_ctx.tcx;
            let body = enc_ctx.body();
            trace!("Encoding MIR: {:?}", body.source.instance);
            debug!(
                "Encoding MIR for {:?} with span {:?}\n{}",
                body.source.instance,
                body.span,
                crate::mir_utils::mir_body_pretty_string(tcx, body)
            );

            let def_id = body.source.def_id();

            if let Some((span, message)) = crate::merged_types::problem(tcx, body) {
                let mut problem_cpn = body_cpn.reborrow().init_merged_types_problem().init_something();
                problem_cpn.set_message(&message);
                Self::encode_span_data(tcx, &span.data(), problem_cpn.init_span());
            }

            if tcx.is_closure_like(def_id) {
                body_cpn.set_inlining_problem(&crate::inlined::problem(def_id));
                body_cpn.set_named_fn_problem(&crate::named_closures::closure_problem(tcx, def_id, body));
                body_cpn.set_mapped_fn_problem(&crate::named_closures::mapped_closure_problem(tcx, def_id, body));
                let sig_lifetimes = crate::named_closures::closure_sig_parent_lifetimes(tcx, def_id);
                body_cpn.fill_closure_sig_parent_lifetimes(sig_lifetimes.iter().map(|s| s.as_str()).collect::<Vec<_>>().into_iter());
            }
            let only_called_params = crate::named_closures::only_called_type_params(tcx, def_id, body);
            body_cpn.fill_only_called_type_params(only_called_params.iter().map(|s| s.as_str()).collect::<Vec<_>>().into_iter());

            let may_dangle_params = crate::may_dangle::type_params(tcx, def_id);
            body_cpn.fill_may_dangle_type_params(may_dangle_params.iter().map(|s| s.as_str()).collect::<Vec<_>>().into_iter());

            let kind = tcx.def_kind(def_id);
            let is_closure = match kind {
                hir::def::DefKind::Fn | hir::def::DefKind::AssocFn => {
                    let mut def_kind_cpn = body_cpn.reborrow().init_def_kind();
                    def_kind_cpn.set_fn(());
                    if kind == hir::def::DefKind::AssocFn {
                        let assoc_item = tcx.associated_item(def_id);
                        if assoc_item.container == ty::AssocContainer::Trait {
                            body_cpn.set_is_trait_fn(true);
                        } else {
                            if let Some(trait_fn) = assoc_item.trait_item_def_id() {
                                if let Some(trait_did) = tcx.trait_of_assoc(trait_fn) {
                                    if let Some(drop_did) = tcx.lang_items().drop_trait() {
                                        if trait_did == drop_did {
                                            body_cpn.set_is_drop_fn(true);
                                            if let Some(problem) = crate::may_dangle::problem(def_id) {
                                                body_cpn.set_may_dangle_problem(&problem);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    false
                }
                hir::def::DefKind::Closure => {
                    let mut def_kind_cpn = body_cpn.reborrow().init_def_kind();
                    def_kind_cpn.set_closure(());
                    true
                }
                _ => std::todo!("Unsupported definition kind"),
            };

            let def_path = super::unique_path(tcx, def_id);
            body_cpn.set_def_path(&def_path);

            let parent_module = tcx.parent_module_from_def_id(def_id.expect_local());
            if parent_module != rustc_span::def_id::CRATE_MOD_ID {
                body_cpn.set_module_def_path(&tcx.def_path_str(parent_module.to_def_id()));
            }

            Self::encode_unsafety(
                if is_closure { hir::Safety::Safe } else { tcx.fn_sig(def_id).skip_binder().safety() },
                body_cpn.reborrow().init_unsafety(),
            );

            if let Some(impl_did) = tcx.impl_of_assoc(def_id) {
                let impl_hir_gens = tcx.hir_get_generics(impl_did.expect_local()).unwrap();
                let impl_hir_generics_cpn = body_cpn.reborrow().init_impl_block_hir_generics();
                let impl_hir_generics_some_cpn = impl_hir_generics_cpn.init_something();
                Self::encode_hir_generics(enc_ctx, impl_hir_gens, impl_hir_generics_some_cpn);

                let impl_gens = tcx.generics_of(impl_did);
                body_cpn.reborrow().fill_impl_block_generics(
                    &impl_gens.own_params,
                    |generic_param_cpn, generic_param| {
                        Self::encode_generic_param_def(generic_param, generic_param_cpn);
                    },
                );

                let impl_clauses = tcx.clauses_of(impl_did).clauses;
                body_cpn.reborrow().fill_impl_block_clauses(impl_clauses, |clause_cpn, clause| {
                    Self::encode_clause(enc_ctx, clause, clause_cpn);
                });

                // The impl's self type, which `Self` names in the fn's specs and ghost code.
                // In terms of the impl's own generic params (as `type_of(..).skip_binder()` for closures below).
                let impl_self_ty = tcx.type_of(impl_did).skip_binder();
                let impl_self_ty_cpn = body_cpn.reborrow().init_impl_self_ty().init_something();
                Self::encode_ty(tcx, enc_ctx, impl_self_ty, impl_self_ty_cpn);
            } else if let Some(trait_did) = tcx.trait_of_assoc(def_id) {
                // A default method body in a trait: the trait's generic parameters (e.g. `'a` in `Searcher<'a>`) are
                // in scope in its spec, as an impl's are in an impl method's. `Self` is added by the translator
                // (is_trait_fn), so it is left out here.
                let trait_gens = tcx.generics_of(trait_did);
                let params: Vec<_> = trait_gens.own_params.iter().filter(|p| p.name.as_str() != "Self").collect();
                body_cpn.reborrow().fill_impl_block_generics(
                    params,
                    |generic_param_cpn, generic_param| {
                        Self::encode_generic_param_def(generic_param, generic_param_cpn);
                    },
                );
            }

            if !is_closure {
                let hir_gens_cpn = body_cpn.reborrow().init_hir_generics();
                let hir_gens = tcx
                    .hir_get_generics(def_id.expect_local())
                    .expect(&format!("Failed to get HIR generics data"));
                Self::encode_hir_generics(enc_ctx, hir_gens, hir_gens_cpn);
            }

            let generics = tcx.generics_of(def_id);
            body_cpn.reborrow().fill_generics(
                &generics.own_params,
                |generic_param_cpn, generic_param| {
                    Self::encode_generic_param_def(generic_param, generic_param_cpn);
                },
            );

            if !is_closure {
                let parent_params = generics.parent.map_or(&[][..], |parent| &tcx.generics_of(parent).own_params[..]);
                let int_const_params: Vec<(rustc_span::Symbol, ty::Ty<'tcx>)> = parent_params
                    .iter()
                    .chain(generics.own_params.iter())
                    .filter(|param| matches!(param.kind, GenericParamDefKind::Const { .. }))
                    .map(|param| (param.name, tcx.type_of(param.def_id).skip_binder()))
                    .filter(|(_, ty)| matches!(ty.kind(), ty::Int(_) | ty::Uint(_)))
                    .collect();
                body_cpn.reborrow().fill_int_const_params(&int_const_params, |mut param_cpn, (name, ty)| {
                    param_cpn.set_name(name.as_str());
                    Self::encode_ty(tcx, enc_ctx, *ty, param_cpn.init_ty());
                });
            }

            let clauses = tcx.clauses_of(def_id).clauses;
            trace!("Encoding clauses: {:?}", clauses);
            body_cpn
                .reborrow()
                .fill_clauses(clauses, |clause_cpn, clause| {
                    Self::encode_clause(enc_ctx, clause, clause_cpn);
                });

            let impl_clauses = tcx.impl_of_assoc(def_id).map_or(&[][..], |impl_did| tcx.clauses_of(impl_did).clauses);
            let mut freeze_tparams: Vec<String> = Vec::new();
            for (param, trait_did) in
                Self::param_trait_bounds(impl_clauses).into_iter().chain(Self::param_trait_bounds(clauses))
            {
                let name = param.name.to_string();
                if !freeze_tparams.contains(&name) && Self::trait_implies_freeze(tcx, trait_did) {
                    freeze_tparams.push(name);
                }
            }
            // A caller through a trait does not prove the facts that only the impl's bounds give. So a fn of a trait impl
            // has them only if no verified code can call it through the trait. The translator checks that the trait fn
            // has no contract; here, that it can have none elsewhere (another crate's spec, or a default body's).
            if let Some(trait_fn) = tcx.opt_associated_item(def_id).and_then(|item| item.trait_item_def_id()) {
                if trait_fn != def_id {
                    body_cpn.set_implemented_trait_fn(&crate::identity::recorded_path(tcx, trait_fn));
                    body_cpn.set_is_derived(tcx.is_builtin_derived(tcx.parent(def_id)));
                    if !trait_fn.is_local() || tcx.defaultness(trait_fn).has_value() {
                        freeze_tparams.clear();
                    }
                }
            }
            body_cpn.fill_freeze_tparams(freeze_tparams.iter().map(|x| x.as_str()));

            if !is_closure {
                let contract_cpn = body_cpn.reborrow().init_contract();
                let body_contract_span = crate::span_utils::body_contract_span(tcx, body);
                let contract_annots = enc_ctx
                    .annots
                    .extract_if(|annot| {
                        body_contract_span.contains(annot.span().expect("Dummy span").data())
                    })
                    .collect::<LinkedList<_>>();
                Self::encode_contract(tcx, contract_annots, &body_contract_span, contract_cpn);
            }

            let local_decls_count = body.local_decls().len();
            
            if !is_closure {
                let polysig = tcx.fn_sig(def_id);
                let sig0 = polysig.skip_binder();
                let sig = sig0.skip_binder();
                Self::encode_ty(
                    tcx,
                    enc_ctx,
                    sig.output(),
                    body_cpn.reborrow().init_output(),
                );
                body_cpn.fill_inputs(sig.inputs(), |input_cpn, input| {
                    Self::encode_ty(tcx, enc_ctx, *input, input_cpn);
                });
                assert!(
                    local_decls_count > sig.inputs().len() as usize,
                    "Local declarations of {} are not more than its args",
                    def_path
                );
            } else {
                let closure_ty = tcx.type_of(def_id).skip_binder();
                if let ty::Closure(_, _) = closure_ty.kind() {
                    // The inputs and output of a closure body are those of its MIR body: the
                    // environment (`&{closure}`, `&mut {closure}` or `{closure}`, depending on the
                    // closure kind), the untupled arguments, and the return place. Their regions
                    // are erased; the translator names them.
                    let inputs: Vec<ty::Ty<'tcx>> =
                        body.args_iter().map(|local| body.local_decls[local].ty).collect();
                    let output = body.local_decls[mir::RETURN_PLACE].ty;
                    Self::encode_ty(tcx, enc_ctx, output, body_cpn.reborrow().init_output());
                    body_cpn.fill_inputs(&inputs, |input_cpn, input| {
                        Self::encode_ty(tcx, enc_ctx, *input, input_cpn);
                    });
                    assert!(
                        local_decls_count > inputs.len() as usize,
                        "Local declarations of {} are not more than its args",
                        def_path
                    );
                }
            }

            body_cpn.fill_local_decls(
                body.local_decls().iter_enumerated(),
                |local_decl_cpn, (local_decl_idx, local_decl)| {
                    Self::encode_local_decl(
                        tcx,
                        enc_ctx,
                        local_decl_idx,
                        local_decl,
                        local_decl_cpn,
                    );
                },
            );

            body_cpn.fill_basic_blocks(
                body.basic_blocks.iter_enumerated(),
                |basic_block_cpn, (basic_block_idx, basic_block)| {
                    Self::encode_basic_block(
                        tcx,
                        enc_ctx,
                        basic_block_idx,
                        basic_block,
                        basic_block_cpn,
                    );
                },
            );

            let span_cpn = body_cpn.reborrow().init_span();
            Self::encode_span_data(tcx, &body.span.data(), span_cpn);
            body_cpn.set_is_from_expansion(body.span.from_expansion());

            let imp_span_cpn = body_cpn.reborrow().init_imp_span();
            let imp_span_data = crate::span_utils::body_imp_span(tcx, body);
            Self::encode_span_data(tcx, &imp_span_data, imp_span_cpn);

            body_cpn.fill_var_debug_info(&body.var_debug_info, |vdi_cpn, vdi| {
                Self::encode_var_debug_info(tcx, enc_ctx, vdi, vdi_cpn);
            });

            let mut ghost_stmts = enc_ctx
                .annots
                .extract_if(|annot| {
                    imp_span_data.contains(annot.span().expect("Dummy ghost range").data())
                })
                .collect::<LinkedList<_>>();
            assert!(
                enc_ctx.annots.is_empty(),
                "There are annotations for {} that are neither in contract nor in the body: {:?}",
                def_path, enc_ctx.annots
            );

            let ghost_decl_blocks = ghost_stmts
                .extract_if(|annot| annot.kind == GhostRangeKind::BlockDecls)
                .collect::<LinkedList<_>>();
            let loop_spec_blocks = ghost_stmts
                .extract_if(|annot| annot.kind == GhostRangeKind::LoopSpec)
                .collect::<LinkedList<_>>();
            // Part C: an `on_unwind` that no call took (encode_fn_call_data) is not directly after a call. It is never dropped
            // silently: that would leave out ghost steps that the proof's author meant to run. One that was refused with an
            // ordinary error (after_analysis) is dropped here; VeriFast reports the error before it verifies any body.
            let _refused_on_unwinds = ghost_stmts
                .extract_if(|annot| annot.kind == GhostRangeKind::OnUnwind && annot.on_unwind_refused)
                .count();
            for annot in &ghost_stmts {
                if annot.kind == GhostRangeKind::OnUnwind && !annot.on_unwind_refused {
                    panic!(
                        "on_unwind is not directly after a call, at line {}: write it right after the call's closing parenthesis (or, for the call on the next line, as //@ on_unwind {{ .. }} on a line of its own)",
                        annot.start_pos().line
                    );
                }
            }
            for b in &ghost_decl_blocks {
                if b.kind == GhostRangeKind::GenericArgs {
                    panic!(
                        "Ghost generic args list not matched to function call at {:?}",
                        b.span()
                    );
                }
            }
            body_cpn.fill_ghost_stmts(&ghost_stmts, |ghost_stmt_cpn, ghost_stmt| {
                Self::encode_annotation(tcx, &ghost_stmt, ghost_stmt_cpn);
            });
            body_cpn.fill_ghost_decl_blocks(
                &ghost_decl_blocks,
                |mut ghost_decl_block_cpn, ghost_decl_block| {
                    Self::encode_annotation(
                        tcx,
                        &ghost_decl_block,
                        ghost_decl_block_cpn.reborrow().init_start(),
                    );
                    Self::encode_span_data(
                        tcx,
                        &ghost_decl_block.block_end_span().data(),
                        ghost_decl_block_cpn.init_close_brace_span(),
                    );
                },
            );
            body_cpn.fill_loop_spec_blocks(
                &loop_spec_blocks,
                |mut loop_spec_block_cpn, loop_spec_block| {
                    Self::encode_annotation(
                        tcx,
                        &loop_spec_block,
                        loop_spec_block_cpn.reborrow().init_start(),
                    );
                    Self::encode_span_data(
                        tcx,
                        &loop_spec_block.block_end_span().data(),
                        loop_spec_block_cpn.init_close_brace_span(),
                    );
                },
            );

            Self::encode_visibility(tcx.visibility(def_id), body_cpn.reborrow().init_visibility());
        }

        fn encode_unsafety(us: hir::Safety, mut us_cpn: unsafety_cpn::Builder<'_>) {
            match us {
                hir::Safety::Safe => us_cpn.set_safe(()),
                hir::Safety::Unsafe => us_cpn.set_unsafe(()),
            }
        }

        fn encode_hir_generics(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            hir_gens: &hir::Generics,
            mut hir_gens_cpn: hir_generics_cpn::Builder<'_>,
        ) {
            debug!("Encoding HIR generics {:?}", hir_gens);
            hir_gens_cpn.fill_params(hir_gens.params, |param_cpn, param| {
                Self::encode_hir_generic_param(enc_ctx, param, param_cpn);
            });
            let span_cpn = hir_gens_cpn.init_span();
            Self::encode_span_data(enc_ctx.tcx, &hir_gens.span.data(), span_cpn);
        }

        fn encode_hir_generic_param(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            p: &hir::GenericParam,
            mut p_cpn: hir_generic_param_cpn::Builder<'_>,
        ) {
            let name_cpn = p_cpn.reborrow().init_name();
            Self::encode_hir_generic_param_name(enc_ctx, p.def_id, &p.name, name_cpn);
            let span_cpn = p_cpn.reborrow().init_span();
            Self::encode_span_data(enc_ctx.tcx, &p.span.data(), span_cpn);
            p_cpn.set_pure_wrt_drop(p.pure_wrt_drop);
            let kind_cpn = p_cpn.init_kind();
            Self::encode_hir_generic_param_kind(&p.kind, kind_cpn);
        }

        fn encode_hir_generic_param_kind(
            gpk: &hir::GenericParamKind,
            mut gpk_cpn: hir_generic_param_kind_cpn::Builder<'_>,
        ) {
            match gpk {
                hir::GenericParamKind::Lifetime { .. } => gpk_cpn.set_lifetime(()),
                hir::GenericParamKind::Type { .. } => gpk_cpn.set_type(()),
                hir::GenericParamKind::Const { .. } => gpk_cpn.set_const(()),
            }
        }

        fn encode_hir_generic_param_name(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            def_id: rustc_span::def_id::LocalDefId,
            n: &hir::ParamName,
            n_cpn: hir_generic_param_name_cpn::Builder<'_>,
        ) {
            match n {
                hir::ParamName::Plain(ident) => {
                    let ident_cpn = n_cpn.init_plain();
                    let mut ident = *ident;
                    if ident.name.as_str().starts_with("impl ") {
                        // The same name as in encode_ty
                        let generics = enc_ctx.tcx.generics_of(enc_ctx.tcx.local_parent(def_id));
                        let index = generics.param_def_id_to_index(enc_ctx.tcx, def_id.to_def_id()).expect("a type parameter");
                        ident.name = rustc_span::Symbol::intern(&crate::identity::type_param_name(ident.name, index));
                    }
                    Self::encode_ident(enc_ctx, &ident, ident_cpn);
                }
                hir::ParamName::Fresh => {
                    let id_cpn = n_cpn.init_fresh();
                    capnp_utils::encode_u_int128(
                        def_id.local_def_index.as_usize().try_into().unwrap(),
                        id_cpn,
                    );
                }
                hir::ParamName::Error(_) => bug!(),
            }
        }

        fn encode_var_debug_info(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            vdi: &mir::VarDebugInfo<'tcx>,
            mut vdi_cpn: var_debug_info_cpn::Builder<'_>,
        ) {
            debug!("Encoding VarDebugInfo {:?}", vdi);
            let name_cpn = vdi_cpn.reborrow().init_name();
            Self::encode_symbol(&vdi.name, name_cpn);
            let src_info_cpn = vdi_cpn.reborrow().init_source_info();
            Self::encode_source_info(tcx, &vdi.source_info, src_info_cpn);
            let value_cpn = vdi_cpn.init_value();
            Self::encode_var_debug_info_contents(tcx, enc_ctx, &vdi.value, value_cpn);
        }

        fn encode_var_debug_info_contents(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            vdi_contents: &mir::VarDebugInfoContents<'tcx>,
            vdi_contents_cpn: var_debug_info_contents_cpn::Builder<'_>,
        ) {
            match vdi_contents {
                mir::VarDebugInfoContents::Place(place) => {
                    let place_cpn = vdi_contents_cpn.init_place();
                    Self::encode_place(enc_ctx, place, place_cpn)
                }
                mir::VarDebugInfoContents::Const(constant) => {
                    let constant_cpn = vdi_contents_cpn.init_const();
                    Self::encode_const_operand(tcx, enc_ctx, constant, constant_cpn);
                }
            }
        }

        #[inline]
        fn encode_symbol(sym: &rustc_span::symbol::Symbol, mut sym_cpn: symbol_cpn::Builder<'_>) {
            sym_cpn.set_name(sym.as_str());
        }

        fn encode_ident(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            ident: &rustc_span::symbol::Ident,
            mut ident_cpn: ident_cpn::Builder<'_>,
        ) {
            let name_cpn = ident_cpn.reborrow().init_name();
            Self::encode_symbol(&ident.name, name_cpn);
            let span_cpn = ident_cpn.init_span();
            Self::encode_span_data(enc_ctx.tcx, &ident.span.data(), span_cpn);
        }

        fn encode_span_data(
            tcx: TyCtxt<'tcx>,
            span_data: &rustc_span::SpanData,
            mut span_data_cpn: span_data_cpn::Builder<'_>,
        ) {
            //debug!("Encoding SpanData {:?}", span_data);
            if span_data.is_dummy() {
                span_data_cpn.set_dummy(());
                return;
            }
            let mut span_data_regular_cpn = span_data_cpn.init_regular();
            let sm = tcx.sess.source_map();
            let lo_cpn = span_data_regular_cpn.reborrow().init_lo();
            let lo = sm.lookup_char_pos(span_data.lo);
            Self::encode_loc(&lo, lo_cpn);
            let hi_cpn = span_data_regular_cpn.init_hi();
            let hi = sm.lookup_char_pos(span_data.hi);
            Self::encode_loc(&hi, hi_cpn);
        }

        fn encode_loc(loc: &rustc_span::Loc, mut loc_cpn: loc_cpn::Builder<'_>) {
            //debug!("Encoding Loc {:?}", loc);
            let file_cpn = loc_cpn.reborrow().init_file();
            Self::encode_source_file(loc.file.as_ref(), file_cpn);

            let line = loc.line.try_into().expect(&format!(
                "The line number of source location cannot be stored in a Capnp message"
            ));
            loc_cpn.set_line(line);

            let col_cpn = loc_cpn.init_col();
            Self::encode_char_pos(&loc.col, col_cpn);
        }

        fn encode_char_pos(cpos: &rustc_span::CharPos, mut cpos_cpn: char_pos_cpn::Builder<'_>) {
            let pos = cpos.0.try_into().expect(&format!(
                "The column of source location cannot be storred in a Capnp message"
            ));
            cpos_cpn.set_pos(pos);
        }

        fn encode_source_file(
            src_file: &rustc_span::SourceFile,
            src_file_cpn: source_file_cpn::Builder<'_>,
        ) {
            //debug!("Encoding SourceFile {:?}", src_file);
            let name_cpn = src_file_cpn.init_name();
            Self::encode_file_name(&src_file.name, name_cpn);
        }

        fn encode_file_name(fname: &rustc_span::FileName, fname_cpn: file_name_cpn::Builder<'_>) {
            //debug!("Encoding FileName {:?}", fname);
            match fname {
                rustc_span::FileName::Real(real_fname) => {
                    let real_fname_cpn = fname_cpn.init_real();
                    Self::encode_real_file_name(real_fname, real_fname_cpn);
                }
                _ => todo!(),
            }
        }

        fn encode_real_file_name(
            real_fname: &rustc_span::RealFileName,
            mut real_fname_cpn: real_file_name_cpn::Builder<'_>,
        ) {
            //debug!("Encoding RealFileName {:?}", real_fname);
            fn get_path_str(path: &std::path::Path) -> &str {
                path.to_str().expect(&format!(
                    "Failed to get the unicode string of PathBuf {:?}",
                    path
                ))
            }
            if let Some(path) = real_fname.local_path() {
                real_fname_cpn.set_local_path(get_path_str(path));
            } else {
                let mut remapped_data_cpn = real_fname_cpn.init_remapped();
                remapped_data_cpn.set_virtual_name(get_path_str(real_fname.path(RemapPathScopeComponents::DOCUMENTATION)));
            }
        }

        fn encode_contract(
            tcx: TyCtxt<'tcx>,
            contract_annots: LinkedList<Box<GhostRange>>,
            body_contract_span: &rustc_span::SpanData,
            mut contract_cpn: contract_cpn::Builder<'_>,
        ) {
            let span_cpn = contract_cpn.reborrow().init_span();
            Self::encode_span_data(tcx, body_contract_span, span_cpn);
            contract_cpn.fill_annotations(&contract_annots, |annot_cpn, annot| {
                Self::encode_annotation(tcx, &annot, annot_cpn);
            });
        }

        fn encode_annotation(
            tcx: TyCtxt<'tcx>,
            annot: &GhostRange,
            mut annot_cpn: annot_cpn::Builder<'_>,
        ) {
            annot_cpn.set_raw(annot.contents());

            let span_cpn = annot_cpn.reborrow().init_span();
            Self::encode_span_data(
                tcx,
                &annot.span().expect("Dummy ghost range ").data(),
                span_cpn,
            );
            annot_cpn.set_start_line(annot.start_pos().line.try_into().unwrap());
            annot_cpn.set_start_col(annot.start_pos().column.try_into().unwrap());
            annot_cpn.set_end_line(annot.end_pos().line.try_into().unwrap());
            annot_cpn.set_end_col(annot.end_pos().column.try_into().unwrap());
        }

        fn compute_local_decl_effective_mutability(enc_ctx: &mut EncCtx<'tcx, 'a>, local_decl: &mir::LocalDecl<'tcx>) -> mir::Mutability {
            if local_decl.mutability == mir::Mutability::Mut {
                return local_decl.mutability;
            }
            let local_span_start = local_decl.source_info.span.data().lo;
            let mut_annot_end = local_span_start - rustc_span::BytePos(1);
            let has_mut_annot = enc_ctx.mut_annots.contains(&mut_annot_end);
            if has_mut_annot {
                trace!("Found mut annotation for {:?} at {:?}", local_decl, mut_annot_end);
                return mir::Mutability::Mut;
            } else {
                trace!("No mut annotation found for {:?} at {:?}", local_decl, mut_annot_end);
            }
            local_decl.mutability
        }

        /// Whether `place` is (part of) an immutable variable that only a `/*@~mut@*/` label makes mutable for VeriFast.
        /// Rust allows changing the bytes of an immutable variable only inside an UnsafeCell. So a variable that is an UnsafeCell, or an
        /// array of them, does not count. One that merely has a field of that type does: a pointer to that field also reaches the other fields.
        fn is_place_in_labelled_immutable_local(enc_ctx: &mut EncCtx<'tcx, 'a>, place: &mir::Place<'tcx>) -> bool {
            let local_decl = &enc_ctx.body().local_decls()[place.local];
            if local_decl.mutability == mir::Mutability::Mut
                || Self::compute_local_decl_effective_mutability(enc_ctx, local_decl) != mir::Mutability::Mut
                || place.projection.iter().any(|elem| matches!(elem, mir::ProjectionElem::Deref))
            {
                return false;
            }
            let mut ty = local_decl.ty;
            while let ty::TyKind::Array(elem_ty, _) = ty.kind() {
                ty = *elem_ty;
            }
            !ty.ty_adt_def().is_some_and(|adt_def| adt_def.is_unsafe_cell())
        }

        /// Whether `rvalue`, which borrows a slice, makes a temporary whose only use is as the argument of `<[T]>::len` or `<[T]>::is_empty`,
        /// as in `x.len()` for an `x: &mut [T]`. SOUNDNESS: VeriFast then asks for less (see create_slice_ref_for_len in aliasing.rsspec). So:
        /// - the temporary is mentioned nowhere else in the body, not even in debug info. So it is not a variable of the program, and ghost code
        ///   cannot name it;
        /// - the call ends the basic block of the borrow, and nothing happens in between;
        /// - the fn is the one of core, not one with the same name.
        /// Whether one of the dereferences on the way to the place is not of a reference, but of a raw pointer (or a Box).
        ///
        /// SOUNDNESS (G235): in `&mut *(*h).r`, with h a raw pointer and r a `&mut`, the last dereference is of a reference, but the borrow checker does
        /// not follow h: it allows two of these at once. rustc's pass Derefer has already split such a place here: `t = copy ((*h).r); &mut (*t)`.
        /// A `&mut` is not Copy, so a local of that type that is assigned a copy is such a temporary; it is followed back.
        fn is_place_behind_raw_ptr(
            tcx: TyCtxt<'tcx>,
            body: &mir::Body<'tcx>,
            place: mir::Place<'tcx>,
            visited: &mut Vec<mir::Local>,
        ) -> bool {
            let mut derefs = place.iter_projections().filter(|(_, elem)| matches!(elem, mir::ProjectionElem::Deref)).peekable();
            if derefs.peek().is_none() {
                return false;
            }
            if derefs.any(|(base, _)| !base.ty(&body.local_decls, tcx).ty.is_ref()) {
                return true;
            }
            if visited.contains(&place.local) || !body.local_decls[place.local].ty.is_mutable_ptr() {
                return false;
            }
            visited.push(place.local);
            body.basic_blocks.iter().flat_map(|block| block.statements.iter()).any(|statement| {
                let mir::StatementKind::Assign((lhs, rhs)) = &statement.kind else { return false };
                let (mir::Rvalue::CopyForDeref(from) | mir::Rvalue::Use(mir::Operand::Copy(from), _)) = rhs else { return false };
                lhs.as_local() == Some(place.local) && Self::is_place_behind_raw_ptr(tcx, body, *from, visited)
            })
        }

        fn is_only_for_slice_len(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, rvalue: &mir::Rvalue<'tcx>) -> bool {
            struct Mentions {
                local: mir::Local,
                count: usize,
            }
            impl<'tcx> mir::visit::Visitor<'tcx> for Mentions {
                fn visit_local(&mut self, local: mir::Local, context: mir::visit::PlaceContext, _: mir::Location) {
                    if local == self.local && !context.is_storage_marker() {
                        self.count += 1;
                    }
                }
            }
            for block in body.basic_blocks.iter() {
                for (i, statement) in block.statements.iter().enumerate() {
                    let mir::StatementKind::Assign((lhs, rhs)) = &statement.kind else { continue };
                    if !std::ptr::eq(rhs, rvalue) {
                        continue;
                    }
                    let Some(local) = lhs.as_local() else { return false };
                    if body.local_kind(local) != mir::LocalKind::Temp {
                        return false;
                    }
                    let nothing_in_between = block.statements[i + 1..].iter().all(|s| {
                        matches!(
                            s.kind,
                            mir::StatementKind::StorageLive(_) | mir::StatementKind::StorageDead(_) | mir::StatementKind::Nop
                        )
                    });
                    let mir::TerminatorKind::Call { func, args, .. } = &block.terminator().kind else { return false };
                    let Some((callee, _)) = func.const_fn_def() else { return false };
                    let is_len = tcx.lang_items().sized_trait().is_some_and(|sized| sized.krate == callee.krate)
                        && matches!(
                            tcx.def_path_str(callee).as_str(),
                            "std::slice::<impl [T]>::len"
                                | "std::slice::<impl [T]>::is_empty"
                                | "core::slice::<impl [T]>::len"
                                | "core::slice::<impl [T]>::is_empty"
                        );
                    let is_argument = args.len() == 1 && args[0].node.place().and_then(|p| p.as_local()) == Some(local);
                    let mut mentions = Mentions { local, count: 0 };
                    mir::visit::Visitor::visit_body(&mut mentions, body);
                    // Two mentions: the borrow and the argument.
                    return nothing_in_between && is_len && is_argument && mentions.count == 2;
                }
            }
            false
        }

        /// Approved by Tony 2026-12-07 23:30 (Ch18). Whether a `&mut` borrow of `place` is the one that rustc makes for `&mut []`: `t = const f::promoted[i]; r = &mut (*t)`.
        /// Only if all of this holds:
        /// - the place is `*t`, where t is a temporary of type `&mut [T; 0]`, and the length is the literal 0, not a const parameter;
        /// - t has two mentions in the whole body: this borrow, and an assignment of a promoted constant. (In the MIR of a fn, the only ones are its own.)
        fn is_promoted_empty_array(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, place: &mir::Place<'tcx>) -> bool {
            use rustc_middle::ty::consts::ConstExt;
            struct Mentions {
                local: mir::Local,
                count: usize,
            }
            impl<'tcx> mir::visit::Visitor<'tcx> for Mentions {
                fn visit_local(&mut self, local: mir::Local, context: mir::visit::PlaceContext, _: mir::Location) {
                    if local == self.local && !context.is_storage_marker() {
                        self.count += 1;
                    }
                }
            }
            let local = place.local;
            if !matches!(place.projection.as_slice(), [mir::ProjectionElem::Deref])
                || body.local_kind(local) != mir::LocalKind::Temp
                || !matches!(body.local_decls[local].ty.kind(), ty::TyKind::Ref(_, _, mir::Mutability::Mut))
            {
                return false;
            }
            let ty::TyKind::Array(_, len) = place.ty(&body.local_decls, tcx).ty.kind() else { return false };
            if len.try_to_target_usize(tcx) != Some(0) {
                return false;
            }
            let is_assigned_promoted = body.basic_blocks.iter().flat_map(|block| block.statements.iter()).any(|statement| {
                let mir::StatementKind::Assign((lhs, mir::Rvalue::Use(mir::Operand::Constant(constant), _))) = &statement.kind else { return false };
                lhs.as_local() == Some(local)
                    && matches!(constant.const_, mir::Const::Unevaluated(unevaluated, _) if unevaluated.promoted.is_some())
            });
            let mut mentions = Mentions { local, count: 0 };
            mir::visit::Visitor::visit_body(&mut mentions, body);
            is_assigned_promoted && mentions.count == 2
        }

        fn encode_local_decl(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            local_decl_idx: mir::Local,
            local_decl: &mir::LocalDecl<'tcx>,
            mut local_decl_cpn: local_decl_cpn::Builder<'_>,
        ) {
            debug!("Encoding local decl {:?}", local_decl);
            let mutability_cpn = local_decl_cpn.reborrow().init_mutability();
            Self::encode_mutability(Self::compute_local_decl_effective_mutability(enc_ctx, local_decl), mutability_cpn);

            let id_cpn = local_decl_cpn.reborrow().init_id();
            Self::encode_local_decl_id(local_decl_idx, id_cpn);

            let ty_cpn = local_decl_cpn.reborrow().init_ty();
            Self::encode_ty(tcx, enc_ctx, local_decl.ty, ty_cpn);

            let src_info_cpn = local_decl_cpn.init_source_info();
            Self::encode_source_info(tcx, &local_decl.source_info, src_info_cpn);
        }

        #[inline]
        fn encode_mutability(m: mir::Mutability, mut mutability_cpn: mutability_cpn::Builder<'_>) {
            match m {
                mir::Mutability::Mut => mutability_cpn.set_mut(()),
                mir::Mutability::Not => mutability_cpn.set_not(()),
            }
        }

        fn encode_local_decl_id(
            local_decl_idx: mir::Local,
            mut id_cpn: local_decl_id_cpn::Builder<'_>,
        ) {
            id_cpn.set_name(&format!("{:?}", local_decl_idx));
        }

        fn encode_ty(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            ty: ty::Ty<'tcx>,
            ty_cpn: ty_cpn::Builder<'_>,
        ) {
            let mut ty_kind_cpn = ty_cpn.init_kind();
            match ty.kind() {
                ty::TyKind::Bool => ty_kind_cpn.set_bool(()),
                ty::TyKind::Int(int_ty) => {
                    let int_ty_cpn = ty_kind_cpn.init_int();
                    Self::encode_ty_int(*int_ty, int_ty_cpn);
                }
                ty::TyKind::Uint(u_int_ty) => {
                    let u_int_ty_cpn = ty_kind_cpn.init_u_int();
                    Self::encode_ty_uint(*u_int_ty, u_int_ty_cpn)
                }
                ty::TyKind::Float(float_ty) => {
                    let mut float_ty_cpn = ty_kind_cpn.init_float();
                    match float_ty {
                        ty::FloatTy::F16 => float_ty_cpn.set_f16(()),
                        ty::FloatTy::F32 => float_ty_cpn.set_f32(()),
                        ty::FloatTy::F64 => float_ty_cpn.set_f64(()),
                        ty::FloatTy::F128 => float_ty_cpn.set_f128(()),
                    }
                }
                ty::TyKind::Char => ty_kind_cpn.set_char(()),
                ty::TyKind::Adt(adt_def, substs) => {
                    let adt_ty_cpn = ty_kind_cpn.init_adt();
                    Self::encode_ty_adt(tcx, enc_ctx, *adt_def, substs, adt_ty_cpn);
                }
                ty::TyKind::Foreign(_) => ty_kind_cpn.set_foreign(()),
                ty::TyKind::RawPtr(ty, mutability) => {
                    let raw_ptr_ty_cpn = ty_kind_cpn.init_raw_ptr();
                    Self::encode_ty_raw_ptr(tcx, enc_ctx, *ty, *mutability, raw_ptr_ty_cpn);
                }
                ty::TyKind::Ref(region, ty, mutability) => {
                    let ref_ty_cpn = ty_kind_cpn.init_ref();
                    Self::encode_ty_ref(tcx, enc_ctx, *region, *ty, *mutability, ref_ty_cpn);
                }
                ty::TyKind::FnDef(def_id, substs) => {
                    let fn_def_ty_cpn = ty_kind_cpn.init_fn_def();
                    let substs = substs.no_bound_vars().expect("FnDef args with bound vars");
                    Self::encode_ty_fn_def(tcx, enc_ctx, def_id, substs, fn_def_ty_cpn);
                }
                ty::TyKind::FnPtr(binder, header) => {
                    let mut fn_ptr_ty_cpn = ty_kind_cpn.init_fn_ptr();
                    let fn_sig = binder
                        .skip_binder();
                    let output_cpn = fn_ptr_ty_cpn.reborrow().init_output();
                    Self::encode_ty(tcx, enc_ctx, fn_sig.output(), output_cpn);

                    // Which region of the binder (or of an enclosing or nested one) each region in the signature is
                    struct BoundRegions(Vec<String>);
                    impl<'tcx> ty::TypeVisitor<TyCtxt<'tcx>> for BoundRegions {
                        fn visit_region(&mut self, region: ty::Region<'tcx>) {
                            self.0.push(match region.kind() {
                                ty::RegionKind::ReBound(index, bound_region) => format!("{:?}.{}", index, bound_region.var.as_usize()),
                                ty::RegionKind::ReVar(vid) => {
                                    crate::clause_lifetimes::clause_lifetime_name(vid).unwrap_or_else(|| "_".to_string())
                                }
                                _ => "_".to_string(),
                            });
                        }
                    }
                    let mut bound_regions = BoundRegions(Vec::new());
                    ty::TypeVisitable::visit_with(binder, &mut bound_regions);
                    let mut bound_regions_cpn = fn_ptr_ty_cpn.reborrow().init_bound_regions(bound_regions.0.len());
                    for (i, region) in bound_regions.0.iter().enumerate() {
                        bound_regions_cpn.set(i, region);
                    }
                    fn_ptr_ty_cpn.set_header(&format!("{:?}", header));
                    let tys = ty::fold_regions(tcx, fn_sig.inputs_and_output, |_, _| tcx.lifetimes.re_erased);
                    let mut tys_cpn = fn_ptr_ty_cpn.reborrow().init_erased_inputs_and_output(tys.len());
                    for (i, ty) in tys.iter().enumerate() {
                        Self::encode_ty(tcx, enc_ctx, ty, tys_cpn.reborrow().get(i));
                    }
                    let (tys, bound_places) = crate::fn_ptrs::signature(tcx, *binder);
                    fn_ptr_ty_cpn.set_bound_places(&bound_places);
                    let mut tys_cpn = fn_ptr_ty_cpn.init_signature(tys.len().try_into().unwrap());
                    for (i, ty) in tys.iter().enumerate() {
                        Self::encode_ty(tcx, enc_ctx, *ty, tys_cpn.reborrow().get(i.try_into().unwrap()));
                    }
                }
                ty::TyKind::Dynamic(preds, region) => {
                    let mut dynamic_ty_cpn = ty_kind_cpn.init_dynamic();
                    dynamic_ty_cpn.set_is_just_trait(false);
                    Self::encode_region(tcx, *region, dynamic_ty_cpn.reborrow().init_region());
                    if preds.len() == 1 {
                        let pred = preds[0];
                        if let Some(pred) = pred.no_bound_vars() {
                            match pred {
                                ty::ExistentialPredicate::Trait(trait_ref) => {
                                    if trait_ref.args.is_empty() {
                                        dynamic_ty_cpn.set_is_just_trait(true);
                                        dynamic_ty_cpn.set_trait_def_id(&crate::identity::recorded_path(tcx, trait_ref.def_id));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                ty::TyKind::Closure(def_id, gen_args) => {
                    let mut closure_ty_cpn = ty_kind_cpn.init_closure();
                    closure_ty_cpn.set_def_id(&super::unique_path(tcx, *def_id));
                    closure_ty_cpn.fill_substs(gen_args.iter(), |gen_arg_cpn, gen_arg| {
                        Self::encode_gen_arg(tcx, enc_ctx, gen_arg, gen_arg_cpn);
                    });
                }
                ty::TyKind::CoroutineClosure(_, _) => ty_kind_cpn.set_coroutine_closure(()),
                ty::TyKind::Coroutine(_, _) => ty_kind_cpn.set_coroutine(()),
                ty::TyKind::CoroutineWitness(_, _) => ty_kind_cpn.set_coroutine_witness(()),
                ty::TyKind::Never => ty_kind_cpn.set_never(()),
                ty::TyKind::Tuple(gen_args) => {
                    ty_kind_cpn.fill_tuple(gen_args.iter(), |gen_arg_cpn, gen_arg| {
                        Self::encode_ty(tcx, enc_ctx, gen_arg, gen_arg_cpn);
                    });
                }
                ty::TyKind::Alias(_is_rigid, alias_ty) => {
                    let mut alias_ty_cpn = ty_kind_cpn.init_alias();
                    let (kind_cpn, alias_def_id) = match alias_ty.kind {
                        ty::AliasTyKind::Projection { def_id } => (crate::vf_mir_capnp::AliasTyKind::Projection, def_id),
                        ty::AliasTyKind::Inherent { def_id } => (crate::vf_mir_capnp::AliasTyKind::Inherent, def_id),
                        ty::AliasTyKind::Opaque { def_id } => (crate::vf_mir_capnp::AliasTyKind::Opaque, def_id),
                        ty::AliasTyKind::Free { def_id } => (crate::vf_mir_capnp::AliasTyKind::Free, def_id),
                    };
                    alias_ty_cpn.set_kind(kind_cpn);
                    alias_ty_cpn.set_def_id(&crate::identity::recorded_path(tcx, alias_def_id));
                    alias_ty_cpn.fill_args(alias_ty.args, |arg_cpn, arg| {
                        Self::encode_gen_arg(tcx, enc_ctx, arg, arg_cpn);
                    });
                }
                ty::TyKind::Param(param_ty) => {
                    ty_kind_cpn.set_param(&crate::identity::type_param_name(param_ty.name, param_ty.index));
                }
                ty::TyKind::Bound(_, _) => ty_kind_cpn.set_bound(()),
                ty::TyKind::Placeholder(_) => ty_kind_cpn.set_placeholder(()),
                ty::TyKind::Infer(_) => ty_kind_cpn.set_infer(()),
                ty::TyKind::Error(_) => ty_kind_cpn.set_error(()),
                ty::TyKind::Str => ty_kind_cpn.set_str(()),
                ty::TyKind::Array(ty, size) => {
                    let mut array_ty_cpn = ty_kind_cpn.init_array();
                    Self::encode_ty(tcx, enc_ctx, *ty, array_ty_cpn.reborrow().init_elem_ty());
                    Self::encode_typesystem_constant(tcx, enc_ctx, size, array_ty_cpn.init_size());
                }
                ty::TyKind::Pat(_, _) => ty_kind_cpn.set_pattern(()),
                ty::TyKind::Slice(elem_ty) => {
                    let elem_ty_cpn = ty_kind_cpn.init_slice();
                    Self::encode_ty(tcx, enc_ctx, *elem_ty, elem_ty_cpn);
                }
                ty::TyKind::UnsafeBinder(_) => todo!()
            }
        }

        fn encode_ty_int(int_ty: ty::IntTy, mut int_ty_cpn: int_ty_cpn::Builder<'_>) {
            match int_ty {
                ty::IntTy::Isize => int_ty_cpn.set_i_size(()),
                ty::IntTy::I8 => int_ty_cpn.set_i8(()),
                ty::IntTy::I16 => int_ty_cpn.set_i16(()),
                ty::IntTy::I32 => int_ty_cpn.set_i32(()),
                ty::IntTy::I64 => int_ty_cpn.set_i64(()),
                ty::IntTy::I128 => int_ty_cpn.set_i128(()),
            }
        }

        fn encode_ty_uint(u_int_ty: ty::UintTy, mut u_int_ty_cpn: u_int_ty_cpn::Builder<'_>) {
            match u_int_ty {
                ty::UintTy::Usize => u_int_ty_cpn.set_u_size(()),
                ty::UintTy::U8 => u_int_ty_cpn.set_u8(()),
                ty::UintTy::U16 => u_int_ty_cpn.set_u16(()),
                ty::UintTy::U32 => u_int_ty_cpn.set_u32(()),
                ty::UintTy::U64 => u_int_ty_cpn.set_u64(()),
                ty::UintTy::U128 => u_int_ty_cpn.set_u128(()),
            }
        }

        fn encode_ty_adt(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            adt_def: ty::AdtDef<'tcx>,
            substs: &'tcx &'tcx ty::List<ty::GenericArg<'tcx>>,
            mut adt_ty_cpn: adt_ty_cpn::Builder<'_>,
        ) {
            debug!("Encoding algebraic data type {:?}", adt_def);
            let adt_did_cpn = adt_ty_cpn.reborrow().init_id();
            Self::encode_adt_def_id(enc_ctx, adt_def.did(), adt_did_cpn);

            let substs_cpn = adt_ty_cpn.reborrow().init_substs(substs.len());
            Self::encode_ty_args(enc_ctx, substs, substs_cpn);

            let kind_cpn = adt_ty_cpn.init_kind();
            Self::encode_adt_kind(adt_def.adt_kind(), kind_cpn);
            // Definitions we use should be encoded later
            enc_ctx.add_req_adt(adt_def);
        }

        fn encode_ty_raw_ptr(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            ty: ty::Ty<'tcx>,
            mutability: mir::Mutability,
            mut raw_ptr_ty_cpn: raw_ptr_ty_cpn::Builder<'_>,
        ) {
            let ty_cpn = raw_ptr_ty_cpn.reborrow().init_ty();
            Self::encode_ty(tcx, enc_ctx, ty, ty_cpn);
            let mut_cpn = raw_ptr_ty_cpn.init_mutability();
            Self::encode_mutability(mutability, mut_cpn);
        }

        fn encode_ty_ref(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            region: ty::Region<'tcx>,
            ty: ty::Ty<'tcx>,
            mutability: mir::Mutability,
            mut ref_ty_cpn: ref_ty_cpn::Builder<'_>,
        ) {
            let region_cpn = ref_ty_cpn.reborrow().init_region();
            Self::encode_region(tcx, region, region_cpn);
            let ty_cpn = ref_ty_cpn.reborrow().init_ty();
            Self::encode_ty(tcx, enc_ctx, ty, ty_cpn);
            let mutability_cpn = ref_ty_cpn.init_mutability();
            Self::encode_mutability(mutability, mutability_cpn);
        }

        fn encode_ty_fn_def(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            def_id: &hir::def_id::DefId,
            substs: ty::GenericArgsRef<'tcx>,
            mut fn_def_ty_cpn: fn_def_ty_cpn::Builder<'_>,
        ) {
            let def_path = super::unique_path(tcx, *def_id);
            let late_bound_generic_param_count =
                tcx.fn_sig(*def_id).skip_binder().bound_vars().len();
            debug!(
                "Encoding FnDef for {} with {} late-bound generic params and substs {:?}",
                def_path, late_bound_generic_param_count, substs
            );
            fn_def_ty_cpn.set_late_bound_generic_param_count(
                late_bound_generic_param_count.try_into().unwrap(),
            );
            let mut id_cpn = fn_def_ty_cpn.reborrow().init_id();
            id_cpn.set_name(&def_path);
            let type_hash = tcx.type_id_hash(ty::Ty::new_fn_def(tcx, *def_id, ty::Binder::dummy(substs)));
            fn_def_ty_cpn.set_type_hash(&format!("{:032x}", type_hash.as_u128()));

            // For the translator, VeriFast_alloc and VF_free have one generic argument. See `rewrite_check`.
            let allocated_ty = crate::rewrite_check::alloc_helper(tcx, *def_id)
                .and_then(|helper| crate::rewrite_check::allocated_ty(helper, substs));
            let substs = match allocated_ty {
                Some(ty) => tcx.mk_args(&[ty.into()]),
                None => substs,
            };
            let substs_cpn = fn_def_ty_cpn.init_substs(substs.len());
            Self::encode_ty_args(enc_ctx, substs, substs_cpn);
        }

        fn encode_region(tcx: TyCtxt<'tcx>, region: ty::Region<'tcx>, mut region_cpn: region_cpn::Builder<'_>) {
            debug!("Encoding region {:?}", region);
            match region.kind() {
                ty::RegionKind::ReEarlyParam(early_bound_region) => {
                    if early_bound_region.name.as_str() == "'_" {
                        let id = Self::anonymous_early_bound_lifetime_name(early_bound_region.index);
                        region_cpn.set_id(&id);
                    } else {
                        region_cpn.set_id(early_bound_region.name.as_str());
                    }
                }
                ty::RegionKind::ReBound(de_bruijn_index, bound_region) => match bound_region.kind {
                    ty::BoundRegionKind::Anon => {
                        let ty::BoundVarIndexKind::Bound(index) = de_bruijn_index else { todo!(); };
                        let id = Self::anonymous_late_bound_lifetime_name(index.as_usize());
                        region_cpn.set_id(&id);
                    }
                    ty::BoundRegionKind::Named(def_id) => {
                        let symbol = tcx.item_name(def_id);
                        if symbol.as_str() == "'_" {
                            let id = Self::anonymous_late_bound_lifetime_name(def_id.index.as_usize());
                            region_cpn.set_id(&id);
                        } else {
                            region_cpn.set_id(symbol.as_str());
                        }
                    }
                    ty::BoundRegionKind::NamedForPrinting(name) => region_cpn.set_id(name.as_str()),
                    ty::BoundRegionKind::ClosureEnv => todo!(),
                },
                ty::RegionKind::ReLateParam(_debruijn_index) => bug!(),
                ty::RegionKind::ReStatic => region_cpn.set_id("'static"),
                ty::RegionKind::ReVar(vid) if crate::clause_lifetimes::clause_lifetime_name(vid).is_some() => {
                    region_cpn.set_id(&crate::clause_lifetimes::clause_lifetime_name(vid).unwrap());
                }
                ty::RegionKind::ReVar(vid) if crate::fn_ptrs::bound_lifetime_name(vid).is_some() => {
                    region_cpn.set_id(&crate::fn_ptrs::bound_lifetime_name(vid).unwrap());
                }
                ty::RegionKind::ReVar(vid) if crate::trait_args::tied_lifetime_name(vid).is_some() => {
                    region_cpn.set_id(&crate::trait_args::tied_lifetime_name(vid).unwrap());
                }
                ty::RegionKind::ReVar(_) | ty::RegionKind::ReErased => {
                    // Todo @Nima: We should find a mapping of `RegionVid`s and lifetime variable names at `hir`
                    region_cpn.set_id(/*&format!("{:?}", region)*/ "'<erased>");
                }
                ty::RegionKind::RePlaceholder(_placeholder_region) => bug!(),
                _ => bug!(),
            }
        }

        fn encode_gen_arg(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            gen_arg: ty::GenericArg<'tcx>,
            gen_arg_cpn: gen_arg_cpn::Builder<'_>,
        ) {
            debug!("Encoding generic arg {:?}", gen_arg);
            let kind_cpn = gen_arg_cpn.init_kind();
            let kind = gen_arg.kind();
            match kind {
                ty::GenericArgKind::Lifetime(region) => {
                    let region_cpn = kind_cpn.init_lifetime();
                    Self::encode_region(tcx, region, region_cpn);
                }
                ty::GenericArgKind::Type(ty) => {
                    let ty_cpn = kind_cpn.init_type();
                    Self::encode_ty(tcx, enc_ctx, ty, ty_cpn);
                }
                ty::GenericArgKind::Const(ty_const) => {
                    Self::encode_typesystem_constant(tcx, enc_ctx, &ty_const, kind_cpn.init_const());
                }
            }
        }

        fn encode_basic_block(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            basic_block_idx: mir::BasicBlock,
            basic_block_data: &mir::BasicBlockData<'tcx>,
            mut basic_block_cpn: basic_block_cpn::Builder<'_>,
        ) {
            let basic_block_id_cpn = basic_block_cpn.reborrow().init_id();
            Self::encode_basic_block_id(basic_block_idx, basic_block_id_cpn);

            basic_block_cpn.fill_statements(
                &basic_block_data.statements,
                |statement_cpn, statement| {
                    Self::encode_statement(tcx, enc_ctx, statement, statement_cpn);
                },
            );

            let terminator_cpn = basic_block_cpn.reborrow().init_terminator();
            Self::encode_terminator(tcx, enc_ctx, basic_block_data.terminator(), terminator_cpn);

            basic_block_cpn.set_is_cleanup(basic_block_data.is_cleanup);
        }

        #[inline]
        fn encode_basic_block_id(
            basic_block_idx: mir::BasicBlock,
            mut basic_block_id_cpn: basic_block_id_cpn::Builder<'_>,
        ) {
            basic_block_id_cpn.set_index(basic_block_idx.as_u32());
        }

        fn encode_statement(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            statement: &mir::Statement<'tcx>,
            mut statement_cpn: statement_cpn::Builder<'_>,
        ) {
            let src_info_cpn = statement_cpn.reborrow().init_source_info();
            Self::encode_source_info(tcx, &statement.source_info, src_info_cpn);
            let kind_cpn = statement_cpn.init_kind();
            Self::encode_statement_kind(tcx, enc_ctx, statement.source_info.span, &statement.kind, kind_cpn);
        }

        fn encode_source_info(
            tcx: TyCtxt<'tcx>,
            src_info: &mir::SourceInfo,
            mut src_info_cpn: source_info_cpn::Builder<'_>,
        ) {
            //debug!("Encoding SourceInfo {:?}", src_info);
            let span_cpn = src_info_cpn.reborrow().init_span();
            Self::encode_span_data(tcx, &src_info.span.data(), span_cpn);
        }

        fn encode_statement_kind(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            span: rustc_span::Span,
            statement_kind: &mir::StatementKind<'tcx>,
            mut statement_kind_cpn: statement_kind_cpn::Builder<'_>,
        ) {
            match statement_kind {
                mir::StatementKind::Assign((lhs_place, rhs_rval)) => {
                    let mut assign_data_cpn = statement_kind_cpn.init_assign();
                    let lhs_place_cpn = assign_data_cpn.reborrow().init_lhs_place();
                    Self::encode_place(enc_ctx, lhs_place, lhs_place_cpn);
                    let rhs_rvalue_cpn = assign_data_cpn.init_rhs_rvalue();
                    Self::encode_rvalue(tcx, enc_ctx, span, rhs_rval, rhs_rvalue_cpn);
                }
                mir::StatementKind::FakeRead(_) => statement_kind_cpn.set_nop(()),
                mir::StatementKind::SetDiscriminant { place, variant_index } => {
                    statement_kind_cpn.set_set_discriminant(()); // TODO encode data
                }
                mir::StatementKind::StorageLive(local) => {
                    let storage_live_cpn = statement_kind_cpn.init_storage_live();
                    Self::encode_local_decl_id(*local, storage_live_cpn);
                }
                mir::StatementKind::StorageDead(local) => {
                    let storage_dead_cpn = statement_kind_cpn.init_storage_dead();
                    Self::encode_local_decl_id(*local, storage_dead_cpn);
                }
                mir::StatementKind::PlaceMention(place) => {
                    let place_cpn = statement_kind_cpn.init_place_mention();
                    Self::encode_place(enc_ctx, place, place_cpn);
                }
                mir::StatementKind::AscribeUserType { .. } => statement_kind_cpn.set_nop(()),
                mir::StatementKind::Coverage(_) => statement_kind_cpn.set_nop(()),
                mir::StatementKind::Intrinsic(intrinsic) => {
                    match &**intrinsic {
                        mir::NonDivergingIntrinsic::Assume(operand) => {
                            let operand_cpn = statement_kind_cpn.init_assume();
                            Self::encode_operand(tcx, enc_ctx, operand, operand_cpn);
                        }
                        mir::NonDivergingIntrinsic::CopyNonOverlapping(_) => {
                            statement_kind_cpn.set_copy_non_overlapping(()); // TODO encode data
                        }
                    }
                }
                mir::StatementKind::ConstEvalCounter => statement_kind_cpn.set_nop(()),
                mir::StatementKind::Nop => statement_kind_cpn.set_nop(()),
                mir::StatementKind::BackwardIncompatibleDropHint { place, reason } => {
                    statement_kind_cpn.set_nop(());
                }
            }
        }

        fn encode_integer_type(
            ty: rustc_abi::IntegerType,
            int_ty_cpn: crate::vf_mir_capnp::integer_type::Builder<'_>,
        ) {
            match ty {
                rustc_abi::IntegerType::Pointer(signed) => {
                    if signed {
                        Self::encode_ty_int(ty::IntTy::Isize, int_ty_cpn.init_signed());
                    } else {
                        Self::encode_ty_uint(ty::UintTy::Usize, int_ty_cpn.init_unsigned());
                    }
                }
                rustc_abi::IntegerType::Fixed(int, signed) => {
                    if signed {
                        let int_ty =
                            match int {
                                rustc_abi::Integer::I8 => ty::IntTy::I8,
                                rustc_abi::Integer::I16 => ty::IntTy::I16,
                                rustc_abi::Integer::I32 => ty::IntTy::I32,
                                rustc_abi::Integer::I64 => ty::IntTy::I64,
                                rustc_abi::Integer::I128 => ty::IntTy::I128,
                            };
                        Self::encode_ty_int(int_ty, int_ty_cpn.init_signed());
                    } else {
                        let u_int_ty =
                            match int {
                                rustc_abi::Integer::I8 => ty::UintTy::U8,
                                rustc_abi::Integer::I16 => ty::UintTy::U16,
                                rustc_abi::Integer::I32 => ty::UintTy::U32,
                                rustc_abi::Integer::I64 => ty::UintTy::U64,
                                rustc_abi::Integer::I128 => ty::UintTy::U128,
                            };
                        Self::encode_ty_uint(u_int_ty, int_ty_cpn.init_unsigned());
                    }
                }
            }
        }

        /// Whether `ty` is a struct, an array or a tuple with an UnsafeCell among its fields or elements, or among those of a field or element that is
        /// itself a struct, array or tuple, and so on. ref_initialized of such a type does not show that the memory of the cell is there (G258): the
        /// lemmas close_ref_initialized_S do not ask for it, and init_ref_share makes the evidence for an array or a tuple from the shares of its parts.
        /// This does not look into structs of the standard library, which have no such lemma, nor into enums. Nobody can define or take apart the share
        /// of an enum, and init_ref_Option_Some keeps a fraction of the tag until the reference ends.
        fn has_unsafe_cell_field(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: ty::Ty<'tcx>) -> bool {
            Self::has_unsafe_cell_field_(tcx, typing_env, ty, false, &mut std::collections::HashSet::new())
        }

        /// The same, but a type parameter or an unknown associated type counts as an UnsafeCell. A proof can be about the case where it is one, or has one:
        /// `typeid(T) == typeid(S)`.
        fn may_have_unsafe_cell_field(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: ty::Ty<'tcx>) -> bool {
            Self::has_unsafe_cell_field_(tcx, typing_env, ty, true, &mut std::collections::HashSet::new())
        }

        /// A struct can contain itself, through an associated type (see Knot in tests/rust/enum_size.rs): rustc only complains when it needs the size.
        /// So a search through the parts of a type skips the types it has seen. rustc refuses the chains with a new type at each step that we tried. In case
        /// it misses one, the search stops after this many types, with the answer that asks the most of the program.
        const MAX_TYPES_SEEN: usize = 500;

        fn has_unsafe_cell_field_(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            ty: ty::Ty<'tcx>,
            unknown_types_count: bool,
            seen: &mut std::collections::HashSet<ty::Ty<'tcx>>,
        ) -> bool {
            if seen.len() >= Self::MAX_TYPES_SEEN {
                return true;
            }
            if !seen.insert(ty) {
                return false;
            }
            let (def, args) = match ty.kind() {
                ty::TyKind::Adt(def, args) => (def, args),
                ty::TyKind::Array(elem_ty, _) => return Self::is_or_has_unsafe_cell(tcx, typing_env, *elem_ty, unknown_types_count, seen),
                ty::TyKind::Tuple(tys) => {
                    return tys.iter().any(|ty| Self::is_or_has_unsafe_cell(tcx, typing_env, ty, unknown_types_count, seen));
                }
                ty::TyKind::Param(_) | ty::TyKind::Alias(..) => return unknown_types_count,
                _ => return false,
            };
            if def.is_manually_drop() {
                return Self::is_or_has_unsafe_cell(tcx, typing_env, args.type_at(0), unknown_types_count, seen);
            }
            def.is_struct()
                && (def.did().is_local() || !Self::is_sysroot_crate(tcx, def.did().krate))
                && def.all_fields().any(|field| {
                    let field_ty = field.ty(tcx, args);
                    let field_ty = tcx.try_normalize_erasing_regions(typing_env, field_ty).unwrap_or(field_ty.skip_norm_wip());
                    Self::is_or_has_unsafe_cell(tcx, typing_env, field_ty, unknown_types_count, seen)
                })
        }

        fn is_or_has_unsafe_cell(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            ty: ty::Ty<'tcx>,
            unknown_types_count: bool,
            seen: &mut std::collections::HashSet<ty::Ty<'tcx>>,
        ) -> bool {
            ty.ty_adt_def().is_some_and(|def| def.is_unsafe_cell())
                || Self::has_unsafe_cell_field_(tcx, typing_env, ty, unknown_types_count, seen)
        }

        /// Whether this is NonNull::<T>::as_ref, for a T that is or has an UnsafeCell, or is a slice of such elements. SOUNDNESS (G258): the contract of as_ref
        /// asks for ref_initialized, which does not show that the memory of such a T is there.
        fn is_nonnull_as_ref_of_cells(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            def_id: rustc_hir::def_id::DefId,
            substs: ty::GenericArgsRef<'tcx>,
        ) -> bool {
            let is_as_ref = tcx.item_name(def_id).as_str() == "as_ref"
                && tcx.inherent_impl_of_assoc(def_id).is_some_and(|impl_id| {
                    // The path in the crate that defines it: it does not depend on how this crate names NonNull.
                    tcx.type_of(impl_id).skip_binder().ty_adt_def().is_some_and(|adt| {
                        tcx.lang_items().sized_trait().is_some_and(|sized| sized.krate == adt.did().krate)
                            && tcx.def_path(adt.did()).to_string_no_crate_verbose() == "::ptr::non_null::NonNull"
                    })
                });
            if !is_as_ref {
                return false;
            }
            let ty = substs.type_at(0);
            let ty = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new_wip(ty))
                .unwrap_or(ty);
            let ty = match ty.kind() {
                ty::TyKind::Slice(elem_ty) => *elem_ty,
                _ => ty,
            };
            Self::is_or_has_unsafe_cell(tcx, typing_env, ty, false, &mut std::collections::HashSet::new())
        }

        /// Whether this is `slice::from_raw_parts::<T>` (core's `slice::raw::from_raw_parts`, also reached as `std::slice::from_raw_parts`),
        /// for a T that is or has an UnsafeCell. SOUNDNESS (G258): its contract asks for slice_ref_initialized, which does not show that the
        /// memory of such elements is there (`&*ptr::slice_from_raw_parts(..)` asks for it: create_slice_ref_cells_raw). A type parameter
        /// does not count, as for `&*p` (see place_is_cell_struct) and for NonNull::as_ref.
        fn is_slice_from_raw_parts_of_cells(
            tcx: TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            def_id: rustc_hir::def_id::DefId,
            substs: ty::GenericArgsRef<'tcx>,
        ) -> bool {
            let is_from_raw_parts = tcx.item_name(def_id).as_str() == "from_raw_parts"
                // The path in the crate that defines it: it does not depend on how this crate names it.
                && tcx.lang_items().sized_trait().is_some_and(|sized| sized.krate == def_id.krate)
                && tcx.def_path(def_id).to_string_no_crate_verbose() == "::slice::raw::from_raw_parts";
            if !is_from_raw_parts {
                return false;
            }
            let Some(ty) = substs.types().next() else { return false };
            let ty = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new_wip(ty))
                .unwrap_or(ty);
            Self::is_or_has_unsafe_cell(tcx, typing_env, ty, false, &mut std::collections::HashSet::new())
        }

        fn encode_rvalue(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            span: rustc_span::Span,
            rvalue: &mir::Rvalue<'tcx>,
            mut rvalue_cpn: rvalue_cpn::Builder<'_>,
        ) {
            debug!("Encoding Rvalue {:?}", rvalue);
            match rvalue {
                mir::Rvalue::Use(operand, _with_retag) => {
                    let operand_cpn = rvalue_cpn.init_use();
                    Self::encode_operand(tcx, enc_ctx, operand, operand_cpn);
                }
                // [x; 32]
                mir::Rvalue::Repeat(operand, count) => {
                    let mut repeat_cpn = rvalue_cpn.init_repeat();
                    let operand_cpn = repeat_cpn.reborrow().init_operand();
                    Self::encode_operand(tcx, enc_ctx, operand, operand_cpn);
                    let count_cpn = repeat_cpn.init_count();
                    Self::encode_typesystem_constant(tcx, enc_ctx, count, count_cpn);
                }
                // &x or &mut x
                mir::Rvalue::Ref(region, bor_kind, place) => {
                    let mut ref_data_cpn = rvalue_cpn.init_ref();
                    let place_ty = place.ty(&enc_ctx.body().local_decls, tcx);
                    let place_ty_cpn = ref_data_cpn.reborrow().init_place_ty();
                    Self::encode_ty(tcx, enc_ctx, place_ty.ty, place_ty_cpn);
                    let region_cpn = ref_data_cpn.reborrow().init_region();
                    Self::encode_region(enc_ctx.tcx, *region, region_cpn);
                    let bor_kind_cpn = ref_data_cpn.reborrow().init_bor_kind();
                    Self::encode_borrow_kind(bor_kind, bor_kind_cpn);
                    let place_cpn = ref_data_cpn.reborrow().init_place();
                    Self::encode_place(enc_ctx, place, place_cpn);
                    if let Ok(source_text) = enc_ctx.tcx.sess.source_map().span_to_snippet(span) {
                        let is_identifier = source_text.chars().all(|c| c.is_alphanumeric() || c == '_');
                        ref_data_cpn.set_is_implicit(is_identifier);
                    }
                    let typing_env = enc_ctx.body().typing_env(tcx);
                    ref_data_cpn.set_place_does_not_need_drop(!place_ty.ty.needs_drop(tcx, typing_env));
                    let through_raw_ptr = match bor_kind {
                        mir::BorrowKind::Mut { .. } => Self::is_place_behind_raw_ptr(tcx, enc_ctx.body(), *place, &mut Vec::new()),
                        _ => place
                            .iter_projections()
                            .filter(|(_, elem)| matches!(elem, mir::ProjectionElem::Deref))
                            .last()
                            .map_or(false, |(base, _)| !base.ty(&enc_ctx.body().local_decls, tcx).ty.is_ref()),
                    };
                    ref_data_cpn.set_place_through_raw_ptr(through_raw_ptr);
                    ref_data_cpn.set_place_is_cell_struct(match place_ty.ty.kind() {
                        // For a slice: whether its elements are or have UnsafeCells.
                        ty::TyKind::Slice(elem_ty) => {
                            Self::is_or_has_unsafe_cell(tcx, typing_env, *elem_ty, false, &mut std::collections::HashSet::new())
                        }
                        _ => Self::has_unsafe_cell_field(tcx, typing_env, place_ty.ty),
                    });
                    ref_data_cpn.set_place_in_labelled_immutable_local(Self::is_place_in_labelled_immutable_local(enc_ctx, place));
                    ref_data_cpn.set_place_is_promoted_empty_array(
                        matches!(bor_kind, mir::BorrowKind::Mut { .. }) && Self::is_promoted_empty_array(tcx, enc_ctx.body(), place),
                    );
                    ref_data_cpn.set_only_for_slice_len(
                        place_ty.ty.is_slice() && Self::is_only_for_slice_len(tcx, enc_ctx.body(), rvalue),
                    );
                    let is_two_phase = crate::two_phase::is_two_phase(bor_kind);
                    ref_data_cpn.set_is_two_phase(is_two_phase);
                    ref_data_cpn.set_is_same_as_ordinary(is_two_phase && crate::two_phase::is_same_as_ordinary(tcx, enc_ctx.body(), rvalue));
                }
                mir::Rvalue::ThreadLocalRef(def_id) => rvalue_cpn.set_thread_local_ref(()),
                mir::Rvalue::RawPtr(raw_ptr_kind, place) => {
                    let mut raw_ptr_data_cpn = rvalue_cpn.init_raw_ptr();
                    let mutability_cpn = raw_ptr_data_cpn.reborrow().init_mutability();
                    Self::encode_mutability(match raw_ptr_kind {
                        mir::RawPtrKind::Mut => mir::Mutability::Mut,
                        mir::RawPtrKind::Const => mir::Mutability::Not,
                        mir::RawPtrKind::FakeForPtrMetadata => mir::Mutability::Mut,
                    }, mutability_cpn);
                    raw_ptr_data_cpn.set_place_in_labelled_immutable_local(Self::is_place_in_labelled_immutable_local(enc_ctx, place));
                    let place_cpn = raw_ptr_data_cpn.init_place();
                    Self::encode_place(enc_ctx, place, place_cpn);
                }
                mir::Rvalue::Cast(cast_kind, operand, ty) => {
                    let mut cast_data_cpn = rvalue_cpn.init_cast();
                    let mut cast_kind_cpn = cast_data_cpn.reborrow().init_kind();
                    match cast_kind {
                        mir::CastKind::PointerExposeProvenance => cast_kind_cpn.set_pointer_expose_provenance(()),
                        mir::CastKind::PointerWithExposedProvenance => cast_kind_cpn.set_pointer_with_exposed_provenance(()),
                        mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::Unsize, _) => {
                            let operand_ty = operand.ty(&enc_ctx.body().local_decls, tcx);
                            let types = ty::print::with_no_trimmed_paths!(format!("`{operand_ty}` to `{ty}`"));
                            cast_kind_cpn.set_unsize(&types)
                        }
                        mir::CastKind::PointerCoercion { .. } => cast_kind_cpn.set_pointer_coercion(()),
                        mir::CastKind::IntToInt => cast_kind_cpn.set_int_to_int(()),
                        mir::CastKind::FloatToInt => cast_kind_cpn.set_float_to_int(()),
                        mir::CastKind::FloatToFloat => cast_kind_cpn.set_float_to_float(()),
                        mir::CastKind::IntToFloat => cast_kind_cpn.set_int_to_float(()),
                        mir::CastKind::PtrToPtr => cast_kind_cpn.set_ptr_to_ptr(()),
                        mir::CastKind::FnPtrToPtr => cast_kind_cpn.set_fn_ptr_to_ptr(()),
                        mir::CastKind::Transmute => cast_kind_cpn.set_transmute(()),
                        // Semantically a transmute, except that it is UB if the input is not a valid `Box<T>`.
                        mir::CastKind::BoxDerefTransmute => cast_kind_cpn.set_transmute(()),
                        mir::CastKind::Subtype => cast_kind_cpn.set_subtype(()),
                    }
                    let operand_cpn = cast_data_cpn.reborrow().init_operand();
                    Self::encode_operand(tcx, enc_ctx, operand, operand_cpn);
                    let operand_ty = operand.ty(&enc_ctx.body().local_decls, tcx);
                    let operand_ty_cpn = cast_data_cpn.reborrow().init_operand_ty();
                    Self::encode_ty(tcx, enc_ctx, operand_ty, operand_ty_cpn);
                    let mut validity_cpn = cast_data_cpn.reborrow().init_transmute_validity();
                    if let mir::CastKind::Transmute | mir::CastKind::BoxDerefTransmute = cast_kind {
                        use crate::transmutes::Validity;
                        let typing_env = enc_ctx.body().typing_env(tcx);
                        match crate::transmutes::validity(tcx, typing_env, operand_ty, *ty) {
                            Validity::Valid => validity_cpn.set_valid(()),
                            Validity::IfUnicodeScalarValue => validity_cpn.set_if_unicode_scalar_value(()),
                            Validity::IfNotNull => validity_cpn.set_if_not_null(()),
                            Validity::Unknown => validity_cpn.set_unknown(()),
                        }
                    } else {
                        validity_cpn.set_valid(());
                    }
                    let ty_cpn = cast_data_cpn.init_ty();
                    Self::encode_ty(tcx, enc_ctx, *ty, ty_cpn);
                }
                mir::Rvalue::BinaryOp(bin_op, (operandl, operandr)) => {
                    let mut bin_op_data_cpn = rvalue_cpn.init_binary_op();
                    let bin_op_cpn = bin_op_data_cpn.reborrow().init_operator();
                    Self::encode_bin_op(*bin_op, bin_op_cpn);
                    let operandl_cpn = bin_op_data_cpn.reborrow().init_operandl();
                    Self::encode_operand(tcx, enc_ctx, operandl, operandl_cpn);
                    let operandr_cpn = bin_op_data_cpn.init_operandr();
                    Self::encode_operand(tcx, enc_ctx, operandr, operandr_cpn);
                }
                mir::Rvalue::UnaryOp(un_op, operand) => {
                    let mut un_op_data_cpn = rvalue_cpn.init_unary_op();
                    let un_op_cpn = un_op_data_cpn.reborrow().init_operator();
                    Self::encode_un_op(*un_op, un_op_cpn);
                    let operand_cpn = un_op_data_cpn.reborrow().init_operand();
                    Self::encode_operand(tcx, enc_ctx, operand, operand_cpn);
                }
                // Read the discriminant of an ADT.
                mir::Rvalue::Discriminant(place) => {
                    let mut discriminant_data_cpn = rvalue_cpn.init_discriminant();

                    let body = enc_ctx.body();
                    let ty = place.ty(body, tcx);
                    let adt_def = ty.ty.ty_adt_def().unwrap();
                    let variants_count = adt_def.variants().len();

                    Self::encode_integer_type(adt_def.repr().discr_type(), discriminant_data_cpn.reborrow().init_discriminant_ty());
                    let mut discr_values_cpn = discriminant_data_cpn.reborrow().init_discriminant_values(variants_count);
                    for (i, discr) in adt_def.discriminants(tcx) {
                        capnp_utils::encode_u_int128(discr.val, discr_values_cpn.reborrow().get(i.into()));
                    }
                    Self::encode_place(enc_ctx, place, discriminant_data_cpn.init_place());
                }
                // Creates an aggregate value, like a tuple or struct.
                mir::Rvalue::Aggregate(aggregate_kind, operands) => {
                    let mut aggregate_data_cpn = rvalue_cpn.init_aggregate();
                    let aggregate_kind_cpn = aggregate_data_cpn.reborrow().init_aggregate_kind();
                    Self::encode_aggregate_kind(enc_ctx, aggregate_kind, aggregate_kind_cpn);
                    aggregate_data_cpn.fill_operands(operands, |operand_cpn, operand| {
                        Self::encode_operand(tcx, enc_ctx, operand, operand_cpn);
                    });
                }
                mir::Rvalue::CopyForDeref(place) => {
                    let operand_cpn = rvalue_cpn.init_use();
                    let place_cpn = operand_cpn.init_copy();
                    Self::encode_place(enc_ctx, place, place_cpn);
                }
                mir::Rvalue::WrapUnsafeBinder(_, _) => todo!(),
                mir::Rvalue::Reborrow(_, _, _) => todo!(),
            }
        }

        fn encode_ty_args(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            targs: &ty::List<ty::GenericArg<'tcx>>,
            mut targs_cpn: capnp::struct_list::Builder<'_, gen_arg_cpn::Owned>,
        ) {
            for (idx, targ) in targs.iter().enumerate() {
                let targ_cpn = targs_cpn.reborrow().get(idx);
                Self::encode_gen_arg(enc_ctx.tcx, enc_ctx, targ, targ_cpn);
            }
        }

        fn encode_aggregate_kind(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            agg_kind: &mir::AggregateKind<'tcx>,
            mut agg_kind_cpn: aggregate_kind_cpn::Builder<'_>,
        ) {
            match agg_kind {
                mir::AggregateKind::Array(_ty) => {
                    Self::encode_ty(enc_ctx.tcx, enc_ctx, *_ty, agg_kind_cpn.init_array());
                }
                mir::AggregateKind::Tuple => agg_kind_cpn.set_tuple(()),
                mir::AggregateKind::Adt(
                    def_id,
                    variant_idx,
                    gen_args,
                    _user_type_annot_idx_opt,
                    union_active_field_opt,
                ) => {
                    let mut adt_data_cpn = agg_kind_cpn.init_adt();
                    let adt_id_cpn = adt_data_cpn.reborrow().init_adt_id();
                    Self::encode_adt_def_id(enc_ctx, *def_id, adt_id_cpn);

                    adt_data_cpn.set_variant_idx(variant_idx.as_u32());
                    adt_data_cpn.set_union_active_field(match union_active_field_opt {
                        None => 0,
                        Some(idx) => idx.as_u32()
                    });

                    let adt_def = enc_ctx.tcx.adt_def(*def_id);
                    let variant = adt_def.variant(*variant_idx);
                    adt_data_cpn.set_variant_id(variant.name.as_str());
                    // SOUNDNESS (G355): with macros, the names of two variants can print the same.
                    crate::identity::recorded_path(enc_ctx.tcx, variant.def_id);
                    Self::encode_adt_kind(
                        adt_def.adt_kind(),
                        adt_data_cpn.reborrow().init_adt_kind(),
                    );
                    adt_data_cpn
                        .reborrow()
                        .fill_fields(&variant.fields, |mut f_cpn, f| {
                            f_cpn.set_name(f.name.as_str());
                            let ty = enc_ctx.tcx.type_of(f.did).instantiate_identity().skip_normalization();
                            f_cpn.set_is_zero_size(ty.is_phantom_data());
                        });

                    let gen_args_cpn = adt_data_cpn.reborrow().init_gen_args(gen_args.len());
                    Self::encode_ty_args(enc_ctx, gen_args, gen_args_cpn);
                }
                mir::AggregateKind::Closure(def_id, gen_args) => {
                    let mut closure_data_cpn = agg_kind_cpn.init_closure();
                    closure_data_cpn.set_closure_id(&super::unique_path(enc_ctx.tcx, *def_id));
                    closure_data_cpn.fill_gen_args(gen_args.iter(), |gen_arg_cpn, gen_arg| {
                        Self::encode_gen_arg(enc_ctx.tcx, enc_ctx, gen_arg, gen_arg_cpn);
                    });
                }
                mir::AggregateKind::Coroutine(_def_id, _substs) => agg_kind_cpn.set_coroutine(()),
                mir::AggregateKind::CoroutineClosure(_def_id, _substs) => agg_kind_cpn.set_coroutine_closure(()),
                mir::AggregateKind::RawPtr(_ty, _mutability) => agg_kind_cpn.set_raw_ptr(()),
            }
        }

        fn encode_borrow_kind(bk: &mir::BorrowKind, mut bk_cpn: borrow_kind_cpn::Builder<'_>) {
            match bk {
                mir::BorrowKind::Shared => bk_cpn.set_shared(()),
                mir::BorrowKind::Mut { kind } => bk_cpn.set_mut(()),
                _ => todo!(),
            }
        }

        fn encode_bin_op(bin_op: mir::BinOp, mut bin_op_cpn: bin_op_cpn::Builder<'_>) {
            match bin_op {
                mir::BinOp::Add => bin_op_cpn.set_add(()),
                mir::BinOp::Sub => bin_op_cpn.set_sub(()),
                mir::BinOp::Mul => bin_op_cpn.set_mul(()),
                mir::BinOp::Div => bin_op_cpn.set_div(()),
                mir::BinOp::Rem => bin_op_cpn.set_rem(()),
                mir::BinOp::BitXor => bin_op_cpn.set_bit_xor(()),
                mir::BinOp::BitAnd => bin_op_cpn.set_bit_and(()),
                mir::BinOp::BitOr => bin_op_cpn.set_bit_or(()),
                mir::BinOp::Shl => bin_op_cpn.set_shl(()),
                mir::BinOp::Shr => bin_op_cpn.set_shr(()),
                mir::BinOp::Eq => bin_op_cpn.set_eq(()),
                mir::BinOp::Lt => bin_op_cpn.set_lt(()),
                mir::BinOp::Le => bin_op_cpn.set_le(()),
                mir::BinOp::Ne => bin_op_cpn.set_ne(()),
                mir::BinOp::Ge => bin_op_cpn.set_ge(()),
                mir::BinOp::Gt => bin_op_cpn.set_gt(()),
                mir::BinOp::Offset => bin_op_cpn.set_offset(()),
                mir::BinOp::AddUnchecked => bin_op_cpn.set_add_unchecked(()),
                mir::BinOp::SubUnchecked => bin_op_cpn.set_sub_unchecked(()),
                mir::BinOp::MulUnchecked => bin_op_cpn.set_mul_unchecked(()),
                // ch16 G-A: in a fn with `#[rustc_inherit_overflow_checks]`.
                mir::BinOp::AddWithOverflow => bin_op_cpn.set_add_with_overflow(()),
                mir::BinOp::SubWithOverflow => bin_op_cpn.set_sub_with_overflow(()),
                mir::BinOp::MulWithOverflow => bin_op_cpn.set_mul_with_overflow(()),
                _ => todo!(),
            }
        }

        fn encode_un_op(un_op: mir::UnOp, mut un_op_cpn: un_op_cpn::Builder<'_>) {
            match un_op {
                mir::UnOp::Not => un_op_cpn.set_not(()),
                mir::UnOp::Neg => un_op_cpn.set_neg(()),
                mir::UnOp::PtrMetadata => un_op_cpn.set_ptr_metadata(()),
            }
        }

        fn encode_terminator(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            terminator: &mir::Terminator<'tcx>,
            mut terminator_cpn: terminator_cpn::Builder<'_>,
        ) {
            let src_info_cpn = terminator_cpn.reborrow().init_source_info();
            Self::encode_source_info(tcx, &terminator.source_info, src_info_cpn);
            let terminator_kind_cpn = terminator_cpn.init_kind();
            Self::encode_terminator_kind(tcx, enc_ctx, &terminator.kind, terminator_kind_cpn);
        }

        /// The G43 test: if `place_ty` (after `real_ty`) is a struct of this crate with a Drop impl and no field that needs drop,
        /// the type of that impl's `drop` (FnDef), which dropping a value of the type exactly calls.
        fn local_drop_fn_ty(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, place_ty: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
            // G43: a struct of this crate with a Drop impl and no field that needs drop is dropped by
            // exactly a call of its `drop`. Rust requires Drop impls to be generic over all the ADT's
            // parameters (E0366), so the ADT's arguments are the impl method's arguments.
            let ty::TyKind::Adt(adt_def, args) = place_ty.kind() else { return None };
            if !(adt_def.did().is_local() && adt_def.is_struct()) { return None; }
            let dtor = tcx.adt_destructor(adt_def.did())?;
            let fields_need_no_drop = adt_def
                .all_fields()
                .all(|f| !f.ty(tcx, args).skip_normalization().needs_drop(tcx, typing_env));
            if !fields_need_no_drop { return None; }
            // type_of(drop) is FnDef(drop, identity args); instantiate with the ADT's args.
            Some(tcx.type_of(dtor.did).instantiate(tcx, args).skip_normalization())
        }

        /// Ch10 G1: the moved place of a call `std::mem::drop(move place)` whose type passes the G43 test (see
        /// `local_drop_fn_ty`); else None. Only `core::mem::drop` itself (the `mem_drop` diagnostic item) counts.
        fn mem_drop_of_local_drop_struct(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            func: &mir::Operand<'tcx>,
            args: &[Spanned<mir::Operand<'tcx>>],
            fn_span: &Span,
        ) -> Option<mir::Place<'tcx>> {
            let ty::TyKind::FnDef(def_id, _) = func.ty(enc_ctx.body(), tcx).kind() else { return None };
            if !tcx.is_diagnostic_item(rustc_span::sym::mem_drop, *def_id) { return None; }
            // A call with an `on_unwind { .. }` block after it stays a call: the block belongs to the call (Part C).
            let call_hi = fn_span.hi();
            if enc_ctx.annots.iter().any(|annot| {
                annot.kind == GhostRangeKind::OnUnwind && !annot.on_unwind_refused && annot.end_of_preceding_token_pos() == Some(call_hi)
            }) {
                return None;
            }
            // A call written with ghost generic args (`drop/*@::<T> @*/(x)`, as in VeriFast's linked_list proof) stays a call:
            // the author chose its type arguments, and the annotation belongs to the call.
            if let mir::Operand::Constant(c) = func {
                let hi = c.span.hi();
                if enc_ctx.annots.iter().any(|annot| annot.kind == GhostRangeKind::GenericArgs && annot.span().unwrap().lo() == hi) {
                    return None;
                }
            }
            let [arg] = args else { return None };
            let mir::Operand::Move(place) = &arg.node else { return None };
            let typing_env = enc_ctx.body().typing_env(tcx);
            let place_ty = place.ty(&enc_ctx.body().local_decls, tcx).ty;
            let ty = match crate::callee_bounds::real_ty(tcx, typing_env, place_ty) { None => return None, Some(t) => t };
            Self::local_drop_fn_ty(tcx, typing_env, ty)?;
            Some(*place)
        }

        /// A Drop terminator's data (also used for a `mem::drop` call; see `mem_drop_of_local_drop_struct`).
        fn encode_drop_data(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            place: &mir::Place<'tcx>,
            target: mir::BasicBlock,
            unwind: &mir::UnwindAction,
            mut drop_data_cpn: drop_data_cpn::Builder<'_>,
        ) {
            Self::encode_place(enc_ctx, place, drop_data_cpn.reborrow().init_place());
            Self::encode_basic_block_id(target, drop_data_cpn.reborrow().init_target());
            Self::encode_unwind_action(unwind, drop_data_cpn.reborrow().init_unwind_action());
            let mut place_ty = place.ty(&enc_ctx.body().local_decls, tcx).ty;
            let typing_env = enc_ctx.body().typing_env(tcx);
            match crate::callee_bounds::real_ty(tcx, typing_env, place_ty) {
                None => drop_data_cpn.set_bounds_unknown(true),
                Some(real_ty) if real_ty != place_ty => {
                    let real_ty_cpn = drop_data_cpn.reborrow().init_real_ty().init_something();
                    Self::encode_ty(tcx, enc_ctx, real_ty, real_ty_cpn);
                    place_ty = real_ty;
                }
                Some(_) => {}
            }
            if let Some(fn_ty) = Self::local_drop_fn_ty(tcx, typing_env, place_ty) {
                Self::encode_ty(tcx, enc_ctx, fn_ty, drop_data_cpn.reborrow().init_local_drop_fn());
                drop_data_cpn.set_has_local_drop_fn(true);
            }
        }

        fn encode_terminator_kind(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            terminator_kind: &mir::TerminatorKind<'tcx>,
            mut terminator_kind_cpn: terminator_kind_cpn::Builder<'_>,
        ) {
            match terminator_kind {
                mir::TerminatorKind::Goto { target } => {
                    let target_cpn = terminator_kind_cpn.init_goto();
                    Self::encode_basic_block_id(*target, target_cpn);
                }
                mir::TerminatorKind::FalseUnwind {
                    real_target,
                    unwind,
                } => {
                    let target_cpn = terminator_kind_cpn.init_goto();
                    Self::encode_basic_block_id(*real_target, target_cpn);
                }
                mir::TerminatorKind::SwitchInt { discr, targets } => {
                    let switch_int_data_cpn = terminator_kind_cpn.init_switch_int();
                    let switch_ty = discr.ty(enc_ctx.body(), tcx);
                    Self::encode_switch_int_data(
                        tcx,
                        enc_ctx,
                        discr,
                        switch_ty,
                        targets,
                        switch_int_data_cpn,
                    );
                }
                mir::TerminatorKind::UnwindResume => terminator_kind_cpn.set_unwind_resume(()),
                mir::TerminatorKind::UnwindTerminate(_) => terminator_kind_cpn.set_unwind_terminate(()),
                mir::TerminatorKind::Return => terminator_kind_cpn.set_return(()),
                mir::TerminatorKind::Unreachable => terminator_kind_cpn.set_unreachable(()),
                mir::TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target,
                    unwind,
                    call_source,
                    fn_span,
                } if target.is_some() && Self::mem_drop_of_local_drop_struct(tcx, enc_ctx, func, args, fn_span).is_some() => {
                    // Ch10 G1: `std::mem::drop(x)`, where `x` is moved and its type is a struct of this crate that G43 drops by
                    // exactly a call of its Drop impl. `mem::drop`'s body is empty (`pub fn drop<T>(_x: T) {}`), so the call
                    // drops the moved value and does nothing else. It is exported as a Drop of the place itself, at the call's
                    // target and unwind action; the translator then calls the impl's `drop` against its explicit spec, as it does
                    // for a drop at the end of a scope. Without this, the call only consumed `.own` and its caller could not
                    // know that the drop ran. Other `mem::drop` calls are exported unchanged. Soundness: VeriFast's `.own` and
                    // `full_borrow_content` are about the value, so dropping it at the call site and not in the callee's copy
                    // makes no difference to what can be proved; the place is moved-from after the call in both.
                    let place = Self::mem_drop_of_local_drop_struct(tcx, enc_ctx, func, args, fn_span).unwrap();
                    let drop_data_cpn = terminator_kind_cpn.init_drop();
                    Self::encode_drop_data(tcx, enc_ctx, &place, target.unwrap(), unwind, drop_data_cpn);
                }
                mir::TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target,
                    unwind,
                    call_source,
                    fn_span,
                } => {
                    let mut fn_call_data_cpn = terminator_kind_cpn.init_call();
                    fn_call_data_cpn.set_is_array_to_slice_coercion(crate::array_to_slice::is_replaceable_by_coercion(tcx, enc_ctx.body(), terminator_kind));
                    Self::encode_fn_call_data(
                        tcx,
                        enc_ctx,
                        func,
                        args,
                        destination,
                        target,
                        unwind,
                        fn_span,
                        fn_call_data_cpn,
                    );
                }
                mir::TerminatorKind::Drop {
                    place,
                    target,
                    unwind,
                    replace,
                    drop,
                } => {
                    assert!(drop.is_none());
                    let drop_data_cpn = terminator_kind_cpn.init_drop();
                    Self::encode_drop_data(tcx, enc_ctx, place, *target, unwind, drop_data_cpn);
                }
                mir::TerminatorKind::TailCall { .. } => terminator_kind_cpn.set_tail_call(()),
                mir::TerminatorKind::Assert {
                    cond,
                    expected,
                    msg,
                    target,
                    unwind,
                } => {
                    let mut assert_data_cpn = terminator_kind_cpn.init_assert();
                    Self::encode_operand(tcx, enc_ctx, cond, assert_data_cpn.reborrow().init_cond());
                    assert_data_cpn.set_expected(*expected);
                    // ch16 G-A: as codegen does (`codegen_assert_terminator`), an optional overflow check is not executed in a
                    // build without overflow checks.
                    assert_data_cpn.set_omitted(
                        msg.is_optional_overflow_check()
                            && !crate::BUILD_OVERFLOW_CHECKS.load(std::sync::atomic::Ordering::Relaxed),
                    );
                    Self::encode_basic_block_id(*target, assert_data_cpn.reborrow().init_target());
                    Self::encode_unwind_action(unwind, assert_data_cpn.reborrow().init_unwind_action());
                }
                mir::TerminatorKind::Yield { .. } => terminator_kind_cpn.set_yield(()),
                mir::TerminatorKind::CoroutineDrop { .. } => terminator_kind_cpn.set_coroutine_drop(()),
                mir::TerminatorKind::FalseEdge { .. } => terminator_kind_cpn.set_false_edge(()),
                mir::TerminatorKind::InlineAsm { .. } => terminator_kind_cpn.set_inline_asm(()),
            }
        }

        fn encode_switch_int_data(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            discr: &mir::Operand<'tcx>,
            discr_ty: ty::Ty<'tcx>,
            targets: &mir::SwitchTargets,
            mut switch_int_data_cpn: switch_int_data_cpn::Builder<'_>,
        ) {
            let discr_cpn = switch_int_data_cpn.reborrow().init_discr();
            Self::encode_operand(tcx, enc_ctx, discr, discr_cpn);
            let discr_ty_cpn = switch_int_data_cpn.reborrow().init_discr_ty();
            Self::encode_ty(tcx, enc_ctx, discr_ty, discr_ty_cpn);
            switch_int_data_cpn.fill_values(targets.all_values(), |value_cpn, val| {
                capnp_utils::encode_u_int128(val.0, value_cpn);
            });
            switch_int_data_cpn.fill_targets(targets.all_targets(), |target_cpn, target| {
                Self::encode_basic_block_id(*target, target_cpn);
            });
        }

        fn encode_unwind_action(
            unwind: &UnwindAction,
            mut unwind_action_cpn: unwind_action_cpn::Builder<'_>,
        ) {
            match unwind {
                UnwindAction::Continue => unwind_action_cpn.set_continue(()),
                UnwindAction::Unreachable => unwind_action_cpn.set_unreachable(()),
                UnwindAction::Terminate(_) => unwind_action_cpn.set_terminate(()),
                UnwindAction::Cleanup(basic_block) => {
                    let cleanup_cpn = unwind_action_cpn.init_cleanup();
                    Self::encode_basic_block_id(*basic_block, cleanup_cpn);
                }
            }
        }

        fn encode_fn_call_data(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            func: &mir::Operand<'tcx>,
            args: &Box<[Spanned<mir::Operand<'tcx>>]>,
            destination: &mir::Place<'tcx>,
            target: &Option<mir::BasicBlock>,
            unwind: &UnwindAction,
            fn_span: &rustc_span::Span,
            mut fn_call_data_cpn: fn_call_data_cpn::Builder<'_>,
        ) {
            let func_cpn = fn_call_data_cpn.reborrow().init_func();
            let func_span_opt = Self::encode_operand(tcx, enc_ctx, func, func_cpn);

            // Encoding args. For the translator, VeriFast_alloc has no arguments and VF_free only the pointer. See `rewrite_check`.
            let alloc_helper = func
                .const_fn_def()
                .and_then(|(def_id, _)| crate::rewrite_check::alloc_helper(tcx, def_id));
            let args: Vec<_> = match alloc_helper {
                None => args.iter().collect(),
                Some(crate::rewrite_check::AllocHelper::Alloc) => Vec::new(),
                Some(crate::rewrite_check::AllocHelper::Free) => args.iter().skip(1).take(1).collect(),
            };
            fn_call_data_cpn.fill_args(&args, |arg_cpn, arg| {
                Self::encode_operand(tcx, enc_ctx, &arg.node, arg_cpn);
            });

            let destination_cpn = fn_call_data_cpn.reborrow().init_destination();
            Self::encode_place(enc_ctx, destination, destination_cpn);

            match target {
                Option::None => (), // diverging call
                Option::Some(dest_bblock_id) => {
                    let target_opt_cpn = fn_call_data_cpn.reborrow().init_target();
                    let target_cpn = target_opt_cpn.init_something();
                    Self::encode_basic_block_id(*dest_bblock_id, target_cpn);
                }
            }

            Self::encode_unwind_action(unwind, fn_call_data_cpn.reborrow().init_unwind_action());

            let call_span_data_cpn = fn_call_data_cpn.reborrow().init_call_span();
            Self::encode_span_data(tcx, &fn_span.data(), call_span_data_cpn);

            // By its type, so that `let f = NonNull::<S>::as_ref; f(&p)` counts too.
            if let ty::TyKind::FnDef(def_id, substs) = func.ty(&enc_ctx.body().local_decls, tcx).kind() {
                let typing_env = enc_ctx.body().typing_env(tcx);
                fn_call_data_cpn.set_is_as_ref_of_cells(Self::is_nonnull_as_ref_of_cells(
                    tcx,
                    typing_env,
                    *def_id,
                    substs.skip_binder(),
                ));
                fn_call_data_cpn.set_is_from_raw_parts_of_cells(Self::is_slice_from_raw_parts_of_cells(
                    tcx,
                    typing_env,
                    *def_id,
                    substs.skip_binder(),
                ));
            }

            if let Some((def_id, substs)) = func.const_fn_def() {
                let typing_env = enc_ctx.body().typing_env(tcx);
                if let Some(callee) = Self::resolved_local_impl_item(tcx, typing_env, def_id, substs) {
                    fn_call_data_cpn.set_resolved_local_impl_item(&crate::unique_path(tcx, callee));
                }
                let trait_substs = crate::trait_args::real_args(tcx, typing_env, def_id, substs);
                if trait_substs.is_none() {
                    fn_call_data_cpn.set_trait_args_unknown(true);
                }
                match crate::callee_bounds::real_fn_args(tcx, typing_env, def_id, trait_substs.unwrap_or(substs)) {
                    None => fn_call_data_cpn.set_bounds_unknown(true),
                    Some(real_substs) if real_substs != substs => {
                        let real_substs_cpn = fn_call_data_cpn.reborrow().init_real_substs(real_substs.len());
                        Self::encode_ty_args(enc_ctx, real_substs, real_substs_cpn);
                    }
                    Some(_) => {}
                }
            }

            if let Some(func_span) = func_span_opt {
                let func_span_hi = func_span.hi();
                let ghost_generic_arg_lists: Vec<_> = enc_ctx
                    .annots
                    .extract_if(|annot| {
                        annot.kind == GhostRangeKind::GenericArgs
                            && annot.span().unwrap().lo() == func_span_hi
                    })
                    .collect();
                assert!(ghost_generic_arg_lists.len() <= 1);
                if ghost_generic_arg_lists.len() == 1 {
                    let annot_opt_cpn = fn_call_data_cpn.reborrow().init_ghost_generic_arg_list();
                    let annot_cpn = annot_opt_cpn.init_something();
                    Self::encode_annotation(tcx, &ghost_generic_arg_lists[0], annot_cpn);
                }
            }

            // Part C: an `on_unwind { .. }` written directly after the call's `)` (only whitespace and comments between) belongs
            // to the call whose span ends there, if it is the only call that ends there. If no call or several calls end there
            // (`a + f(x)` with an overloaded `+`, `f(x)?`), it was refused with an ordinary error already (`on_unwind_refused`,
            // see after_analysis) and is attached to no call.
            let call_hi = fn_span.hi();
            if enc_ctx.annots.iter().any(|annot| {
                annot.kind == GhostRangeKind::OnUnwind
                    && !annot.on_unwind_refused
                    && annot.end_of_preceding_token_pos() == Some(call_hi)
            }) {
                let calls_ending_here = enc_ctx
                    .body()
                    .basic_blocks
                    .iter()
                    .filter(|bb| matches!(&bb.terminator().kind, mir::TerminatorKind::Call { fn_span: other, .. } if other.hi() == call_hi))
                    .count();
                if calls_ending_here != 1 {
                    panic!("on_unwind after {:?}: {} calls end here, but the check in after_analysis found one", fn_span, calls_ending_here);
                }
                {
                    let on_unwinds: Vec<_> = enc_ctx
                        .annots
                        .extract_if(|annot| {
                            annot.kind == GhostRangeKind::OnUnwind
                                && !annot.on_unwind_refused
                                && annot.end_of_preceding_token_pos() == Some(call_hi)
                        })
                        .collect();
                    if on_unwinds.len() > 1 {
                        panic!("More than one on_unwind after the call at {:?}; put the ghost steps in one block", fn_span);
                    }
                    let annot_cpn = fn_call_data_cpn.reborrow().init_on_unwind_ghost().init_something();
                    Self::encode_annotation(tcx, &on_unwinds[0], annot_cpn);
                }
            }
        }

        fn encode_operand(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            operand: &mir::Operand<'tcx>,
            operand_cpn: operand_cpn::Builder<'_>,
        ) -> Option<Span> {
            debug!("Encoding Operand {:?}", operand);
            match operand {
                mir::Operand::Copy(place) => {
                    let place_cpn = operand_cpn.init_copy();
                    Self::encode_place(enc_ctx, place, place_cpn);
                    None
                }
                mir::Operand::Move(place) => {
                    let place_cpn = operand_cpn.init_move();
                    Self::encode_place(enc_ctx, place, place_cpn);
                    None
                }
                mir::Operand::Constant(constant) => {
                    let constant_cpn = operand_cpn.init_constant();
                    Some(Self::encode_const_operand(tcx, enc_ctx, constant, constant_cpn))
                }
                mir::Operand::RuntimeChecks(checks) => {
                    let mut runtime_checks_cpn = operand_cpn.init_runtime_checks();
                    match checks {
                        mir::RuntimeChecks::UbChecks => runtime_checks_cpn.set_ub_checks(()),
                        mir::RuntimeChecks::ContractChecks => runtime_checks_cpn.set_contract_checks(()),
                        mir::RuntimeChecks::OverflowChecks => runtime_checks_cpn.set_overflow_checks(()),
                    }
                    None
                }
            }
        }

        fn encode_const_operand(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            const_operand: &mir::ConstOperand<'tcx>,
            mut const_operand_cpn: const_operand_cpn::Builder<'_>,
        ) -> Span {
            let span_data_cpn = const_operand_cpn.reborrow().init_span();
            Self::encode_span_data(tcx, &const_operand.span.data(), span_data_cpn);
            let const_cpn = const_operand_cpn.init_const();
            Self::encode_const(tcx, enc_ctx, &const_operand.const_, const_cpn);
            const_operand.span
        }

        fn encode_const(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            const_: &mir::Const<'tcx>,
            const_cpn: const_cpn::Builder<'_>,
        ) {
            match const_ {
                mir::Const::Ty(ty, ty_const) => {
                    let mut ty_const_cpn = const_cpn.init_ty();
                    Self::encode_ty(tcx, enc_ctx, *ty, ty_const_cpn.reborrow().init_ty());
                    Self::encode_typesystem_constant(tcx, enc_ctx, ty_const, ty_const_cpn.init_const());
                }
                mir::Const::Val(const_value, ty) => {
                    let mut val_cpn = const_cpn.init_val();
                    Self::encode_const_value(
                        tcx,
                        enc_ctx,
                        *ty,
                        const_value,
                        val_cpn.reborrow().init_const_value(),
                    );
                    Self::encode_ty(tcx, enc_ctx, *ty, val_cpn.init_ty());
                }
                mir::Const::Unevaluated(unevaluated_const, ty) => {
                    if let Ok(const_value) = const_.eval(tcx, enc_ctx.body().typing_env(tcx), Span::default()) {
                        let mut val_cpn = const_cpn.init_val();
                        Self::encode_const_value(
                            tcx,
                            enc_ctx,
                            *ty,
                            &const_value,
                            val_cpn.reborrow().init_const_value(),
                        );
                        Self::encode_ty(tcx, enc_ctx, *ty, val_cpn.init_ty());
                    } else {
                        let mut unevaluated_cpn = const_cpn.init_unevaluated();
                        let mut def = crate::identity::recorded_path(tcx, unevaluated_const.def);
                        if let Some(promoted) = unevaluated_const.promoted {
                            // A part of the fn `def` that is a const, such as `X::A` in `&X::A`. It has no path of its own.
                            def = format!("{def}::{{promoted#{}}}", promoted.as_usize());
                        }
                        unevaluated_cpn.set_def(def.as_str());
                        unevaluated_cpn.fill_args(unevaluated_const.args, |arg_cpn, arg| {
                            Self::encode_gen_arg(tcx, enc_ctx, arg, arg_cpn);
                        });
                        Self::encode_ty(tcx, enc_ctx, *ty, unevaluated_cpn.init_ty());
                    }
                }
            }
        }

        /// Whether `ty` is an enum without fields and `val_tree` is a variant of it whose discriminant
        /// equals its variant index, encoded by rustc as a branch holding just that index.
        fn is_fieldless_enum_index(
            tcx: TyCtxt<'tcx>,
            ty: ty::Ty<'tcx>,
            val_tree: &ty::ValTree<'tcx>,
        ) -> bool {
            let ty::Adt(adt_def, _) = ty.kind() else { return false };
            if !adt_def.is_enum() {
                return false;
            }
            let ty::ValTreeKind::Branch(children) = &**val_tree else { return false };
            if children.len() != 1 {
                return false;
            }
            let ty::ConstKind::Value(child) = children[0].kind() else { return false };
            let ty::ValTreeKind::Leaf(scalar_int) = *child.valtree else { return false };
            let index = scalar_int.to_bits_unchecked();
            if index >= adt_def.variants().len() as u128 {
                return false;
            }
            let variant_idx = rustc_abi::VariantIdx::from_usize(index as usize);
            // SOUNDNESS (G414): only then is a value stored as its discriminant, so that the index is also what it is stored as.
            // E.g. in `enum G { A(bool), B }`, B has index 1 but is stored as 2, and A(true) is stored as 1.
            // This also refuses honest programs: one variant with a field, even a unit one, is enough. E.g. in `enum G { A(()), B, C }`,
            // `{ G::B }` and `{ G::A(()) }` as const arguments are refused, though there each value is stored as its index (round 122).
            adt_def.variants().iter().all(|variant| variant.fields.is_empty())
                && adt_def.discriminant_for_variant(tcx, variant_idx).val == index
        }

        fn encode_typesystem_constant(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            ty_const: &ty::Const<'tcx>,
            ty_const_cpn: ty_const_cpn::Builder<'_>,
        ) {
            debug!("Encoding typesystem constant {:?}", ty_const);
            let mut ty_const = *ty_const;
            if let ty::ConstKind::Alias(_, _) = ty_const.kind() {
                let typing_env = ty::TypingEnv::new(ty::ParamEnv::empty(), ty::TypingMode::PostAnalysis);
                if let Ok(ty_const_normalized) =
                    tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(ty_const))
                {
                    ty_const = ty_const_normalized;
                }
            }
            let kind_cpn = ty_const_cpn.init_kind();
            Self::encode_const_kind(tcx, enc_ctx, &ty_const.kind(), kind_cpn);
        }

        fn encode_const_kind(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            const_kind: &ty::ConstKind<'tcx>,
            mut const_kind_cpn: const_kind_cpn::Builder<'_>,
        ) {
            use ty::ConstKind as CK;
            match const_kind {
                // A const generic parameter.
                CK::Param(param_const) => {
                    let mut param_const_cpn = const_kind_cpn.init_param();
                    param_const_cpn.set_index(param_const.index);
                    param_const_cpn.set_name(param_const.name.as_str());
                }
                // Infer the value of the const.
                CK::Infer(infer_const) => const_kind_cpn.set_infer(()),
                // Bound const variable, used only when preparing a trait query.
                CK::Bound(debruijn_idx, bound_var) => const_kind_cpn.set_bound(()),
                // A placeholder const - universally quantified higher-ranked const.
                CK::Placeholder(placeholder_const) => const_kind_cpn.set_placeholder(()),
                // An unnormalized const item (anon const, assoc const or free const item); normalized
                // to one of the other variants when the code is monomorphic enough for that.
                CK::Alias(_is_rigid, _alias_const) => const_kind_cpn.set_alias(()),
                // Used to hold computed value.
                CK::Value(value) => {
                    let mut value_cpn = const_kind_cpn.init_value();
                    value_cpn.set_fieldless_enum_index(Self::is_fieldless_enum_index(tcx, value.ty, &value.valtree));
                    Self::encode_ty(tcx, enc_ctx, value.ty, value_cpn.reborrow().init_ty());
                    Self::encode_val_tree(tcx, enc_ctx, &value.valtree, value_cpn.init_val_tree());
                }
                // A placeholder for a const which could not be computed; this is
                // propagated to avoid useless error messages.
                CK::Error(delay_span_bug_emitted) => const_kind_cpn.set_error(()),
                CK::Expr(_) => const_kind_cpn.set_expr(()),
            }
        }

        fn encode_val_tree(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            val_tree: &ty::ValTree<'tcx>,
            mut val_tree_cpn: val_tree_cpn::Builder<'_>,
        ) {
            use ty::ValTreeKind as VT;
            match **val_tree {
                // Used only for types with `layout::abi::Scalar` ABI and ZSTs.
                VT::Leaf(scalar_int) => {
                    let scalar_int_cpn = val_tree_cpn.init_leaf();
                    Self::encode_scalar_int(tcx, scalar_int, scalar_int_cpn);
                }
                // Used only for `&[u8]` and `&str`
                VT::Branch(children) => {
                    val_tree_cpn.fill_branch(children.iter(), |child_cpn, child| {
                        Self::encode_typesystem_constant(tcx, enc_ctx, &child, child_cpn);
                    });
                }
            }
        }

        fn encode_alloc_id(
            tcx: TyCtxt<'tcx>,
            alloc_id: rustc_middle::mir::interpret::AllocId,
            mut global_alloc_cpn: crate::vf_mir_capnp::global_alloc::Builder<'_>,
        ) {
            let alloc = tcx.global_alloc(alloc_id);
            match alloc {
                rustc_middle::mir::interpret::GlobalAlloc::Function{..} => global_alloc_cpn.set_function(()),
                rustc_middle::mir::interpret::GlobalAlloc::VTable(_, _) => global_alloc_cpn.set_v_table(()),
                rustc_middle::mir::interpret::GlobalAlloc::Static(def_id) => global_alloc_cpn.set_static(&crate::identity::recorded_path(tcx, def_id)),
                rustc_middle::mir::interpret::GlobalAlloc::Memory(allocation) => {
                    let mut allocation_cpn = global_alloc_cpn.init_memory();
                    let alloc_bytes = allocation.inner().get_bytes_unchecked(AllocRange {
                        start: rustc_abi::Size::ZERO,
                        size: allocation.inner().size(),
                    });
                    // get_bytes_unchecked does not promise anything about uninitialized bytes.
                    let size = alloc_bytes.len();
                    let initialized: Vec<u8> = (0..size)
                        .map(|i| allocation.inner().init_mask().get(rustc_abi::Size::from_bytes(i)) as u8)
                        .collect();
                    let bytes: Vec<u8> = alloc_bytes.iter().zip(&initialized).map(|(byte, init)| byte * init).collect();
                    allocation_cpn.set_bytes(&bytes);
                    allocation_cpn.set_initialized(&initialized);
                    let provenance = allocation.inner().provenance();
                    let pointers: Vec<_> = provenance.ptrs().iter().collect();
                    let pointer_size = tcx.data_layout.pointer_size().bytes_usize();
                    let is_in_pointer =
                        |i: usize| pointers.iter().any(|(offset, _)| (offset.bytes_usize()..offset.bytes_usize() + pointer_size).contains(&i));
                    let has_partial_pointers = (0..size)
                        .any(|i| provenance.get_byte(rustc_abi::Size::from_bytes(i), &tcx).is_some() && !is_in_pointer(i));
                    allocation_cpn.set_has_partial_pointers(has_partial_pointers);
                    allocation_cpn.fill_pointers(&pointers, |mut pointer_cpn, (offset, provenance)| {
                        pointer_cpn.set_offset(offset.bytes());
                        Self::encode_provenance(tcx, None, *provenance, pointer_cpn.init_provenance());
                    });
                }
                rustc_middle::mir::interpret::GlobalAlloc::TypeId{..} => global_alloc_cpn.set_type_id(()),
            }
        }

        /// `enc_ctx` is given only for the pointer that is the value of a constant operand (see `staticTy` in vf_mir.capnp).
        fn encode_provenance(
            tcx: TyCtxt<'tcx>,
            enc_ctx: Option<&mut EncCtx<'tcx, 'a>>,
            provenance: rustc_middle::mir::interpret::CtfeProvenance,
            mut provenance_cpn: crate::vf_mir_capnp::ctfe_provenance::Builder<'_>,
        ) {
            Self::encode_alloc_id(tcx, provenance.alloc_id(), provenance_cpn.reborrow().init_alloc());
            provenance_cpn.set_immutable(provenance.immutable());
            provenance_cpn.set_shared_ref(provenance.shared_ref());
            // Approved 2026-12-15 (statics): the value of a `static` that nothing can write. Writing an immutable `static` whose type has no
            // `UnsafeCell` is undefined behavior through any pointer, so its memory holds, for the whole run, the value that
            // rustc evaluated for its initializer (the bytes rustc puts in the program). Not for `static mut`, not for a foreign
            // or thread-local static, and not for a type with interior mutability.
            if let rustc_middle::mir::interpret::GlobalAlloc::Static(def_id) = tcx.global_alloc(provenance.alloc_id()) {
                // Approved 2026-12-15 (T1a link attributes): not for a static whose symbol the linker or the loader can bind to another definition
                // (weak or other linkage, an exported or unmangled symbol name, its own section, std-internal or externally
                // implementable symbols): then the memory read at run time need not hold this initializer. The same list as the
                // SYMBOL check of unverified_code.rs, plus import_linkage, but checked on the static itself, so that it also
                // covers statics of other crates.
                let link_attrs = {
                    use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
                    let attrs = tcx.codegen_fn_attrs(def_id);
                    attrs.flags.contains(CodegenFnAttrFlags::NO_MANGLE)
                        || attrs.flags.contains(CodegenFnAttrFlags::RUSTC_STD_INTERNAL_SYMBOL)
                        || attrs.flags.contains(CodegenFnAttrFlags::EXTERNALLY_IMPLEMENTABLE_ITEM)
                        || attrs.symbol_name.is_some()
                        || attrs.link_section.is_some()
                        || attrs.linkage.is_some()
                        || attrs.import_linkage.is_some()
                };
                let frozen = !tcx.is_foreign_item(def_id)
                    && tcx.static_mutability(def_id) == Some(rustc_middle::mir::Mutability::Not)
                    && !tcx.is_thread_local_static(def_id)
                    && tcx.generics_of(def_id).count() == 0
                    && !link_attrs;
                if frozen {
                    let typing_env = ty::TypingEnv::fully_monomorphized();
                    // Approved 2026-12-15 (T1 fix): normalized, as the types in a MIR body are, so that it can be compared with a pointer's type.
                    let ty = tcx.type_of(def_id).instantiate_identity();
                    let ty = tcx.try_normalize_erasing_regions(typing_env, ty).unwrap_or(ty.skip_normalization());
                    if ty.is_freeze(tcx, typing_env) {
                        // Approved 2026-12-15 (statics), as in our earlier draft 73cfe608 (vf-static28-wt): rustc does not set these flags on the
                        // pointer to a `static` that a MIR body reads; the refinement checker needs them to evaluate the read.
                        provenance_cpn.set_immutable(true);
                        provenance_cpn.set_shared_ref(true);
                        // Approved 2026-12-15 (T1 fix): the value only with the static's own type (staticTy), and only for a constant operand's
                        // pointer: the MIR translator compares that type with the pointer's pointee type.
                        if let (Some(enc_ctx), Ok(alloc)) = (enc_ctx, tcx.eval_static_initializer(def_id)) {
                            let alloc = alloc.inner();
                            if Self::static_value_supported(tcx, alloc, rustc_abi::Size::ZERO, ty) {
                                provenance_cpn.set_has_static_value(true);
                                Self::encode_ty(tcx, enc_ctx, ty, provenance_cpn.reborrow().init_static_ty());
                                if let Ok(layout) = tcx.layout_of(typing_env.as_query_input(ty)) {
                                    if let rustc_abi::FieldsShape::Array { stride, .. } = layout.fields {
                                        provenance_cpn.set_static_elem_size(stride.bytes());
                                    }
                                }
                                Self::encode_static_value(tcx, alloc, rustc_abi::Size::ZERO, ty, provenance_cpn.reborrow().init_static_value());
                            }
                        }
                    }
                }
            }
        }

        /// Approved 2026-12-15 (statics): the value at `offset` in `alloc` can be given as a tree of integers, bools and chars (all bytes initialized,
        /// no pointer among them).
        fn static_value_supported(
            tcx: TyCtxt<'tcx>,
            alloc: &rustc_middle::mir::interpret::Allocation,
            offset: rustc_abi::Size,
            ty: ty::Ty<'tcx>,
        ) -> bool {
            let typing_env = ty::TypingEnv::fully_monomorphized();
            let Ok(layout) = tcx.layout_of(typing_env.as_query_input(ty)) else { return false };
            match ty.kind() {
                ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char => {
                    let range = rustc_middle::mir::interpret::AllocRange { start: offset, size: layout.size };
                    matches!(alloc.read_scalar(&tcx, range, false), Ok(rustc_middle::mir::interpret::Scalar::Int(_)))
                        && alloc.provenance().range_empty(range, &tcx)
                }
                ty::Array(elem_ty, _) => {
                    let rustc_abi::FieldsShape::Array { stride, count } = layout.fields else { return false };
                    (0..count).all(|i| Self::static_value_supported(tcx, alloc, offset + stride * i, *elem_ty))
                }
                ty::Tuple(tys) => tys
                    .iter()
                    .enumerate()
                    .all(|(i, fty)| Self::static_value_supported(tcx, alloc, offset + layout.fields.offset(i), fty)),
                _ => false,
            }
        }

        fn encode_static_value(
            tcx: TyCtxt<'tcx>,
            alloc: &rustc_middle::mir::interpret::Allocation,
            offset: rustc_abi::Size,
            ty: ty::Ty<'tcx>,
            cpn: crate::vf_mir_capnp::static_value::Builder<'_>,
        ) {
            let typing_env = ty::TypingEnv::fully_monomorphized();
            let layout = tcx.layout_of(typing_env.as_query_input(ty)).unwrap();
            match ty.kind() {
                ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char => {
                    let range = rustc_middle::mir::interpret::AllocRange { start: offset, size: layout.size };
                    let Ok(rustc_middle::mir::interpret::Scalar::Int(scalar_int)) = alloc.read_scalar(&tcx, range, false) else {
                        unreachable!()
                    };
                    Self::encode_scalar_int(tcx, &scalar_int, cpn.init_leaf());
                }
                ty::Array(elem_ty, _) => {
                    let rustc_abi::FieldsShape::Array { stride, count } = layout.fields else { unreachable!() };
                    let mut fields_cpn = cpn.init_fields(count.try_into().unwrap());
                    for i in 0..count {
                        Self::encode_static_value(tcx, alloc, offset + stride * i, *elem_ty, fields_cpn.reborrow().get(i.try_into().unwrap()));
                    }
                }
                ty::Tuple(tys) => {
                    let mut fields_cpn = cpn.init_fields(tys.len().try_into().unwrap());
                    for (i, fty) in tys.iter().enumerate() {
                        Self::encode_static_value(tcx, alloc, offset + layout.fields.offset(i), fty, fields_cpn.reborrow().get(i.try_into().unwrap()));
                    }
                }
                _ => unreachable!(),
            }
        }

        fn encode_const_value(
            tcx: TyCtxt<'tcx>,
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            ty: ty::Ty<'tcx>,
            const_value: &mir::ConstValue,
            mut const_value_cpn: const_value_cpn::Builder<'_>,
        ) {
            use mir::ConstValue as CV;
            match const_value {
                // Used only for types with `layout::abi::Scalar` ABI and ZSTs.
                CV::Scalar(rustc_middle::mir::interpret::Scalar::Int(scalar_int)) => {
                    // `Scalar`s are a limited number of primitives.
                    // It is easier to encode the value itself instead of its internal representation in the compiler
                    let scalar_cpn = const_value_cpn.init_scalar();
                    let scalar_int_cpn = scalar_cpn.init_int();
                    Self::encode_scalar_int(tcx, scalar_int, scalar_int_cpn);
                }
                CV::Scalar(rustc_middle::mir::interpret::Scalar::Ptr(pointer, pointer_size)) => {
                    let scalar_cpn = const_value_cpn.init_scalar();
                    let mut scalar_ptr_cpn = scalar_cpn.init_ptr();
                    let (prov, offset) = pointer.prov_and_relative_offset();
                    Self::encode_provenance(tcx, Some(enc_ctx), prov, scalar_ptr_cpn.reborrow().init_provenance());
                    scalar_ptr_cpn.set_offset(offset.bits());
                }
                CV::ZeroSized => {
                    trace!("mir::ConstValue::ZeroSized for type {:?}", ty);
                    const_value_cpn.set_zero_sized(());
                }
                // Used only for `&[u8]` and `&str`
                CV::Slice { alloc_id, meta} => {
                    let allocation = tcx.global_alloc(*alloc_id).unwrap_memory().inner();
                    let bytes = allocation.get_bytes_unchecked(AllocRange {
                        start: rustc_abi::Size::ZERO,
                        size: allocation.size(),
                    });
                    const_value_cpn.set_slice(bytes);
                }
                CV::Indirect { alloc_id, offset } => {
                    // Only an allocation that holds exactly this value, has no pointers in it, and has no
                    // uninitialized bytes is represented by its bytes.
                    let allocation = tcx.global_alloc(*alloc_id).unwrap_memory().inner();
                    let whole = AllocRange {
                        start: rustc_abi::Size::ZERO,
                        size: allocation.size(),
                    };
                    if *offset == rustc_abi::Size::ZERO
                        && allocation.provenance().ptrs().is_empty()
                        && allocation.init_mask().is_range_initialized(whole).is_ok()
                    {
                        const_value_cpn.set_indirect_bytes(allocation.get_bytes_unchecked(whole));
                    } else {
                        const_value_cpn.set_indirect(());
                    }
                }
            }
        }

        fn encode_scalar_int(
            tcx: TyCtxt<'tcx>,
            scalar_int: &rustc_middle::ty::ScalarInt,
            mut scalar_int_cpn: scalar_int_cpn::Builder<'_>,
        ) {
            capnp_utils::encode_u_int128(scalar_int.to_bits_unchecked(), scalar_int_cpn.reborrow().init_data());
            scalar_int_cpn.set_size(scalar_int.size().bytes().try_into().unwrap());
        }

        fn encode_place(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            place: &mir::Place<'tcx>,
            mut place_cpn: place_cpn::Builder<'_>,
        ) {
            let local_decl_id_cpn = place_cpn.reborrow().init_local();
            Self::encode_local_decl_id(place.local, local_decl_id_cpn);
            let decl = &enc_ctx.body().local_decls()[place.local];
            place_cpn.set_local_is_mutable(Self::compute_local_decl_effective_mutability(enc_ctx, decl) == mir::Mutability::Mut);

            let local = &enc_ctx.body().local_decls()[place.local];
            let mut pty = mir::PlaceTy::from_ty(local.ty);
            let mut kind = PlaceKind::Other;
            let is_box_field0_projection = local.ty.is_box()
                && !place.projection.is_empty()
                && place.projection.len() <= 2
                && place.projection.iter().all(|elem| {
                    matches!(elem, mir::ProjectionElem::Field(field_idx, _) if field_idx.as_usize() == 0)
                });
            if is_box_field0_projection {
                // The only projections that can be applied to a Box are
                // `X.0: std::ptr::Unique<T>` (emitted by ElaborateBoxDerefs) and
                // `(X.0: std::ptr::Unique<T>).0: std::ptr::NonNull<T>` (emitted by drop glue).
                let place_projection_cpn = place_cpn.reborrow().init_projection(1);
                let place_elem_cpn = place_projection_cpn.get(0);
                let ty_cpn = place_elem_cpn.init_box_as_non_null();
                Self::encode_ty(enc_ctx.tcx, enc_ctx, local.ty.boxed_ty().unwrap(), ty_cpn);
            } else {
                place_cpn.reborrow().fill_projection(place.projection, |place_elm_cpn, place_elm| {
                    kind = Self::encode_place_element(enc_ctx, pty.ty, &place_elm, place_elm_cpn, kind);
                    pty = pty.projection_ty(enc_ctx.tcx, place_elm);
                });
            }
            let mut kind_cpn = place_cpn.init_kind();
            match kind {
                PlaceKind::MutableRef => kind_cpn.set_mutable_ref(()),
                PlaceKind::SharedRef => kind_cpn.set_shared_ref(()),
                PlaceKind::Other => kind_cpn.set_other(()),
            }
        }

        fn encode_place_element(
            enc_ctx: &mut EncCtx<'tcx, 'a>,
            ty: ty::Ty<'tcx>,
            place_elm: &mir::PlaceElem<'tcx>,
            mut place_elm_cpn: place_element_cpn::Builder<'_>,
            place_kind: PlaceKind
        ) -> PlaceKind {
            debug!(
                "Encoding place element {:?} Projecting from {:?}",
                place_elm, ty
            );
            match place_elm {
                mir::ProjectionElem::Deref => {
                    place_elm_cpn.set_deref(());
                    match ty.kind() {
                        ty::TyKind::Ref(_, _, mutability) =>
                            match mutability {
                                ty::Mutability::Not => PlaceKind::SharedRef,
                                ty::Mutability::Mut => PlaceKind::MutableRef,
                            },
                        _ => PlaceKind::Other,
                    }
                }
                mir::ProjectionElem::Field(field, fty) => {
                    let mut field_data_cpn = place_elm_cpn.init_field();
                    field_data_cpn.set_index(field.as_u32());
                    match ty.kind() {
                        ty::TyKind::Adt(adt_def, gen_args) => {
                            if adt_def.is_struct() {
                                let name = adt_def.non_enum_variant().fields[*field].name;
                                let name_cpn = field_data_cpn.reborrow().init_name();
                                Self::encode_symbol(&name, name_cpn.init_something());
                            }
                        }
                        _ => {}
                    }
                    let ty_cpn = field_data_cpn.init_ty();
                    Self::encode_ty(enc_ctx.tcx, enc_ctx, *fty, ty_cpn);
                    /* Todo @Nima: When `encode_ty` becomes a method of `EncCtx` there would not be
                     * such strange arguments `enc_ctx.tcx` and `enc_tcx`
                     */
                    PlaceKind::Other
                }
                mir::ProjectionElem::Index(local) => {
                    let elem_ty = ty.builtin_index().expect("Index projection on a type that is neither a slice nor an array");
                    let mut index_data_cpn = place_elm_cpn.init_index();
                    Self::encode_local_decl_id(*local, index_data_cpn.reborrow().init_local());
                    Self::encode_ty(enc_ctx.tcx, enc_ctx, elem_ty, index_data_cpn.init_elem_ty());
                    PlaceKind::Other
                }
                mir::ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                    let elem_ty = ty.builtin_index().expect("ConstantIndex projection on a type that is neither a slice nor an array");
                    let (offset, from_end) = match ty.kind() {
                        // For an array, `from_end` is resolved here: index `N - offset` from the start.
                        ty::TyKind::Array(_, len) if *from_end => {
                            use rustc_middle::ty::consts::ConstExt;
                            let n = len.try_to_target_usize(enc_ctx.tcx).expect("ConstantIndex from_end on an array of unknown length");
                            (n - *offset, false)
                        }
                        _ => (*offset, *from_end),
                    };
                    let mut data_cpn = place_elm_cpn.init_constant_index();
                    data_cpn.set_offset(offset);
                    data_cpn.set_min_length(*min_length);
                    data_cpn.set_from_end(from_end);
                    Self::encode_ty(enc_ctx.tcx, enc_ctx, elem_ty, data_cpn.init_elem_ty());
                    PlaceKind::Other
                }
                mir::ProjectionElem::Subslice{ .. } => {
                    place_elm_cpn.set_subslice(());
                    PlaceKind::Other
                }
                mir::ProjectionElem::Downcast(symbol, variant_idx) => {
                    place_elm_cpn.set_downcast(variant_idx.as_u32());
                    PlaceKind::Other
                }
                mir::ProjectionElem::OpaqueCast(_) => {
                    place_elm_cpn.set_opaque_cast(());
                    PlaceKind::Other
                }
                mir::ProjectionElem::UnwrapUnsafeBinder(_) => todo!(),
                mir::ProjectionElem::PhantomDeref => todo!(),
            }
        }
    }
}

// This module should be in the crate root because the generated code counts on it
mod vf_mir_capnp {
    #![allow(unused)]
    include!(concat!(env!("OUT_DIR"), "/vf_mir_capnp.rs"));
}

mod mir_utils {
    use rustc_hir::def_id::DefId;
    use rustc_middle::mir;
    use rustc_middle::mir::pretty::PrettyPrintMirOptions;
    use rustc_middle::ty::TyCtxt;

    pub fn mir_body_pretty_string<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> String {
        use rustc_middle::mir::pretty::MirWriter;
        let mir_writer = MirWriter::new(tcx);
        let mut buf: Vec<u8> = Vec::new();
        mir_writer.write_mir_fn(body, &mut buf).expect(&format!(
            "Failed to generate pretty MIR for {:?}",
            body.source.instance
        ));
        let pretty_mir = String::from_utf8(buf).expect(&format!(
            "Failed to read pretty MIR string for {:?}",
            body.source.instance,
        ));
        pretty_mir
    }
}

mod span_utils {

    use crate::hir_utils;
    use rustc_ast::util::comments::Comment;
    use rustc_hir::def_id::DefId;
    use rustc_middle::{mir, ty::TyCtxt};
    use rustc_span::{BytePos, ExpnKind, Span, SpanData, SyntaxContext};
    use tracing::debug;

    // Copy from rustc_mir_transform/src/coverage/mod.rs
    fn get_hir_body_span<'tcx>(
        tcx: TyCtxt<'tcx>,
        hir_body: &rustc_hir::Body<'tcx>,
        def_id: DefId,
    ) -> Span {
        let body_span = hir_body.value.span;
        // if tcx.is_closure(def_id) {
        //     // If the MIR function is a closure, and if the closure body span
        //     // starts from a macro, but it's content is not in that macro, try
        //     // to find a non-macro callsite, and instrument the spans there
        //     // instead.
        //     loop {
        //         let expn_data = body_span.ctxt().outer_expn_data();
        //         if expn_data.is_root() {
        //             break;
        //         }
        //         if let ExpnKind::Macro { .. } = expn_data.kind {
        //             body_span = expn_data.call_site;
        //         } else {
        //             break;
        //         }
        //     }
        // }
        body_span
    }

    pub fn body_imp_span<'tcx>(tcx: TyCtxt<'tcx>, mir_body: &mir::Body<'tcx>) -> SpanData {
        let def_id = mir_body.source.def_id();
        let hir_body = hir_utils::fn_body(tcx, def_id);
        let body_imp_span = get_hir_body_span(tcx, &hir_body, def_id);
        debug!(
            "The body implementation span for {:?} at {:?} is {:?}",
            mir_body.source.instance, mir_body.span, body_imp_span
        );
        body_imp_span.data()
    }

    pub fn body_contract_span<'tcx>(tcx: TyCtxt<'tcx>, mir_body: &mir::Body<'tcx>) -> SpanData {
        let def_id = mir_body.source.def_id();
        let fn_sig = hir_utils::fn_sig(tcx, def_id);
        let hir_body = hir_utils::fn_body(tcx, def_id);
        let body_span = get_hir_body_span(tcx, &hir_body, def_id);
        let cspan = fn_sig.span.shrink_to_hi().with_hi(body_span.lo());
        debug!(
            "Contract span for {:?} is {:?}",
            mir_body.source.instance, cspan
        );
        cspan.data()
    }
}

// Todo @Nima: Some mut vars might not need to be mut.
// Todo @Nima: The encoding functions need to be turned to method to prevent passing context around
// Todo @Nima: Change the encode functions that require the EncCtx as a parameter to methods of EncCtx
// Todo @Nima: Extract lifetime beginning and ends to produce and consume their tokens in those compiler-inferred places
