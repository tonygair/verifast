//! Soundness: macros that other crates can use. Their output in other crates is not verified.
//!
//! 1. Private names (G337). The names in the output of `macro m(..) { .. }` are looked up where the macro is defined, with the privacy of that
//! place. So if other crates can use the macro, safe code there can make a struct by its private fields, change them, or, in some places, call
//! a private fn. VeriFast relies on privacy: only this crate makes a value of a type with an explicit type predicate (e.g. `<S>.own`), and
//! only this crate calls a private fn, which can have a precondition even if it is safe.
//!
//! Such names keep their meaning if the macro's output is itself a macro. So a private one can make one that other crates can use.
//!
//! 2. Unsafe code (G348). rustc accepts `unsafe` from another crate's macro even under `#![forbid(unsafe_code)]`, so the crate that uses the
//! macro is safe code, and nobody verifies the unsafe block. The same goes for `global_asm!` and for attributes that choose a symbol or a
//! section, which VeriFast refuses in the crate itself (see unverified_code.rs). So the text of a macro that other crates can use must have
//! none of these words. That covers the macros that it makes, whose text is part of its own, and those of this crate that it calls, since
//! other crates must be able to use these too.
//!
//! A macro can also put such a word together, with `${concat(no_, mangle)}`. So the word `concat` is refused too, except in `concat!` and `.concat`.
//! And it can take the code from a file, with `include!`. So `include` is refused too, except in `.include`.
//!
//! Not covered: the crate that uses the macro hands it the word, e.g. `m!(unsafe)` for `($u:tt) => { $u { .. } }`, or `m!(no_mangle)` for
//! `($a:ident) => { #[$a] .. }`. rustc accepts that under `forbid(unsafe_code)` as well. Refusing it here would take a rule against variables in
//! the arguments of other macros, as in `println!("{}", $x)`: the word can get to its place through a macro that only forwards attributes.
//! Nor is a macro that takes the `concat` of its own `concat!` apart from the `!`.

use rustc_ast::token::TokenKind;
use rustc_ast::tokenstream::{TokenStream, TokenTree};
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_middle::ty::TyCtxt;
use rustc_span::{Span, Symbol};
use rustc_span::hygiene::Transparency;

const EXPOSED: &str = "A macro that other crates can use, and whose names are looked up where it is defined, is not supported: \
    through it, safe code in another crate can use private fields and functions of this crate";

const UNSAFE: &str = "A macro that other crates can use, and whose text has `unsafe`, `global_asm`, an attribute that chooses a symbol or \
    a section, `include`, or `${concat(..)}`, is not supported: its output in another crate is not verified";

const RENAMED: &str = "Giving other crates `global_asm` or `include` under another name is not supported: a macro could use it there";

/// The words that the text of a macro that other crates can use must not have
const UNSAFE_WORDS: [&str; 8] = [
    "unsafe",
    "global_asm",
    "naked",
    "no_mangle",
    "export_name",
    "link_section",
    "rustc_std_internal_symbol",
    "eii",
];

/// Whether a name with this span is looked up where some macro is defined
fn is_from_opaque_macro(span: Span) -> bool {
    span.ctxt().marks().iter().any(|(_, transparency)| *transparency == Transparency::Opaque)
}

fn has_token_from_opaque_macro(tokens: &TokenStream) -> bool {
    tokens.iter().any(|tree| match tree {
        TokenTree::Token(token, _) => is_from_opaque_macro(token.span),
        TokenTree::Delimited(_, _, _, tokens) => has_token_from_opaque_macro(tokens),
    })
}

/// `linkage` counts only if this crate can use #[allow_internal_unstable]. Otherwise the attribute works only in a crate that has the feature
/// `linkage`, and such a crate can write it itself, also under `forbid(unsafe_code)`.
fn has_unsafe_word(tokens: &TokenStream, linkage_counts: bool) -> bool {
    let is_token = |tree: Option<&TokenTree>, kind| matches!(tree, Some(TokenTree::Token(token, _)) if token.kind == kind);
    let mut previous = None;
    let mut trees = tokens.iter().peekable();
    while let Some(tree) = trees.next() {
        let is_unsafe = match tree {
            TokenTree::Token(token, _) => token.ident().is_some_and(|(ident, _)| match ident.name.as_str() {
                "concat" => !is_token(trees.peek().copied(), TokenKind::Bang) && !is_token(previous, TokenKind::Dot),
                "include" => !is_token(previous, TokenKind::Dot),
                "linkage" => linkage_counts,
                word => UNSAFE_WORDS.contains(&word),
            }),
            TokenTree::Delimited(_, _, _, tokens) => has_unsafe_word(tokens, linkage_counts),
        };
        if is_unsafe {
            return true;
        }
        previous = Some(tree);
    }
    false
}

/// Whether this is a `use` that gives other crates `global_asm` or `include` under another name
fn renames_unsafe_macro(tcx: TyCtxt<'_>, item: &hir::Item<'_>) -> bool {
    let hir::ItemKind::Use(path, hir::UseKind::Single(name)) = item.kind else { return false };
    let Some(Res::Def(DefKind::Macro(..), def_id)) = path.res.macro_ns else { return false };
    tcx.visibility(item.owner_id.def_id).is_public()
        && matches!(tcx.item_name(def_id).as_str(), "global_asm" | "include")
        && name.name != tcx.item_name(def_id)
}

/// The macros of this crate that are refused, with the reason
pub fn exposed_macros(tcx: TyCtxt<'_>) -> Vec<(Span, &'static str)> {
    let mut result = Vec::new();
    let linkage_counts = tcx.features().enabled(Symbol::intern("allow_internal_unstable"));
    for def_id in tcx.hir_crate_items(()).definitions() {
        match tcx.def_kind(def_id) {
            DefKind::Use if renames_unsafe_macro(tcx, tcx.hir_expect_item(def_id)) => result.push((tcx.def_span(def_id), RENAMED)),
            DefKind::Macro(..) => {
                // For macro_rules!, this is whether it has #[macro_export].
                if !tcx.visibility(def_id).is_public() {
                    continue;
                }
                let hir::ItemKind::Macro(_, macro_def, _) = tcx.hir_expect_item(def_id).kind else { continue };
                let transparency = hir::find_attr!(tcx, def_id, RustcMacroTransparency(transparency) => *transparency)
                    .unwrap_or(Transparency::fallback(macro_def.macro_rules));
                if transparency == Transparency::Opaque || has_token_from_opaque_macro(&macro_def.body.tokens) {
                    result.push((tcx.def_span(def_id), EXPOSED));
                } else if has_unsafe_word(&macro_def.body.tokens, linkage_counts) {
                    result.push((tcx.def_span(def_id), UNSAFE));
                }
            }
            _ => {}
        }
    }
    result
}
