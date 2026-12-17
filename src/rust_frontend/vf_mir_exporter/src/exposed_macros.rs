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
//! Some words are harmless in some places:
//! - `concat`: a macro can put a word together with `${concat(no_, mangle)}`, but `concat!` and `x.concat()` are fine,
//! - `include`: `include!` takes the code from a file, but `x.include` is fine,
//! - `path`: `#[path = "file.rs"] mod m;` takes the code from a file too, also inside `cfg_attr`. Outside an attribute the word is fine.
//! But the macro can hand its text to another macro, which can take it apart: `n!(x.include)`, with `($x:ident . $i:ident) => { $i!("file.rs") }`.
//! So in text that is handed on, these words are refused everywhere. See `Words::is_handed_on`.
//!
//! That goes for text that is handed to `println!` and the like too. The crate that uses the macro looks up that name, and it can have another
//! meaning there: the macro's output, or that of another macro, can have its own `macro_rules! println`, or `use $crate::n as println;`. So this also
//! refuses correct macros with, for example, `println!("{}", $x.path)`, `compile_error!(concat!(..))`, or `$crate::show!($x.path)`. For a field, what
//! helps is `let p = &$x.path;` before the call.
//!
//! An attribute macro or a derive macro gets the text of the item that it is on, and it can be one of another crate. So all of the macro's output counts
//! as handed on if it has a derive, or an attribute that is not in `HARMLESS_ATTRIBUTES`. The same goes for an output that uses a `tt` variable, which
//! can be a part of such an attribute. See `Words::can_have_attribute_macro`. This also refuses correct macros with, for example, `std::path::Path` and
//! `#[test]`. What helps is `pub use std::path::{Path, PathBuf};` in the crate, and `$crate::Path` in the macro.
//!
//! Any word is fine as the name of one of the macro's own variables, as in `($include:expr) => { $include }`.
//!
//! Not covered: the crate that uses the macro hands it the word, e.g. `m!(unsafe)` for `($u:tt) => { $u { .. } }`, or `m!(no_mangle)` for
//! `($a:ident) => { #[$a] .. }`. rustc accepts that under `forbid(unsafe_code)` as well. Refusing it here would take a rule against variables in
//! the arguments of other macros, as in `println!("{}", $x)`: the word can get to its place through a macro that only forwards attributes.

use rustc_ast::token::{Delimiter, TokenKind};
use rustc_ast::tokenstream::{TokenStream, TokenTree};
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_middle::ty::TyCtxt;
use rustc_span::{Span, Symbol};
use rustc_span::hygiene::Transparency;
use std::collections::HashSet;

const EXPOSED: &str = "A macro that other crates can use, and whose names are looked up where it is defined, is not supported: \
    through it, safe code in another crate can use private fields and functions of this crate";

const UNSAFE: &str = "A macro that other crates can use, and whose text has `unsafe`, `global_asm`, an attribute that chooses a symbol or \
    a section, `include`, `path` in an attribute, or `${concat(..)}`, or hands one of these words to another macro, is not supported: \
    its output in another crate is not verified. All of the output can be handed on if it has a derive, an attribute that can be a macro \
    (such as `#[test]`), a forwarded attribute, or a `tt` variable; then `include`, `path` and `concat` are refused everywhere in it";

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

/// Attributes that are built into rustc, so that their names can't mean a macro, and that take no other attributes. `derive`, `test` and the like are
/// macros of the standard library, whose names can get another meaning. `cfg_attr` can give any attribute.
const HARMLESS_ATTRIBUTES: [&str; 20] = [
    "allow",
    "automatically_derived",
    "cfg",
    "cold",
    "deny",
    "deprecated",
    "doc",
    "expect",
    "forbid",
    "inline",
    "macro_export",
    "macro_use",
    "must_use",
    "non_exhaustive",
    "repr",
    "rustc_const_stable",
    "stable",
    "track_caller",
    "unstable",
    "warn",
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

fn is_token(tree: Option<&&TokenTree>, kind: TokenKind) -> bool {
    matches!(tree, Some(TokenTree::Token(token, _)) if token.kind == kind)
}

fn name_of(tree: Option<&&TokenTree>) -> Option<Symbol> {
    match tree {
        Some(TokenTree::Token(token, _)) => token.ident().map(|(ident, _)| ident.name),
        _ => None,
    }
}

/// The tree that is `n` places before place `i`
fn before<'a, 'b>(trees: &'b [&'a TokenTree], i: usize, n: usize) -> Option<&'b &'a TokenTree> {
    i.checked_sub(n).map(|j| &trees[j])
}

/// Adds the variables that this pattern of a macro declares, e.g. x for `$x:expr`. Returns whether one of them is a `tt`.
fn add_variables(pattern: &TokenStream, variables: &mut HashSet<Symbol>) -> bool {
    let trees: Vec<_> = pattern.iter().collect();
    let mut has_tt = false;
    for (i, tree) in trees.iter().enumerate() {
        if let TokenTree::Delimited(_, _, _, tokens) = tree {
            has_tt |= add_variables(tokens, variables);
        } else if is_token(before(&trees, i, 1), TokenKind::Dollar) && is_token(trees.get(i + 1), TokenKind::Colon) {
            variables.extend(name_of(Some(tree)));
            has_tt |= name_of(trees.get(i + 2)).is_some_and(|kind| kind.as_str() == "tt");
        }
    }
    has_tt
}

/// Whether this is the text of an attribute in `HARMLESS_ATTRIBUTES`: its name, then nothing, `= ..` or `(..)`
fn is_harmless_attribute(tokens: &TokenStream) -> bool {
    let trees: Vec<_> = tokens.iter().collect();
    name_of(trees.first()).is_some_and(|name| HARMLESS_ATTRIBUTES.contains(&name.as_str()))
        && (trees.len() == 1 || is_token(trees.get(1), TokenKind::Eq) || matches!(trees.get(1), Some(TokenTree::Delimited(..))))
}

struct Words {
    /// `linkage` counts only if this crate can use #[allow_internal_unstable]. Otherwise the attribute works only in a crate that has the feature
    /// `linkage`, and such a crate can write it itself, also under `forbid(unsafe_code)`.
    linkage_counts: bool,
}

impl Words {
    /// Whether the macro's text has a word that it must not have
    fn are_in_macro(&self, body: &TokenStream) -> bool {
        // The body is a list of `(pattern) => { output }`, also for `macro m(pattern) { output }`.
        let trees: Vec<_> = body.iter().collect();
        let mut variables = HashSet::new();
        let mut has_tt = false;
        for (i, tree) in trees.iter().enumerate() {
            let TokenTree::Delimited(_, _, _, tokens) = tree else { continue };
            if is_token(before(&trees, i, 1), TokenKind::FatArrow) {
                if self.are_in(tokens, &variables, has_tt || self.can_have_attribute_macro(tokens, false), false) {
                    return true;
                }
                variables.clear();
                has_tt = false;
            } else {
                has_tt |= add_variables(tokens, &mut variables);
            }
        }
        false
    }

    /// Whether this output can have an attribute that is a macro, also one of another crate, or a derive. Such a macro gets the text of an item.
    fn can_have_attribute_macro(&self, tokens: &TokenStream, repeated: bool) -> bool {
        let trees: Vec<_> = tokens.iter().collect();
        (0..trees.len()).any(|i| {
            let TokenTree::Delimited(_, _, delimiter, tokens) = trees[i] else { return false };
            let is_repetition = is_token(before(&trees, i, 1), TokenKind::Dollar);
            // In `name![..]` the brackets are the arguments of a macro.
            let is_call = is_token(before(&trees, i, 1), TokenKind::Bang) && name_of(before(&trees, i, 2)).is_some();
            let is_attribute = *delimiter == Delimiter::Bracket && !is_call && self.is_handed_on(&trees, i, repeated);
            (is_attribute && !is_harmless_attribute(tokens)) || self.can_have_attribute_macro(tokens, is_repetition)
        })
    }

    /// `handed_on`: whether another macro or an attribute gets this text. `repeated`: whether this is the inside of `$( .. )*`.
    fn are_in(&self, tokens: &TokenStream, variables: &HashSet<Symbol>, handed_on: bool, repeated: bool) -> bool {
        let trees: Vec<_> = tokens.iter().collect();
        // `macro m(..) { .. }` inside the output
        let handed_on = handed_on || (0..trees.len()).any(|i| name_of(trees.get(i)).is_some_and(|name| name.as_str() == "macro"));
        (0..trees.len()).any(|i| {
            let previous = before(&trees, i, 1);
            if let TokenTree::Delimited(_, _, _, tokens) = trees[i] {
                let is_repetition = is_token(previous, TokenKind::Dollar);
                let handed_on = handed_on || self.is_handed_on(&trees, if is_repetition { i - 1 } else { i }, repeated);
                return self.are_in(tokens, variables, handed_on, is_repetition);
            }
            let Some(name) = name_of(Some(&trees[i])) else { return false };
            // `$$x` is not a variable. An unknown `$x` is not one either: it stays as it is, for a macro in the output.
            if is_token(previous, TokenKind::Dollar) && !is_token(before(&trees, i, 2), TokenKind::Dollar) && variables.contains(&name) {
                return false;
            }
            match name.as_str() {
                "concat" => handed_on || !(is_token(trees.get(i + 1), TokenKind::Bang) || is_token(previous, TokenKind::Dot)),
                "include" => handed_on || !is_token(previous, TokenKind::Dot),
                "path" => handed_on,
                "linkage" => self.linkage_counts,
                word => UNSAFE_WORDS.contains(&word),
            }
        })
    }

    /// Whether the text in the brackets at place `i` can be that of an attribute, or go to a macro that takes it apart
    fn is_handed_on(&self, trees: &[&TokenTree], i: usize, repeated: bool) -> bool {
        match before(trees, i, 1) {
            // What comes before the start of a repetition is the end of the previous round, or what is before the repetition.
            None => repeated,
            // After `$(..)*`, or similar. A `#` or `!` can be in there.
            Some(TokenTree::Delimited(..)) => is_token(before(trees, i, 2), TokenKind::Dollar),
            Some(TokenTree::Token(token, _)) => match token.kind {
                TokenKind::Pound | TokenKind::Bang => true,
                TokenKind::Star | TokenKind::Plus | TokenKind::Question => {
                    // Also if there is a separator, as in `$(..),*`
                    (2..=3).any(|n| matches!(before(trees, i, n), Some(TokenTree::Delimited(..))) && is_token(before(trees, i, n + 1), TokenKind::Dollar))
                }
                // A variable, which can be a `#` or `!`, or the name in `macro_rules! m { .. }`
                _ => token.ident().is_some() && (is_token(before(trees, i, 2), TokenKind::Dollar) || is_token(before(trees, i, 2), TokenKind::Bang)),
            },
        }
    }
}

/// If this is a `use` of a macro: the macro, and the name that it gets
fn used_macro(tcx: TyCtxt<'_>, item: &hir::Item<'_>) -> Option<(Symbol, Symbol)> {
    let hir::ItemKind::Use(path, hir::UseKind::Single(name)) = item.kind else { return None };
    let Some(Res::Def(DefKind::Macro(..), def_id)) = path.res.macro_ns else { return None };
    Some((tcx.item_name(def_id), name.name))
}

/// The macros of this crate that are refused, with the reason
pub fn exposed_macros(tcx: TyCtxt<'_>) -> Vec<(Span, &'static str)> {
    let mut result = Vec::new();
    let has_feature = |name| tcx.features().enabled(Symbol::intern(name));
    let words = Words {
        linkage_counts: has_feature("allow_internal_unstable"),
    };
    for def_id in tcx.hir_crate_items(()).definitions() {
        match tcx.def_kind(def_id) {
            DefKind::Use => {
                if let Some((macro_name, name)) = used_macro(tcx, tcx.hir_expect_item(def_id)) {
                    if tcx.visibility(def_id).is_public() && matches!(macro_name.as_str(), "global_asm" | "include") && name != macro_name {
                        result.push((tcx.def_span(def_id), RENAMED));
                    }
                }
            }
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
                } else if words.are_in_macro(&macro_def.body.tokens) {
                    result.push((tcx.def_span(def_id), UNSAFE));
                }
            }
            _ => {}
        }
    }
    result
}
