//! Soundness: macros through which other crates can get at what is private in this crate.
//!
//! The names in the output of `macro m(..) { .. }` are looked up where the macro is defined, with the privacy of that place. So if other
//! crates can use the macro, safe code there can make a struct by its private fields, change them, or, in some places, call a private fn.
//! VeriFast relies on privacy: only this crate makes a value of a type with an explicit type predicate (e.g. `<S>.own`), and only this crate
//! calls a private fn, which can have a precondition even if it is safe. The output in other crates is not verified.
//!
//! Such names keep their meaning if the macro's output is itself a macro. So a private one can make one that other crates can use.

use rustc_ast::tokenstream::{TokenStream, TokenTree};
use rustc_hir as hir;
use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;
use rustc_span::hygiene::Transparency;

const EXPOSED: &str = "A macro that other crates can use, and whose names are looked up where it is defined, is not supported: \
    through it, safe code in another crate can use private fields and functions of this crate";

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

/// The macros of this crate that are refused, with the reason
pub fn exposed_macros(tcx: TyCtxt<'_>) -> Vec<(Span, &'static str)> {
    let mut result = Vec::new();
    for def_id in tcx.hir_crate_items(()).definitions() {
        let DefKind::Macro(..) = tcx.def_kind(def_id) else { continue };
        // For macro_rules!, this is whether it has #[macro_export].
        if !tcx.visibility(def_id).is_public() {
            continue;
        }
        let hir::ItemKind::Macro(_, macro_def, _) = tcx.hir_expect_item(def_id).kind else { continue };
        let transparency = hir::find_attr!(tcx, def_id, RustcMacroTransparency(transparency) => *transparency)
            .unwrap_or(Transparency::fallback(macro_def.macro_rules));
        if transparency == Transparency::Opaque || has_token_from_opaque_macro(&macro_def.body.tokens) {
            result.push((tcx.def_span(def_id), EXPOSED));
        }
    }
    result
}
