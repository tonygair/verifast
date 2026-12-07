//! Soundness (G274, G280): constants that make a value of a struct for which nobody has proved `<S>.own`.
//!
//! In a fn, rustc makes a constant of an expression such as `&S { x: 0 }` (a promoted constant), and the reference is `&'static S`.
//! VeriFast does not verify that constant. It takes the reference to be owned, so it takes `<S>.share` to hold. That is wrong if
//! - S has explicit type predicates: they can ask for more than that the fields are valid, or
//! - S is Copy and has only private fields, and no explicit type predicates: `<S>.own` and `<S>.share` are false then.
//! For other structs, share is shareable_place, with that of the fields if any is public. The translator knows which structs have explicit type predicates.
//!
//! unverified_code.rs has the first rule for the initializers of constants and statics. The second one is here for them too.

use rustc_hir as hir;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{self, visit::Visitor};
use rustc_middle::ty::{AdtDef, TyCtxt};
use rustc_span::Span;

pub struct ConstantStruct {
    pub def_id: DefId,
    pub span: Span,
    /// Whether `<S>.own` and `<S>.share` are false if there are no explicit type predicates.
    pub is_never_owned: bool,
}

/// Whether there is an impl of Copy for at least some instances. The impls are looked up by rustc's own Copy, so it does not matter
/// how the program names it or where the impl is.
pub fn implements_copy<'tcx>(tcx: TyCtxt<'tcx>, adt_def: AdtDef<'tcx>) -> bool {
    tcx.lang_items().copy_trait().is_some_and(|copy| {
        tcx.all_impls(copy).any(|impl_did| {
            tcx.type_of(impl_did).skip_binder().ty_adt_def().is_some_and(|self_adt| self_adt.did() == adt_def.did())
        })
    })
}

/// This must agree with the default type predicates in the translator (translate_adt_def).
fn is_never_owned<'tcx>(tcx: TyCtxt<'tcx>, adt_def: AdtDef<'tcx>) -> bool {
    let others_can_make_it = tcx.visibility(adt_def.did()).is_public() && adt_def.all_fields().count() == 0;
    adt_def.is_struct()
        && !others_can_make_it
        && !adt_def.all_fields().any(|field| field.vis.is_public())
        && implements_copy(tcx, adt_def)
}

struct AggregateVisitor<'tcx, 'b> {
    tcx: TyCtxt<'tcx>,
    body: &'b mir::Body<'tcx>,
    is_promoted: bool,
    result: &'b mut Vec<ConstantStruct>,
}

impl<'tcx, 'b> Visitor<'tcx> for AggregateVisitor<'tcx, 'b> {
    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        if let mir::Rvalue::Aggregate(kind, _) = rvalue {
            if let mir::AggregateKind::Adt(def_id, ..) = **kind {
                if def_id.is_local() {
                    let is_never_owned = is_never_owned(self.tcx, self.tcx.adt_def(def_id));
                    if self.is_promoted || is_never_owned {
                        self.result.push(ConstantStruct { def_id, span: self.body.source_info(location).span, is_never_owned });
                    }
                }
            }
        }
        self.super_rvalue(rvalue, location);
    }
}

pub fn find_constant_structs<'tcx>(tcx: TyCtxt<'tcx>) -> Vec<ConstantStruct> {
    let mut result = Vec::new();
    for def_id in tcx.hir_body_owners() {
        let mut visit = |body: &mir::Body<'tcx>, is_promoted| {
            AggregateVisitor { tcx, body, is_promoted, result: &mut result }.visit_body(body);
        };
        match tcx.hir_body_owner_kind(def_id) {
            hir::BodyOwnerKind::Const { .. } | hir::BodyOwnerKind::Static(_) => {
                visit(tcx.mir_for_ctfe(def_id), false);
                for body in tcx.promoted_mir(def_id) {
                    visit(body, false);
                }
            }
            _ => {
                for body in tcx.promoted_mir(def_id) {
                    visit(body, true);
                }
            }
        }
    }
    result
}
