//! Texts for the refinement checker. Two definitions, one in each crate, get the same text only if rustc gives them the same meaning.
//!
//! Generic params and lifetimes are written by their position, not by their name: an early-bound one by its index, and a late-bound one by
//! its binder and its index in there. So it does not matter how they are called, and a name cannot refer to two of them.
//!
//! A type is written in prefix notation, with the number of its arguments where that can vary. So two different types have different texts.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, TyCtxt, TypeSuperVisitable, TypeVisitable, TypeVisitor};
use std::fmt::Write;

/// The generic params of a fn, its type and its where-clauses, including those of the impl or trait that it is in, and for each
/// `impl Trait` in its output type, and in the bounds of one, its bounds and what it captures. Not whether the fn is unsafe.
pub fn signature_text<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> String {
    let mut printer = Printer::new(tcx);
    let mut scopes = vec![def_id];
    while let Some(parent) = tcx.generics_of(*scopes.last().unwrap()).parent {
        scopes.push(parent);
    }
    for scope in scopes.iter().rev() {
        for param in &tcx.generics_of(*scope).own_params {
            let kind = match param.kind {
                ty::GenericParamDefKind::Lifetime => "lifetime",
                ty::GenericParamDefKind::Type { .. } => "type",
                ty::GenericParamDefKind::Const { .. } => "const",
            };
            printer.push(&format!("{kind}#{}", param.index));
        }
    }
    printer.push("sig");
    let sig = tcx.fn_sig(def_id).skip_binder();
    printer.push(&sig.skip_binder().inputs().len().to_string());
    sig.inputs_and_output().visit_with(&mut printer);
    for scope in scopes.iter().rev() {
        printer.push("where");
        for (clause, _) in tcx.clauses_of(*scope).clauses {
            printer.clause(*clause);
        }
    }
    let mut i = 0;
    while i < printer.impl_traits.len() {
        let impl_trait = printer.impl_traits[i];
        printer.push(&format!("impl {:?}", tcx.variances_of(impl_trait)));
        for (clause, _) in tcx.explicit_item_bounds(impl_trait).skip_binder() {
            printer.clause(*clause);
        }
        i += 1;
    }
    printer.text
}

struct Printer<'tcx> {
    tcx: TyCtxt<'tcx>,
    text: String,
    /// Each `impl Trait` that has been mentioned, in order
    impl_traits: Vec<DefId>,
}

impl<'tcx> Printer<'tcx> {
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        Printer { tcx, text: String::new(), impl_traits: Vec::new() }
    }

    fn push(&mut self, token: &str) {
        self.text.push_str(token);
        self.text.push(' ');
    }

    fn path(&self, def_id: DefId) -> String {
        ty::print::with_no_trimmed_paths!(crate::unique_path(self.tcx, def_id))
    }

    fn push_path(&mut self, kind: &str, def_id: DefId, arg_count: usize) {
        let path = self.path(def_id);
        write!(self.text, "{kind}<{path}>{arg_count} ").unwrap();
    }

    fn clause(&mut self, clause: ty::Clause<'tcx>) {
        let kind = clause.kind();
        match kind.skip_binder() {
            ty::ClauseKind::Trait(clause) => {
                self.push(&format!("trait-{:?}", clause.polarity));
                self.push_path("", clause.trait_ref.def_id, clause.trait_ref.args.len());
            }
            ty::ClauseKind::Projection(clause) => {
                self.push_path("projection", clause.def_id(), clause.projection_term.args.len());
            }
            ty::ClauseKind::HostEffect(clause) => {
                self.push(&format!("const-{:?}", clause.constness));
                self.push_path("", clause.trait_ref.def_id, clause.trait_ref.args.len());
            }
            ty::ClauseKind::RegionOutlives(_) => self.push("lifetime-outlives"),
            ty::ClauseKind::TypeOutlives(_) => self.push("type-outlives"),
            ty::ClauseKind::ConstArgHasType(..) => self.push("const-has-type"),
            ty::ClauseKind::WellFormed(_) => self.push("well-formed"),
            ty::ClauseKind::ConstEvaluatable(_) => self.push("const-evaluatable"),
            ty::ClauseKind::UnstableFeature(feature) => self.push(&format!("feature-{feature}")),
        }
        kind.visit_with(self);
    }
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Printer<'tcx> {
    fn visit_binder<T: TypeVisitable<TyCtxt<'tcx>>>(&mut self, binder: &ty::Binder<'tcx, T>) {
        self.push(&format!("for{}", binder.bound_vars().len()));
        binder.super_visit_with(self)
    }

    fn visit_region(&mut self, region: ty::Region<'tcx>) {
        match region.kind() {
            ty::ReStatic => self.push("'static"),
            ty::ReEarlyParam(param) => self.push(&format!("'#{}", param.index)),
            ty::ReBound(binder, bound) => self.push(&format!("'^{binder:?}.{}", bound.var.as_usize())),
            // In MIR
            ty::ReErased | ty::ReVar(_) => self.push("'_"),
            kind => self.push(&format!("{kind:?}")),
        }
    }

    fn visit_ty(&mut self, ty: ty::Ty<'tcx>) {
        match *ty.kind() {
            ty::Param(param) => self.push(&format!("#{}", param.index)),
            ty::Adt(adt, args) => self.push_path("adt", adt.did(), args.len()),
            ty::Foreign(def_id) => self.push_path("foreign", def_id, 0),
            ty::FnDef(def_id, args) => self.push_path("fn", def_id, args.skip_binder().len()),
            ty::Closure(def_id, args) => self.push_path("closure", def_id, args.len()),
            ty::CoroutineClosure(def_id, args) => self.push_path("async-closure", def_id, args.len()),
            ty::Coroutine(def_id, args) => self.push_path("coroutine", def_id, args.len()),
            ty::CoroutineWitness(def_id, args) => self.push_path("coroutine-witness", def_id, args.len()),
            ty::Alias(_, alias) => {
                let (kind, def_id) = match alias.kind {
                    ty::AliasTyKind::Projection { def_id } => ("projection", def_id),
                    ty::AliasTyKind::Inherent { def_id } => ("inherent", def_id),
                    ty::AliasTyKind::Opaque { def_id } => ("opaque", def_id),
                    ty::AliasTyKind::Free { def_id } => ("alias", def_id),
                };
                let is_impl_trait = kind == "opaque" || self.tcx.is_impl_trait_in_trait(def_id);
                if is_impl_trait {
                    if !self.impl_traits.contains(&def_id) {
                        self.impl_traits.push(def_id);
                    }
                    // These have no name.
                    let i = self.impl_traits.iter().position(|d| *d == def_id).unwrap();
                    self.push(&format!("impl{i}/{}", alias.args.len()));
                } else {
                    self.push_path(kind, def_id, alias.args.len());
                }
            }
            ty::Ref(_, _, mutability) => self.push(&format!("&{}", mutability.prefix_str())),
            ty::RawPtr(_, mutability) => self.push(&format!("*{}", mutability.ptr_str())),
            ty::Array(..) => self.push("array"),
            ty::Slice(_) => self.push("slice"),
            ty::Tuple(tys) => self.push(&format!("tuple{}", tys.len())),
            ty::Pat(_, pat) => self.push(&format!("pattern<{pat:?}>")),
            ty::FnPtr(sig, header) => {
                let count = sig.skip_binder().inputs_and_output.len();
                self.push(&format!(
                    "fn-ptr{count}<{:?} {:?} {}>",
                    header.safety(),
                    header.abi(),
                    header.c_variadic()
                ));
            }
            ty::UnsafeBinder(_) => self.push("unsafe-binder"),
            ty::Dynamic(predicates, _) => {
                self.push(&format!("dyn{}", predicates.len()));
                for predicate in predicates {
                    match predicate.skip_binder() {
                        ty::ExistentialPredicate::Trait(t) => self.push_path("trait", t.def_id, t.args.len()),
                        ty::ExistentialPredicate::Projection(p) => self.push_path("projection", p.def_id, p.args.len()),
                        ty::ExistentialPredicate::AutoTrait(def_id) => self.push_path("auto", def_id, 0),
                    }
                }
            }
            // Types without parts
            _ => self.push(&format!("{ty:?}")),
        }
        ty.super_visit_with(self)
    }

    fn visit_const(&mut self, ct: ty::Const<'tcx>) {
        match ct.kind() {
            ty::ConstKind::Param(param) => self.push(&format!("const#{}", param.index)),
            ty::ConstKind::Alias(_, alias) => {
                let (kind, def_id) = match alias.kind {
                    ty::AliasConstKind::Projection { def_id } => ("const-projection", def_id),
                    ty::AliasConstKind::InherentSelf { def_id } => ("const-self", def_id),
                    ty::AliasConstKind::InherentImpl { def_id } => ("const-impl", def_id),
                    ty::AliasConstKind::Free { def_id } => ("const", def_id),
                    ty::AliasConstKind::Anon { def_id } => ("const-anon", def_id),
                };
                self.push_path(kind, def_id, alias.args.len());
            }
            // Includes its type
            ty::ConstKind::Value(value) => self.push(&format!("value<{value:?}>")),
            kind => self.push(&format!("const<{kind:?}>")),
        }
        ct.super_visit_with(self)
    }
}
