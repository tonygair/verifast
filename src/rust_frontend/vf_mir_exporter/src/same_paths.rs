//! SOUNDNESS (G375, G322): VeriFast knows an item by its printed path. Two items can have the same one:
//! - items in two blocks of a fn, or in a module `f` (or an enum or trait) and a fn `f`,
//! - an item in this crate's module `foo` and one in another crate `foo`,
//! - items that a macro makes with its own names.
//!
//! One would then get the other's spec, type or value. This finds such pairs, for VeriFast to refuse. `core::` and `std::` are the same here, as in
//! canonicalize_item_name in the translator.
//!
//! For this crate, all items count, also those that nothing uses, but two consts or statics inside bodies may have the same path (see
//! is_inner_constant). The fns go by the path that unique_path gives them. For other crates, those count
//! whose paths were written for VeriFast, and those in the self types and traits of this crate's impls, whose paths are parts of other paths.
//!
//! A spec file for another crate can describe one item while this crate uses only another one with the same path. The items that share their path
//! with another item of their own crate are inside a fn or another body, or have a name that a macro made, and then rustc's number is above 0 for
//! all but the first. So these items of other crates are refused too, whether there is a second item or not.

use rustc_hir::def::{DefKind, Namespace};
use rustc_hir::def_id::{CRATE_DEF_ID, DefId};
use rustc_hir::definitions::DefPathData;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::Span;
use std::collections::HashMap;

/// What VeriFast keeps apart although the paths are the same: a type or trait, and a value (a fn, const, static or constructor)
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Class {
    Type,
    Value,
}

fn canonical(path: &str) -> String {
    let path = path.replace("<impl core::", "<impl std::");
    match path.strip_prefix("core::") {
        Some(rest) => format!("std::{rest}"),
        None => path,
    }
}

fn has_body(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    matches!(
        tcx.def_kind(def_id),
        DefKind::Fn
            | DefKind::AssocFn
            | DefKind::Closure
            | DefKind::Const { .. }
            | DefKind::AssocConst { .. }
            | DefKind::Static { .. }
            | DefKind::AnonConst
    )
}

/// Whether another item of the same crate can have the same path as this item of another crate
fn can_have_twin(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let mut is_named = false;
    let mut ancestor = def_id;
    loop {
        let key = tcx.def_key(ancestor);
        // An opaque type or a closure of a fn is also inside it, but has no name.
        if has_body(tcx, ancestor) && is_named {
            return true;
        }
        if let DefPathData::TypeNs(_) | DefPathData::ValueNs(_) = key.disambiguated_data.data {
            if key.disambiguated_data.disambiguator > 0 {
                return true;
            }
            is_named = true;
        }
        let Some(parent) = key.parent else { return false };
        ancestor = DefId { krate: ancestor.krate, index: parent };
    }
}

/// Whether this is a const or static of this crate inside a body, such as the `static` that a logging macro makes at each use. Two of them can have
/// the same path, since VeriFast does not go by it. It gets the value of a const, or an unknown value at each use if rustc cannot compute it here.
/// For a static, it gets a reference to an unknown place. Specs and ghost code cannot name them. Not for an associated const, which a type can mention, or a static in an `extern` block.
///
/// What is inside such an item counts on its own: e.g. types with the same path in the initializers of two statics are refused.
fn is_inner_constant(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    def_id.is_local()
        && matches!(tcx.def_kind(def_id), DefKind::Const { .. } | DefKind::Static { .. })
        && !tcx.is_foreign_item(def_id)
        && std::iter::successors(tcx.opt_parent(def_id), |ancestor| tcx.opt_parent(*ancestor)).any(|ancestor| has_body(tcx, ancestor))
}

struct Finder<'tcx> {
    tcx: TyCtxt<'tcx>,
    items: HashMap<(Class, String), DefId>,
    errors: Vec<(Span, String)>,
}

impl<'tcx> Finder<'tcx> {
    fn describe(&self, def_id: DefId) -> String {
        let tcx = self.tcx;
        let place = if def_id.is_local() {
            tcx.sess.source_map().span_to_diagnostic_string(tcx.def_span(def_id))
        } else {
            format!("in the crate {}", tcx.crate_name(def_id.krate))
        };
        format!("{} {place}", tcx.def_descr(def_id))
    }

    fn add(&mut self, path: &str, def_id: DefId) {
        let tcx = self.tcx;
        // A constructor has the path of its struct or variant, and belongs to it.
        let is_ctor = matches!(tcx.def_kind(def_id), DefKind::Ctor(..));
        let item = if is_ctor { tcx.parent(def_id) } else { def_id };
        let classes: &[Class] = match tcx.def_kind(item) {
            // VeriFast has a fn for each variant, also for one with named fields.
            DefKind::Variant => &[Class::Type, Class::Value],
            _ if is_ctor => &[Class::Value],
            kind if kind.ns() == Some(Namespace::TypeNS) => &[Class::Type],
            _ => &[Class::Value],
        };
        for class in classes {
            let other = *self.items.entry((*class, canonical(path))).or_insert(item);
            if other != item && !(is_inner_constant(tcx, other) && is_inner_constant(tcx, item)) {
                let local = [item, other].into_iter().find(|def_id| def_id.is_local());
                let span = tcx.def_span(local.unwrap_or(CRATE_DEF_ID.to_def_id()));
                let message = format!(
                    "VeriFast knows items by their paths, so two items with the same path are not supported: {path} is the {} and the {}",
                    self.describe(other),
                    self.describe(item)
                );
                self.errors.push((span, message));
                return;
            }
        }
    }

    fn add_foreign(&mut self, path: &str, def_id: DefId, span: Span) {
        let tcx = self.tcx;
        self.add(path, def_id);
        // The path of a closure of another crate is its identity. See unique_path.
        if tcx.def_kind(def_id) != DefKind::Closure && can_have_twin(tcx, def_id) {
            let message = format!(
                "VeriFast knows items by their paths, and the crate {} can have another item with the path {path}; this is not supported",
                tcx.crate_name(def_id.krate)
            );
            self.errors.push((span, message));
        }
    }

    fn add_parts(&mut self, arg: ty::GenericArg<'tcx>, span: Span) {
        for part in arg.walk() {
            let Some(ty) = part.as_type() else { continue };
            let def_id = match ty.kind() {
                ty::Adt(adt_def, _) => adt_def.did(),
                ty::Foreign(def_id) => *def_id,
                ty::Dynamic(predicates, ..) => match predicates.principal_def_id() {
                    Some(def_id) => def_id,
                    None => continue,
                },
                _ => continue,
            };
            if !def_id.is_local() {
                self.add_foreign(&self.tcx.def_path_str(def_id), def_id, span);
            }
        }
    }
}

/// The pairs of items with the same path, each with a place and a message. To be called when all paths have been written.
pub fn find(tcx: TyCtxt<'_>) -> Vec<(Span, String)> {
    let mut finder = Finder { tcx, items: HashMap::new(), errors: Vec::new() };
    for local_def_id in tcx.iter_local_def_id().collect::<Vec<_>>() {
        let def_id = local_def_id.to_def_id();
        match tcx.def_kind(def_id) {
            DefKind::Fn | DefKind::AssocFn => finder.add(&super::unique_path_core(tcx, def_id), def_id),
            // An associated type or const of a trait impl goes by the trait's one. With specialization, two impls can have the same path.
            DefKind::AssocTy | DefKind::AssocConst { .. } if tcx.trait_impl_of_assoc(def_id).is_some() => {}
            DefKind::Struct
            | DefKind::Enum
            | DefKind::Union
            | DefKind::Variant
            | DefKind::Ctor(..)
            | DefKind::Trait
            | DefKind::TraitAlias
            | DefKind::TyAlias
            | DefKind::ForeignTy
            | DefKind::AssocTy
            | DefKind::Static { .. }
            | DefKind::Const { .. }
            | DefKind::AssocConst { .. } => {
                // Nothing can refer to `const _: T = ..;`.
                if tcx.opt_item_name(def_id).is_none_or(|name| name != rustc_span::symbol::kw::Underscore) {
                    finder.add(&tcx.def_path_str(def_id), def_id);
                }
            }
            DefKind::Impl { of_trait } => {
                let span = tcx.def_span(def_id);
                finder.add_parts(tcx.type_of(def_id).instantiate_identity().skip_normalization().into(), span);
                if of_trait {
                    let trait_ref = tcx.impl_trait_ref(def_id).instantiate_identity().skip_normalization();
                    if !trait_ref.def_id.is_local() {
                        finder.add_foreign(&tcx.def_path_str(trait_ref.def_id), trait_ref.def_id, span);
                    }
                    for arg in trait_ref.args {
                        finder.add_parts(arg, span);
                    }
                }
            }
            _ => {}
        }
    }
    for (path, def_id) in crate::identity::written_items(tcx) {
        if !def_id.is_local() {
            finder.add_foreign(&path, def_id, tcx.def_span(CRATE_DEF_ID));
        } else if !(tcx.def_kind(def_id) == DefKind::AssocTy && tcx.trait_impl_of_assoc(def_id).is_some()) {
            // E.g. a constant in a type, or a closure, inside the second of two fns with the same path
            finder.add(&path, def_id);
        }
    }
    finder.errors
}
