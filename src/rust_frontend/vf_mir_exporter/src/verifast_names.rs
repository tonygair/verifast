//! Names in the original crate that a fn of only the verified crate (`f__VeriFast_wrapper`) could hide, for the refinement checker.
//!
//! SOUNDNESS (G369): an item hides what a `use m::*` in the same module gives under the same name, also if the item is private. So such a fn can change
//! what a name means, in this crate or in one that uses this crate. The checker refuses an original crate with such a name in its text. But a
//! crate can have a name that is not in its text:
//! - a macro can make it from parts;
//! - a `use m::*` can give it, where m is in another crate. This crate can then pass it on to its users without using it.

use rustc_hir as hir;
use rustc_hir::def::Res;
use rustc_hir::def_id::DefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_metadata::creader::CStore;
use rustc_middle::ty::TyCtxt;
use std::collections::BTreeSet;

const MARKER: &str = "__VeriFast_";

struct NameVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    names: BTreeSet<String>,
}

impl<'tcx> NameVisitor<'tcx> {
    fn add(&mut self, name: &str) {
        if name.contains(MARKER) {
            self.names.insert(name.to_string());
        }
    }

    /// The names that `use m::*` gives, where m is a module, enum or trait of another crate. What m has from a `use` of its own is included. Those of
    /// this crate need not be looked up: the visitor sees the names in m, and each `use` in it.
    fn add_names_in(&mut self, def_id: DefId) {
        if def_id.is_local() {
            return;
        }
        let tcx = self.tcx;
        for child in tcx.module_children(def_id) {
            self.add(child.ident.as_str());
        }
        // Names that m has from two globs. rustc keeps these apart, but still lets other crates use some of them.
        let ambiguous: Vec<_> = CStore::from_tcx(tcx).ambig_module_children_untracked(tcx, def_id).map(|child| child.main.ident).collect();
        for ident in ambiguous {
            self.add(ident.as_str());
        }
    }
}

impl<'tcx> Visitor<'tcx> for NameVisitor<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_ident(&mut self, ident: rustc_span::Ident) {
        self.add(ident.as_str());
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) {
        // rustc's own `#[prelude_import] use std::prelude::..::*` gives no module a name, so it cannot be passed on. If this crate uses a name from it, the
        // visitor sees that.
        let is_prelude = hir::find_attr!(self.tcx, item.owner_id.def_id, PreludeImport);
        if let (hir::ItemKind::Use(path, hir::UseKind::Glob), false) = (item.kind, is_prelude) {
            // An enum is in another namespace here than a module or trait.
            let targets: Vec<DefId> = path.res.present_items().filter_map(|res| if let Res::Def(_, def_id) = res { Some(def_id) } else { None }).collect();
            assert!(!targets.is_empty(), "a `use` with `*`, of which it is not known what it gives: {:?}", item.span);
            for def_id in targets {
                self.add_names_in(def_id);
            }
        }
        intravisit::walk_item(self, item);
    }
}

/// See `VfMir.verifastNames`.
pub fn verifast_names(tcx: TyCtxt<'_>) -> Vec<String> {
    let mut visitor = NameVisitor { tcx, names: BTreeSet::new() };
    tcx.hir_walk_toplevel_module(&mut visitor);
    visitor.names.into_iter().collect()
}
