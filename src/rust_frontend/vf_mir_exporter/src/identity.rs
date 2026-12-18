//! What tells an item apart from all others, for the refinement checker.
//!
//! A printed path (`def_path_str`) does not: two types in different blocks of a fn have the same one, and so can a fn in the body of a trait's
//! fn and another fn of the trait. The identity of an item is its crate and its definition path. Each step of that path has a kind, a name if it
//! has one, and rustc's number among the steps with the same kind and name.
//!
//! A fn that only the verified crate has (`f__VeriFast_wrapper`) does not change the numbers of other items, since it has its own name.

use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE, LocalDefId};
use rustc_hir::definitions::DefPathData;
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::atomic::{AtomicBool, Ordering};

thread_local! {
    /// Each path that was written for the refinement checker, with the namespace and the identity of the item
    static WRITTEN_PATHS: RefCell<BTreeSet<(String, String, String)>> = const { RefCell::new(BTreeSet::new()) };
    /// The same items. See same_paths.rs.
    static WRITTEN_ITEMS: RefCell<HashMap<DefId, BTreeSet<String>>> = RefCell::new(HashMap::new());
    /// For each item of this crate, the number of closures directly inside it
    static CLOSURE_COUNTS: RefCell<Option<HashMap<LocalDefId, usize>>> = const { RefCell::new(None) };
}

fn closure_count(tcx: TyCtxt<'_>, parent: LocalDefId) -> usize {
    CLOSURE_COUNTS.with_borrow_mut(|counts| {
        let counts = counts.get_or_insert_with(|| {
            let mut counts = HashMap::new();
            for def_id in tcx.iter_local_def_id() {
                if tcx.def_kind(def_id) == DefKind::Closure {
                    *counts.entry(tcx.local_parent(def_id)).or_insert(0) += 1;
                }
            }
            counts
        });
        counts.get(&parent).copied().unwrap_or(0)
    })
}

/// The identity of an item. For this crate, the crate itself is left out: the two crates of a pair are different crates.
///
/// SOUNDNESS (G314): the identity of another crate has its stable id, which differs between two versions of the crate, and its hash, which depends
/// on its contents. The stable id is the same for two crates with the same name that were compiled with the same `-C metadata`. rustc refuses to
/// load both, but the original crate can use one and the verified crate the other.
pub fn identity(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    let mut steps = Vec::new();
    let mut ancestor = def_id;
    loop {
        let key = tcx.def_key(ancestor);
        let Some(parent) = key.parent else { break };
        let parent = DefId { krate: ancestor.krate, index: parent };
        let data = key.disambiguated_data;
        let mut step = format!("{:?}#{}", data.data, data.disambiguator);
        // A closure has no name, only a number. If the two fns do not have the same number of them, it says nothing.
        if let (DefPathData::Closure, Some(parent)) = (data.data, parent.as_local()) {
            write!(step, "/{}", closure_count(tcx, parent)).unwrap();
        }
        steps.push(step);
        ancestor = parent;
    }
    let mut result = if def_id.krate == LOCAL_CRATE {
        "crate".to_string()
    } else {
        let krate = def_id.krate;
        format!("{}[{:016x} {}]", tcx.crate_name(krate), tcx.stable_crate_id(krate).as_u64(), tcx.crate_hash(krate))
    };
    for step in steps.iter().rev() {
        write!(result, "::{step}").unwrap();
    }
    result
}

/// Remembers that `path` was written for this item, and returns it.
pub fn record(tcx: TyCtxt<'_>, path: String, def_id: DefId) -> String {
    let namespace = format!("{:?}", tcx.def_kind(def_id).ns());
    let identity = identity(tcx, def_id);
    WRITTEN_PATHS.with_borrow_mut(|paths| paths.insert((path.clone(), namespace, identity)));
    WRITTEN_ITEMS.with_borrow_mut(|items| items.entry(def_id).or_default().insert(path.clone()));
    path
}

/// The paths that were written so far, with their items, in a fixed order
pub fn written_items(tcx: TyCtxt<'_>) -> Vec<(String, DefId)> {
    let mut result: Vec<_> = WRITTEN_ITEMS
        .with_borrow(|items| items.iter().flat_map(|(def_id, paths)| paths.iter().map(|path| (path.clone(), *def_id))).collect());
    result.sort_by_cached_key(|(path, def_id)| (path.clone(), identity(tcx, *def_id)));
    result
}

/// The printed path of an item, remembered.
pub fn recorded_path(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    record(tcx, tcx.def_path_str(def_id), def_id)
}

/// The paths that were written so far, with the namespaces and identities of their items
pub fn written_paths() -> Vec<(String, String, String)> {
    WRITTEN_PATHS.with_borrow(|paths| paths.iter().cloned().collect())
}

/// SOUNDNESS (G334): what is linked with this crate can change what its code does, even if the code does not use it: another crate can have the
/// global allocator, or code that runs before `main`. rustc links a crate as soon as its name occurs somewhere: in an `extern crate`, but also in a
/// `use`, a type or an array length, in any fn or closure. So this asks rustc which crates it has loaded, and does not look for the places.
///
/// The file that a crate comes from is there because two builds of one crate with different native libraries have the same stable id and hash.
/// Their order is there because the linker can take the first of two definitions of a symbol.
///
/// Which object files the linker takes from them is not checked. See the assumption in the refinement checker's main.ml.
pub fn linked(tcx: TyCtxt<'_>) -> Vec<String> {
    let mut result = Vec::new();
    for &krate in tcx.crates(()) {
        let source = tcx.used_crate_source(krate);
        let mut text = format!(
            "crate {}[{:016x} {}] {:?}",
            tcx.crate_name(krate),
            tcx.stable_crate_id(krate).as_u64(),
            tcx.crate_hash(krate),
            tcx.crate_dep_kind(krate)
        );
        for path in source.paths() {
            write!(text, " {}", path.display()).unwrap();
        }
        result.push(text);
    }
    for lib in tcx.native_libraries(LOCAL_CRATE) {
        result.push(format!("native library {} {:?} {:?} {:?}", lib.name, lib.kind, lib.verbatim, lib.cfg));
    }
    if tcx.has_global_allocator(LOCAL_CRATE) {
        result.push("global allocator in this crate".to_string());
    }
    if tcx.has_alloc_error_handler(LOCAL_CRATE) {
        result.push("alloc error handler in this crate".to_string());
    }
    result
}

/// Set if the output is for the refinement checker, and not for VeriFast
pub static FOR_REFINEMENT_CHECKER: AtomicBool = AtomicBool::new(false);

/// The name of a type parameter. rustc calls the parameter for an `impl Trait` argument `impl Trait`, so a fn can have two with the same name. For the
/// refinement checker, such a name gets the parameter's number. No other name has a space in it.
///
/// For VeriFast (Ch10 `String::from_utf16_units(units: impl Iterator<Item = u16>, ..)`), such a parameter is named `Impl$<index>`, so that
/// VeriFast accepts it as a type parameter and a contract can name it. `$` cannot occur in a Rust identifier, so the name is not the name
/// of any other parameter, and the index makes it unique among a fn's parameters.
pub fn type_param_name(name: Symbol, index: u32) -> String {
    if name.as_str().starts_with("impl ") {
        if FOR_REFINEMENT_CHECKER.load(Ordering::Relaxed) { format!("{name}#{index}") } else { format!("Impl${index}") }
    } else {
        name.to_string()
    }
}

/// SOUNDNESS (G321): the refinement checker knows type and const parameters by their names. With macros, two parameters can have names that print
/// the same and are not the same. The items of this crate where that is so, each with such a name. Not for `impl Trait`: see type_param_name.
pub fn same_name_params(tcx: TyCtxt<'_>) -> Vec<(String, String)> {
    let mut result = Vec::new();
    for def_id in tcx.iter_local_def_id().collect::<Vec<_>>() {
        let is_param = |def_id| matches!(tcx.def_kind(def_id), DefKind::TyParam | DefKind::ConstParam);
        if !is_param(def_id.to_def_id()) {
            continue;
        }
        // It is enough to look at the other parameters of the same item, and at those of the items around it.
        let item = tcx.local_parent(def_id);
        let name = tcx.item_name(def_id.to_def_id());
        if name.as_str().starts_with("impl ") {
            continue;
        }
        let mut scope = Some(item.to_def_id());
        while let Some(did) = scope {
            let generics = tcx.generics_of(did);
            if generics.own_params.iter().any(|param| param.def_id != def_id.to_def_id() && is_param(param.def_id) && param.name == name) {
                result.push((tcx.def_path_str(item), name.to_string()));
            }
            scope = generics.parent;
        }
    }
    result
}

/// The items of this crate: their printed path, kind and identity. Without closures and what is inside them, and without generic parameters: these
/// go by their positions, which are compared with the signatures, and can have other names in the other crate.
///
/// Also without the array lengths and other constants in types that are directly in a fn, such as the 2 in `let b: [u8; 2] = a;`: one crate can
/// leave out a type that the other writes. Such a constant does nothing but give a value to a type. The types are compared with the fn's signature
/// and MIR, and so is the constant's own body if the MIR mentions it. Items inside the constant are listed. A `const { .. }` block is listed too: it
/// is code that can fail.
///
/// And without a `use` that is directly in a fn. It says what names mean in that fn, which the MIR shows, and in the items inside the fn. For
/// those, see check_nested_items in the refinement checker. It can also link another crate. For that, see `linked`.
pub fn items(tcx: TyCtxt<'_>) -> Vec<(String, String)> {
    let mut result = Vec::new();
    for def_id in tcx.iter_local_def_id().collect::<Vec<_>>() {
        let mut ancestors = std::iter::successors(Some(def_id), |def_id| tcx.opt_local_parent(*def_id));
        let is_param = matches!(tcx.def_kind(def_id), DefKind::LifetimeParam | DefKind::TyParam | DefKind::ConstParam);
        let is_directly_in_fn = tcx.opt_local_parent(def_id).is_some_and(|parent| matches!(tcx.def_kind(parent), DefKind::Fn | DefKind::AssocFn));
        let may_differ_in_fn = match tcx.def_kind(def_id) {
            DefKind::AnonConst => matches!(tcx.hir_node_by_def_id(def_id), rustc_hir::Node::AnonConst(_)),
            DefKind::Use => true,
            _ => false,
        };
        if is_param || (is_directly_in_fn && may_differ_in_fn) || ancestors.any(|a| tcx.def_kind(a) == DefKind::Closure) {
            continue;
        }
        let kind: String = format!("{:?}", tcx.def_kind(def_id)).chars().take_while(|c| c.is_ascii_alphanumeric()).collect();
        result.push((tcx.def_path_str(def_id), format!("{kind} {}", identity(tcx, def_id.to_def_id()))));
    }
    result
}
