//! When the verified crate may have a named fn in place of a closure (`f__VeriFast_closure`), for the refinement checker (G214).
//!
//! The original calls `g(.., |x, y| e)`, where `g<F: FnOnce(X, Y) -> R, R>(.., result: F) -> R` calls `result` once. The verified crate calls a
//! copy of g without that parameter, which calls the named fn instead. All calls stay calls, so nothing is inlined. But the closure and its type are gone.
//! So this module checks
//! - that the closure is no more than its code (`closure_problem`);
//! - that g does nothing with the closure and its type but that one call (`only_called_type_params`).
//! Both are about the original crate, and go by rustc's types, not by their text: a closure or const block inside g has all type parameters of g, and
//! the text does not show them.

use crate::inlined;
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{self, Operand, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeSuperVisitable, TypeVisitable, TypeVisitableExt, TypeVisitor};
use std::collections::HashSet;
use std::ops::ControlFlow;

/// Whether something mentions the type parameter with this index
struct MentionsParam(u32);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for MentionsParam {
    type Result = ControlFlow<()>;

    fn visit_ty(&mut self, ty: Ty<'tcx>) -> ControlFlow<()> {
        match ty.kind() {
            ty::Param(param) if param.index == self.0 => ControlFlow::Break(()),
            _ => ty.super_visit_with(self),
        }
    }
}

fn mentions<'tcx>(value: &impl TypeVisitable<TyCtxt<'tcx>>, param: u32) -> bool {
    value.visit_with(&mut MentionsParam(param)).is_break()
}

/// Whether something uses one of these locals, for anything but the start and end of its storage
struct UsesLocal<'a> {
    locals: &'a HashSet<mir::Local>,
    found: bool,
}

impl<'tcx> Visitor<'tcx> for UsesLocal<'_> {
    fn visit_local(&mut self, local: mir::Local, context: PlaceContext, _location: mir::Location) {
        if self.locals.contains(&local) && context.is_use() {
            self.found = true;
        }
    }
}

/// See `Body.namedFnProblem`.
pub fn closure_problem<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> String {
    check_closure(tcx, def_id, body).err().unwrap_or_default()
}

fn check_closure<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> Result<(), String> {
    check_kind_and_attributes(tcx, def_id, body)?;
    // Not its size: a captured value without size can have a Drop impl.
    if !upvar_tys(tcx, def_id).is_empty() || !tcx.closure_captures(def_id.expect_local()).is_empty() {
        return Err("it captures something".to_owned());
    }
    let mut uses = UsesLocal { locals: &HashSet::from([CLOSURE_ITSELF]), found: false };
    uses.visit_body(body);
    if uses.found {
        return Err("it uses itself".to_owned());
    }
    // A call does something with the references that it is given (see inlined.rs). Here a call stays a call, but do not rely on the details.
    let env = body.typing_env(tcx);
    let params_and_result = body.args_iter().skip(1).chain([mir::RETURN_PLACE]);
    if params_and_result.into_iter().any(|local| inlined::can_contain_refs(tcx, env, body.local_decls[local].ty)) {
        return Err("a parameter or the result can contain a reference or a box".to_owned());
    }
    check_callees(tcx, body)
}

/// The named fn is at another line than the closure. A fn with #[track_caller] can return the line that it is called from. For a method of a trait, the
/// attribute can also be on an impl that is not known here: that is a limit, as for all calls of such methods in the verified crate (G343).
fn check_callees<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Result<(), String> {
    let env = body.typing_env(tcx);
    let tracks_caller = |def_id: DefId| tcx.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::TRACK_CALLER);
    for data in body.basic_blocks.iter() {
        if let TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } = &data.terminator().kind {
            if let ty::FnDef(callee, args) = func.ty(&body.local_decls, tcx).kind() {
                let resolved = args
                    .no_bound_vars()
                    .and_then(|args| tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(args)).ok())
                    .and_then(|args| ty::Instance::try_resolve(tcx, env, *callee, args).ok().flatten());
                if (tracks_caller(*callee) || resolved.is_some_and(|instance| tracks_caller(instance.def_id())))
                    && !is_assume_init_of_integer(tcx, env, *callee, func.ty(&body.local_decls, tcx))
                {
                    return Err(format!("it calls {}, which has #[track_caller]", tcx.def_path_str(*callee)));
                }
            }
        }
    }
    Ok(())
}

/// Whether this is `MaybeUninit::<T>::assume_init`, by value, for a primitive integer type T. It has #[track_caller], but its body uses the caller's line
/// only if `assert_inhabited::<T>()` panics, and an integer type has values. Then it does nothing but transmute the value.
/// SOUNDNESS: this relies on the body of assume_init (read in rustc f7575a9da, library/core/src/mem/maybe_uninit.rs). Read it again for another toolchain.
fn is_assume_init_of_integer<'tcx>(tcx: TyCtxt<'tcx>, env: ty::TypingEnv<'tcx>, callee: DefId, func: Ty<'tcx>) -> bool {
    // By its impl, not by its path: a trait or another crate can have a fn with this name.
    let is_assume_init = tcx.item_name(callee).as_str() == "assume_init"
        && tcx.inherent_impl_of_assoc(callee).is_some_and(|impl_id| {
            tcx.lang_items().sized_trait().is_some_and(|sized| sized.krate == impl_id.krate)
                && tcx.type_of(impl_id).skip_binder().ty_adt_def().is_some_and(|adt| tcx.lang_items().maybe_uninit() == Some(adt.did()))
        });
    if !is_assume_init {
        return false;
    }
    let ty::FnDef(_, args) = func.kind() else { return false };
    let Some(args) = args.no_bound_vars() else { return false };
    tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(args.type_at(0)))
        .is_ok_and(|ty| matches!(ty.kind(), ty::Int(_) | ty::Uint(_)))
}

/// Whether this is `&T`, where T is Sized and has no interior mutability, whatever the where-clauses say.
///
/// Such a parameter of the closure may be given to the named fn instead. The call of Option::map checks the reference at its start, and protects it until it
/// returns. The named fn's call does the same for the same bytes. Before that call, Option::map only looks at its own copy of the Option; after it, it only
/// wraps the result, and it has nothing to drop. With interior mutability the rules for references are looser, so that is left out.
fn is_shared_ref_without_cells<'tcx>(tcx: TyCtxt<'tcx>, env: ty::TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
    let Ok(ty) = tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(ty)) else { return false };
    let ty::Ref(_, target, mir::Mutability::Not) = ty.kind() else { return false };
    // What an associated type stands for can depend on the where-clauses.
    if target.has_aliases() {
        return false;
    }
    // Anyone can write the bound `T: Freeze`. So ask without the bounds: then it does not hold for a type parameter.
    let without_bounds = ty::TypingEnv::new(ty::ParamEnv::empty(), env.typing_mode());
    target.is_sized(tcx, without_bounds) && target.is_freeze(tcx, without_bounds)
}

/// See `Body.closureSigParentLifetimes`.
///
/// rustc's type of the closure has its signature with every free region erased (writeback), so the named ones are read from the signature
/// that the user wrote (`user_provided_sigs`): a named early-bound or late-bound lifetime of an item around the closure gets its name, as
/// the exporter writes it in types (`encode_region`); 'static is left out; regions bound in the signature, and the holes `_` (canonical
/// variables), are not free lifetimes of the items around it; any other region is "?".
///
/// A free region R that rustc inferred (not written) is not known by name, so it cannot be held. It is accepted only if
/// - the closure expression is itself an argument of a call of a fn or method (not of a constructor such as `Some`, which is no call in
///   MIR); the entry is then `'<call>:L:C:L':C'`, that call's span (1-based columns, as the translator's locations), and the translator
///   accepts the closure only at the call with that span; and
/// - the closure expression (signature and body) names no lifetime parameter of an item around it (`mentions_outer_lifetime`).
/// Otherwise "?".
///
/// Why this is sound: the closure's type then occurs only in that call's generic arguments and in the closure itself, and the closure
/// names no outer lifetime, so R is constrained only at that call, by the lifetimes in its generic arguments, which the caller holds for
/// the whole call. (R is not constrained by its body alone in a way that matters: without outer names the body can relate R only to the
/// closure's own lifetimes and 'static.)
pub fn closure_sig_parent_lifetimes<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<String> {
    let Some(local) = def_id.as_local() else { return vec!["?".to_string()] };
    let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
    let ty::Closure(_, args) = ty.kind() else { return vec!["?".to_string()] };
    let sig = args.as_closure().sig();
    let mut names: Vec<String> = Vec::new();
    let mut add = |name: String| {
        if !names.contains(&name) {
            names.push(name);
        }
    };
    match tcx.typeck(local).user_provided_sigs.get(&local) {
        Some(user_sig) => tcx.for_each_free_region(&user_sig.value, |r| match r.kind() {
            ty::ReStatic | ty::ReBound(..) => {}
            ty::ReEarlyParam(p) if p.name.as_str() != "'_" => add(p.name.as_str().to_string()),
            ty::ReEarlyParam(p) => add(format!("'_{}", p.index)),
            ty::ReLateParam(lp) => match lp.kind {
                ty::LateParamRegionKind::Named(def_id) if tcx.item_name(def_id).as_str() != "'_" => {
                    add(tcx.item_name(def_id).as_str().to_string())
                }
                _ => add("?".to_string()),
            },
            _ => add("?".to_string()),
        }),
        None => add("?".to_string()),
    }
    if has_inferred_regions(tcx, local, sig) {
        match call_of_argument(tcx, local) {
            Some(_) if mentions_outer_lifetime(tcx, local) => add("?".to_string()),
            Some(span) => {
                let sm = tcx.sess.source_map();
                let (lo, hi) = (sm.lookup_char_pos(span.lo()), sm.lookup_char_pos(span.hi()));
                add(format!("'<call>:{}:{}:{}:{}", lo.line, lo.col.0 + 1, hi.line, hi.col.0 + 1));
            }
            None => add("?".to_string()),
        }
    }
    names
}

/// Whether the closure's signature has a free region that rustc inferred, i.e. one that the user did not write. In rustc's signature
/// every free region is erased ('static perhaps not); in the written one (`user_provided_sigs`) the written free regions are named
/// ('static or a lifetime parameter) and the rest are holes. So there is one iff rustc's signature has more free regions (erased or
/// 'static) than the written one has named ones. Without a written signature: whether rustc's has any free region.
fn has_inferred_regions<'tcx>(tcx: TyCtxt<'tcx>, closure: rustc_hir::def_id::LocalDefId, sig: ty::PolyFnSig<'tcx>) -> bool {
    struct Count(usize);
    impl<'tcx> ty::TypeVisitor<TyCtxt<'tcx>> for Count {
        fn visit_region(&mut self, r: ty::Region<'tcx>) {
            match r.kind() {
                ty::ReBound(..) => {} // bound in the signature, or a hole (canonical variable) of the written one
                ty::ReErased | ty::ReStatic | ty::ReEarlyParam(_) | ty::ReLateParam(_) => self.0 += 1,
                _ => self.0 += 1,
            }
        }
    }
    let mut free = Count(0);
    ty::TypeVisitable::visit_with(&sig, &mut free);
    let mut named = Count(0);
    if let Some(user_sig) = tcx.typeck(closure).user_provided_sigs.get(&closure) {
        ty::TypeVisitable::visit_with(&user_sig.value, &mut named);
    }
    free.0 > named.0
}

/// Whether the closure expression (its signature or its body, and closures inside it) names a lifetime parameter of an item around it
/// (`'static` and anonymous lifetimes do not count; a lifetime introduced inside the closure, e.g. by `for<'b>`, does not either).
/// Such a name could constrain a lifetime of the signature that rustc inferred (r05: `let (_y,): (&'e u8,) = (x,);`).
fn mentions_outer_lifetime(tcx: TyCtxt<'_>, closure: rustc_hir::def_id::LocalDefId) -> bool {
    struct Finder<'tcx> {
        tcx: TyCtxt<'tcx>,
        closure: rustc_hir::def_id::LocalDefId,
        found: bool,
    }
    impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for Finder<'tcx> {
        type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
        fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn visit_lifetime(&mut self, lifetime: &'tcx rustc_hir::Lifetime) {
            // An elided or `'_` lifetime (e.g. in `|x: &u8|`) is lowered as a fresh parameter of the item around the closure, but it
            // has no name, so nothing else in the closure can name it; only named ones count.
            if let rustc_hir::LifetimeKind::Param(param) = lifetime.kind {
                if lifetime.ident.name.as_str() != "'_" && !self.tcx.is_descendant_of(param.to_def_id(), self.closure.to_def_id()) {
                    self.found = true;
                }
            }
        }
    }
    let rustc_hir::Node::Expr(expr) = tcx.hir_node_by_def_id(closure) else { return true };
    let mut finder = Finder { tcx, closure, found: false };
    rustc_hir::intravisit::Visitor::visit_expr(&mut finder, expr);
    finder.found
}

/// If the closure expression is directly an argument (not the receiver) of a call of a fn or method: that call's span. Not for a call of
/// a constructor (`Some(..)`, a tuple struct), which is an aggregate in MIR, not a call.
fn call_of_argument(tcx: TyCtxt<'_>, closure: rustc_hir::def_id::LocalDefId) -> Option<rustc_span::Span> {
    let hir_id = tcx.local_def_id_to_hir_id(closure);
    let rustc_hir::Node::Expr(e) = tcx.parent_hir_node(hir_id) else { return None };
    match e.kind {
        rustc_hir::ExprKind::Call(callee, args) if args.iter().any(|a| a.hir_id == hir_id) => {
            let callee_ty = tcx.typeck(closure).node_type(callee.hir_id);
            match callee_ty.kind() {
                ty::FnDef(def_id, _) if !matches!(tcx.def_kind(*def_id), rustc_hir::def::DefKind::Ctor(..)) => Some(e.span),
                _ => None,
            }
        }
        rustc_hir::ExprKind::MethodCall(_, _, args, _) if args.iter().any(|a| a.hir_id == hir_id) => Some(e.span),
        _ => None,
    }
}

/// See `Body.mappedFnProblem`.
///
/// The original has `o.map(|x| e)`, and the verified crate has `match o { None => None, Some(x) => Some(f__VeriFast_closure(c, x)) }`, where `c` are the
/// captures, borrowed where the original borrows them. So Option::map is inlined, but the closure's call stays a call. It protects the references in the
/// captures until it returns, whatever the closure does (G330). What is lost is what the call of Option::map itself does: see `problem_of_caller`.
pub fn mapped_closure_problem<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> String {
    check_mapped_closure(tcx, def_id, body).err().unwrap_or_default()
}

fn check_mapped_closure<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> Result<(), String> {
    check_kind_and_attributes(tcx, def_id, body)?;
    let problem = inlined::problem_of_caller(def_id);
    if !problem.is_empty() {
        return Err(problem);
    }
    let env = body.typing_env(tcx);
    let result_ty = body.local_decls[mir::RETURN_PLACE].ty;
    for param in body.args_iter().skip(1) {
        let param_ty = body.local_decls[param].ty;
        if !inlined::can_contain_refs(tcx, env, param_ty) {
            continue;
        }
        if !is_shared_ref_without_cells(tcx, env, param_ty) {
            return Err("a parameter can contain a reference or a box, and is not just a shared reference to a Sized type without interior mutability".to_owned());
        }
        // A closure can return a reference that is no longer valid (G352). Do not add to that.
        if inlined::can_contain_refs(tcx, env, result_ty) {
            return Err("a parameter is a reference, and the result can contain a reference or a box".to_owned());
        }
    }
    if inlined::can_contain_mutable_refs(tcx, env, result_ty) {
        return Err("the result can contain a mutable reference or a box".to_owned());
    }
    let locals = HashSet::from([CLOSURE_ITSELF]);
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            if is_copy_of_capture(statement) {
                continue;
            }
            let mut uses = UsesLocal { locals: &locals, found: false };
            uses.visit_statement(statement, mir::Location { block, statement_index });
            if uses.found {
                return Err("it does something else with itself than to copy a capture".to_owned());
            }
        }
        let terminator = data.terminator();
        let mut uses = UsesLocal { locals: &locals, found: false };
        uses.visit_terminator(terminator, mir::Location { block, statement_index: data.statements.len() });
        if uses.found {
            return Err("it does something else with itself than to copy a capture".to_owned());
        }
    }
    check_callees(tcx, body)
}

/// Whether this is `x = copy (_1.i)`, where x is a local. The refinement checker relies on this form (see with_captures_as_params there).
fn is_copy_of_capture(statement: &mir::Statement<'_>) -> bool {
    let StatementKind::Assign(assign) = &statement.kind else { return false };
    let (lhs, rvalue) = &**assign;
    let (Rvalue::Use(Operand::Copy(rhs), ..) | Rvalue::CopyForDeref(rhs)) = rvalue else { return false };
    lhs.as_local().is_some_and(|local| local != CLOSURE_ITSELF)
        && rhs.local == CLOSURE_ITSELF
        && matches!(rhs.projection[..], [mir::ProjectionElem::Field(..)])
}

/// The first parameter of a closure's body
const CLOSURE_ITSELF: mir::Local = mir::Local::from_u32(1);

fn upvar_tys<'tcx>(tcx: TyCtxt<'tcx>, closure: DefId) -> &'tcx ty::List<Ty<'tcx>> {
    match tcx.type_of(closure).skip_binder().kind() {
        ty::Closure(_, args) => args.as_closure().upvar_tys(),
        _ => ty::List::empty(),
    }
}

/// What must hold for each closure that a named fn stands for
fn check_kind_and_attributes<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> Result<(), &'static str> {
    let closure_ty = tcx.type_of(def_id).skip_binder();
    let ty::Closure(_, args) = closure_ty.kind() else { return Err("it is not an ordinary closure") };
    let args = args.as_closure();
    // Otherwise `call_once` goes through a shim that makes a reference to the closure.
    if args.kind() != ty::ClosureKind::FnOnce {
        return Err("it can be called more than once");
    }
    if !args.sig().bound_vars().is_empty() {
        return Err("its signature has lifetimes of its own");
    }
    if !matches!(body.local_decls[CLOSURE_ITSELF].ty.kind(), ty::Closure(did, _) if *did == def_id) {
        return Err("it does not get itself by value");
    }
    if !tcx.nested_bodies_within(def_id.expect_local()).is_empty() {
        return Err("there is a closure or a const in it");
    }
    // A closure has the target features of the fn that it is in.
    let attrs = tcx.codegen_fn_attrs(def_id);
    if !attrs.target_features.is_empty() {
        return Err("it has target features");
    }
    if attrs.flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err("it has #[track_caller]");
    }
    Ok(())
}

/// See `Body.onlyCalledTypeParams`.
pub fn only_called_type_params<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> Vec<String> {
    // Those have all type parameters of this fn.
    if !tcx.def_kind(def_id).is_fn_like() || tcx.is_closure_like(def_id) || !tcx.nested_bodies_within(def_id.expect_local()).is_empty() {
        return Vec::new();
    }
    let mut params: Vec<ty::ParamTy> = Vec::new();
    for local in body.args_iter() {
        if let ty::Param(param) = body.local_decls[local].ty.kind() {
            if !params.contains(param) && is_only_called(tcx, body, *param) {
                params.push(*param);
            }
        }
    }
    params.into_iter().map(|param| param.name.to_string()).collect()
}

/// Whether there is one parameter of this type, and all that the body does with it, and with the type, is to move it to temporaries and to call it, in one
/// place. An unwind path may also drop it.
fn is_only_called<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, param: ty::ParamTy) -> bool {
    let is_param = |ty: Ty<'tcx>| matches!(ty.kind(), ty::Param(p) if *p == param);
    let locals: HashSet<mir::Local> = body.local_decls.iter_enumerated().filter(|(_, decl)| is_param(decl.ty)).map(|(local, _)| local).collect();
    if body.args_iter().filter(|local| locals.contains(local)).count() != 1 || locals.contains(&mir::RETURN_PLACE) {
        return false;
    }
    if body.local_decls.iter_enumerated().any(|(local, decl)| !locals.contains(&local) && mentions(&decl.ty, param.index)) {
        return false;
    }
    let is_local = |place: &mir::Place<'tcx>| place.as_local().is_some_and(|local| locals.contains(&local));
    let mut calls = 0;
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &statement.kind {
                if let (lhs, Rvalue::Use(Operand::Move(rhs), ..)) = &**assign {
                    if is_local(lhs) && is_local(rhs) {
                        continue;
                    }
                }
            }
            let mut uses = UsesLocal { locals: &locals, found: false };
            uses.visit_statement(statement, mir::Location { block, statement_index });
            if uses.found || mentions(&statement.kind, param.index) {
                return false;
            }
        }
        let terminator = data.terminator();
        match &terminator.kind {
            TerminatorKind::Call { func, args, destination, .. } if let Some((this_ty, args_ty)) = call_once_types(tcx, func) && is_param(this_ty) => {
                // The second argument is the tuple of the closure's arguments.
                let [this, closure_args] = &args[..] else { return false };
                if !matches!(&this.node, Operand::Move(place) if is_local(place)) || data.is_cleanup {
                    return false;
                }
                if mentions(&args_ty, param.index) || mentions(&closure_args.node, param.index) || mentions(destination, param.index) {
                    return false;
                }
                calls += 1;
            }
            TerminatorKind::Drop { place, .. } if is_local(place) && data.is_cleanup => {}
            kind => {
                let mut uses = UsesLocal { locals: &locals, found: false };
                uses.visit_terminator(terminator, mir::Location { block, statement_index: data.statements.len() });
                if uses.found || mentions(kind, param.index) {
                    return false;
                }
            }
        }
    }
    calls == 1
}

/// See `Body.fnCalledTypeParams` (2026-12-23). The type parameters P of a fn such that all that its body does with P, and with values of
/// type P, is: have them as locals (arguments included) of type P; move them between such locals; borrow such a local (`&p`, `&mut p`)
/// into a local of type `&P` or `&mut P`; give such a borrow, or such a local, as the first argument of `<P as Fn*<A>>::call*`, where A
/// does not mention P; and drop such a local. No other local, call, statement or the result mentions P. So the fn calls a value of
/// type P only directly, and hands neither P nor the value to any other fn (the translator then checks each of these calls: it holds
/// the lifetimes in their generic arguments). Not for a fn with nested bodies (they have all of its type parameters).
pub fn fn_called_type_params<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &mir::Body<'tcx>) -> Vec<String> {
    if !tcx.def_kind(def_id).is_fn_like() || tcx.is_closure_like(def_id) || !tcx.nested_bodies_within(def_id.expect_local()).is_empty() {
        return Vec::new();
    }
    let generics = tcx.generics_of(def_id);
    let mut result = Vec::new();
    for param_def in generics.own_params.iter() {
        if !matches!(param_def.kind, ty::GenericParamDefKind::Type { .. }) {
            continue;
        }
        let param = ty::ParamTy::for_def(param_def);
        if is_fn_called(tcx, body, param) {
            result.push(param.name.to_string());
        }
    }
    result
}

fn is_fn_called<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, param: ty::ParamTy) -> bool {
    let is_param = |ty: Ty<'tcx>| matches!(ty.kind(), ty::Param(p) if *p == param);
    let is_ref_to_param = |ty: Ty<'tcx>| matches!(ty.kind(), ty::Ref(_, target, _) if is_param(*target));
    let values: HashSet<mir::Local> = body.local_decls.iter_enumerated().filter(|(_, d)| is_param(d.ty)).map(|(l, _)| l).collect();
    let refs: HashSet<mir::Local> = body.local_decls.iter_enumerated().filter(|(_, d)| is_ref_to_param(d.ty)).map(|(l, _)| l).collect();
    if values.is_empty() || values.contains(&mir::RETURN_PLACE) || refs.contains(&mir::RETURN_PLACE) {
        return false;
    }
    if body.local_decls.iter_enumerated().any(|(l, d)| !values.contains(&l) && !refs.contains(&l) && mentions(&d.ty, param.index)) {
        return false;
    }
    let all: HashSet<mir::Local> = values.union(&refs).copied().collect();
    let in_set = |set: &HashSet<mir::Local>, place: &mir::Place<'tcx>| place.as_local().is_some_and(|l| set.contains(&l));
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            match &statement.kind {
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => continue,
                StatementKind::Assign(assign) => {
                    let (lhs, rhs) = &**assign;
                    match rhs {
                        Rvalue::Use(Operand::Move(src), ..) if in_set(&values, lhs) && in_set(&values, src) => continue,
                        Rvalue::Use(Operand::Move(src) | Operand::Copy(src), ..) if in_set(&refs, lhs) && in_set(&refs, src) => continue,
                        Rvalue::Ref(_, _, src) if in_set(&refs, lhs) && in_set(&values, src) => continue,
                        _ => {}
                    }
                }
                _ => {}
            }
            let mut uses = UsesLocal { locals: &all, found: false };
            uses.visit_statement(statement, mir::Location { block, statement_index });
            if uses.found || mentions(&statement.kind, param.index) {
                return false;
            }
        }
        let terminator = data.terminator();
        match &terminator.kind {
            TerminatorKind::Call { func, args, destination, .. } if let Some((this_ty, args_ty)) = fn_trait_call_types(tcx, func) && is_param(this_ty) => {
                let [this, closure_args] = &args[..] else { return false };
                let this_ok = match &this.node {
                    Operand::Move(place) => in_set(&values, place) || in_set(&refs, place),
                    Operand::Copy(place) => in_set(&refs, place),
                    _ => false,
                };
                if !this_ok || mentions(&args_ty, param.index) || mentions(&closure_args.node, param.index) || mentions(destination, param.index) {
                    return false;
                }
                let mut uses = UsesLocal { locals: &all, found: false };
                uses.visit_operand(&closure_args.node, mir::Location { block, statement_index: data.statements.len() });
                if uses.found || destination.as_local().is_some_and(|l| all.contains(&l)) {
                    return false;
                }
            }
            TerminatorKind::Drop { place, .. } if in_set(&values, place) => {}
            kind => {
                let mut uses = UsesLocal { locals: &all, found: false };
                uses.visit_terminator(terminator, mir::Location { block, statement_index: data.statements.len() });
                if uses.found || mentions(kind, param.index) {
                    return false;
                }
            }
        }
    }
    true
}

/// If this is `<T as FnOnce<U>>::call_once`, `<T as FnMut<U>>::call_mut` or `<T as Fn<U>>::call`: T and U
fn fn_trait_call_types<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    let Operand::Constant(constant) = func else { return None };
    let ty::FnDef(def_id, args) = constant.const_.ty().kind() else { return None };
    let trait_did = tcx.trait_of_assoc(*def_id)?;
    if !tcx.is_fn_trait(trait_did) {
        return None;
    }
    let args = args.no_bound_vars()?;
    Some((args.type_at(0), args.type_at(1)))
}

/// If this is `<T as FnOnce<U>>::call_once`: T and U
fn call_once_types<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    let Operand::Constant(constant) = func else { return None };
    let ty::FnDef(def_id, args) = constant.const_.ty().kind() else { return None };
    let fn_once = tcx.lang_items().fn_once_trait()?;
    if tcx.trait_of_assoc(*def_id) != Some(fn_once) {
        return None;
    }
    let args = args.no_bound_vars()?;
    Some((args.type_at(0), args.type_at(1)))
}
