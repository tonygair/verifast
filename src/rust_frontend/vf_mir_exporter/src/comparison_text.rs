//! Texts for the refinement checker. Two definitions, one in each crate, get the same text only if rustc gives them the same meaning.
//!
//! Generic params and lifetimes are written by their position, not by their name: an early-bound one by its index, and a late-bound one by
//! its binder and its index in there. So it does not matter how they are called, and a name cannot refer to two of them.
//!
//! A type is written in prefix notation, with the number of its arguments where that can vary. So two different types have different texts.

use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::Visitor;
use rustc_middle::ty::{self, TyCtxt, TypeSuperVisitable, TypeVisitable, TypeVisitor};
use std::collections::{HashMap, HashSet};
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

/// The MIR of a fn or closure, and that of the constants that rustc made from parts of it.
pub fn body_text<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> String {
    let mut printer = Printer::new(tcx);
    printer.body(body);
    for promoted in tcx.promoted_mir(body.source.def_id()) {
        printer.push("promoted");
        printer.body(promoted);
    }
    printer.text
}

/// The same for a fn or closure whose MIR rustc has already optimized, so that only the result is left. For an async block, that is the code
/// that polls it; the code that drops it before it is done is separate.
pub fn optimized_body_text<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> String {
    let body = tcx.optimized_mir(def_id);
    let mut text = format!("optimized {}", body_text(tcx, body));
    for drop_body in [body.coroutine_drop(), body.coroutine_drop_async()] {
        let mut printer = Printer::new(tcx);
        printer.push("drop");
        if let Some(drop_body) = drop_body {
            printer.body(drop_body);
        }
        text.push_str(&printer.text);
    }
    text
}

/// The same for a const, static, array length, discriminant, const block, ...
pub fn const_body_text<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> String {
    if let Some((value, ty)) = tcx.trivial_const(def_id.to_def_id()) {
        let mut printer = Printer::new(tcx);
        ty.visit_with(&mut printer);
        printer.const_value(value);
        printer.text
    } else {
        body_text(tcx, tcx.mir_for_ctfe(def_id))
    }
}

/// The fns that are mentioned in this crate other than to call them: `f` in `g(f)`, but not in `f(x)` or `x.f()`. Each expression whose
/// type is that of the fn gets it from such a mention.
pub fn fns_used_as_values(tcx: TyCtxt<'_>) -> HashSet<DefId> {
    struct Finder<'tcx> {
        typeck_results: &'tcx ty::TypeckResults<'tcx>,
        fns: HashSet<DefId>,
    }
    impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for Finder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx rustc_hir::Expr<'tcx>) {
            match expr.kind {
                rustc_hir::ExprKind::Call(callee, args) if matches!(callee.kind, rustc_hir::ExprKind::Path(_)) => {
                    for arg in args {
                        self.visit_expr(arg);
                    }
                }
                rustc_hir::ExprKind::Path(ref path) => {
                    if let Res::Def(DefKind::Fn | DefKind::AssocFn, def_id) = self.typeck_results.qpath_res(path, expr.hir_id) {
                        self.fns.insert(def_id);
                    }
                }
                _ => rustc_hir::intravisit::walk_expr(self, expr),
            }
        }
    }
    let mut fns = HashSet::new();
    // These include the closures and const blocks.
    for owner in tcx.hir_body_owners() {
        let mut finder = Finder { typeck_results: tcx.typeck(owner), fns };
        rustc_hir::intravisit::Visitor::visit_body(&mut finder, tcx.hir_body_owned_by(owner));
        fns = finder.fns;
    }
    fns
}

/// See `NestedItem.textMatters`.
pub fn fns_whose_text_matters(tcx: TyCtxt<'_>) -> HashSet<LocalDefId> {
    let is_fn = |def_id: LocalDefId| matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure);
    let ancestors = |def_id: LocalDefId| std::iter::successors(Some(def_id), |def_id| tcx.opt_local_parent(*def_id));
    let mut result = HashSet::new();
    // What comes from each use of an attribute or derive macro, also if it comes from another macro in the output
    let mut outputs: HashMap<rustc_span::ExpnId, Vec<LocalDefId>> = HashMap::new();
    for def_id in tcx.iter_local_def_id().collect::<Vec<_>>() {
        let mut expansion = tcx.expn_that_defined(def_id.to_def_id());
        while expansion != rustc_span::ExpnId::root() {
            let data = expansion.expn_data();
            if let rustc_span::ExpnKind::Macro(rustc_span::MacroKind::Attr | rustc_span::MacroKind::Derive, _) = data.kind {
                // For rustc, an attribute such as #[rustfmt::skip] has an expansion too, but there is no macro.
                if data.macro_def_id.is_some() {
                    outputs.entry(expansion).or_default().push(def_id);
                }
            }
            expansion = data.parent;
        }
        let is_in_type = || ancestors(def_id).any(|a| matches!(tcx.def_kind(a), DefKind::Struct | DefKind::Enum | DefKind::Union));
        if tcx.def_kind(def_id) == DefKind::Closure && is_in_type() {
            result.insert(def_id);
        }
    }
    for output in outputs.values() {
        // If it is one fn, with what is inside it, the fn is compared as it is after the macro.
        let is_one_fn = output.iter().any(|f| is_fn(*f) && output.iter().all(|def_id| ancestors(*def_id).any(|a| a == *f)));
        if !is_one_fn {
            result.extend(output.iter().copied().filter(|def_id| is_fn(*def_id)));
        }
    }
    result
}

/// Leaves out what depends on where the code is, or on the crate: in `{closure@src/lib.rs:1:2: 3:4}` everything from the `@`, the number in
/// `{alloc12: &T}`, and what is in `DefId(0:3 ~ ..)`. Printer writes which closure, allocation or static it is.
///
/// Only where the text is as rustc writes these: the names `alloc12` and `DefId` can also be the program's own.
fn without_positions(text: &str) -> String {
    let mut result = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(|c| c == '@' || c == 'a' || c == 'D') {
        result.push_str(&rest[..i]);
        rest = &rest[i..];
        let is_in_type_name = || {
            result.rfind('{').is_some_and(|j| j + 1 < result.len() && result[j + 1..].chars().all(|c| c.is_ascii_lowercase() || c == ' '))
        };
        if let Some(after) = rest.strip_prefix('@').filter(|_| is_in_type_name()).and_then(after_position) {
            rest = after;
        } else if let Some(after) = rest.strip_prefix("DefId(").and_then(after_def_id) {
            result.push_str("DefId(");
            rest = after;
        } else if let Some(after) = rest.strip_prefix("alloc").and_then(|after| after_alloc_number(&result, after)) {
            result.push_str("alloc");
            rest = after;
        } else {
            result.push_str(&rest[..1]);
            rest = &rest[1..];
        }
    }
    result.push_str(rest);
    result
}

/// If this starts with `src/lib.rs:1:2: 3:4`, perhaps with ` (#0)` after it, or with `no-location`, and then a `}`: the rest, from the `}`
fn after_position(text: &str) -> Option<&str> {
    fn without_number(text: &str) -> Option<&str> {
        let rest = text.trim_end_matches(|c: char| c.is_ascii_digit());
        (rest.len() < text.len()).then_some(rest)
    }
    let (position, rest) = text.split_at(text.find('}')?);
    let without_context = position.strip_suffix(')').and_then(without_number).and_then(|text| text.strip_suffix(" (#"));
    let mut file = Some(without_context.unwrap_or(position));
    for separator in [":", ": ", ":", ":"] {
        file = file.and_then(without_number).and_then(|text| text.strip_suffix(separator));
    }
    // With one of these, it can be that the `@` is in a string, and the position is that of something else.
    let is_position = position == "no-location" || file.is_some_and(|file| !file.contains(['"', '{']));
    is_position.then_some(rest)
}

/// If this starts as what rustc writes after `DefId(`, which is `0:3 ~ ..)`: the rest, from the `)`
fn after_def_id(text: &str) -> Option<&str> {
    fn without_number(text: &str) -> Option<&str> {
        let rest = text.trim_start_matches(|c: char| c.is_ascii_digit());
        (rest.len() < text.len()).then_some(rest)
    }
    let path = without_number(text)?.strip_prefix(':').and_then(without_number)?.strip_prefix(" ~ ")?;
    Some(&path[path.find(')')?..])
}

/// What comes after the number of an allocation, if `after` starts with one. `before` is the text up to and not including `alloc`. rustc
/// writes pointers as `{alloc12+0x4<imm>: &T}`. Constants that it has no syntax for start with `Indirect { alloc_id: alloc12, offset: Size(`
/// or `Slice { alloc_id: alloc12, meta: `. In what it writes for a struct or a field called `alloc12`, there is a space after the brace.
fn after_alloc_number<'a>(before: &str, after: &'a str) -> Option<&'a str> {
    let rest = after.trim_start_matches(|c: char| c.is_ascii_digit());
    let is_number = rest.len() < after.len()
        && (before.ends_with('{') && [": ", "<imm>: ", "+0x"].iter().any(|s| rest.starts_with(s))
            || before.ends_with("Indirect { alloc_id: ") && rest.starts_with(", offset: Size(")
            || before.ends_with("Slice { alloc_id: ") && rest.starts_with(", meta: "));
    is_number.then_some(rest)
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

    fn push_path(&mut self, kind: &str, def_id: DefId, arg_count: usize) {
        let identity = crate::identity::identity(self.tcx, def_id);
        write!(self.text, "{kind}<{identity}>{arg_count} ").unwrap();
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

    fn body(&mut self, body: &mir::Body<'tcx>) {
        self.push(&format!("body {} {:?}", body.arg_count, body.spread_arg));
        for decl in &body.local_decls {
            decl.ty.visit_with(self);
        }
        for (block, data) in body.basic_blocks.iter_enumerated() {
            self.push(&format!("{block:?}{}:", if data.is_cleanup { " cleanup" } else { "" }));
            for (statement_index, statement) in data.statements.iter().enumerate() {
                self.push_debug(&statement.kind);
                self.visit_statement(statement, mir::Location { block, statement_index });
            }
            let terminator = data.terminator();
            self.push_debug(&terminator.kind);
            self.visit_terminator(terminator, mir::Location { block, statement_index: data.statements.len() });
        }
    }

    /// Writes a part of the MIR the way rustc does. That does not always tell two types or constants apart.
    fn push_debug(&mut self, part: &dyn std::fmt::Debug) {
        let text = ty::print::with_no_trimmed_paths!(format!("{part:?}"));
        self.push(&without_positions(&text));
    }

    fn const_value(&mut self, value: mir::ConstValue) {
        match value {
            mir::ConstValue::Scalar(Scalar::Int(int)) => self.push(&format!("int{}<{int:?}>", int.size().bytes())),
            mir::ConstValue::Scalar(Scalar::Ptr(pointer, _)) => {
                let (provenance, offset) = pointer.into_raw_parts();
                self.push(&format!("pointer+{}", offset.bytes()));
                self.allocation(provenance.alloc_id());
            }
            mir::ConstValue::ZeroSized => self.push("zero-sized"),
            mir::ConstValue::Slice { alloc_id, meta } => {
                self.push(&format!("slice{meta}"));
                self.allocation(alloc_id);
            }
            mir::ConstValue::Indirect { alloc_id, offset } => {
                self.push(&format!("memory+{}", offset.bytes()));
                self.allocation(alloc_id);
            }
        }
    }

    fn allocation(&mut self, alloc_id: AllocId) {
        match self.tcx.global_alloc(alloc_id) {
            GlobalAlloc::Function { instance } => {
                self.push_path("fn", instance.def_id(), instance.args.len());
                instance.args.visit_with(self);
            }
            GlobalAlloc::VTable(ty, predicates) => {
                self.push(&format!("vtable{}", predicates.len()));
                ty.visit_with(self);
                predicates.visit_with(self);
            }
            GlobalAlloc::Static(def_id) => self.push_path("static", def_id, 0),
            GlobalAlloc::TypeId { ty } => {
                self.push("type-id");
                ty.visit_with(self);
            }
            GlobalAlloc::Memory(memory) => {
                let memory = memory.inner();
                let bytes = memory.inspect_with_uninit_and_ptr_outside_interpreter(0..memory.len());
                self.push(&format!("bytes{:?} {:?} {:?} {bytes:?}", memory.align, memory.mutability, memory.init_mask()));
                for (offset, provenance) in memory.provenance().ptrs().iter() {
                    self.push(&format!("pointer-at-{}", offset.bytes()));
                    self.allocation(provenance.alloc_id());
                }
            }
        }
    }
}

impl<'tcx> mir::visit::Visitor<'tcx> for Printer<'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _: mir::visit::TyContext) {
        ty.visit_with(self);
    }

    fn visit_args(&mut self, args: &ty::GenericArgsRef<'tcx>, _: mir::Location) {
        self.push(&format!("args{}", args.len()));
        args.visit_with(self);
    }

    fn visit_ty_const(&mut self, ct: ty::Const<'tcx>, _: mir::Location) {
        ct.visit_with(self);
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, _: mir::Location) {
        constant.const_.ty().visit_with(self);
        match constant.const_ {
            mir::Const::Ty(_, ct) => {
                ct.visit_with(self);
            }
            mir::Const::Val(value, _) => self.const_value(value),
            mir::Const::Unevaluated(unevaluated, _) => {
                // In the MIR of a fn or const, the only promoteds are its own.
                self.push(&format!("{:?}", unevaluated.promoted));
                self.push_path("const", unevaluated.def, unevaluated.args.len());
                unevaluated.args.visit_with(self);
            }
        }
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
                if kind == "const-anon" && def_id.is_local() {
                    // It has no name, so its path does not say what it is.
                    let text = const_body_text(self.tcx, def_id.expect_local());
                    self.push(&format!("{{ {text}}}"));
                }
            }
            // Includes its type
            ty::ConstKind::Value(value) => self.push(&format!("value<{value:?}>")),
            kind => self.push(&format!("const<{kind:?}>")),
        }
        ct.super_visit_with(self)
    }
}
