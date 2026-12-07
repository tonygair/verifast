//! Soundness: transmutes to types with invalid values (G259).
//!
//! VeriFast translates a transmute to a cast, and a cast does not look at whether the result is valid: not every `u32` is a `char`, and
//! not every `*const T` is a `&T`. To make an invalid value is undefined behavior, even if it is not used. So a transmute is accepted
//! only if its result is certainly valid, or if VeriFast can express what must be checked.
//!
//! The result must also be the same value as that of the cast (G376). The bytes of a `*const [u8]` are the address and the length, but a cast
//! to a `u128` gives the address alone. See `is_cast`.

use rustc_attr_ir::lang_items::LangItem;
use rustc_middle::ty::{self, GenericArgsRef, Ty, TyCtxt, TypeVisitableExt};

#[derive(Clone, Copy, PartialEq)]
pub enum Validity {
    /// The result is valid if the operand is.
    Valid,
    /// The operand must be a Unicode scalar value.
    IfUnicodeScalarValue,
    /// The operand must not be null.
    IfNotNull,
    /// VeriFast cannot check it.
    Unknown,
}

const MAX_DEPTH: usize = 16;

/// What a scalar or pointer value consists of.
#[derive(Clone, Copy, PartialEq)]
enum Repr {
    /// A number, or an address without metadata, of so many bytes
    Number(u64),
    /// An address and a length
    AddressAndLength,
}

struct Checker<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
}

pub fn validity<'tcx>(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, from: Ty<'tcx>, to: Ty<'tcx>) -> Validity {
    let checker = Checker { tcx, typing_env };
    let (from, to) = (checker.normalize(from), checker.normalize(to));
    if checker.is_valid(from, to, MAX_DEPTH) {
        return if checker.is_cast(from, to, MAX_DEPTH) { Validity::Valid } else { Validity::Unknown };
    }
    match (from.kind(), to.kind()) {
        (ty::Uint(ty::UintTy::U32), ty::Char) => Validity::IfUnicodeScalarValue,
        (ty::RawPtr(pointee, _), ty::FnPtr(..)) if pointee.is_sized(tcx, typing_env) => Validity::IfNotNull,
        // The translator checks that it is not null (`NonNull::new_unchecked`).
        (ty::RawPtr(pointee, _), ty::Adt(adt_def, args))
            if matches!(tcx.def_path_str(adt_def.did()).as_str(), "std::ptr::NonNull" | "core::ptr::NonNull")
                && args.type_at(0) == *pointee =>
        {
            Validity::IfNotNull
        }
        _ => Validity::Unknown,
    }
}

impl<'tcx> Checker<'tcx> {
    /// Validity does not depend on lifetimes. (Ownership does.)
    fn normalize(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        let ty = self.tcx.erase_and_anonymize_regions(ty);
        self.tcx.try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ty)).unwrap_or(ty)
    }

    fn field_tys(&self, adt_def: ty::AdtDef<'tcx>, args: GenericArgsRef<'tcx>) -> Vec<Ty<'tcx>> {
        adt_def.all_fields().map(|field| self.normalize(field.ty(self.tcx, args).skip_norm_wip())).collect()
    }

    /// The type without `repr(transparent)` structs around it. It has the same layout and the same valid values. (The field of e.g. NonNull has
    /// a pattern type, `*const T is !null`, which is not the same as `*const T`.)
    fn peel(&self, mut ty: Ty<'tcx>) -> Ty<'tcx> {
        for _ in 0..MAX_DEPTH {
            let ty::Adt(adt_def, args) = ty.kind() else { return ty };
            if !adt_def.repr().transparent() || !adt_def.is_struct() {
                return ty;
            }
            let fields = self.field_tys(*adt_def, args);
            let mut fields = fields.iter().filter(|field| !field.is_phantom_data() && !field.is_unit());
            match (fields.next(), fields.next()) {
                (Some(field), None) => ty = *field,
                _ => return ty,
            }
        }
        ty
    }

    /// As `peel`, for what a reference points to. Its contents need not be valid for the reference to be, so look inside `MaybeUninit` too.
    fn peel_pointee(&self, mut ty: Ty<'tcx>) -> Ty<'tcx> {
        for _ in 0..MAX_DEPTH {
            ty = self.peel(ty);
            match ty.kind() {
                ty::Adt(adt_def, args) if self.tcx.is_lang_item(adt_def.did(), LangItem::MaybeUninit) => {
                    ty = args.type_at(0)
                }
                ty::Str => return Ty::new_slice(self.tcx, self.tcx.types.u8),
                _ => return ty,
            }
        }
        ty
    }

    /// `None` if in doubt. Not for floats: a cast between a float and an integer converts the number.
    fn repr(&self, ty: Ty<'tcx>) -> Option<Repr> {
        // Not from the layout: the pointee can have type parameters.
        let address = Repr::Number(self.tcx.data_layout.pointer_size().bytes());
        match ty.kind() {
            ty::Int(_) | ty::Uint(_) | ty::Char | ty::Bool => self.size_and_align(ty).map(|(size, _)| Repr::Number(size)),
            ty::FnPtr(..) => Some(address),
            ty::RawPtr(pointee, _) | ty::Ref(_, pointee, _) => {
                if pointee.is_sized(self.tcx, self.typing_env) {
                    return Some(address);
                }
                let pointee = self.peel_pointee(*pointee);
                (pointee.is_slice() || pointee.is_str()).then_some(Repr::AddressAndLength)
            }
            _ => None,
        }
    }

    /// Whether a cast gives the value that the transmute gives. If in doubt, `false`.
    /// SOUNDNESS (G376): a cast from a pointer with metadata to an integer drops the metadata.
    /// SOUNDNESS (G378): the sizes must be equal. rustc checks that for `transmute`, but not for `transmute_unchecked`.
    fn is_cast(&self, from: Ty<'tcx>, to: Ty<'tcx>, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        let (from, to) = (self.peel(from), self.peel(to));
        if from == to {
            return true;
        }
        match (from.kind(), to.kind()) {
            (ty::Array(from, from_len), ty::Array(to, to_len)) => from_len == to_len && self.is_cast(*from, *to, depth - 1),
            _ => matches!((self.repr(from), self.repr(to)), (Some(from), Some(to)) if from == to),
        }
    }

    /// Whether each initialized byte string is a valid value of the type.
    fn has_no_invalid_value(&self, ty: Ty<'tcx>, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        match ty.kind() {
            ty::Int(_) | ty::Uint(_) | ty::Float(_) => true,
            ty::RawPtr(pointee, _) => pointee.is_slice() || pointee.is_str() || pointee.is_sized(self.tcx, self.typing_env),
            ty::Array(elem, _) => self.has_no_invalid_value(*elem, depth - 1),
            ty::Tuple(tys) => tys.iter().all(|ty| self.has_no_invalid_value(ty, depth - 1)),
            ty::Adt(adt_def, args) => {
                self.tcx.is_lang_item(adt_def.did(), LangItem::MaybeUninit)
                    || adt_def.is_struct()
                        && self.field_tys(*adt_def, args).iter().all(|field| self.has_no_invalid_value(*field, depth - 1))
            }
            _ => false,
        }
    }

    /// The size and alignment of a sized type, if it is known.
    fn size_and_align(&self, ty: Ty<'tcx>) -> Option<(u64, u64)> {
        if ty.has_param() || ty.has_aliases() {
            return None;
        }
        let layout = self.tcx.layout_of(self.typing_env.as_query_input(ty)).ok()?;
        layout.is_sized().then(|| (layout.size.bytes(), layout.align.abi.bytes()))
    }

    /// Whether a pointer that can be dereferenced as a `&from` can be dereferenced as a `&to`.
    fn is_valid_pointee(&self, from: Ty<'tcx>, to: Ty<'tcx>) -> bool {
        let (from, to) = (self.peel_pointee(from), self.peel_pointee(to));
        if from == to {
            return true;
        }
        let (from, to) = match (from.kind(), to.kind()) {
            (ty::Slice(from), ty::Slice(to)) => (self.peel_pointee(*from), self.peel_pointee(*to)),
            _ => (from, to),
        };
        if from == to {
            return true;
        }
        match (self.size_and_align(from), self.size_and_align(to)) {
            (Some((from_size, from_align)), Some((to_size, to_align))) => to_size <= from_size && to_align <= from_align,
            _ => false,
        }
    }

    fn is_valid(&self, from: Ty<'tcx>, to: Ty<'tcx>, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        let (from, to) = (self.peel(from), self.peel(to));
        if from == to || self.has_no_invalid_value(to, depth - 1) {
            return true;
        }
        match (from.kind(), to.kind()) {
            (ty::Ref(_, from, from_mut), ty::Ref(_, to, to_mut)) => {
                (from_mut.is_mut() || to_mut.is_not()) && self.is_valid_pointee(*from, *to)
            }
            (ty::FnPtr(..), ty::FnPtr(..)) => true,
            (ty::Array(from, from_len), ty::Array(to, to_len)) => from_len == to_len && self.is_valid(*from, *to, depth - 1),
            _ => false,
        }
    }
}
