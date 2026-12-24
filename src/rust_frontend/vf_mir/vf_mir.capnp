@0x810f32815ffa3aa2;

struct Int128 {
    h @0: Int64;
    l @1: UInt64;
}

struct UInt128 {
    h @0: UInt64;
    l @1: UInt64;
}

using BigInt = Int128;
using BigUInt = UInt128;
# Todo @Nima: We are using `BigUInt` for encoding `usize` values. It is better to have a distinct type for them.

struct Option(T) {
    union {
        nothing @0: Void;
        something @1: T;
    }
}

struct IndList(T) {
    union {
        nil @0: Void;
        cons :group {
            h @1: T;
            t @2: IndList(T);
        }
    }
}

struct TextWrapper {text @0: Text;} #The pointer in Option just supports structs

struct CharPos {
    pos @0: UInt64;
}

struct RealFileName {
    struct RemappedData {
        localPath @0: Option(TextWrapper);
        virtualName @1: Text;
    }
    union {
        localPath @0: Text;
        remapped @1: RemappedData;
    }
}

struct FileName {
    union {
        real @0: RealFileName;
        quoteExpansion @1: UInt64;
    }
}

struct SourceFile {
    name @0: FileName;
}

struct Loc {
    file @0: SourceFile;
    # 1 based
    line @1: UInt64;
    # 0 based
    col @2: CharPos;
}

struct SpanData {
    union {
        dummy @0: Void;
        regular :group {
            lo @1: Loc;
            hi @2: Loc;
        }
    }
}

# It is also possible to use `Enum`s here but it would be easier to add
# data to variants later in case it became necessary
struct Unsafety {
    union {
        safe @0: Void;
        unsafe @1: Void;
    }
}

struct Mutability {
    union {
        mut @0: Void;
        not @1: Void;
    }
}

struct Symbol {
    name @0: Text;
}

struct Ident {
    name @0: Symbol;
    span @1: SpanData;
}

struct Visibility {
    union {
        public @0: Void;
        restricted @1: Void;
    }
}

struct Annotation {
    raw @0: Text;
    span @1: SpanData;
    startLine @2: UInt64;
    startCol @3: UInt64;
    endLine @4: UInt64;
    endCol @5: UInt64;
}

struct Hir {
    struct Generics {
        struct GenericParam {
            struct ParamName {
                union {
                    plain @0: Ident;
                    fresh @1: BigUInt;
                }
            }
            struct GenericParamKind {
                union {
                    lifetime @0: Void;
                    type @1: Void;
                    const @2: Void;
                }
            }
            name @0: ParamName;
            bounds @1: Void;
            span @2: SpanData;
            pureWrtDrop @3: Bool;
            kind @4: GenericParamKind;
        }
        params @0: List(GenericParam);
        whereClause @1: Void;
        span @2: SpanData;
    }
}

enum Variance {
    covariant @0;
    invariant @1;
    contravariant @2;
    bivariant @3;
}

struct ScalarInt {
    data @0: UInt128;
    size @1: UInt8;
}

struct ParamConst {
    index @0: UInt32;
    name @1: Text;
}

struct ValTree {
    union {
        leaf @0: ScalarInt;
        branch @1: List(TyConst);
    }
}

struct Value {
    ty @0: Ty;
    valTree @1: ValTree;
    # True iff `ty` is an enum, `valTree` is a branch whose only child is a leaf holding a variant
    # index, that variant has no fields, and its discriminant equals its index (e.g.
    # `AtomicOrdering::Relaxed`). Only such enum values are accepted as const generic arguments.
    fieldlessEnumIndex @2: Bool;
}

struct ConstKind {
    union {
        param @0: ParamConst;
        infer @2: Void;
        bound @3: Void;
        placeholder @4: Void;
        alias @5: Void;
        value @1: Value;
        error @6: Void;
        expr @7: Void;
    }
}

# Typesystem constant
struct TyConst {
    kind @0: ConstKind;
}

struct Region {
    id @0: Text;
}

struct GenericArgKind {
    union {
        lifetime @0: Region;
        type @1: Ty;
        const @2: TyConst;
    }
}
struct IntTy {
    union {
        iSize @0: Void;
        i8 @1: Void;
        i16 @2: Void;
        i32 @3: Void;
        i64 @4: Void;
        i128 @5: Void;
    }
}

struct UIntTy {
    union {
        uSize @0: Void;
        u8 @1: Void;
        u16 @2: Void;
        u32 @3: Void;
        u64 @4: Void;
        u128 @5: Void;
    }
}

struct FloatTy {
    union {
        f16 @0: Void;
        f32 @1: Void;
        f64 @2: Void;
        f128 @3: Void;
    }
}


struct GenericArg {
    kind @0: GenericArgKind;
}

struct AdtDefId {
    name @0: Text;
}

struct AdtKind {
    union {
        structKind @0: Void;
        enumKind @1: Void;
        unionKind @2: Void;
    }
}

struct VariantDef {
    struct FieldDef {
        name @0: Symbol;
        ty @1: Ty;
        vis @2: Visibility;
        span @3: SpanData;
        # rustc's `needs_drop` for the field type: false only if dropping the field runs no code, for every instance.
        needsDrop @4: Bool;
        # Whether the field type mentions an associated type (or another alias) that stands for a type in which an UnsafeCell occurs, or may occur.
        aliasMayHaveUnsafeCell @5: Bool;
    }

    span @2: SpanData;
    name @1: Text;
    #discr @1: UInt64;
    fields @0: List(FieldDef);
}

struct AdtDef {
    id @0: AdtDefId;
    variants @1: List(VariantDef);
    kind @2: AdtKind;
    span @3: SpanData; # The span of the name of the ADT
    defSpan @9: SpanData; # The span of the entire ADT definition
    vis @4: Visibility;
    isLocal @5: Bool;
    hirGenerics @6: Hir.Generics;
    variances @10: List(Variance); # One for each generic lifetime or type parameter
    clauses @7: List(Clause);
    implementsDrop @8: Bool;
    isReprC @11: Bool;
    # For an enum: true if rustc's layout stores the tag apart from every variant's fields (no niche),
    # i.e. it is non-generic and its layout is `Multiple` with direct tag encoding, or it has a single variant.
    tagApartFromFields @12: Bool;
    # For a struct that rustc lays out by the plain repr(C) algorithm (repr(C), possibly with align(N); not packed):
    # N, or 1 if there is no align(N). Otherwise 0.
    cLayoutMinAlign @13: UInt64;
    # Whether the alignment can be more than that of the fields: repr(align(N)) or repr(simd)
    hasExplicitAlign @14: Bool;
    isPacked @15: Bool;
    implementsCopy @16: Bool; # Whether there is an impl of Copy for at least some instances
    # The type has no type parameters, and there is no UnsafeCell in its own bytes.
    isFreeze @17: Bool;
    # A struct with an UnsafeCell in it, or a type that can have one, where no other field has to have memory for a reference to the struct.
    isCellsOnly @18: Bool;
    # Whether S_share_memory can be about the shares of the fields, or say that they have no bytes. If so, the struct is sized, whatever its type arguments
    # are, and it does not contain itself.
    shareMemoryFromFields @19: Bool;
}

enum AliasTyKind {
    projection @0;
    inherent @1;
    opaque @2;
    free @3;
}

struct FnDefId {
    name @0: Text;
}

struct TyKind {
    struct AdtTy {
        id @0: AdtDefId;
        kind @1: AdtKind;
        substs @2: List(GenericArg);
    }

    struct FnDefTy {
        id @0: FnDefId;
        substs @1: List(GenericArg);
        lateBoundGenericParamCount @2: UInt16; # The generic args are only for the early-bound params.
        # rustc's hash of this type, as for TypeId: of the fn and its type and const args, without lifetimes. It depends on the name of the crate.
        typeHash @3: Text;
    }

    struct FnPtrTy {
        output @0: Ty; # VeriFast only needs the return type for now
        # The rest identifies the type; the refinement checker compares it.
        erasedInputsAndOutput @1: List(Ty); # The input types and the output type, with all regions erased
        header @2: Text; # Safety, ABI and whether it is variadic
        # One item for each region that occurs in the signature, in order: which bound region it is, or "_" for a free one.
        boundRegions @3: List(Text);
        # For VeriFast's typeid of the type: the output type and then the input types, with their free regions. The region with number v of the
        # d-th enclosing binder, counted from the region outwards, is called '<boundN>, with N = 65536 * d + v (see fn_ptrs.rs).
        signature @4: List(Ty);
        boundPlaces @5: Text; # Where in the signature the type's own regions occur, and which ones (see fn_ptrs.rs)
    }

    struct RawPtrTy {
        ty @0: Ty;
        mutability @1: Mutability;
    }

    struct RefTy {
        region @0: Region;
        ty @1: Ty;
        mutability @2: Mutability;
    }

    struct DynamicTy {
        isJustTrait @0: Bool; # True if this type is simply `dyn Trait + 'a`, false if it is e.g. `dyn Trait<Args> + Foo + 'a`
        traitDefId @1: Text;
        region @2: Region; # The 'a. If it is not written, rustc has filled it in.
    }

    struct ClosureTy {
        defId @0: Text;
        substs @1: List(GenericArg);
    }

    struct AliasTy {
        kind @0: AliasTyKind;
        defId @1: Text;
        args @2: List(GenericArg);
    }

    struct ArrayTy {
        elemTy @0: Ty;
        size @1: TyConst;
    }

    union {
        bool @0: Void;
        int @1: IntTy;
        uInt @2: UIntTy;
        char @9: Void;
        float @16: FloatTy;
        adt @3: AdtTy;
        foreign @17: Void; # TODO: Elaborate
        rawPtr @4: RawPtrTy;
        ref @5: RefTy;
        fnDef @6: FnDefTy;
        fnPtr @10: FnPtrTy;
        dynamic @19: DynamicTy;
        closure @20: ClosureTy; # TODO: Elaborate
        coroutineClosure @21: Void; # TODO: Elaborate
        coroutine @22: Void; # TODO: Elaborate
        coroutineWitness @23: Void; # TODO: Elaborate
        never @7: Void;
        tuple @8: List(Ty);
        alias @14: AliasTy;
        param @11: Text;
        bound @24: Void; # TODO: Elaborate
        placeholder @25: Void; # TODO: Elaborate
        infer @26: Void; # TODO: Elaborate
        error @27: Void; # TODO: Elaborate
        str @12: Void;
        array @15: ArrayTy;
        pattern @18: Void; # TODO: Elaborate
        slice @13: Ty;
    }
}

struct Ty {
    kind @0: TyKind;
}

# rustc_middle::ty::generics::GenericParamDefKind
struct GenericParamDefKind {
    union {
        lifetime @0: Void;
        type @1: Void;
        const @2: Void;
    }
}

# rustc_middle::ty::generics::GenericParamDef
struct GenericParamDef {
    name @0: Text;
    kind @1: GenericParamDefKind;
}

# A clause that can appear in a 'where' clause
struct Clause {
    struct Outlives {
        region1 @0: Region;
        region2 @1: Region;
    }
    struct Trait { # T : Foo<A, B, C>
        boundRegions @2: List(Text);
        defId @0: Text; # DefId of the trait (Foo)
        args @1: List(GenericArg); # The Self type (T) followed by the trait type args (A, B, C)
    }
    struct Projection { # <T as Trait<A, B, C>>::AssocType<D, E, F> == G
        struct AliasTerm { # <T as Trait<A, B, C>>::AssocType<D, E, F>
            defId @0: Text; # DefId of the associated type Trait::AssocType
            args @1: List(GenericArg); # The Self type (T) followed by the trait args (A, B, C) and the associated type args (D, E, F)
        }
        struct Term {
            union {
                ty @0: Ty;
                const @1: TyConst;
            }
        }
        boundRegions @2: List(Text);
        projectionTerm @0: AliasTerm;
        term @1: Term; # G
    }
    struct ConstArgHasType { # const N: T (the type of a const generic parameter)
        param @0: TyConst; # N
        ty @1: Ty; # T
    }
    union {
        outlives @0: Outlives;
        trait @2: Trait;
        projection @3: Projection;
        ignored @1: Void; # A clause that we are ignoring for now
        constArgHasType @4: ConstArgHasType;
    }
}

struct LocalDeclId {
    name @0: Text;
}

struct LocalDecl {
    mutability @0: Mutability;
    id @1: LocalDeclId;
    ty @2: Ty;
    sourceInfo @3: SourceInfo;
}

struct PlaceKind {
    union {
        mutableRef @0: Void;
        sharedRef @1: Void;
        other @2: Void;
    }
}

struct PlaceElem {
    struct FieldData {
        index @0: UInt32;
        name @1: Option(Symbol);
        ty @2: Ty;
    }
    # `P[i]` where P is a place of type `[T]` or `[T; N]` and i is a local of type usize.
    struct IndexData {
        local @0: LocalDeclId;
        elemTy @1: Ty; # T
    }
    # `P[offset]` (fromEnd = false) or `P[len(P) - offset]` (fromEnd = true), with len(P) >= minLength.
    # For arrays the exporter turns fromEnd into an offset from the start, so fromEnd only occurs for slices.
    struct ConstantIndexData {
        offset @0: UInt64;
        minLength @1: UInt64;
        fromEnd @2: Bool;
        elemTy @3: Ty; # T
    }
    union {
        deref @0: Void;
        field @1: FieldData;
        boxAsNonNull @7: Ty; # The MIR pattern `X.0: std::ptr::Unique<T>` when X is a Box<T>. The Ty is T. Always appears as part of an RValue::Cast(CastKind::BoxDerefTransmute, Operand::Copy(local.BoxAsNonNull)), which we encode as CastKind.transmute (https://github.com/rust-lang/rust/blob/18491d5be00eb3ed2f1ccee2ac5b792694f2a7a0/compiler/rustc_mir_transform/src/elaborate_box_derefs.rs#L71)
        index @3: IndexData;
        constantIndex @4: ConstantIndexData;
        subslice @5: Void;
        downcast @2: UInt32;
        opaqueCast @6: Void;
    }
}

struct Place {
    local @0: LocalDeclId;
    localIsMutable @2: Bool;
    projection @1: List(PlaceElem);
    kind @3: PlaceKind;
}

struct Allocation {
    struct InnerPointer {
        offset @0: UInt64; # Where the pointer is in the allocation. The bytes there hold its offset in the allocation it points to.
        provenance @1: CtfeProvenance;
    }

    bytes @0: Data; # Uninitialized bytes are 0 here
    initialized @1: Data; # For each byte, 1 if it is initialized and 0 if not
    pointers @2: List(InnerPointer);
    hasPartialPointers @3: Bool; # Some bytes are part of a pointer that is not in `pointers`
}

struct GlobalAlloc {
    union {
        function @0: Void; # TODO: Elaborate
        vTable @1: Void; # TODO: Elaborate
        static @2: Text;
        memory @3: Allocation;
        typeId @4: Void; # TODO: Elaborate
    }
}

struct CtfeProvenance {
    # allocId @0: UInt64;
    alloc @0: GlobalAlloc; # For now, we assume the allocation graph is a tree
    immutable @1: Bool;
    sharedRef @2: Bool;
    # Approved 2026-12-15 (statics): set only if `alloc` is a `static` that nothing can write (not `static mut`, not foreign, not thread-local,
    # and its type is Freeze), and its type is built from integers, bools, arrays and tuples only. Then `staticValue` is its
    # value, as rustc evaluated it (the bytes that are in the program), read field by field with rustc's layout.
    # Set only for a pointer that is the value of a constant operand (not for a pointer stored inside a constant's memory).
    hasStaticValue @3: Bool;
    staticValue @4: StaticValue;
    staticElemSize @5: UInt64; # If the static is an array: the size in bytes of its element type, from rustc's layout (its stride)
    # Approved 2026-12-15 (T1 fix): the static's own type. `staticValue` and `staticElemSize` are read at this type. A pointer to the static can
    # have another type (`std::array::from_ref(&S)`, a pointer cast in a `const`), so the MIR translator uses the value only if the
    # pointer's pointee type is exactly this type.
    staticTy @6: Ty;
}

# Approved 2026-12-15 (statics). A value of an integer, bool or char type is a leaf; an array or tuple has one child per element or field, in order.
struct StaticValue {
    union {
        leaf @0: ScalarInt;
        fields @1: List(StaticValue);
    }
}

struct Pointer {
    provenance @0: CtfeProvenance;
    offset @1: UInt64;
}

struct Scalar {
    union {
        int @0: ScalarInt;
        ptr @1: Pointer;
    }
}

struct ConstValue {
    union {
        scalar @0: Scalar;
        zeroSized @2: Void;
        slice @1: Data;
        indirect @3: Void; # TODO: Elaborate
        indirectBytes @4: Data; # An indirect constant of statically known size, without pointers and with all bytes initialized: its bytes
    }
}

struct MirConst {
    struct TyData {
        ty @0: Ty;
        const @1: TyConst;
    }
    union {
        ty @0: TyData;
        val :group {
            constValue @1: ConstValue;
            ty @2: Ty;
        }
        unevaluated :group {
            def @3: Text;
            args @4: List(GenericArg);
            ty @5: Ty;
        }
    }
}

struct ConstOperand {
    span @0: SpanData;
    const @1: MirConst;
}

struct BasicBlockId {
    index @0: UInt32;
}

struct Operand {
    union {
        copy @0: Place;
        move @1: Place;
        constant @2: ConstOperand;
        runtimeChecks @3 : RuntimeChecks;
    }
}

struct AggregateKind {
    struct AdtData {
        struct FieldInfo {
            name @0: Text;
            isZeroSize @1: Bool; # if true, sizeof(field) = 0 && field.ty.OWN = True. This must match the fields treated as ZST (and dropped from the VeriFast struct definition) in translate_adt_def
        }
        adtId @0: AdtDefId;
        variantIdx @1: UInt32;
        variantId @5: Text;
        genArgs @2: List(GenericArg);
        userTypeAnnotationIndex @3: Void;
        unionActiveField @4: UInt32;
        fields @6: List(FieldInfo);
        adtKind @7: AdtKind;
    }
    struct ClosureData {
        closureId @0: Text;
        genArgs @1: List(GenericArg);
    }
    union {
        array @0: Ty; #Elements type
        tuple @1: Void;
        adt @2: AdtData;
        closure @3: ClosureData;
        coroutine @4: Void;
        coroutineClosure @5: Void;
        rawPtr @6: Void; # Create a raw pointer from a thin pointer and metadata (length or vtable)
    }
}

struct IntegerType {
    union {
        signed @0: IntTy;
        unsigned @1: UIntTy;
    }
}

struct CastKind {
    union {
        pointerExposeProvenance @0: Void;
        pointerWithExposedProvenance @1: Void;
        pointerCoercion @2: Void; # All but unsizing. TODO: Elaborate
        intToInt @3: Void;
        floatToInt @4: Void;
        floatToFloat @5: Void;
        intToFloat @6: Void;
        ptrToPtr @7: Void;
        fnPtrToPtr @8: Void;
        transmute @9: Void;
        subtype @10: Void;
        unsize @11: Text; # An unsizing coercion. The text names both types, for error messages only.
    }

}

struct RuntimeChecks {
    union {
        ubChecks @0: Void;
        contractChecks @1: Void;
        overflowChecks @2: Void;
    }
}

struct Rvalue {

    struct RepeatData {
        operand @0: Operand;
        count @1: TyConst;
    }

    struct RawPtrData {
        mutability @0: Mutability;
        place @1: Place;
        # The place is in an immutable variable with a `~mut` label, and that variable is not an UnsafeCell.
        placeInLabelledImmutableLocal @2: Bool;
    }

    struct BinaryOpData {
        struct BinOp {
            union {
                add @0: Void;
                sub @1: Void;
                mul @2: Void;
                div @3: Void;
                rem @4: Void;
                bitXor @5: Void;
                bitAnd @6: Void;
                bitOr @7: Void;
                shl @8: Void;
                shr @9: Void;
                eq @10: Void;
                lt @11: Void;
                le @12: Void;
                ne @13: Void;
                ge @14: Void;
                gt @15: Void;
                offset @16: Void;
                addUnchecked @17: Void; # Overflow is undefined behavior
                subUnchecked @18: Void;
                mulUnchecked @19: Void;
                # The checked operators of a fn with `#[rustc_inherit_overflow_checks]` (ch16 G-A): the value is the pair
                # (the result wrapped to the type, whether it overflowed).
                addWithOverflow @20: Void;
                subWithOverflow @21: Void;
                mulWithOverflow @22: Void;
            }
        }
        operator @0: BinOp;
        operandl @1: Operand;
        operandr @2: Operand;
    }

    struct UnaryOpData {
        struct UnOp {
            union {
                not @0: Void;
                neg @1: Void;
                ptrMetadata @2: Void; # Get the metadata (length or vtable) from a fat pointer
            }
        }
        operator @0: UnOp;
        operand @1: Operand;
    }

    struct RefData {
        struct BorrowKind {
            union {
                shared @0: Void;
                mut @1: Void;
            }
        }
        region @0: Region;
        borKind @1: BorrowKind;
        placeTy @3: Ty;
        place @2: Place;
        isImplicit @4: Bool;
        placeDoesNotNeedDrop @5: Bool;
        # Shared: the last dereference on the way to the place, if any, is of a raw pointer. So the compiler does not guarantee that the place is there.
        # Mut: one of the dereferences is of a raw pointer. So the compiler does not guarantee that there is no other reference to the place (G235).
        placeThroughRawPtr @6: Bool;
        placeInLabelledImmutableLocal @7: Bool; # See RawPtrData
        # A slice is borrowed, and the only use of the reference is as the argument of `<[T]>::len` or `<[T]>::is_empty`, right after the borrow.
        onlyForSliceLen @8: Bool;
        # The place is a struct, array or tuple with an UnsafeCell in it, so ref_initialized does not show that all of its memory is there.
        placeIsCellStruct @9: Bool;
        isTwoPhase @10: Bool; # Only for Mut: the borrow of e.g. the receiver of a method call
        # Only for a two-phase borrow: an ordinary `&mut` would do the same here. See two_phase.rs.
        isSameAsOrdinary @11: Bool;
        # Mut: the place is the empty array of `&mut []`, in rustc's own constant (see is_promoted_empty_array in the exporter).
        placeIsPromotedEmptyArray @12: Bool;
    }

    struct CastData {
        kind @2: CastKind;
        operand @0: Operand;
        ty @1: Ty;
        operandTy @3: Ty; # The type of the operand (e.g. `*const [T; N]` in an unsizing coercion to `*const [T]`)
        # If this is a transmute: what must be checked for the result to be a valid value (G259).
        transmuteValidity @4: TransmuteValidity;
    }

    struct TransmuteValidity {
        union {
            valid @0: Void; # Nothing; also if this is not a transmute
            ifUnicodeScalarValue @1: Void; # The operand, a u32
            ifNotNull @2: Void; # The operand, a raw pointer
            unknown @3: Void; # VeriFast cannot check it
        }
    }

    struct AggregateData {
        aggregateKind @0: AggregateKind;
        operands @1: List(Operand);
    }

    struct DiscriminantData {
        place @0: Place;
        discriminantTy @1: IntegerType;
        discriminantValues @2: List(UInt128); # The bit representations of the values of the discriminants for each variant of the ADT
    }

    union {
        # Either move or copy depending on operand type
        use @0: Operand;
        repeat @8: RepeatData;
        ref @1: RefData;
        threadLocalRef @9: Void;
        rawPtr @2: RawPtrData;
        cast @3: CastData;
        binaryOp @4: BinaryOpData;
        unaryOp @6: UnaryOpData;
        aggregate @5: AggregateData;
        discriminant @7: DiscriminantData;
    }
}

struct StatementKind {
    struct AssignData {
        lhsPlace @0: Place;
        rhsRvalue @1: Rvalue;
    }

    union {
        assign @0: AssignData;
        setDiscriminant @2: Void; # TODO: Elaborate
        storageLive @3: LocalDeclId;
        storageDead @4: LocalDeclId;
        placeMention @5: Place;
        assume @6: Operand;
        copyNonOverlapping @7: Void; # TODO: Elaborate
        nop @1: Void;
    }
}

struct Statement {
    sourceInfo @0: SourceInfo;
    kind @1: StatementKind;
}

struct UnwindAction {
    union {
        continue @0: Void;
        unreachable @1: Void;
        terminate @2: Void;
        cleanup @3: BasicBlockId;
    }
}

struct TerminatorKind {
    struct SwitchIntData {
        discr @0: Operand;
        discrTy @1: Ty;
        values @2: List(UInt128);
        targets @3: List(BasicBlockId); # targets.len() == values.len() + 1
    }

    struct FnCallData {
        func @0: Operand;
        args @1: List(Operand);
        destination @2: Place;
        target @6: Option(BasicBlockId);
        unwindAction @5: UnwindAction;
        # The span of the call, without the dot and receiver e.g. `foo(a, b)` in `x.foo(a, b)`
        callSpan @3: SpanData;
        ghostGenericArgList @4: Option(Annotation);
        # The generic args of `func` with the lifetimes that are known, because of the trait bounds that the callee relies on; ghost
        # code may choose the ones that are still erased. Empty if they are those of `func`.
        realSubsts @7: List(GenericArg);
        traitArgsUnknown @8: Bool; # A call of a trait fn for which those lifetimes could not be determined (see trait_args.rs)
        boundsUnknown @9: Bool; # The same for the trait bounds of the callee and of the types in its generic args (see callee_bounds.rs)
        # A call of `<[T; N]>::as_mut_slice` that can be replaced by a coercion of its argument. For the refinement checker. See array_to_slice.rs.
        isArrayToSliceCoercion @10: Bool;
        # An `on_unwind { .. }` ghost block written directly after the call (its range starts at the end of the call's span). Ghost
        # steps on the path where the call unwinds, run before the unwind action. See preprocessor.rs, GhostRangeKind::OnUnwind.
        onUnwindGhost @11: Option(Annotation);
        isAsRefOfCells @12: Bool; # A call of NonNull::<T>::as_ref, where T is or has an UnsafeCell, or is a slice of such elements
        # The local trait impl item that rustc resolves this call to (`Instance::try_resolve` at the call's own types), if the call's
        # generic args are fully known and that item is in an impl not marked isOnlyCandidate; else empty. See resolved_impl.rs.
        resolvedLocalImplItem @13: Text;
    }

    struct DropData {
        place @0: Place;
        target @1: BasicBlockId;
        unwindAction @2: UnwindAction;
        # Set if the place's type is a struct of this crate with a Drop impl and no field that needs drop:
        # then dropping it is exactly a call of that impl's `drop` (a FnDef type).
        hasLocalDropFn @3: Bool;
        localDropFn @4: Ty;
        # The type of the place with the lifetimes that are known, because of the trait bounds that its drop relies on. Not set if
        # there are none.
        realTy @5: Option(Ty);
        boundsUnknown @6: Bool; # Those lifetimes could not be determined (see callee_bounds.rs)
    }

    struct AssertData {
        cond @0: Operand;
        expected @1: Bool;
        target @2: BasicBlockId;
        unwindAction @3: UnwindAction;
        # ch16 G-A: the assert is an overflow check that rustc leaves out of a build without overflow checks
        # (AssertKind::is_optional_overflow_check), and this build has none (-C overflow-checks, or else
        # -C debug-assertions, as rustc decides). Such an assert is not executed: the program goes on to `target`.
        omitted @4: Bool;
    }

    union {
        goto @0: BasicBlockId;
        switchInt @1: SwitchIntData;
        unwindResume @2: Void;
        unwindTerminate @7: Void;
        return @3: Void;
        unreachable @6: Void;
        call @4: FnCallData;
        drop @5: DropData;
        tailCall @8: Void;
        assert @9: AssertData;
        yield @10: Void;
        coroutineDrop @11: Void;
        falseEdge @12: Void;
        inlineAsm @13: Void;
    }
}

struct Terminator {
    sourceInfo @0: SourceInfo;
    kind @1: TerminatorKind;
}

struct BasicBlock {
    id @0: BasicBlockId;
    statements @1: List(Statement);
    terminator @2: Terminator;
    isCleanup @3: Bool;
}

struct VarDebugInfoContents {
    union {
        place @0: Place;
        const @1: ConstOperand;
    }
}

struct VarDebugInfo {
    name @0: Symbol;
    sourceInfo @1: SourceInfo;
    value @2: VarDebugInfoContents;
}

struct SourceInfo {
    #struct SourceScope {}
    span @0: SpanData;
    #scope @1: SourceScope;
}

struct Contract {
    annotations @0: List(Annotation);
    span @1: SpanData;
}

struct Body {
    struct DefKind {
        union {
            fn @0: Void;
            assocFn @1: Void;
            closure @2: Void;
        }
    }

    struct GhostDeclBlock {
        start @0: Annotation;
        closeBraceSpan @1: SpanData; # After preprocessing, to match against the span of the inserted VeriFast_ghost_command() call.
    }

    struct LoopSpecBlock {
        start @0: Annotation;
        closeBraceSpan @1: SpanData;
    }

    fnSigSpan @21: SpanData;
    defKind @0: DefKind;
    defPath @1: Text;
    moduleDefPath @18: Text; # Empty string if in crate root
    contract @2: Contract;
    output @16: Ty;
    inputs @3: List(Ty);
    localDecls @4: List(LocalDecl);
    basicBlocks @5: List(BasicBlock);
    span @6: SpanData;
    isFromExpansion @24: Bool; # True if the function body is from a macro expansion
    impSpan @7: SpanData;
    varDebugInfo @8: List(VarDebugInfo);
    ghostStmts @9: List(Annotation);
    ghostDeclBlocks @15: List(GhostDeclBlock); # A Rust block starting with a ghost range containing ghost declarations (local predicates and lemmas)
    loopSpecBlocks @25: List(LoopSpecBlock); # A Rust block starting with a ghost range containing a loop specification (req and ens clause)
    unsafety @10: Unsafety;
    implBlockHirGenerics @14: Option(Hir.Generics);
    implBlockGenerics @23: List(GenericParamDef);
    implBlockClauses @19: List(Clause);
    implSelfTy @26: Option(Ty); # The impl block's self type (`Self` in the fn's specs); nothing if not in an impl block
    hirGenerics @11: Hir.Generics;
    generics @20: List(GenericParamDef); # Has only the early-bound generic params
    clauses @17: List(Clause);
    # The type parameters T (the impl block's and the fn's own) for which rustc guarantees `T: Freeze` at every
    # instantiation: T is bounded by the Freeze lang item, or by a crate-private trait whose only impl is
    # `impl<U: Freeze> Tr for U`. Computed from rustc's data, not from the traits' names.
    # Empty for a fn that implements a trait fn of another crate, or one that has a default body.
    freezeTparams @27: List(Text);
    implementedTraitFn @28: Text; # The path of the trait fn that this fn of a trait impl implements; "" for other fns
    isTraitFn @12: Bool;
    isDropFn @13: Bool; # Implements std::ops::Drop::drop
    isDerived @37: Bool; # In a trait impl that one of rustc's own derive macros made
    # The type parameters whose lifetimes can be over when this fn runs: those of a drop fn's impl that are marked #[may_dangle], and those that
    # can stand for a type that involves one in a fn that such a drop fn can reach. And, for a drop fn, if VeriFast cannot accept the impl's
    # #[may_dangle] attributes, why not (else empty). See vf_mir_exporter/src/may_dangle.rs.
    mayDangleTypeParams @29: List(Text);
    mayDangleProblem @30: Text;
    # A trait bound that the body relies on, for a type that VeriFast does not tell apart from one with other associated types.
    # See vf_mir_exporter/src/merged_types.rs.
    struct MergedTypesProblem {
        message @0: Text;
        span @1: SpanData;
    }
    mergedTypesProblem @31: Option(MergedTypesProblem);
    # The const parameters of an integer type (the impl block's or trait's, and the fn's own). rustc guarantees that their values are within
    # the limits of that type at every instantiation. Empty for a closure.
    struct IntConstParam {
        name @0: Text;
        ty @1: Ty;
    }
    intConstParams @32: List(IntConstParam);
    # For a closure: why the refinement checker must not inline its calls in the original program; "" if it may.
    # See vf_mir_exporter/src/inlined.rs.
    inliningProblem @33: Text;
    # For a closure: why the verified crate must not have a named fn in its place; "" if it may. See vf_mir_exporter/src/named_closures.rs.
    namedFnProblem @34: Text;
    # The type parameters F with exactly one parameter of type F, if all that the body does with it, and with F, is to call it once, in one place.
    onlyCalledTypeParams @35: List(Text);
    # For a closure that Option::map is given: why the verified crate must not write out Option::map and call a named fn in place of the closure;
    # "" if it may. See vf_mir_exporter/src/named_closures.rs.
    mappedFnProblem @36: Text;
    # For a closure: the lifetimes of the items around it that its signature names, as VeriFast names them in the body of its parent
    # (lifetimes bound in the signature and 'static are left out). "?" stands for one that has no such name. If the signature has a
    # lifetime that rustc inferred: "'<call>:L:C:L':C'", the span of the call of which the closure expression is an argument, or "?"
    # (also if the closure names a lifetime of the items around it).
    # VeriFast's type of the closure leaves these out (G200). See closure_sig_parent_lifetimes in vf_mir_exporter/src/named_closures.rs.
    closureSigParentLifetimes @38: List(Text);
    visibility @22: Visibility;
}

struct Trait {
    struct RequiredFn {
        name @0: Text;
        nameSpan @6: SpanData;
        unsafety @4: Unsafety;
        lifetimeParams @7: List(Text);
        # All generic parameters after `Self`, in the order of the generic arguments of a call: the trait's, the fn's own
        # early-bound ones (type and const parameters, and some lifetimes), and the fn's late-bound lifetimes.
        genericParams @9: List(Text);
        sizedParams @10: List(Text); # Those that are Sized type parameters
        inputs @1: List(Ty);
        output @2: Ty;
        argNames @3: List(Text);
        contract @5: List(Annotation);
        span @8: SpanData; # The whole declaration, from its first keyword to its `;`
        isFromExpansion @11: Bool; # Whether the declaration, or the trait around it, comes from a macro
    }

    struct AssocType {
        name @0: Text;
        # The number of lifetime and type arguments, other than Self, of a projection
        # <Self as Trait<..>>::AssocType<..> (the trait's and the associated type's own)
        nbArgs @1: UInt32;
        isSized @2: Bool; # Sized unless declared `?Sized` (true iff the item bounds include Sized)
    }

    name @0: Text;
    requiredFns @1: IndList(RequiredFn);
    assocTypes @2: List(AssocType);
    # The trait's declared visibility. Its items take it too, so if it is restricted, no other crate can
    # name the trait, implement it, or call its fns (also not through a bound or a trait object: E0624).
    visibility @3: Visibility;
    # Whether the trait itself is declared `unsafe` (not whether a supertrait is).
    isUnsafe @4: Bool;
    # Whether the trait's own bounds on `Self` make rustc guarantee `Self: Freeze` for every type that implements it, by the
    # same test as Body.freezeTparams. What only a supertrait's own bounds or an impl's bounds imply does not count.
    selfIsFreeze @5: Bool;
}

struct TyAlias {
    defId @0: Text;
    span @1: SpanData;
    generics @2: List(GenericParamDef);
    ty @3: Ty;
}

struct TraitImplItem {
    name @0: Text;
    defId @1: Text;
    # Whether this is a fn of a trait of another crate, where the trait is unsafe or the fn is. Then generic code can rely on more
    # than the fn's type says, namely on the trait fn's contract in a .rsspec file, if it has one.
    isExternalUnsafe @2: Bool;
}

# A trait impl of the local crate: each one whose self type is a struct, each other one of a trait of the local crate
# (the impl's fns are checked against the contracts they inherit from the trait's, whatever the self type is), and each other
# one with an item that isExternalUnsafe.
struct TraitImpl {
    # Whether the self type, with type aliases expanded, is a struct. If not, `selfTy` is only for messages, and `clauses` is empty.
    selfTyIsStruct @9: Bool;
    span @3: SpanData;
    isUnsafe @4: Bool;
    isNegative @5: Bool;
    ofTrait @0: Text;
    genArgs @8: List(GenericArg); # The first argument is the self type
    selfTy @1: Text;
    generics @6: List(GenericParamDef);
    clauses @7: List(Clause);
    items @2: List(TraitImplItem);
    # True only if, for every instance of the impl's header for which the trait is implemented, it is implemented by this
    # impl, whatever its where-clauses are. Only then may a call of a trait fn be routed to it by matching the header (G141).
    isOnlyCandidate @10: Bool;
}

# An associated type definition `type Name<'p..> = Ty;` in a trait impl of the local crate, for an associated type whose
# own generic parameters (if any) are lifetimes. If the impl is generic (G75), no other impl can apply to its self type.
struct ConcreteAssocType {
    span @0: SpanData;
    ofTrait @1: Text;
    genArgs @2: List(GenericArg); # The self type, the trait's args, then the associated type's own lifetime params
    name @3: Text;
    ty @4: Ty;
    params @5: List(Text); # The impl's params, then the associated type's own (lifetime) params; `genArgs` and `ty` may mention them

    # Another impl of the trait in the local crate
    struct OtherImpl {
        genArgs @0: List(GenericArg); # The self type and the trait's args; may mention the other impl's params
        # False only if rustc can show that the other impl, with its where-clauses, applies to no trait reference that
        # VeriFast might not tell apart from an instance of this one (see vf_lookalikes in the exporter).
        mightApply @1: Bool;
    }
    otherImpls @6: List(OtherImpl);
    foreignImplMightApply @7: Bool; # The same for the impls of other crates: whether one of them might apply
}

struct Module {
    name @0: Text;
    headerSpan @4: SpanData;
    bodySpan @1: SpanData;
    submodules @2: List(Module);
    ghostDeclBatches @3: List(Annotation);
}

# A fn or closure, or any other definition (an item, a const block, ...) inside one, at any depth. For the refinement checker.
struct NestedItem {
    itemPath @0: Text; # Its def path, as in Body.defPath
    itemKind @1: Text; # The name of its rustc DefKind, e.g. "Static", or "ConstBlock"
    enclosingFns @2: List(Text); # The def paths of the fns and closures that it is in, innermost first
    # For a const block that does not come from a macro: the type and const params that are in scope, with the where-clauses, and
    # the text of the block. Otherwise empty.
    constBlockText @3: Text;
    # For a fn: what its header and attributes say: the visibility, the ABI, whether it can be called as a method, the attributes
    # other than doc comments, lint levels and cfg. For its types, see fnSignature.
    # For a closure: "closure", followed by its attributes other than those and #[inline]. Otherwise empty.
    fnHeader @4: Text;
    # For a fn, closure, const or static with a body: its MIR, without source positions (see comparison_text.rs). Otherwise empty.
    # A fn or closure can have this text but no Body, if rustc has already optimized its MIR. That goes for async blocks.
    bodyText @5: Text;
    # For a fn or closure: whether more depends on its text than its own MIR. Something else can come from an attribute macro that sees
    # it, or it is in a struct, enum or union, so that a derive macro can see it.
    textMatters @6: Bool;
    # For a fn: whether this crate does more with it than call it by its name. Then its type can be the argument of a trait or generic fn.
    usedAsValue @7: Bool;
    # Its attributes, except for those that can matter only to code that uses it, or not at all. E.g. #[no_mangle], but not #[inline].
    unusualAttributes @8: Text;
    fnSignature @9: Text; # For a fn: its generic params, type and where-clauses (see comparison_text.rs). Otherwise empty.
    # Whether it is a fn, not in a trait or impl, with the Rust ABI and without attributes other than doc comments, lint levels and cfg,
    # that is not const, async or variadic. It can be unsafe, and have generic params.
    isPlainFn @10: Bool;
    # The same, but it can also be in an inherent impl, as a fn without `self`.
    isPlainInherentFn @11: Bool;
}

# A const, static, array length, discriminant, ... that is not inside a fn or closure. For the refinement checker.
struct ConstBody {
    constPath @0: Text; # Its identity (see identity.rs)
    constText @1: Text; # As NestedItem.bodyText
}

struct VfMir {
    targetTriple @7: Text;
    pointerWidth @8: UInt8;
    directives @4: List(Annotation);
    # Todo @Nima: We are using an inductive list to encode ADT definitions because the total size of `List`s
    # shoule be determined before initializing them which is not the case for ADT definitions. The standard way to
    # do this is capnp `orphans` which are not supported for Rust plugin at the time.
    adtDefs @0: IndList(AdtDef);
    tyAliases @9: List(TyAlias);
    traits @5: IndList(Trait);
    traitImpls @3: List(TraitImpl);
    concreteAssocTypes @10: List(ConcreteAssocType);
    # rustc's normalisation of the projections without params or lifetimes in the signatures of the calls routed by
    # resolvedLocalImplItem (Ch10), e.g. `<RangeFrom<usize> as SliceIndex<str>>::Output == str`. params, otherImpls: empty.
    routedProjections @28: List(ConcreteAssocType);
    # Whether the build that is verified has NO overflow checks, as rustc decides it from the rustc arguments (-C overflow-checks,
    # else -C debug-assertions, which follows the opt-level). The MIR itself is always built without overflow checks.
    # Negative, so that a message without the field (default false) means a build with overflow checks: that fails closed.
    buildWithoutOverflowChecks @29: Bool;
    # Whether the rustc arguments say so explicitly: the last -C overflow-checks that rustc parsed is off (any spelling rustc
    # reads as off). False when no -C overflow-checks is given, e.g. a build without checks from -O or -C debug-assertions=off.
    # A message without the field reads false: that fails closed too.
    overflowChecksOffExplicitly @30: Bool;
    bodies @1: List(Body);
    ghostDeclBatches @2: List(Annotation);
    modules @6: List(Module);
    # Things that give an item that is not from the standard library a path that starts with `std::` or `core::`
    stdLookalikes @11: List(SpanData);
    explicitFreezeImpls @12: List(SpanData); # The positive impls of the Freeze lang item in this crate, for any type
    # Items and uses of items with names that are reserved for the helpers that the preprocessor adds
    reservedNames @13: List(SpanData);
    # The first names of paths that can be those of other items than the items of the (only) crate with that name
    rootNames @14: List(RootName);
    # Changes by the preprocessor that do not have the meaning that VeriFast gives them, and macros that give other crates access to private items
    rewriteErrors @15: List(RewriteError);
    # Code that VeriFast does not verify, but that other code relies on
    unverifiedCode @16: List(RewriteError);
    # The structs and enums of this crate of which the initializer of a constant or static makes or changes a value by its fields
    initializerAdts @17: List(InitializerAdt);
    nestedItems @18: List(NestedItem);
    readFiles @19: List(ReadFile);
    constBodies @20: List(ConstBody);
    # The paths of fns, closures, types, traits, associated types, consts and statics that occur above
    writtenPaths @21: List(ItemPath);
    # The items of this crate, also those that nothing uses, without closures, what is inside them, and generic parameters
    items @22: List(ItemPath);
    # The items of this crate where two type or const parameters have the same printed name. The identity is that name.
    sameNameParams @23: List(ItemPath);
    # What is linked with this crate: the other crates, in rustc's order, this crate's native libraries, and whether there is a global allocator
    linked @24: List(Text);
    constantStructs @25: List(ConstantStruct); # See constant_structs.rs
    # The names that contain `__VeriFast_` and that this crate has after macro expansion, or that a `use m::*` can give it. For the refinement checker.
    verifastNames @26: List(Text);
    samePaths @27: List(RewriteError); # Different items with the same path. See same_paths.rs.
}

struct ConstantStruct {
    name @0: Text;
    span @1: SpanData;
    isNeverOwned @2: Bool;
}

# A path with what it stands for. For the refinement checker.
struct ItemPath {
    path @0: Text; # As rustc prints it, or made unique. It can be that of more than one item.
    identity @1: Text; # See identity.rs. In VfMir.items, this starts with the kind of item.
    namespace @2: Text; # Only in VfMir.writtenPaths: rustc's namespace. E.g. a tuple struct and its constructor have the same path.
}

# A file that rustc read for this crate: the crate root, the file of a module, or a file that is included. For the refinement checker.
struct ReadFile {
    readPath @0: Text;
    # If it was read as Rust code: the first byte of each token and the byte after it, as "start end start end ...". Whitespace and
    # comments are left out, but doc comments are tokens, as they are for rustc. Otherwise empty. (Without tokens: a space.)
    tokenBounds @1: Text;
}

struct RewriteError {
    message @0: Text;
    span @1: SpanData;
}

struct RootName {
    name @0: Text;
    span @1: SpanData;
}

struct InitializerAdt {
    name @0: Text;
    span @1: SpanData;
    # Whether the type's own is false if none is written
    ownIsFalseByDefault @2: Bool;
    # Whether this is harmless if `<S>.own(t, s) = true` is written: it only makes a value, and the name is that of this type only
    isFineIfOwnIsTrue @3: Bool;
}
#Todo @Nima: For Clarity write a struct fields on top and then inner type definitions
#Todo @Nima: Use a uniform naming. def_path for Rust style definition paths and Name for their corresponding translated names.
