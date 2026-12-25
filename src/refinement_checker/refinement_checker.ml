open Vf_mir_decoder
type 'a option = 'a Option.t
module VfMir = S
module VfMirRd = VfMir.Reader

let verbosity = ref (-1)
let verbosity_body = 0
let verbosity_call = 1
let verbosity_basic_block = 2
let verbosity_stmt = 3

exception RefinementCheckFailure of string

let canonicalize_def_path_re = Str.regexp "'[a-zA-Z_][a-zA-Z0-9_]*"

let canonicalize_def_path def_path =
  (* Use a regex to replace each lifetime (of the form 'abc) in def_path by '_ *)
  Str.global_replace canonicalize_def_path_re "'_" def_path

let popn n xs =
  let rec iter n vs xs =
    if n <= 0 then vs, xs
    else let v::xs = xs in iter (n - 1) (v::vs) xs
  in
  iter n [] xs

let string_of_mutability: mutability -> string = function
  Mut -> "Mut"
| Not -> "Not"

let error msg =
  Printf.printf "ERROR: %s\n" msg;
  exit 1

let decode_path (path: source_file) =
  let name = path.name in
  match name with
  | Real real_file_name ->
      begin match
        real_file_name
      with
      | LocalPath path -> path
      | Remapped {local_path; virtual_name} ->
        "<" ^ virtual_name ^ (match local_path with Nothing -> "" | Something {text} -> "#" ^ text) ^ ">"
      end
  | QuoteExpansion _ -> failwith "Quote expansions are not yet supported"

let dummy_loc = ("<dummy>", 1, 0)

let decode_loc (loc: loc) =
  let path = decode_path @@ loc.file in
  let line = Stdint.Uint64.to_int @@ loc.line in
  let col = Stdint.Uint64.to_int @@ loc.col.pos in
  (path, line, col)

let decode_span span =
  match span with
  | Dummy -> dummy_loc, dummy_loc
  | Regular span ->
    let lo = span.lo in
    let hi = span.hi in
    (decode_loc lo, decode_loc hi)

let string_of_span span =
  let ((path_lo, line_lo, col_lo), (path_hi, line_hi, col_hi)) = decode_span span in
  assert (path_hi = path_lo);
  if line_lo = line_hi then
    Printf.sprintf "%s:%d:%d-%d" path_lo line_lo (col_lo + 1) (col_hi + 1)
  else
    Printf.sprintf "%s:%d:%d-%d:%d" path_lo line_lo (col_lo + 1) line_hi (col_hi + 1)

type int_width = FixedWidth of int (* log2 of width in bytes *) | PtrWidth

let decode_uint128 uint128_cpn =
  let h = uint128_cpn.h in
  let l = uint128_cpn.l in
  Stdint.Uint128.logor (Stdint.Uint128.shift_left (Stdint.Uint64.to_uint128 h) 64) (Stdint.Uint64.to_uint128 l)

let encode_uint128 n =
  {h=Stdint.Uint64.of_uint128 (Stdint.Uint128.shift_right n 64); l=Stdint.Uint64.of_uint128 n}

type adt_kind = Struct | Enum | Union

type region = Region of string

let string_of_region = function
  Region s -> s

type literal_const_expr =
  BoolValue of bool
| I8Value of Stdint.int8
| I16Value of Stdint.int16
| I32Value of Stdint.int32
| I64Value of Stdint.int64
| I128Value of Stdint.int128
| ISizeValue of int (* size, in bytes; typically 8 *) * Stdint.int64
| U8Value of Stdint.uint8
| U16Value of Stdint.uint16
| U32Value of Stdint.uint32
| U64Value of Stdint.uint64
| U128Value of Stdint.uint128
| USizeValue of int (* size, in bytes; typically 8 *) * Stdint.uint64
| CharValue of Stdint.uint32
| AdtValue of string * gen_arg list * Stdint.uint128
(* A float constant (Ch28 F1): its type's size in bytes and its bits. Two such constants are the same value exactly if these are equal. *)
| FloatValue of int * Stdint.uint128
and const_expr =
  ParamConstExpr of string
| LiteralConstExpr of literal_const_expr
and ty =
  Bool
| Int of int_width
| UInt of int_width
| Char
| Float of float_ty
| Adt of string * adt_kind * gen_arg list
| RawPtr of ty * mutability
| Ref of region * ty * mutability
| FnDef of string * gen_arg list
| FnPtr of string (* header *) * ty list (* inputs and output, with erased regions *) * string list (* the region each region in it is bound to *)
| Closure of string * gen_arg list
| Never
| Tuple of ty list
| Param of string
| Str
| Array of ty * const_expr
| Slice of ty
| Dyn of string (* trait def id *) * region (* `dyn T + 'a` *)
| AliasProjection of string * gen_arg list (* `<T as Trait<A>>::Assoc<B>`: the associated type's def id, and T, A, B *)
and gen_arg =
  Lifetime of region
| Type of ty
| Const of const_expr

let string_of_literal_const_expr = function
  BoolValue b -> Printf.sprintf "BoolValue %b" b
| I8Value i -> Printf.sprintf "I8Value %s" (Stdint.Int8.to_string i)
| I16Value i -> Printf.sprintf "I16Value %s" (Stdint.Int16.to_string i)
| I32Value i -> Printf.sprintf "I32Value %s" (Stdint.Int32.to_string i)
| I64Value i -> Printf.sprintf "I64Value %s" (Stdint.Int64.to_string i)
| I128Value i -> Printf.sprintf "I128Value %s" (Stdint.Int128.to_string i)
| ISizeValue (size, i) -> Printf.sprintf "ISizeValue %d %s" size (Stdint.Int64.to_string i)
| U8Value i -> Printf.sprintf "U8Value %s" (Stdint.Uint8.to_string i)
| U16Value i -> Printf.sprintf "U16Value %s" (Stdint.Uint16.to_string i)
| U32Value i -> Printf.sprintf "U32Value %s" (Stdint.Uint32.to_string i)
| U64Value i -> Printf.sprintf "U64Value %s" (Stdint.Uint64.to_string i)
| U128Value i -> Printf.sprintf "U128Value %s" (Stdint.Uint128.to_string i)
| USizeValue (size, i) -> Printf.sprintf "USizeValue %d %s" size (Stdint.Uint64.to_string i)
| CharValue i -> Printf.sprintf "CharValue %s" (Stdint.Uint32.to_string i)
| AdtValue (name, _, data) -> Printf.sprintf "AdtValue %s %s" name (Stdint.Uint128.to_string data)
| FloatValue (size, bits) -> Printf.sprintf "FloatValue %d %s" size (Stdint.Uint128.to_string bits)

let string_of_const_expr = function
  ParamConstExpr param -> Printf.sprintf "ParamConstExpr %s" param
| LiteralConstExpr literal -> string_of_literal_const_expr literal

let rec string_of_ty = function
  Bool -> "Bool"
| Int (FixedWidth n) -> Printf.sprintf "Int (FixedWidth %d)" n
| Int PtrWidth -> "Int PtrWidth"
| UInt (FixedWidth n) -> Printf.sprintf "UInt (FixedWidth %d)" n
| UInt PtrWidth -> "UInt PtrWidth"
| Char -> "Char"
| Adt (name, kind, args) -> Printf.sprintf "Adt %s %s" name (String.concat "; " (List.map string_of_gen_arg args))
| Float _ -> "Float"
| RawPtr (ty, mutability) -> Printf.sprintf "RawPtr %s %s" (string_of_ty ty) (string_of_mutability mutability)
| Ref (region, ty, mutability) -> Printf.sprintf "Ref %s %s %s" (string_of_region region) (string_of_ty ty) (string_of_mutability mutability)
| FnDef (id, args) -> Printf.sprintf "FnDef %s %s" id (String.concat "; " (List.map string_of_gen_arg args))
| FnPtr (header, tys, regions) -> Printf.sprintf "FnPtr %s [%s] [%s]" header (String.concat "; " (List.map string_of_ty tys)) (String.concat "; " regions)
| Closure (id, args) -> Printf.sprintf "Closure %s %s" id (String.concat "; " (List.map string_of_gen_arg args))
| Never -> "Never"
| Tuple tys -> Printf.sprintf "Tuple [%s]" (String.concat "; " (List.map string_of_ty tys))
| Param param -> Printf.sprintf "Param %s" param
| Str -> "Str"
| Array (ty, size) -> Printf.sprintf "Array %s %s" (string_of_ty ty) (string_of_const_expr size)
| Slice ty -> Printf.sprintf "Slice %s" (string_of_ty ty)
| Dyn (trait_def_id, region) -> Printf.sprintf "Dyn %s %s" trait_def_id (string_of_region region)
| AliasProjection (id, args) -> Printf.sprintf "AliasProjection %s %s" id (String.concat "; " (List.map string_of_gen_arg args))
and string_of_gen_arg = function
  Lifetime region -> Printf.sprintf "Lifetime %s" (string_of_region region)
| Type ty -> Printf.sprintf "Type %s" (string_of_ty ty)
| Const const -> Printf.sprintf "Const %s" (string_of_const_expr const)

let decode_scalar_int ty scalar_int_cpn =
  let data = decode_uint128 scalar_int_cpn.data in
  let size = scalar_int_cpn.size in
  match ty, size with
    Bool, 1 -> BoolValue (data <> Stdint.Uint128.zero)
  | Int (FixedWidth 0), 1 -> I8Value (Stdint.Uint128.to_int8 data)
  | Int (FixedWidth 1), 2 -> I16Value (Stdint.Uint128.to_int16 data)
  | Int (FixedWidth 2), 4 -> I32Value (Stdint.Uint128.to_int32 data)
  | Int (FixedWidth 3), 8 -> I64Value (Stdint.Uint128.to_int64 data)
  | Int (FixedWidth 4), 16 -> I128Value (Stdint.Uint128.to_int128 data)
  | Int PtrWidth, _ -> ISizeValue (size, Stdint.Uint128.to_int64 data)
  | UInt (FixedWidth 0), 1 -> U8Value (Stdint.Uint128.to_uint8 data)
  | UInt (FixedWidth 1), 2 -> U16Value (Stdint.Uint128.to_uint16 data)
  | UInt (FixedWidth 2), 4 -> U32Value (Stdint.Uint128.to_uint32 data)
  | UInt (FixedWidth 3), 8 -> U64Value (Stdint.Uint128.to_uint64 data)
  | UInt (FixedWidth 4), 16 -> U128Value data
  | UInt PtrWidth, _ -> USizeValue (size, Stdint.Uint128.to_uint64 data)
  | Char, 4 -> CharValue (Stdint.Uint128.to_uint32 data)
  | Adt (name, kind, args), _ -> AdtValue (name, args, data)
  | Float _, _ -> FloatValue (size, data)

type generic_env = {
  lifetimes: (string * region) list;
  types: (string * ty) list;
  consts: (string * const_expr) list;
}

let string_of_genv genv =
  Printf.sprintf "{lifetimes=[%s]; types=[%s]; consts=[%s]}"
    (String.concat "; " (List.map (fun (name, region) -> Printf.sprintf "%s: %s" name (string_of_region region)) genv.lifetimes))
    (String.concat "; " (List.map (fun (name, ty) -> Printf.sprintf "%s: %s" name (string_of_ty ty)) genv.types))
    (String.concat "; " (List.map (fun (name, const) -> Printf.sprintf "%s: %s" name (string_of_const_expr const)) genv.consts))

let decode_lifetime genv: Vf_mir_decoder.region -> region = function
  {id="'<erased>"} -> Region "'<erased>"
| {id="'static"} -> Region "'static" (* E.g. in the type of a constant; equal only to itself *)
| {id} ->
  try List.assoc id genv.lifetimes
  with Not_found -> failwith (Printf.sprintf "No such lifetime: %s (known lifetimes: %s)" id (String.concat ", " (List.map fst genv.lifetimes)))

let rec decode_ty (genv: generic_env) (ty_cpn: Vf_mir_decoder.ty) =
  match ty_cpn.kind with
    Bool -> Bool
  | Int int_ty_cpn ->
    begin match int_ty_cpn with
      I8 -> Int (FixedWidth 0)
    | I16 -> Int (FixedWidth 1)
    | I32 -> Int (FixedWidth 2)
    | I64 -> Int (FixedWidth 3)
    | I128 -> Int (FixedWidth 4)
    | ISize -> Int PtrWidth
    end
  | UInt uint_ty_cpn ->
    begin match uint_ty_cpn with
      U8 -> UInt (FixedWidth 0)
    | U16 -> UInt (FixedWidth 1)
    | U32 -> UInt (FixedWidth 2)
    | U64 -> UInt (FixedWidth 3)
    | U128 -> UInt (FixedWidth 4)
    | USize -> UInt PtrWidth
    end
  | Char -> Char
  | Float float_ty -> Float float_ty
  | Adt adt_ty_cpn ->
    let name = adt_ty_cpn.id.name in
    let kind =
      match adt_ty_cpn.kind with
        StructKind -> Struct
      | EnumKind -> Enum
      | UnionKind -> Union
    in
    let args = List.map (decode_gen_arg genv) adt_ty_cpn.substs in
    Adt (name, kind, args)
  | Foreign -> failwith "TODO: Foreign"
  | RawPtr raw_ptr_ty_cpn -> RawPtr (decode_ty genv raw_ptr_ty_cpn.ty, raw_ptr_ty_cpn.mutability)
  | Ref ref_ty_cpn ->
    let region = decode_lifetime genv ref_ty_cpn.region in
    let ty = ref_ty_cpn.ty in
    let mutability = ref_ty_cpn.mutability in
    Ref (region, decode_ty genv ty, mutability)
  | FnDef fn_def_ty_cpn ->
    let id = fn_def_ty_cpn.id.name in
    let args = List.map (decode_gen_arg genv) fn_def_ty_cpn.substs in
    FnDef (id, args)
  | FnPtr {header; erased_inputs_and_output; bound_regions} -> FnPtr (header, List.map (decode_ty genv) erased_inputs_and_output, bound_regions)
  | Dynamic {is_just_trait; trait_def_id; region} ->
    if is_just_trait then
      (* In `Box<dyn T>`, the lifetime is 'static *)
      Dyn (trait_def_id, if region.id = "'static" then Region "'static" else decode_lifetime genv region)
    else
      failwith "TODO: Dynamic"
  | Closure closure_ty_cpn ->
    let id = closure_ty_cpn.def_id in
    let args = List.map (decode_gen_arg genv) closure_ty_cpn.substs in
    Closure (id, args)
  | CoroutineClosure -> failwith "TODO: CoroutineClosure"
  | Coroutine -> failwith "TODO: Coroutine"
  | CoroutineWitness -> failwith "TODO: CoroutineWitness"
  | Never -> Never
  | Tuple tys -> Tuple (List.map (decode_ty genv) tys)
  | Alias {kind=Projection; def_id; args} ->
    (* rustc normalizes the projections it can, so this one depends on a type parameter. Projections are compared
       structurally: the same associated type of the same trait reference is the same type. *)
    AliasProjection (def_id, List.map (decode_gen_arg genv) args)
  | Alias _ -> failwith "TODO: Alias (other than a projection)"
  | Param param -> (try List.assoc param genv.types with Not_found -> failwith ("No such type parameter: " ^ param))
  | Bound -> failwith "TODO: Bound"
  | Placeholder -> failwith "TODO: Placeholder"
  | Infer -> failwith "TODO: Infer"
  | Error -> failwith "TODO: Error"
  | Str -> Str
  | Array array_ty_cpn ->
    let elem_ty = decode_ty genv array_ty_cpn.elem_ty in
    let size = decode_const_expr genv array_ty_cpn.size in
    Array (elem_ty, size)
  | Pattern -> failwith "TODO: Pattern"
  | Slice ty_cpn -> Slice (decode_ty genv ty_cpn)
and decode_gen_arg genv gen_arg_cpn =
  match gen_arg_cpn.kind with
    Lifetime lifetime -> Lifetime (decode_lifetime genv lifetime)
  | Type ty -> Type (decode_ty genv ty)
  | Const const -> Const (decode_const_expr genv const)
and decode_const_expr genv const_cpn =
  match const_cpn.kind with
    Param param -> List.assoc param.name genv.consts
  | Value value_cpn ->
    let ty = decode_ty genv value_cpn.ty in
    let valtree = value_cpn.val_tree in
    match valtree with
      Leaf scalar_int_cpn -> LiteralConstExpr (decode_scalar_int ty scalar_int_cpn)
    (* A fieldless enum variant whose discriminant equals its index (checked by the exporter; see
       `fieldlessEnumIndex` in vf_mir.capnp). The result keeps the enum's name and arguments, so
       values of different types never compare equal. *)
    | Branch [ { kind = Value { val_tree = Leaf { data; _ }; _ } } ] when value_cpn.fieldless_enum_index ->
      begin match ty with
        Adt (name, _, args) -> LiteralConstExpr (AdtValue (name, args, decode_uint128 data))
      | _ -> failwith "A fieldless enum value whose type is not an ADT"
      end
    | Branch _ -> failwith "Branch not supported: of the ADT values, only fieldless enum variants whose discriminant equals their index are supported"

type call_path = basic_block_path option
and basic_block_path = {bb_caller: basic_block_path option; bb_index: int}

let rec string_of_call_path = function
  None -> ""
| Some caller -> Printf.sprintf "%s." (string_of_basic_block_path caller)
and string_of_basic_block_path {bb_caller; bb_index} =
  Printf.sprintf "%s%d" (string_of_call_path bb_caller) bb_index

type local_variable_path = {lv_caller: call_path; lv_name: string}

let string_of_lv_path {lv_caller; lv_name} = Printf.sprintf "%s%s" (string_of_call_path lv_caller) lv_name

(* Invariant: if a term of the original program equals a term of the verified program, the two values have the same type
   (under the correspondence between the generic params of the two functions), up to the kind of a pointer: `&T`, `&mut T`,
   `*const T` and `*mut T` can share a term, because `&*p` and `&raw const *p` evaluate to p. So a term includes its type
   unless the type follows from the rest of the term, and a Symbol is only shared if the types of the two values are the same.
   Where the behavior of the program depends on the kind of pointer or on the type of a local, the types are compared. *)
type term =
  Symbol of int
| Tuple of term list
| StructValue of ty * term list
| EnumValue of ty * string * term list
| Closure of string * gen_arg list * term list (* The closure's def path and generic args. The bodies of two closures with the same def path are checked against each other, like those of functions. *)
| FnDef of string * gen_arg list
| ScalarInt of literal_const_expr
| StaticPtr of ty * string (* The type of the constant pointer, and the static it points to (at offset 0). Approved 2026-12-15 (T1 fix): with the type,
                             because a `const` can point to a static at another type, and then reads through it give other values. *)
| ConstPtr of ty * allocation (* The type of the constant pointer and the memory it points to, with that which the pointers in it point to *)
| SliceConstant of ty * string
| IndirectConstant of ty * string (* A value of the type, as bytes (no pointers) *)
| AddressOfNonMutLocal of < > * local_variable_path (* The object serves to ensure two AddressOfNonMutLocal values do not compare equal even if their variable names happen to match. *)
| FieldTerm of term * int
| DowncastTerm of term * int (* The variant with the given index of the given enum value *)
| UnevaluatedConstTerm of string * gen_arg list
| PromotedEmptyArrayRef of string * gen_arg list * ty (* `&[]` in a generic fn: the fn's path with the constant's number, the fn's generic args, the type *)
| RepeatTerm of term * const_expr
| ConstExprTerm of const_expr (* The value of a const generic parameter *)

let rec string_of_term = function
  Symbol id -> Printf.sprintf "Symbol %d" id
| Tuple ts -> Printf.sprintf "Tuple %s" (string_of_terms ts)
| StructValue (ty, ts) -> Printf.sprintf "StructValue (%s) %s" (string_of_ty ty) (string_of_terms ts)
| EnumValue (ty, variant, ts) -> Printf.sprintf "EnumValue (%s) %s %s" (string_of_ty ty) variant (string_of_terms ts)
| FnDef (fn, genArgs) -> Printf.sprintf "FnDef %s [%s]" fn (String.concat "; " (List.map string_of_gen_arg genArgs))
| ScalarInt literal -> Printf.sprintf "ScalarInt %s" (string_of_literal_const_expr literal)
| ConstPtr (ty, {bytes; pointers}) -> Printf.sprintf "ConstPtr (%s) %s with %d pointers inside" (string_of_ty ty) bytes (List.length pointers)
| StaticPtr (ty, def_id) -> Printf.sprintf "StaticPtr (%s) %s" (string_of_ty ty) def_id
| SliceConstant (ty, bytes) -> Printf.sprintf "SliceConstant %s %s" (string_of_ty ty) bytes
| IndirectConstant (ty, bytes) -> Printf.sprintf "IndirectConstant %s %s" (string_of_ty ty) (String.escaped bytes)
| Closure (id, args, ts) -> Printf.sprintf "Closure %s [%s] %s" id (String.concat "; " (List.map string_of_gen_arg args)) (string_of_terms ts)
| AddressOfNonMutLocal (_, lv_path) -> Printf.sprintf "AddressOfNonMutLocal %s" (string_of_lv_path lv_path)
| FieldTerm (term, i) -> Printf.sprintf "FieldTerm %s %d" (string_of_term term) i
| DowncastTerm (term, i) -> Printf.sprintf "DowncastTerm %s %d" (string_of_term term) i
| UnevaluatedConstTerm (def, args) -> Printf.sprintf "UnevaluatedConstTerm %s::<%s>" def (String.concat ", " (List.map string_of_gen_arg args))
| PromotedEmptyArrayRef (def, args, ty) -> Printf.sprintf "PromotedEmptyArrayRef %s::<%s> (%s)" def (String.concat ", " (List.map string_of_gen_arg args)) (string_of_ty ty)
| RepeatTerm (term, count) -> Printf.sprintf "RepeatTerm %s %s" (string_of_term term) (string_of_const_expr count)
| ConstExprTerm e -> Printf.sprintf "ConstExprTerm %s" (string_of_const_expr e)
and string_of_terms ts =
  Printf.sprintf "[%s]" (String.concat "; " (List.map string_of_term ts))

let next_symbol_id = ref 0

let fresh_symbol () =
  let id = !next_symbol_id in
  next_symbol_id := id + 1;
  Symbol id

type local_var_state =
  Value of term (* This local has not (yet) had its address taken. The term denote the value of the local. *)
| Address of term (* This local has its address taken somewhere in this function. The term denotes the address of the local. *)

let string_of_local_var_state = function
  Value v -> Printf.sprintf "Value %s" (string_of_term v)
| Address v -> Printf.sprintf "Address %s" (string_of_term v)

let canonicalize_item_name name =
  if String.starts_with ~prefix:"core::" name then
    "std::" ^ String.sub name 6 (String.length name - 6)
  else
    name

(* Two allocations are compared with `=`: their bytes, which of those are initialized, and recursively what the pointers in
   them point to. That is only right if the MIR exporter exports all of it, so refuse the rest. *)
let rec check_allocation_is_comparable ({has_partial_pointers; pointers}: allocation) =
  if has_partial_pointers then failwith "Constants that contain parts of pointers are not supported";
  pointers |> List.iter @@ fun ({provenance={alloc}}: allocation_inner_pointer) ->
    match alloc with
      Memory alloc -> check_allocation_is_comparable alloc
    | Static _ -> ()
    | Function -> failwith "Constants that contain function pointers are not supported"
    | VTable -> failwith "Constants that contain trait object pointers are not supported"
    | TypeId -> failwith "Constants that contain type IDs are not supported"

(* The def paths of the consts and const blocks that are declared inside a fn, in either crate. Set by main.ml. *)
let nested_consts: (string, unit) Hashtbl.t = Hashtbl.create 100

let eval_mir_const genv mir_const_cpn =
  match mir_const_cpn with
    Ty {const} ->
    (* E.g. the array length in the bounds check of `a[0]`. A literal is the same value as the same literal given as a `Val`. *)
    begin match decode_const_expr genv const with
      LiteralConstExpr c -> ScalarInt c
    | ParamConstExpr _ as e -> ConstExprTerm e (* A const generic parameter `N` used as a value: equal only to itself *)
    end
  | Val mir_val_const_cpn ->
    let ty = decode_ty genv mir_val_const_cpn.ty in
    let mir_const_value_cpn = mir_val_const_cpn.const_value in
    begin match mir_const_value_cpn with
      Scalar scalar_cpn ->
      begin match scalar_cpn with
        Int scalar_int_cpn -> ScalarInt (decode_scalar_int ty scalar_int_cpn)
      | Ptr {provenance; offset} ->
        assert (offset = Stdint.Uint64.zero);
        (* rustc does not set these flags for a byte string literal, but by its type `&[u8; N]` (no interior mutability)
           nobody can write through it, or through any other pointer to the constant. *)
        let is_byte_string_literal =
          match ty, provenance.alloc with Ref (_, Array (UInt (FixedWidth 0), _), Not), Memory _ -> true | _ -> false
        in
        assert (provenance.immutable || is_byte_string_literal);
        assert (provenance.shared_ref || is_byte_string_literal);
        match provenance.alloc with
          Function -> failwith "TODO: GlobalAlloc::Function"
        | VTable -> failwith "TODO: GlobalAlloc::VTable"
        | Static def_id -> StaticPtr (ty, def_id)
        | Memory alloc -> check_allocation_is_comparable alloc; ConstPtr (ty, alloc)
        | TypeId -> failwith "TODO: GlobalAlloc::TypeId"
      end
    | ZeroSized ->
      begin match ty with
        Tuple [] -> Tuple []
      | Adt (name, Struct, args) -> StructValue (Adt (canonicalize_item_name name, Struct, args), []) (* E.g. a unit struct such as `Global`; must match Aggregate evaluation *)
      | FnDef (fn, genArgs) ->
        let fn =
          if String.starts_with ~prefix:"core::" fn then
            "std::" ^ String.sub fn 6 (String.length fn - 6)
          else
            fn
        in
        FnDef (fn, genArgs)
      | _ -> failwith (Printf.sprintf "Zero-sized constants of type %s are not yet supported" (string_of_ty ty))
      end
    | Slice bytes -> SliceConstant (ty, bytes)
    | IndirectBytes bytes -> IndirectConstant (ty, bytes)
    | Indirect -> failwith "Indirect constants with pointers or uninitialized bytes are not yet supported"
    end
  | Unevaluated {def; args; ty} when (try ignore (Str.search_forward (Str.regexp_string "::{promoted#") def 0); true with Not_found -> false) ->
    (* Soundness: a promoted const is an expression in the fn's own body, such as `X::A` in `&X::A`, with a body of its own that is
       not available here. Two of them can have the same number and type, and differ. *)
    begin match decode_ty genv ty with
      Ref (_, Array (_, LiteralConstExpr (USizeValue (_, n))), _) as ty when n = Stdint.Uint64.zero ->
      (* Except a reference to an empty array, however it is written: `&[]`, `&mut []`, `&X::E` with `const E: [u8; 0]` (G134). The
         array has no contents that could differ, and its length and element type are in the type, which is compared. What is left is
         its address. Which one it gets is unspecified, but a program can observe it, and two such constants need not have the same
         one. So the constant is equal only to the one with the same number in the same fn, not to every `&[]`. *)
      PromotedEmptyArrayRef (def, List.map (decode_gen_arg genv) args, ty)
    | _ ->
      failwith (Printf.sprintf "The value of the promoted constant %s depends on a type or const parameter; comparing such constants is not supported" def)
    end
  | Unevaluated {def; args} ->
    (* Such a const is compared by its path. That is only right if its text is compared too, as it is outside the fns. *)
    if Hashtbl.mem nested_consts def then
      failwith (Printf.sprintf "The value of %s is not known here, and it is declared inside a function; comparing such consts is not supported" def);
    UnevaluatedConstTerm (def, List.map (decode_gen_arg genv) args)

let eval_const_operand genv const_operand_cpn =
  let mir_const_cpn = const_operand_cpn.const in
  eval_mir_const genv mir_const_cpn

  type env = (local_variable_path * local_var_state) list

let string_of_env env =
  String.concat "; " (List.map (fun (x, v) -> Printf.sprintf "%s: %s" (string_of_lv_path x) (string_of_local_var_state v)) env)

let update_env x v env = (x, v) :: List.remove_assoc x env

let local_name (locals: local_decl array) i = locals.(i).id.name

(* The bodies of `NonNull::<T>::as_ref` and `NonNull::<T>::as_mut` in core/src/ptr/non_null.rs:
     pub const unsafe fn as_ref<'a>(&self) -> &'a T { unsafe { &*self.as_ptr().cast_const() } }
     pub const unsafe fn as_mut<'a>(&mut self) -> &'a mut T { unsafe { &mut *self.as_ptr() } }
   without the debug checks, and without the reborrows of the new reference that rustc adds when it is returned.
   So a verified version can write out the dereference, and VeriFast then checks the creation of the reference. *)
let nonnull_ref_fn name mutability: string * body =
  let def_path = "std::ptr::NonNull::<T>::" ^ name in
  let span =
    let loc = {file={name=Real (LocalPath ("<core>/non_null.rs:" ^ name))}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}} in
    Regular {lo=loc; hi=loc}
  in
  let place ?(projection=[]) x = {local={name=x}; projection; local_is_mutable=false; kind=Other} in
  let tparam: Vf_mir_decoder.ty = {kind=Param "T"} in
  let nonnull: Vf_mir_decoder.ty = {kind=Adt {id={name="std::ptr::NonNull"}; kind=StructKind; substs=[{kind=Type tparam}]}} in
  let raw_ptr mutability: Vf_mir_decoder.ty = {kind=RawPtr {mutability; ty=tparam}} in
  let reference ty: Vf_mir_decoder.ty = {kind=Ref {region={id="'<erased>"}; mutability; ty}} in
  let local_decl (x, ty): local_decl = {id={name=x}; ty; mutability=Not; source_info={span}} in
  let assign x rhs_rvalue: statement = {kind=Assign {lhs_place=place x; rhs_rvalue}; source_info={span}} in
  let block i statements kind: basic_block =
    {id={index=Stdint.Uint32.of_int i}; statements; terminator={kind; source_info={span}}; is_cleanup=false}
  in
  let call fn arg destination target: terminator_kind =
    Call {
      func=Constant {
        const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=fn}; substs=[{kind=Type tparam}]; late_bound_generic_param_count=0; type_hash=""}}};
        span
      };
      args=[Move (place arg)];
      destination=place destination;
      target=Something {index=Stdint.Uint32.of_int target};
      unwind_action=Continue;
      call_span=span;
      ghost_generic_arg_list=Nothing; real_substs=[]; trait_args_unknown=false; bounds_unknown=false; is_array_to_slice_coercion=false; on_unwind_ghost=Nothing; is_as_ref_of_cells=false
    }
  in
  let load_self = assign "nn" (Use (Copy (place ~projection:[Deref] "self"))) in
  let create_ref p =
    assign "result" (Ref {
      region={id="'<erased>"};
      bor_kind=(match mutability with Not -> Shared | Mut -> Mut);
      place_ty=tparam;
      place=place ~projection:[Deref] p;
      is_implicit=false;
      place_does_not_need_drop=false; place_through_raw_ptr=false;
      place_in_labelled_immutable_local=false; only_for_slice_len=false; place_is_cell_struct=false;
      is_two_phase=false; is_same_as_ordinary=false;
      place_is_promoted_empty_array=false;
    })
  in
  let basic_blocks =
    match mutability with
      Not -> [
        block 0 [load_self] (call "std::ptr::NonNull::<T>::as_ptr" "nn" "p" 1);
        block 1 [] (call "std::ptr::mut_ptr::<impl *mut T>::cast_const" "p" "cp" 2);
        block 2 [create_ref "cp"] Return
      ]
    | Mut -> [
        block 0 [load_self] (call "std::ptr::NonNull::<T>::as_ptr" "nn" "p" 1);
        block 1 [create_ref "p"] Return
      ]
  in
  def_path,
  {
    fn_sig_span=span;
    def_kind=Fn;
    def_path;
    module_def_path="std::ptr";
    contract={annotations=[]; span};
    output=reference tparam;
    inputs=[reference nonnull];
    local_decls=List.map local_decl ["result", reference tparam; "self", reference nonnull; "nn", nonnull; "p", raw_ptr Mut; "cp", raw_ptr Not];
    basic_blocks;
    span;
    is_from_expansion=false;
    imp_span=span;
    var_debug_info=[];
    ghost_stmts=[];
    ghost_decl_blocks=[];
    loop_spec_blocks=[];
    unsafety=Unsafe;
    impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
    impl_block_generics=[];
    impl_block_clauses=[];
    hir_generics={
      params=[{name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type}];
      where_clause=();
      span
    };
    generics=[{name="T"; kind=Type}; {name="'a"; kind=Lifetime}];
    clauses=[];
    freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
    is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
    visibility=Public;
  }

(* `<[T; N]>::as_mut_slice`: `self as &mut [T]`. SOUNDNESS: only used for a call with is_array_to_slice_coercion, in the original program. Then the exporter
   has seen that this is all that the fn does, in the MIR of the core library, that the call is given a new reference, and that its result goes straight to
   get_unchecked_mut (see vf_mir_exporter/src/array_to_slice.rs). So a verified version can write the coercion, and have ghost code between the borrow of the array and the use of the slice. *)
let array_as_mut_slice: body =
  let _, (body: body) = nonnull_ref_fn "as_mut" Mut in
  let def_path = "std::array::<impl [T; N]>::as_mut_slice" in
  let span =
    let loc = {file={name=Real (LocalPath "<core>/array/mod.rs:as_mut_slice")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}} in
    Regular {lo=loc; hi=loc}
  in
  let place x = {local={name=x}; projection=[]; local_is_mutable=false; kind=Other} in
  let reference ty: Vf_mir_decoder.ty = {kind=Ref {region={id="'<erased>"}; mutability=Mut; ty}} in
  let array = reference {kind=Array {elem_ty={kind=Param "T"}; size={kind=Param {index=Stdint.Uint32.of_int 1; name="N"}}}} in
  let slice = reference {kind=Slice {kind=Param "T"}} in
  let local_decl (x, ty): local_decl = {id={name=x}; ty; mutability=Not; source_info={span}} in
  let coercion = Cast {kind=Unsize ""; operand=Move (place "self"); ty=slice; operand_ty=array; transmute_validity=Valid} in
  {body with
    fn_sig_span=span; def_path; module_def_path="std::array"; contract={annotations=[]; span}; span; imp_span=span;
    output=slice;
    inputs=[array];
    local_decls=List.map local_decl ["result", slice; "self", array];
    basic_blocks=[{
      id={index=Stdint.Uint32.of_int 0};
      statements=[{kind=Assign {lhs_place=place "result"; rhs_rvalue=coercion}; source_info={span}}];
      terminator={kind=Return; source_info={span}};
      is_cleanup=false
    }];
    unsafety=Safe;
    generics=[{name="T"; kind=Type}; {name="N"; kind=Const}]}

let fns_to_be_inlined: (string * body) list =
  nonnull_ref_fn "as_ref" Not ::
  nonnull_ref_fn "as_mut" Mut ::
  let local x = {local={name=x}; projection=[]; local_is_mutable=false; kind=Other} in
 [
  (
    "std::boxed::Box::<T, A>::into_inner",
    let span = Regular
      {
        lo={file={name=Real (LocalPath "<core>/box.rs:into_inner")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}};
        hi={file={name=Real (LocalPath "<core>/box.rs:into_inner")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}}
      }
    in
    let local_decls: local_decl list =
      [
        {id={name="result"}; ty={kind=Param "T"}; mutability=Not; source_info={span}};
        {id={name="self"}; ty={kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "A"}}]}}; mutability=Not; source_info={span}};
        {id={name="contents_ptr"}; ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}}; mutability=Not; source_info={span}};
        {id={name="ref_self"}; ty={kind=Ref {region={id="'<erased>"}; mutability=Mut; ty={kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "A"}}]}}}}; mutability=Not; source_info={span}};
        {id={name="drop_result"}; ty={kind=Tuple []}; mutability=Not; source_info={span}};
        {id={name="contents_ptr2"}; ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}}; mutability=Not; source_info={span}};
      ]
    in
    let basic_blocks: basic_block list =
      [
        {
          id={index=Stdint.Uint32.of_int 0};
          statements=[
            {
              kind=Assign {
                lhs_place=local "contents_ptr";
                rhs_rvalue=Cast {
                  kind=PtrToPtr;
                  operand=Copy {
                    local={name="self"};
                    projection=[
                      BoxAsNonNull {kind=Param "T"}
                    ];
                    local_is_mutable=false;
                    kind=Other
                  };
                  ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}};
                  operand_ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}}; (* not used by the checker *)
                  transmute_validity=Valid
                }
              };
              source_info={span}
            };
            {
              kind=Assign {
                lhs_place=local "result";
                rhs_rvalue=Use (Move {
                  local={name="contents_ptr"};
                  projection=[Deref];
                  local_is_mutable=false;
                  kind=Other
                })
              };
              source_info={span}
            };
            {
              kind=Assign {
                lhs_place=local "contents_ptr2";
                rhs_rvalue=Cast {
                  kind=PtrToPtr;
                  operand=Copy {
                    local={name="self"};
                    projection=[
                      BoxAsNonNull {kind=Param "T"}
                    ];
                    local_is_mutable=false;
                    kind=Other
                  };
                  ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}};
                  operand_ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}}; (* not used by the checker *)
                  transmute_validity=Valid
                }
              };
              source_info={span}
            };
            {
              kind=Assign {
                lhs_place=local "ref_self";
                rhs_rvalue=Ref {
                  region={id="'<erased>"};
                  bor_kind=Mut;
                  place=local "self";
                  place_ty={kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "A"}}]}};
                  is_implicit=false;
                  place_does_not_need_drop=false;
                  place_through_raw_ptr=false;
                  place_in_labelled_immutable_local=false;
                  only_for_slice_len=false;
                  place_is_cell_struct=false;
                  is_two_phase=false;
                  is_same_as_ordinary=false;
                  place_is_promoted_empty_array=false;
                }
              };
              source_info={span}
            };
          ];
          terminator={
            kind=Call {
              func=Constant {
                const=Val {
                  const_value=ZeroSized;
                  ty={
                    kind=FnDef {
                      id={name="std::ops::Drop::drop"};
                      substs=[
                        {kind=Type {kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "A"}}]}}};
                      ];
                      late_bound_generic_param_count=1;
                      type_hash="";
                    }
                  }
                };
                span
              };
              args=[
                Move (local "ref_self");
              ];
              destination=local "drop_result";
              target=Something {index=Stdint.Uint32.of_int 1};
              unwind_action=Cleanup {index=Stdint.Uint32.of_int 3};
              call_span=span;
              ghost_generic_arg_list=Nothing; real_substs=[]; trait_args_unknown=false; bounds_unknown=false; is_array_to_slice_coercion=false; on_unwind_ghost=Nothing; is_as_ref_of_cells=false
            };
            source_info={span}
          };
          is_cleanup=false;
        };
        {
          id={index=Stdint.Uint32.of_int 1};
          statements=[];
          terminator={
            kind=Drop {
              place={
                local={name="self"};
                projection=[Field {index=Stdint.Uint32.of_int 1; name=Something {name="1"}; ty={kind=Param "A"}}];
                local_is_mutable=false;
                kind=Other
              };
              target={index=Stdint.Uint32.of_int 2};
              unwind_action=Cleanup {index=Stdint.Uint32.of_int 4};
              has_local_drop_fn=false;
              local_drop_fn={kind=Param "A"}; real_ty=Nothing; bounds_unknown=false;
            };
            source_info={span}
          };
          is_cleanup=false;
        };
        {
          id={index=Stdint.Uint32.of_int 2};
          statements=[];
          terminator={kind=Return; source_info={span}};
          is_cleanup=false;
        };
        {
          id={index=Stdint.Uint32.of_int 3};
          statements=[];
          terminator={
            kind=Drop {
              place={
                local={name="self"};
                projection=[Field {index=Stdint.Uint32.of_int 1; name=Something {name="1"}; ty={kind=Param "A"}}];
                local_is_mutable=false;
                kind=Other
              };
              target={index=Stdint.Uint32.of_int 4};
              unwind_action=Terminate;
              has_local_drop_fn=false;
              local_drop_fn={kind=Param "A"}; real_ty=Nothing; bounds_unknown=false;
            };
            source_info={span}
          };
          is_cleanup=false;
        };
        {
          id={index=Stdint.Uint32.of_int 4};
          statements=[];
          terminator={kind=UnwindResume; source_info={span}};
          is_cleanup=true;
        }
      ]
    in
    {
      fn_sig_span=span;
      def_kind=Fn;
      def_path="std::boxed::Box::<T, A>::into_inner";
      module_def_path="std::boxed";
      contract={annotations=[]; span};
      output={kind=Param "T"};
      inputs=[
        {kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}};
      ];
      local_decls;
      basic_blocks;
      span;
      is_from_expansion=false;
      imp_span=span;
      var_debug_info=[];
      ghost_stmts=[];
      ghost_decl_blocks=[];
      loop_spec_blocks=[];
      unsafety=Safe;
      impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
      impl_block_generics=[];
      impl_block_clauses=[];
      hir_generics={
        params=[
          {name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
          {name=Plain {name={name="A"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        ];
        where_clause=();
        span
      };
      generics=[
        {name="T"; kind=Type};
        {name="A"; kind=Type};
      ];
      clauses=[];
      freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
      is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
      visibility=Public;
    }
  );
  (
  "std::boxed::Box::<T, A>::as_ptr",
  let span = Regular
    {
      lo={file={name=Real (LocalPath "<core>/box.rs:as_ptr")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}};
      hi={file={name=Real (LocalPath "<core>/box.rs:as_ptr")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}}
    }
  in
  let local_decls: local_decl list =
    [
      {id={name="result"}; ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}}; mutability=Not; source_info={span}};
      {id={name="self"}; ty={kind=Ref {region={id="'<erased>"}; mutability=Not; ty={kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}}}}; mutability=Not; source_info={span}};
      {id={name="b"}; ty={kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}}; mutability=Not; source_info={span}};
    ]
  in
  let basic_blocks: basic_block list =
    [
      {
        id={index=Stdint.Uint32.of_int 0};
        statements=[
          {
            kind=Assign {
              lhs_place=local "b";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[Deref];
                local_is_mutable=false;
                kind=Other
              })
            };
            source_info={span}
          };
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Cast {
                kind=PtrToPtr;
                operand=Copy {
                  local={name="b"};
                  projection=[
                    BoxAsNonNull {kind=Param "T"}
                  ];
                  local_is_mutable=false;
                  kind=Other
                };
                ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}};
                operand_ty={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}}; (* not used by the checker *)
                transmute_validity=Valid
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Return; source_info={span}};
        is_cleanup=false;
      }
    ]
  in
  {
    fn_sig_span=span;
    def_kind=Fn;
    def_path="std::boxed::Box::<T, A>::as_ptr";
    module_def_path="std::boxed";
    contract={annotations=[]; span};
    output={kind=RawPtr {mutability=Not; ty={kind=Param "T"}}};
    inputs=[
      {kind=Ref {region={id="'<erased>"}; mutability=Not; ty={kind=Adt {id={name="std::boxed::Box"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}}}};
    ];
    local_decls;
    basic_blocks;
    span;
    is_from_expansion=false;
    imp_span=span;
    var_debug_info=[];
    ghost_stmts=[];
    ghost_decl_blocks=[];
    loop_spec_blocks=[];
    unsafety=Safe;
    impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
    impl_block_generics=[];
    impl_block_clauses=[];
    hir_generics={
      params=[
        {name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="A"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
      ];
      where_clause=();
      span
    };
    generics=[
      {name="T"; kind=Type};
      {name="A"; kind=Type};
    ];
    clauses=[];
    freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
    is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
    visibility=Public;
  }
  );
  ("std::result::Result::<T, E>::map",
  let span = Regular
    {
      lo={file={name=Real (LocalPath "<core>/result.rs:map")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}};
      hi={file={name=Real (LocalPath "<core>/result.rs:map")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}}
    }
  in
  let local_decls: local_decl list =
    [
      {id={name="result"}; ty={kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "U"}}; {kind=Type {kind=Param "E"}}]}}; mutability=Not; source_info={span}};
      {id={name="self"}; ty={kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "E"}}]}}; mutability=Not; source_info={span}};
      {id={name="f"}; ty={kind=Param "F"}; mutability=Not; source_info={span}};
      {id={name="discr"}; ty={kind=Int ISize}; mutability=Not; source_info={span}};
      {id={name="payload"}; ty={kind=Param "T"}; mutability=Not; source_info={span}};
      {id={name="error"}; ty={kind=Param "E"}; mutability=Not; source_info={span}};
      (*{id={name="argsTuple"}; ty={kind=Tuple [{kind=Param "T"}]}; mutability=Not; source_info={span}};*)
      {id={name="fResult"}; ty={kind=Param "U"}; mutability=Not; source_info={span}};
    ]
  in
  let basic_blocks: basic_block list =
    [
      {
        id={index=Stdint.Uint32.of_int 0};
        statements=[
          {kind=Assign {lhs_place=local "discr"; rhs_rvalue=Discriminant {place=local "self"; discriminant_ty=Signed ISize; discriminant_values=[]}}; source_info={span}}
        ];
        terminator={
          kind=SwitchInt {
            discr=Move (local "discr");
            discr_ty={kind=Int ISize};
            values=[encode_uint128 (Stdint.Uint128.of_int 0); encode_uint128 (Stdint.Uint128.of_int 1)];
            targets=[{index=Stdint.Uint32.of_int 3}; {index=Stdint.Uint32.of_int 2}; {index=Stdint.Uint32.of_int 1}]
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 1};
        statements=[];
        terminator={kind=Unreachable; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 2};
        statements=[
          {
            kind=Assign {
              lhs_place=local "error";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[
                  Downcast (Stdint.Uint32.of_int 1);
                  Field {
                    index=Stdint.Uint32.of_int 0;
                    ty={kind=Param "E"};
                    name=Nothing;
                  }
                ];
                local_is_mutable=false;
                kind=Other;
              })
            };
            source_info={span}
          };
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Aggregate {
                aggregate_kind=Adt {
                  adt_id={name="std::result::Result"};
                  variant_idx=Stdint.Uint32.of_int 1;
                  gen_args=[{kind=Type {kind=Param "U"}}; {kind=Type {kind=Param "E"}}];
                  user_type_annotation_index=();
                  union_active_field=Stdint.Uint32.of_int 0;
                  variant_id="Err";
                  fields=[{name="0"; is_zero_size=false}];
                  adt_kind=EnumKind;
                };
                operands=[Move (local "error")]
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 6}; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 3};
        statements=[
          {
            kind=Assign {
              lhs_place=local "payload";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[
                  Downcast (Stdint.Uint32.of_int 0);
                  Field {
                    index=Stdint.Uint32.of_int 0;
                    ty={kind=Param "T"};
                    name=Nothing;
                  }
                ];
                local_is_mutable=false;
                kind=Other;
              })
            };
            source_info={span}
          };
          (* {
            kind=Assign {
              lhs_place=local "argsTuple";
              rhs_rvalue=Aggregate {
                aggregate_kind=Tuple;
                operands=[Move (local "payload")]
              }
            };
            source_info={span}
          } *)
        ];
        terminator={
          kind=Call {
            func=Constant {
              const=Val {
                const_value=ZeroSized;
                ty={
                  kind=FnDef {
                    id={name="std::ops::FnOnce::call_once--VeriFast"};
                    substs=[
                      {kind=Type {kind=Param "F"}};
                      {kind=Type {kind=Tuple [{kind=Param "T"}]}};
                    ];
                    late_bound_generic_param_count=0;
                    type_hash="";
                  }
                }
              };
              span
            };
            args=[
              Move (local "f");
              Move (local (*"argsTuple"*)"payload")
            ];
            destination=local "fResult";
            target=Something {index=Stdint.Uint32.of_int 4};
            unwind_action=Cleanup {index=Stdint.Uint32.of_int 5};
            call_span=span;
            ghost_generic_arg_list=Nothing; real_substs=[]; trait_args_unknown=false; bounds_unknown=false; is_array_to_slice_coercion=false; on_unwind_ghost=Nothing; is_as_ref_of_cells=false
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 4};
        statements=[
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Aggregate {
                aggregate_kind=Adt {
                  adt_id={name="std::result::Result"};
                  variant_idx=Stdint.Uint32.of_int 0;
                  gen_args=[{kind=Type {kind=Param "U"}}; {kind=Type {kind=Param "E"}}];
                  user_type_annotation_index=();
                  union_active_field=Stdint.Uint32.of_int 0;
                  variant_id="Ok";
                  fields=[{name="0"; is_zero_size=false}];
                  adt_kind=EnumKind;
                };
                operands=[Move (local "fResult")]
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 6}; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 5};
        statements=[];
        terminator={kind=UnwindResume; source_info={span}};
        is_cleanup=true;
      };
      {
        id={index=Stdint.Uint32.of_int 6};
        statements=[];
        terminator={kind=Return; source_info={span}};
        is_cleanup=false;
      }
    ]
  in
  {
    fn_sig_span=span;
    def_kind=Fn;
    def_path="std::result::Result::map";
    module_def_path="std::result";
    contract={annotations=[]; span};
    output={kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "U"}}; {kind=Type {kind=Param "E"}}]}};
    inputs=[
      {kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "E"}}]}};
      {kind=Param "F"};
    ];
    local_decls;
    basic_blocks;
    span;
    is_from_expansion=false;
    imp_span=span;
    var_debug_info=[];
    ghost_stmts=[];
    ghost_decl_blocks=[];
    loop_spec_blocks=[];
    unsafety=Safe;
    impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
    impl_block_generics=[];
    impl_block_clauses=[];
    hir_generics={
      params=[
        {name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="E"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="U"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="F"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
      ];
      where_clause=();
      span
    };
    generics=[
      {name="T"; kind=Type};
      {name="E"; kind=Type};
      {name="U"; kind=Type};
      {name="F"; kind=Type};
    ];
    clauses=[];
    freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
    is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
    visibility=Public;
  });
  ("std::result::Result::<T, E>::map_err",
  let span = Regular
    {
      lo={file={name=Real (LocalPath "<core>/result.rs:map_err")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}};
      hi={file={name=Real (LocalPath "<core>/result.rs:map_err")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}}
    }
  in
  let local_decls: local_decl list =
    [
      {id={name="result"}; ty={kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "F"}}]}}; mutability=Not; source_info={span}};
      {id={name="self"}; ty={kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "E"}}]}}; mutability=Not; source_info={span}};
      {id={name="op"}; ty={kind=Param "O"}; mutability=Not; source_info={span}};
      {id={name="discr"}; ty={kind=Int ISize}; mutability=Not; source_info={span}};
      {id={name="payload"}; ty={kind=Param "T"}; mutability=Not; source_info={span}};
      {id={name="error"}; ty={kind=Param "E"}; mutability=Not; source_info={span}};
      (*{id={name="argsTuple"}; ty={kind=Tuple [{kind=Param "T"}]}; mutability=Not; source_info={span}};*)
      {id={name="opResult"}; ty={kind=Param "F"}; mutability=Not; source_info={span}};
    ]
  in
  let basic_blocks: basic_block list =
    [
      {
        id={index=Stdint.Uint32.of_int 0};
        statements=[
          {kind=Assign {lhs_place=local "discr"; rhs_rvalue=Discriminant {place=local "self"; discriminant_ty=Signed ISize; discriminant_values=[]}}; source_info={span}}
        ];
        terminator={
          kind=SwitchInt {
            discr=Move (local "discr");
            discr_ty={kind=Int ISize};
            values=[encode_uint128 (Stdint.Uint128.of_int 0); encode_uint128 (Stdint.Uint128.of_int 1)];
            targets=[{index=Stdint.Uint32.of_int 2}; {index=Stdint.Uint32.of_int 3}; {index=Stdint.Uint32.of_int 1}]
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 1};
        statements=[];
        terminator={kind=Unreachable; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 2};
        statements=[
          {
            kind=Assign {
              lhs_place=local "payload";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[
                  Downcast (Stdint.Uint32.of_int 0);
                  Field {
                    index=Stdint.Uint32.of_int 0;
                    ty={kind=Param "T"};
                    name=Nothing;
                  }
                ];
                local_is_mutable=false;
                kind=Other;
              })
            };
            source_info={span}
          };
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Aggregate {
                aggregate_kind=Adt {
                  adt_id={name="std::result::Result"};
                  variant_idx=Stdint.Uint32.of_int 0;
                  gen_args=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "F"}}];
                  user_type_annotation_index=();
                  union_active_field=Stdint.Uint32.of_int 0;
                  variant_id="Ok";
                  fields=[{name="0"; is_zero_size=false}];
                  adt_kind=EnumKind;
                };
                operands=[Move (local "payload")]
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 6}; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 3};
        statements=[
          {
            kind=Assign {
              lhs_place=local "error";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[
                  Downcast (Stdint.Uint32.of_int 1);
                  Field {
                    index=Stdint.Uint32.of_int 0;
                    ty={kind=Param "E"};
                    name=Nothing;
                  }
                ];
                local_is_mutable=false;
                kind=Other;
              })
            };
            source_info={span}
          };
          (* {
            kind=Assign {
              lhs_place=local "argsTuple";
              rhs_rvalue=Aggregate {
                aggregate_kind=Tuple;
                operands=[Move (local "payload")]
              }
            };
            source_info={span}
          } *)
        ];
        terminator={
          kind=Call {
            func=Constant {
              const=Val {
                const_value=ZeroSized;
                ty={
                  kind=FnDef {
                    id={name="std::ops::FnOnce::call_once--VeriFast"};
                    substs=[
                      {kind=Type {kind=Param "O"}};
                      {kind=Type {kind=Tuple [{kind=Param "E"}]}};
                    ];
                    late_bound_generic_param_count=0;
                    type_hash="";
                  }
                }
              };
              span
            };
            args=[
              Move (local "op");
              Move (local (*"argsTuple"*)"error")
            ];
            destination=local "fResult";
            target=Something {index=Stdint.Uint32.of_int 4};
            unwind_action=Cleanup {index=Stdint.Uint32.of_int 5};
            call_span=span;
            ghost_generic_arg_list=Nothing; real_substs=[]; trait_args_unknown=false; bounds_unknown=false; is_array_to_slice_coercion=false; on_unwind_ghost=Nothing; is_as_ref_of_cells=false
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 4};
        statements=[
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Aggregate {
                aggregate_kind=Adt {
                  adt_id={name="std::result::Result"};
                  variant_idx=Stdint.Uint32.of_int 1;
                  gen_args=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "F"}}];
                  user_type_annotation_index=();
                  union_active_field=Stdint.Uint32.of_int 0;
                  variant_id="Err";
                  fields=[{name="0"; is_zero_size=false}];
                  adt_kind=EnumKind;
                };
                operands=[Move (local "fResult")]
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 6}; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 5};
        statements=[];
        terminator={kind=UnwindResume; source_info={span}};
        is_cleanup=true;
      };
      {
        id={index=Stdint.Uint32.of_int 6};
        statements=[];
        terminator={kind=Return; source_info={span}};
        is_cleanup=false;
      }
    ]
  in
  {
    fn_sig_span=span;
    def_kind=Fn;
    def_path="std::result::Result::map_err";
    module_def_path="std::result";
    contract={annotations=[]; span};
    output={kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "F"}}]}};
    inputs=[
      {kind=Adt {id={name="std::result::Result"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}; {kind=Type {kind=Param "E"}}]}};
      {kind=Param "O"};
    ];
    local_decls;
    basic_blocks;
    span;
    is_from_expansion=false;
    imp_span=span;
    var_debug_info=[];
    ghost_stmts=[];
    ghost_decl_blocks=[];
    loop_spec_blocks=[];
    unsafety=Safe;
    impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
    impl_block_generics=[];
    impl_block_clauses=[];
    hir_generics={
      params=[
        {name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="E"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="F"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="O"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
      ];
      where_clause=();
      span
    };
    generics=[
      {name="T"; kind=Type};
      {name="E"; kind=Type};
      {name="F"; kind=Type};
      {name="O"; kind=Type};
    ];
    clauses=[];
    freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
    is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
    visibility=Public;
  });
  ("std::option::Option::<T>::map",
  let span = Regular
    {
      lo={file={name=Real (LocalPath "<core>/option.rs:map")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}};
      hi={file={name=Real (LocalPath "<core>/option.rs:map")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}}
    }
  in
  let local_decls: local_decl list =
    [
      {id={name="result"}; ty={kind=Adt {id={name="std::option::Option"}; kind=StructKind; substs=[{kind=Type {kind=Param "U"}}]}}; mutability=Not; source_info={span}};
      {id={name="self"}; ty={kind=Adt {id={name="std::option::Option"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}}; mutability=Not; source_info={span}};
      {id={name="f"}; ty={kind=Param "F"}; mutability=Not; source_info={span}};
      {id={name="discr"}; ty={kind=Int ISize}; mutability=Not; source_info={span}};
      {id={name="payload"}; ty={kind=Param "T"}; mutability=Not; source_info={span}};
      (*{id={name="argsTuple"}; ty={kind=Tuple [{kind=Param "T"}]}; mutability=Not; source_info={span}};*)
      {id={name="fResult"}; ty={kind=Param "U"}; mutability=Not; source_info={span}};
    ]
  in
  let basic_blocks: basic_block list =
    [
      {
        id={index=Stdint.Uint32.of_int 0};
        statements=[
          {kind=Assign {lhs_place=local "discr"; rhs_rvalue=Discriminant {place=local "self"; discriminant_ty=Signed ISize; discriminant_values=[]}}; source_info={span}}
        ];
        terminator={
          kind=SwitchInt {
            discr=Move (local "discr");
            discr_ty={kind=Int ISize};
            values=[encode_uint128 (Stdint.Uint128.of_int 0); encode_uint128 (Stdint.Uint128.of_int 1)];
            targets=[{index=Stdint.Uint32.of_int 2}; {index=Stdint.Uint32.of_int 3}; {index=Stdint.Uint32.of_int 1}];
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 1};
        statements=[];
        terminator={kind=Unreachable; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 2};
        statements=[
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Aggregate {
                aggregate_kind=Adt {
                  adt_id={name="std::option::Option"};
                  variant_idx=Stdint.Uint32.of_int 0;
                  gen_args=[{kind=Type {kind=Param "U"}}];
                  user_type_annotation_index=();
                  union_active_field=Stdint.Uint32.of_int 0;
                  variant_id="None";
                  fields=[];
                  adt_kind=EnumKind;
                };
                operands=[]
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 6}; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 3};
        statements=[
          {
            kind=Assign {
              lhs_place=local "payload";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[
                  Downcast (Stdint.Uint32.of_int 1);
                  Field {
                    index=Stdint.Uint32.of_int 0;
                    ty={kind=Param "T"};
                    name=Nothing;
                  }
                ];
                local_is_mutable=false;
                kind=Other;
              })
            };
            source_info={span}
          };
          (* {
            kind=Assign {
              lhs_place=local "argsTuple";
              rhs_rvalue=Aggregate {
                aggregate_kind=Tuple;
                operands=[Move (local "payload")]
              }
            };
            source_info={span}
          } *)
        ];
        terminator={
          kind=Call {
            func=Constant {
              const=Val {
                const_value=ZeroSized;
                ty={
                  kind=FnDef {
                    id={name="std::ops::FnOnce::call_once--VeriFast"};
                    substs=[
                      {kind=Type {kind=Param "F"}};
                      {kind=Type {kind=Tuple [{kind=Param "T"}]}};
                    ];
                    late_bound_generic_param_count=0;
                    type_hash="";
                  }
                }
              };
              span
            };
            args=[
              Move (local "f");
              Move (local (*"argsTuple"*)"payload")
            ];
            destination=local "fResult";
            target=Something {index=Stdint.Uint32.of_int 4};
            unwind_action=Cleanup {index=Stdint.Uint32.of_int 5};
            call_span=span;
            ghost_generic_arg_list=Nothing; real_substs=[]; trait_args_unknown=false; bounds_unknown=false; is_array_to_slice_coercion=false; on_unwind_ghost=Nothing; is_as_ref_of_cells=false
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 4};
        statements=[
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Aggregate {
                aggregate_kind=Adt {
                  adt_id={name="std::option::Option"};
                  variant_idx=Stdint.Uint32.of_int 1;
                  gen_args=[{kind=Type {kind=Param "U"}}];
                  user_type_annotation_index=();
                  union_active_field=Stdint.Uint32.of_int 1;
                  variant_id="Some";
                  fields=[];
                  adt_kind=EnumKind;
                };
                operands=[Move (local "fResult")]
              }
            };
            source_info={span}
          }
        ];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 6}; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 5};
        statements=[];
        terminator={kind=UnwindResume; source_info={span}};
        is_cleanup=true;
      };
      {
        id={index=Stdint.Uint32.of_int 6};
        statements=[];
        terminator={kind=Return; source_info={span}};
        is_cleanup=false;
      }
    ]
  in
  {
    fn_sig_span=span;
    def_kind=Fn;
    def_path="std::option::Option::map";
    module_def_path="std::option";
    contract={annotations=[]; span};
    output={kind=Adt {id={name="std::option::Option"}; kind=StructKind; substs=[{kind=Type {kind=Param "U"}}]}};
    inputs=[
      {kind=Adt {id={name="std::option::Option"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}};
      {kind=Param "F"};
    ];
    local_decls;
    basic_blocks;
    span;
    is_from_expansion=false;
    imp_span=span;
    var_debug_info=[];
    ghost_stmts=[];
    ghost_decl_blocks=[];
    loop_spec_blocks=[];
    unsafety=Safe;
    impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
    impl_block_generics=[];
    impl_block_clauses=[];
    hir_generics={
      params=[
        {name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="U"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="F"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
      ];
      where_clause=();
      span
    };
    generics=[
      {name="T"; kind=Type};
      {name="U"; kind=Type};
      {name="F"; kind=Type};
    ];
    clauses=[];
    freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
    is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
    visibility=Public;
  });
  "std::option::Option::<T>::unwrap_or_else",
  let span = Regular
    {
      lo={file={name=Real (LocalPath "<core>/option.rs:unwrap_or_else")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}};
      hi={file={name=Real (LocalPath "<core>/option.rs:unwrap_or_else")}; line=Stdint.Uint64.of_int 1; col={pos=Stdint.Uint64.of_int 1}}
    }
  in
  let local_decls: local_decl list =
    [
      {id={name="result"}; ty={kind=Param "T"}; mutability=Not; source_info={span}};
      {id={name="self"}; ty={kind=Adt {id={name="std::option::Option"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}}; mutability=Not; source_info={span}};
      {id={name="f"}; ty={kind=Param "F"}; mutability=Not; source_info={span}};
      {id={name="discr"}; ty={kind=Int ISize}; mutability=Not; source_info={span}};
    ]
  in
  let basic_blocks: basic_block list =
    [
      {
        id={index=Stdint.Uint32.of_int 0};
        statements=[
          {kind=Assign {lhs_place=local "discr"; rhs_rvalue=Discriminant {place=local "self"; discriminant_ty=Signed ISize; discriminant_values=[]}}; source_info={span}}
        ];
        terminator={
          kind=SwitchInt {
            discr=Move (local "discr");
            discr_ty={kind=Int ISize};
            values=[encode_uint128 (Stdint.Uint128.of_int 0); encode_uint128 (Stdint.Uint128.of_int 1)];
            targets=[{index=Stdint.Uint32.of_int 2}; {index=Stdint.Uint32.of_int 3}; {index=Stdint.Uint32.of_int 1}];
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 1};
        statements=[];
        terminator={kind=Unreachable; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 2};
        statements=[];
        terminator={
          kind=Call {
            func=Constant {
              const=Val {
                const_value=ZeroSized;
                ty={
                  kind=FnDef {
                    id={name="std::ops::FnOnce::call_once--VeriFast"};
                    substs=[
                      {kind=Type {kind=Param "F"}};
                      {kind=Type {kind=Tuple []}};
                    ];
                    late_bound_generic_param_count=0;
                    type_hash="";
                  }
                }
              };
              span
            };
            args=[
              Move (local "f")(*;
              Constant {
                const=Val {
                  const_value=ZeroSized;
                  ty={kind=Tuple []}
                };
                span
              }*)
            ];
            destination=local "result";
            target=Something {index=Stdint.Uint32.of_int 6};
            unwind_action=Cleanup {index=Stdint.Uint32.of_int 5};
            call_span=span;
            ghost_generic_arg_list=Nothing; real_substs=[]; trait_args_unknown=false; bounds_unknown=false; is_array_to_slice_coercion=false; on_unwind_ghost=Nothing; is_as_ref_of_cells=false
          };
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 3};
        statements=[
          {
            kind=Assign {
              lhs_place=local "result";
              rhs_rvalue=Use (Copy {
                local={name="self"};
                projection=[
                  Downcast (Stdint.Uint32.of_int 1);
                  Field {
                    index=Stdint.Uint32.of_int 0;
                    ty={kind=Param "T"};
                    name=Nothing;
                  }
                ];
                local_is_mutable=false;
                kind=Other;
              })
            };
            source_info={span}
          };
          (* {
            kind=Assign {
              lhs_place=local "argsTuple";
              rhs_rvalue=Aggregate {
                aggregate_kind=Tuple;
                operands=[Move (local "payload")]
              }
            };
            source_info={span}
          } *)
        ];
        terminator={
          kind=Goto {index=Stdint.Uint32.of_int 4};
          source_info={span}
        };
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 4};
        statements=[];
        terminator={kind=Return; source_info={span}};
        is_cleanup=false;
      };
      {
        id={index=Stdint.Uint32.of_int 5};
        statements=[];
        terminator={kind=UnwindResume; source_info={span}};
        is_cleanup=true;
      };
      {
        id={index=Stdint.Uint32.of_int 6};
        statements=[];
        terminator={kind=Goto {index=Stdint.Uint32.of_int 4}; source_info={span}};
        is_cleanup=false;
      };
    ]
  in
  {
    fn_sig_span=span;
    def_kind=Fn;
    def_path="std::option::Option::unwrap_or_else";
    module_def_path="std::option";
    contract={annotations=[]; span};
    output={kind=Param "U"};
    inputs=[
      {kind=Adt {id={name="std::option::Option"}; kind=StructKind; substs=[{kind=Type {kind=Param "T"}}]}};
      {kind=Param "F"};
    ];
    local_decls;
    basic_blocks;
    span;
    is_from_expansion=false;
    imp_span=span;
    var_debug_info=[];
    ghost_stmts=[];
    ghost_decl_blocks=[];
    loop_spec_blocks=[];
    unsafety=Safe;
    impl_block_hir_generics=Nothing; impl_self_ty=Nothing; may_dangle_type_params=[]; may_dangle_problem=""; merged_types_problem=Nothing; int_const_params=[]; inlining_problem=""; named_fn_problem=""; only_called_type_params=[]; mapped_fn_problem="";
    impl_block_generics=[];
    impl_block_clauses=[];
    hir_generics={
      params=[
        {name=Plain {name={name="T"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
        {name=Plain {name={name="F"}; span}; bounds=(); span; pure_wrt_drop=false; kind=Type};
      ];
      where_clause=();
      span
    };
    generics=[
      {name="T"; kind=Type};
      {name="F"; kind=Type};
    ];
    clauses=[];
    freeze_tparams=[]; copy_tys=[]; implemented_trait_fn=""; is_trait_fn=false;
    is_drop_fn=false; is_derived=false; closure_sig_parent_lifetimes=[];
    visibility=Public;
  }
]

(* `o.map_or(default, Err)`, for `o: Option<T>` and `default: Result<A, T>`, without its last argument:
   `match o { None => default, Some(payload) => Err::<A, T>(payload) }`. Blocks 0 and 1, and the statement that reads the payload, are those of
   Option::map. See args_of_map_or_err for when it is used. *)
let option_map_or_err: body =
  let map = List.assoc "std::option::Option::<T>::map" fns_to_be_inlined in
  let span = map.span in
  let local x = {local={name=x}; projection=[]; local_is_mutable=false; kind=Other} in
  let assign_result rhs_rvalue: statement = {kind=Assign {lhs_place=local "result"; rhs_rvalue}; source_info={span}} in
  let returning_block i statements: basic_block =
    {id={index=Stdint.Uint32.of_int i}; statements; terminator={kind=Return; source_info={span}}; is_cleanup=false}
  in
  let param x: Vf_mir_decoder.ty = {kind=Param x} in
  let gen_args: Vf_mir_decoder.generic_arg list = [{kind=Type (param "A")}; {kind=Type (param "T")}] in
  let result_ty: Vf_mir_decoder.ty = {kind=Adt {id={name="std::result::Result"}; kind=EnumKind; substs=gen_args}} in
  let err =
    Aggregate {
      aggregate_kind=Adt {
        adt_id={name="std::result::Result"};
        variant_idx=Stdint.Uint32.of_int 1;
        gen_args;
        user_type_annotation_index=();
        union_active_field=Stdint.Uint32.of_int 1;
        variant_id="Err";
        fields=[];
        adt_kind=EnumKind;
      };
      operands=[Move (local "payload")]
    }
  in
  let find_local x = List.find (fun ({id={name}}: local_decl) -> name = x) map.local_decls in
  let read_discriminant, unreachable, read_payload =
    match map.basic_blocks with
      bb0::bb1::_::bb3::_ -> bb0, bb1, bb3.statements
    | _ -> assert false
  in
  {map with
    def_path="std::option::Option::map_or";
    output=result_ty;
    inputs=[List.hd map.inputs; result_ty];
    local_decls=[
      {id={name="result"}; ty=result_ty; mutability=Not; source_info={span}};
      find_local "self";
      {id={name="default"}; ty=result_ty; mutability=Not; source_info={span}};
      find_local "discr";
      find_local "payload";
    ];
    basic_blocks=[
      read_discriminant;
      unreachable;
      returning_block 2 [assign_result (Use (Move (local "default")))];
      returning_block 3 (read_payload @ [assign_result err]);
    ];
    generics=[{name="T"; kind=Type}; {name="A"; kind=Type}];
  }

(* In `Some(x) if x > 0 => ..`, rustc gives the guard a shared reference `r = &(L as Some).0` to the matched variant's field,
   and reads the field through it. `read_guard_refs` replaces such a reference by a copy of the field: `r = copy (L as Some).0`,
   and `copy *r` by `copy r`. So a verified version that tests a copy of the field can be checked against it.

   It does so only if, in the whole body:
   - r is assigned once, is not the return place or a parameter, and is otherwise only read through (`copy *r` or a field of it): it is not
     itself copied, passed, reborrowed or compared. So replacing it changes no other value.
   - the address of L, or of a part of L, is taken nowhere else (other than by references that are replaced too), and L is not
     dropped. So no pointer to L exists through which the field could be written.
   Then the field can be written only by name, and the borrow checker rejects a write by name between the creation of r and a
   use of r. So each read through r gives the value that the field had when r was created.
   A body with a construct that is not handled here is left as it is. *)
module Guard_refs = struct

  open Vf_mir_decoder

  exception Unsupported

  (* A place that is (part of) the storage of its local *)
  let is_in_local ({projection}: place) = not (List.mem Deref projection)

  let iter_operand ~read (o: operand) =
    match o with
      Copy p -> read `Copy p
    | Move p -> read `Move p
    | Constant _ | RuntimeChecks _ -> ()

  let iter_rvalue ~read ~addr (rv: rvalue) =
    let operand = iter_operand ~read in
    match rv with
      Use o -> operand o
    | Ref {place} -> addr place
    | RawPtr {place} -> addr place
    | Cast {operand=o} -> operand o
    | BinaryOp {operandl; operandr} -> operand operandl; operand operandr
    | Aggregate {operands} -> List.iter operand operands
    | UnaryOp {operand=o} -> operand o
    | Discriminant {place} -> read `Copy place
    | Repeat {operand=o} -> operand o
    | ThreadLocalRef -> raise Unsupported

  let iter_bodies ~read ~write ~addr (bbs: basic_block list) =
    let operand = iter_operand ~read in
    bbs |> List.iter @@ fun ({statements; terminator={kind}}: basic_block) ->
      statements |> List.iter begin fun ({kind}: statement) ->
        match kind with
          Assign {lhs_place; rhs_rvalue} -> iter_rvalue ~read ~addr rhs_rvalue; write lhs_place
        | Nop | StorageLive _ | StorageDead _ -> ()
        | Assume o -> operand o
        | SetDiscriminant | PlaceMention _ | CopyNonOverlapping -> raise Unsupported
      end;
      match kind with
        Goto _ | UnwindResume | Return | Unreachable | UnwindTerminate -> ()
      | SwitchInt {discr} -> operand discr
      | Call {func; args; destination} -> operand func; List.iter operand args; write destination
      | Drop {place} -> addr place
      | Assert {cond} -> operand cond
      | TailCall | Yield | CoroutineDrop | FalseEdge | InlineAsm -> raise Unsupported

  let as_guard_ref ({kind}: statement) =
    match kind with
      Assign {lhs_place={local={name=r}; projection=[]}; rhs_rvalue=Ref {bor_kind=Shared; place={local={name=l}; projection=[Downcast _; Field _]}}} when r <> l -> Some (r, l)
    | _ -> None

  let read_guard_refs ({inputs; local_decls; basic_blocks=bbs}: body): basic_block list =
    (* The return place (local 0) is read by the caller, and the parameters (the next locals) have a value at entry. *)
    let interface_locals = local_decls |> List.filteri (fun i _ -> i <= List.length inputs) |> List.map (fun ({id={name}}: local_decl) -> name) in
    let candidates = bbs |> List.concat_map (fun ({statements}: basic_block) -> List.filter_map as_guard_ref statements) in
    let candidates = List.filter (fun (r, _) -> not (List.mem r interface_locals)) candidates in
    if candidates = [] then bbs else
    try
      let is_candidate r = List.mem_assoc r candidates in
      let bad_refs = ref [] in
      let writes = ref [] in
      let addrs = ref [] in (* The locals of which the address (of a part) is taken, with multiplicity *)
      iter_bodies bbs
        ~read:(fun mode ({local={name}; projection}: place) ->
          if is_candidate name then
            match mode, projection with
              `Copy, Deref::_ -> ()
            | _ -> bad_refs := name::!bad_refs)
        ~write:(fun ({local={name}; projection}: place) ->
          if is_candidate name then
            if projection = [] then writes := name::!writes else bad_refs := name::!bad_refs)
        ~addr:(fun ({local={name}} as p: place) ->
          if is_candidate name then bad_refs := name::!bad_refs;
          if is_in_local p then addrs := name::!addrs);
      let count x xs = List.length (List.filter ((=) x) xs) in
      let candidates = candidates |> List.filter (fun (r, _) -> not (List.mem r !bad_refs) && count r !writes = 1) in
      (* Every taking of L's address must be by a reference that is replaced. *)
      let candidates = candidates |> List.filter (fun (_, l) -> count l !addrs = List.length (List.filter (fun (_, l') -> l' = l) candidates)) in
      let is_replaced r = List.mem_assoc r candidates in
      let place ({local={name}; projection} as p: place) =
        match projection with
          Deref::projection when is_replaced name -> {p with projection}
        | _ -> p
      in
      let operand (o: operand): operand = match o with Copy p -> Copy (place p) | Move p -> Move (place p) | _ -> o in
      let rvalue (rv: rvalue): rvalue =
        match rv with
          Use o -> Use (operand o)
        | Cast d -> Cast {d with operand=operand d.operand}
        | BinaryOp d -> BinaryOp {d with operandl=operand d.operandl; operandr=operand d.operandr}
        | Aggregate d -> Aggregate {d with operands=List.map operand d.operands}
        | UnaryOp d -> UnaryOp {d with operand=operand d.operand}
        | Discriminant d -> Discriminant {d with place=place d.place}
        | Repeat d -> Repeat {d with operand=operand d.operand}
        | Ref _ | RawPtr _ | ThreadLocalRef -> rv
      in
      bbs |> List.map @@ fun (bb: basic_block) ->
        let statements = bb.statements |> List.map @@ fun (s: statement) ->
          match as_guard_ref s, s.kind with
            Some (r, _), Assign ({rhs_rvalue=Ref {place}} as d) when is_replaced r -> {s with kind=Assign {d with rhs_rvalue=Use (Copy place)}}
          | _, Assign d -> {s with kind=Assign {d with rhs_rvalue=rvalue d.rhs_rvalue}}
          | _, Assume o -> {s with kind=Assume (operand o)}
          | _ -> s
        in
        let kind: terminator_kind =
          match bb.terminator.kind with
            SwitchInt d -> SwitchInt {d with discr=operand d.discr}
          | Call d -> Call {d with func=operand d.func; args=List.map operand d.args}
          | Assert d -> Assert {d with cond=operand d.cond}
          | k -> k
        in
        {bb with statements; terminator={bb.terminator with kind}}
    with Unsupported -> bbs

end

(* We translate the MIR basic block to an RCIR basic block, which uses more elementary instructions that interact with an operand stack. *)
type command =
  Store of place (* Pop a value from the top of the operand stack and store it at the specified place *)
| LoadLocal of local_decl_id (* Push the value of the specified local variable onto the operand stack *)
| Deref (* Pop a value from the top of the operand stack, which is an address, and push the value at that address *)
| Field of int (* Pop a value from the top of the operand stack, which is an aggregate value, and push the specified field of the aggregate value *)
| BoxAsPtr (* Pop a value from the top of the operand stack, which is a Box, and push a pointer to the contents of the Box *)
| Downcast of int (* Pop a value from the top of the operand stack, which is an enum value, and push the specified variant of the enum value *)
| Index of local_decl_id (* Pop a value from the top of the operand stack, which is an array or slice, and push the element at the index held by the specified local *)
| ConstantIndex of place_elem_constant_index_data (* Pop an array or slice value and push the element at the specified constant position *)
| Constant of const_operand (* Push a constant operand onto the operand stack *)
| Repeat of ty_const
| Ref of rvalue_ref_data
| RawPtr of rvalue_raw_ptr_data
| Cast of cast_kind * Vf_mir_decoder.ty * Vf_mir_decoder.ty (* Pop a value of the first type from the top of the operand stack, cast it to the second type, and push the result *)
| BinaryOp of rvalue_binary_op_data_bin_op (* Pop two values from the top of the operand stack, apply the specified binary operator to them, and push the result *)
| RuntimeChecks of runtime_checks (* Push the specified runtime checks settings onto the operand stack *)
| UnaryOp of rvalue_unary_op_data_un_op (* Pop a value from the top of the operand stack, apply the specified unary operator to it, and push the result *)
| Aggregate of aggregate_kind * int (* Pop the specified number of values from the top of the operand stack and push an aggregate value *)
| Discriminant (* Pop a value from the top of the operand stack, which is an enum value, and push the discriminant of the enum value *)
| SourceInfo of source_info
| Assume (* Pop a Boolean value from the top of the operand stack. Produce UB if false. *)
| BeginStorage of local_decl_id (* The local gets its memory *)
| EndStorage of local_decl_id (* The local loses its memory. A pointer to it is dangling from here on, also if the local gets memory again. *)

(* SOUNDNESS: where locals lose their memory (G331, https://github.com/verifast/verifast/issues/948)

   The verified program must not keep a local alive that is dead in the original program: a pointer to it would be valid only in the verified
   program. This matters only for locals that something can point to. For each of those, the environment has an extra entry, under the name
   `storage_of x`, whose value is one of the terms below. These entries are in the environment so that loop invariants treat them like values:
   what is not the same in each iteration is forgotten, except that it is equal in both programs. *)
let storage_unborn = FnDef ("storage: none yet", []) (* since the start of the function *)
let storage_first = FnDef ("storage: first, new since the last step", [])
let storage_reborn = FnDef ("storage: again, new since the last step", [])
let storage_live = FnDef ("storage: live", [])
let storage_dead = FnDef ("storage: dead", [])

let storage_prefix = "storage of " (* Not the start of any local's name, because of the spaces *)
let storage_of x = {x with lv_name=storage_prefix ^ x.lv_name}

(* The locals of the body that something can point to: they are borrowed or dropped (`drop` gets a reference), as a whole or in part. *)
let locals_with_pointers (body: body) =
  let local_of ({local; projection}: Vf_mir_decoder.place) = if List.mem (Deref: place_elem) projection then [] else [local.name] in
  body.basic_blocks |> List.concat_map (fun (bb: basic_block) ->
    let borrowed = bb.statements |> List.concat_map (fun ({kind}: statement) ->
      match kind with
        Assign {rhs_rvalue=Ref {place}} -> local_of place
      | Assign {rhs_rvalue=RawPtr {place}} -> local_of place
      | _ -> [])
    in
    match bb.terminator.kind with
      Drop {place} -> local_of place @ borrowed
    | _ -> borrowed)

let initial_storage caller (body: body): env =
  let with_pointers = locals_with_pointers body in
  let with_storage_statements = body.basic_blocks |> List.concat_map (fun (bb: basic_block) ->
    bb.statements |> List.concat_map (fun ({kind}: statement) ->
      match kind with StorageLive {name} | StorageDead {name} -> [name] | _ -> []))
  in
  body.local_decls |> List.concat_map (fun ({id={name}}: local_decl) ->
    if not (List.mem name with_pointers) then [] else
    let storage =
      match List.mem name with_storage_statements, caller with
        true, None -> storage_unborn
      | false, None -> storage_live (* E.g. a parameter *)
      (* The locals of an inlined function might have lived before, in an earlier iteration of a loop. *)
      | true, Some _ -> storage_dead
      | false, Some _ -> storage_reborn
    in
    [storage_of {lv_caller=caller; lv_name=name}, Value storage])

let begin_storage x (env: env): env =
  match List.assoc_opt (storage_of x) env with
    None -> env
  | Some s -> update_env (storage_of x) (Value (if s = Value storage_unborn then storage_first else storage_reborn)) env

let end_storage x (env: env): env =
  if List.mem_assoc (storage_of x) env then update_env (storage_of x) (Value storage_dead) env else env

(* All locals of an inlined function are dead after it returns. *)
let end_storage_of_callee callee (env: env): env =
  env |> List.map (fun (x, s) ->
    if x.lv_caller = callee && String.starts_with ~prefix:storage_prefix x.lv_name then (x, Value storage_dead) else (x, s))

let is_known_to_be_live x (env: env) =
  match List.assoc_opt (storage_of x) env with
    Some (Value s) -> List.mem s [storage_live; storage_first; storage_reborn]
  | _ -> false

(* To be called where a step of the original program that might access memory is compared with one of the verified program. For each pair of
   locals whose address is taken:
   - If the original program's might be dead, then the verified program's is dead too. (It may die earlier: that only adds UB.)
   - If the original program's lost its memory and got new memory since the last such step, then the verified program's is new since then too,
     or dead. Otherwise, a pointer to the old memory would still be valid in the verified program.
   Returns the environments for after the step. *)
let check_storage (env0: env) (env1: env): env * env =
  env0 |> List.iter (function
    (x0, Address a0) ->
    begin match List.assoc_opt (storage_of x0) env0 with
      None -> () (* Nothing points to it in the original program *)
    | Some (Value s0) when List.mem s0 [storage_unborn; storage_first; storage_live] -> ()
    | Some s0 ->
      env1 |> List.iter (function
        (x1, Address a1) when a1 = a0 ->
        begin match List.assoc_opt (storage_of x1) env1 with
          Some (Value s1) when s1 = storage_dead || Value s1 = s0 || s0 = Value storage_reborn && s1 = storage_first -> ()
        | _ ->
          error (Printf.sprintf "The local %s of the original program might have lost its memory while the local %s of the verified program has not. If the two programs do the same, try ending the latter's scope earlier, with braces."
            (string_of_lv_path x0) (string_of_lv_path x1))
        end
      | _ -> ())
    end
  | _ -> ());
  let after_step = List.map (function
    (x, Value s) when s = storage_first || s = storage_reborn -> (x, Value storage_live)
  | x -> x)
  in
  after_step env0, after_step env1

let string_of_command c =
  let open Stringifier in
  match c with
    Store place -> Printf.sprintf "Store %s" (string_of_place place)
  | LoadLocal {name} -> Printf.sprintf "LoadLocal %s" name
  | Deref -> "Deref"
  | Field i -> Printf.sprintf "Field %d" i
  | BoxAsPtr -> "BoxAsPtr"
  | Downcast i -> Printf.sprintf "Downcast %d" i
  | Index {name} -> Printf.sprintf "Index %s" name
  | ConstantIndex {offset; from_end} -> Printf.sprintf "ConstantIndex %s%s" (if from_end then "-" else "") (Stdint.Uint64.to_string offset)
  | Constant {const} -> Printf.sprintf "Constant %s" (string_of_mir_const const)
  | Repeat count -> Printf.sprintf "Repeat <TyConst>"
  | Ref data -> string_of_rvalue_ref_data data
  | RawPtr {place} -> Printf.sprintf "RawPtr %s" (string_of_place place)
  | Cast (_, operand_ty, ty) -> Printf.sprintf "Cast %s to %s" (string_of_ty operand_ty) (string_of_ty ty)
  | BinaryOp operator -> Printf.sprintf "BinaryOp %s" (string_of_bin_op operator)
  | UnaryOp _ -> "UnaryOp" (* was missing: printing an error message mentioning a UnaryOp crashed *)
  | RuntimeChecks checks -> Printf.sprintf "RuntimeChecks"
  | Aggregate (aggregate_kind, n) -> Printf.sprintf "Aggregate %s %d" (string_of_aggregate_kind aggregate_kind) n
  | Discriminant -> "Discriminant"
  | SourceInfo {span} -> Printf.sprintf "SourceInfo %s" (string_of_span span)
  | Assume -> "Assume"
  | BeginStorage {name} -> Printf.sprintf "BeginStorage %s" name
  | EndStorage {name} -> Printf.sprintf "EndStorage %s" name

let commands_for_loading_place {local; projection}: command list =
  let proj_cmds =
    projection |> List.map @@ function
      (Deref: place_elem) -> (Deref: command)
    | Field {index} -> Field (Stdint.Uint32.to_int index)
    | Downcast index -> Downcast (Stdint.Uint32.to_int index)
    | Index ({local}: place_elem_index_data) -> Index local
    | ConstantIndex data -> ConstantIndex data
    | BoxAsNonNull _ -> failwith "TODO: BoxAsNonNull in a loaded place"
    | Subslice -> failwith "TODO: PlaceElement::Subslice"
    | OpaqueCast -> failwith "TODO: PlaceElement::OpaqueCast"
  in
  LoadLocal local::proj_cmds

let commands_of_operand = function
  Copy place | Move place -> commands_for_loading_place place
| Constant c -> [Constant c]
| RuntimeChecks checks -> [RuntimeChecks checks]

let commands_of_rvalue = function
  Use operand -> commands_of_operand operand
| Repeat {operand; count} -> commands_of_operand operand @ [Repeat count]
| Ref rvalue_ref_data -> [Ref rvalue_ref_data]
| ThreadLocalRef -> failwith "TODO: ThreadLocalRef"
| RawPtr rvalue_raw_ptr_data -> [RawPtr rvalue_raw_ptr_data]
| Cast {operand=Copy {local; projection=[BoxAsNonNull _]}} -> [LoadLocal local; BoxAsPtr]
| Cast {kind; operand; operand_ty; ty} -> commands_of_operand operand @ [Cast (kind, operand_ty, ty)]
| BinaryOp {operator; operandl; operandr} -> commands_of_operand operandl @ commands_of_operand operandr @ [BinaryOp operator]
| UnaryOp {operator; operand} -> commands_of_operand operand @ [UnaryOp operator]
| Aggregate {aggregate_kind; operands} -> List.concat_map commands_of_operand operands @ [Aggregate (aggregate_kind, List.length operands)]
| Discriminant {place} -> commands_for_loading_place place @ [Discriminant]

let commands_of_statement_kind = function
  Assign {lhs_place; rhs_rvalue} ->
  (* ASSUMPTION: It's fine to first evaluate the RHS and then the LHS.
     Evaluating a place expression or an rvalue does not have "physical" side-effects but
     it might have a side-effects on the Tree Borrows state? *)
  commands_of_rvalue rhs_rvalue @ [Store lhs_place]
| SetDiscriminant -> failwith "TODO: SetDiscriminant"
| StorageLive x -> [BeginStorage x]
| StorageDead x -> [EndStorage x]
| PlaceMention _ -> failwith "TODO: PlaceMention"
| Assume operand -> commands_of_operand operand @ [Assume]
| CopyNonOverlapping -> failwith "TODO: CopyNonOverlapping"
| Nop -> []

let commands_of_statement ({source_info; kind}: statement) = SourceInfo source_info::commands_of_statement_kind kind

type basic_block_info = <
  id: basic_block_path;
  predecessors: int list; (* indices of predecessor basic blocks *)
  genv: generic_env;
  statements: statement list;
  fn_statements: statement list; (* of all basic blocks of the function *)
  commands: command list;
  terminator: terminator;
  to_string: string;
  sibling: int -> basic_block_info;
  caller: (string (* callee result variable *) * place (* destination place *) * basic_block_info (* destination basic block *)) option;
>

let rec basic_block_info_of genv bbs predecessors bb_idx: basic_block_info =
  let bb = bbs.(bb_idx) in
  let id = {bb_caller=None; bb_index=bb_idx} in
  let cmds = List.concat_map commands_of_statement bb.statements in
  object
    method id = id
    method predecessors = predecessors
    method genv = genv
    method statements = bb.statements
    method fn_statements = List.concat_map (fun (bb: basic_block) -> bb.statements) (Array.to_list bbs)
    method commands = cmds
    method terminator = bb.terminator
    method to_string = string_of_basic_block_path id
    method sibling i = basic_block_info_of genv bbs (bb_idx::predecessors) i
    method caller = None
  end

(* The types of the locals of the function being checked and of the functions inlined into it. (Lazy because not all types are supported.) *)
type local_tys = (local_variable_path, ty Lazy.t) Hashtbl.t

let register_local_tys (local_tys: local_tys) caller genv (locals: local_decl list) =
  locals |> List.iter @@ fun ({id={name}; ty}: local_decl) ->
    Hashtbl.replace local_tys {lv_caller=caller; lv_name=name} (lazy (decode_ty genv ty))

let check_local_tys_match (local_tys0: local_tys) x0 (local_tys1: local_tys) x1 =
  let ty0 = Lazy.force (Hashtbl.find local_tys0 x0) in
  let ty1 = Lazy.force (Hashtbl.find local_tys1 x1) in
  if ty0 <> ty1 then
    failwith (Printf.sprintf "The types of the locals %s and %s do not match: %s versus %s" (string_of_lv_path x0) (string_of_lv_path x1) (string_of_ty ty0) (string_of_ty ty1))

(* A parameter declared `mut` that the function never mutates means the same without `mut`. VeriFast gives a function only half of the
   permission for a parameter that is not `mut`, so a verified version may have to add it. So treat shared references to such a
   parameter like those to a parameter that is not `mut`.
   Not mutated means: no assignment to it or to a place inside it, no call that stores its result there, and no reference to it other
   than shared ones, and no raw pointer. (Also counted are places behind it, if it is a pointer; that only means the parameter stays
   `mut`.) Moving out of a parameter and dropping it do not need `mut`. *)
let ignore_unneeded_mut_of_params (body: body): body =
  let mutated_locals =
    body.basic_blocks |> List.concat_map @@ fun (bb: basic_block) ->
      let by_statements =
        bb.statements |> List.concat_map @@ fun (s: statement) ->
          match s.kind with
            Assign {lhs_place; rhs_rvalue} ->
            lhs_place.local.name::
            begin match rhs_rvalue with
              Ref {bor_kind; place} when bor_kind <> Shared -> [place.local.name]
            | RawPtr {place} -> [place.local.name]
            | _ -> []
            end
          | _ -> []
      in
      match bb.terminator.kind with
        Call {destination} -> destination.local.name::by_statements
      | _ -> by_statements
  in
  let nb_params = List.length body.inputs in
  let unmutated_params =
    body.local_decls
    |> List.filteri (fun i _ -> 1 <= i && i <= nb_params)
    |> List.filter_map (fun ({id={name}}: local_decl) -> if List.mem name mutated_locals then None else Some name)
  in
  let map_statement (s: statement): statement =
    match s.kind with
      Assign {lhs_place; rhs_rvalue=Ref ({bor_kind=Shared; place={projection=[]} as place} as ref_data)} when List.mem place.local.name unmutated_params ->
      {s with kind=Assign {lhs_place; rhs_rvalue=Ref {ref_data with place={place with local_is_mutable=false}}}}
    | _ -> s
  in
  {body with basic_blocks=body.basic_blocks |> List.map (fun (bb: basic_block) -> {bb with statements=List.map map_statement bb.statements})}

(* The body of a closure or fn of the crate that `bodies` is from, for inlining.
   SOUNDNESS (G287): by its own path, which is unique in the crate. Not by its key in `bodies`, nor by its canonical path: these leave out the
   lifetimes' names, so they do not tell the closures in two impls apart if the impls differ only in their lifetimes.
   Ch28: an inlined body gets ignore_unneeded_mut_of_params too, as the bodies that are checked against each other do. It is the same
   program: a `mut` parameter that the body never mutates (no assignment, no `&mut` or raw borrow, no call result into it) behaves as
   one without `mut`, whether the body is inlined or not. *)
let find_body_to_inline bodies path: body =
  match List.filter (fun (_, (body: body)) -> body.def_path = path) bodies with
    [_, body] -> ignore_unneeded_mut_of_params body
  | [] -> failwith (Printf.sprintf "Cannot inline %s: it has no body in this crate" path)
  | _ -> failwith (Printf.sprintf "Cannot inline %s: several bodies have this path" path)

let reported_closures: (string, unit) Hashtbl.t = Hashtbl.create 10

(* SOUNDNESS (G330): a call of the original program requires that the references it is given are valid, and that nothing conflicts with them until it
   returns. Inlining loses that. So a call of, say, Option::map is not inlined if the MIR exporter found that this matters for the closure it is given
   (see vf_mir_exporter/src/inlined.rs). Such a call only refines the same call with the same closure, and the bodies of the two closures are checked
   against each other like those of fns. For the verified program this is not needed for soundness, but then the same calls are inlined in both. *)
let is_closure_not_to_inline bodies: gen_arg -> bool = function
  Type (Closure (path, _)) ->
    let {inlining_problem}: body = find_body_to_inline bodies path in
    if inlining_problem <> "" && not (Hashtbl.mem reported_closures path) then begin
      Hashtbl.add reported_closures path ();
      Printf.printf "Note: calls that are given the closure %s are not inlined: %s\n" path inlining_problem
    end;
    inlining_problem <> ""
| _ -> false

(* The generic params that the body of the closure `path` mentions:those of the fn it is in, in the order of the closure's generic args.
   SOUNDNESS (G288): with the names they have in the closure's own crate. So not read off from the decoded generic args of the closure's type: these
   have the names from the original crate, so if the verified crate names its params otherwise (say, swaps `T` and `U`), the closure's `T` would get the
   wrong arg. They are read off from the expression that creates the closure, where the generic args are the params of the fn themselves. *)
let closure_generic_params bodies path: generic_param_def list =
  let gen_args_of_statement (statement: statement) =
    match statement.kind with
      Assign {rhs_rvalue=Aggregate {aggregate_kind=Closure {closure_id; gen_args}}} when closure_id = path -> Some gen_args
    | _ -> None
  in
  let gen_args_of_body (_, (body: body)) =
    List.concat_map (fun (bb: basic_block) -> List.filter_map gen_args_of_statement bb.statements) body.basic_blocks
  in
  let param_of_gen_arg (arg: generic_arg): generic_param_def =
    match arg.kind with
      Lifetime {id} -> {name=id; kind=Lifetime}
    | Type {kind=Param name} -> {name; kind=Type}
    | Const {kind=Param {name}} -> {name; kind=Const}
    | _ -> failwith (Printf.sprintf "Cannot inline %s: a generic argument is not a generic parameter" path)
  in
  (* The last three args are the closure's kind, its signature and the types of its captures. *)
  let params_of_gen_args gen_args = List.map param_of_gen_arg (List.filteri (fun i _ -> i < List.length gen_args - 3) gen_args) in
  match List.sort_uniq compare (List.map params_of_gen_args (List.concat_map gen_args_of_body bodies)) with
    [params] ->
    (* Two params can have the same name: `impl Tr` as the type of two arguments *)
    let names = List.filter_map (fun ({name; kind}: generic_param_def) -> if kind = Lifetime then None else Some name) params in
    if List.length (List.sort_uniq compare names) <> List.length names then
      failwith (Printf.sprintf "Cannot inline %s: two generic parameters have the same name" path);
    params
  | [] -> failwith (Printf.sprintf "Cannot inline %s: the expression that creates it was not found" path)
  | _ -> failwith (Printf.sprintf "Cannot inline %s: it is created with different generic arguments" path)

(* Soundness (G321): generic parameters are looked up by name, but each `impl Tr` in a fn's parameters is one named `impl Tr`. *)
let check_generic_names_distinct def_path names =
  let rec iter = function
    [] -> ()
  | name::names ->
    if List.mem name names then failwith (Printf.sprintf "%s has two generic parameters named %s; that is not supported" def_path name);
    iter names
  in
  iter names

(* Whether dropping a value of this type certainly does nothing. (For generic code, rustc generates a drop of each value that may need
   one; for a specialized copy of it, it leaves it out if the type does not need it.) The ranges of std are structs without a Drop impl.

   Such drops are skipped in every body, not only in those of copies, and in both versions. That is sound. Drop elaboration is done in
   this MIR, so `Drop` runs the drop glue of the place's type and goes to `target`. For these types the glue is empty: it reads and
   writes nothing, runs no code of the crate, and cannot panic, so the unwind edge is never taken. So the program does the same with a
   `Goto` to `target`, which is also skipped if it does not jump back. Not skipping the drop of a local does not keep its storage
   alive either: StorageDead is a statement of its own. The type is that of the local after substitution of the generic arguments
   of inlined calls, and a type parameter, an opaque type and any other Adt give false. A crate cannot add a Drop impl to one of
   these types, and a crate with items that look like those of std is refused (see std_lookalikes). *)
let rec drop_is_no_op = function
  Bool | Int _ | UInt _ | Char | Float _ | RawPtr _ | Ref _ | FnDef _ | FnPtr _ | Never -> true
| Tuple tys -> List.for_all drop_is_no_op tys
| Array (ty, _) -> drop_is_no_op ty
| Adt (name, Struct, [Type ty]) -> List.mem (canonicalize_item_name name) ["std::ops::Range"; "std::ops::RangeInclusive"] && drop_is_no_op ty
| _ -> false

(* Values of these types contain no references and no boxes, and dropping them does nothing. Type parameters are not among them. *)
let rec is_plain_data = function
  Bool | Int _ | UInt _ | Char -> true
| Tuple tys -> List.for_all is_plain_data tys
| Adt (name, Struct, [Type ty]) -> canonicalize_item_name name = "std::num::NonZero" && is_plain_data ty
| _ -> false

(* For a call of Option::map_or with these generic args: `Some [T; A]`, for option_map_or_err, if the call is replaced by that.
   SOUNDNESS: the fn that it is given must be the constructor Result::Err itself. A call of that only makes the value: it runs no other code, and cannot
   panic. A closure or another fn is not supported here: for those, the checks of G330 (see vf_mir_exporter/src/inlined.rs) are needed.
   T and A must be plain data, because
   - map_or requires that the references it is given are valid, and protects them until it returns. Inlining loses that (G330).
   - map_or drops `default` if the option is Some, and option_map_or_err does not (compare G332). *)
let args_of_map_or_err = function
  [Type t; Type (Adt (result, Enum, [Type a; Type e])); Type (FnDef (fn, fn_args))]
  when canonicalize_item_name result = "std::result::Result" &&
       List.mem (canonicalize_item_name fn) ["std::prelude::v1::Err"; "std::result::Result::Err"] && (* rustc gives the path in the prelude *)
       e = t && fn_args = [Type a; Type t] && is_plain_data t && is_plain_data a ->
  Some [Type t; Type a]
| _ -> None

(* SOUNDNESS (G353): the fns in fns_to_be_inlined of which a call is not inlined in the original program, because something could conflict with the
   references that the call is given:
   - Box::into_inner runs the allocator's `deallocate`, which can be any code. The allocator, which is an argument too, can contain references.
   - NonNull::as_mut makes a mutable reference to what the NonNull points to. That can be the NonNull itself, which its `&mut self` points to.
     Such a call is inlined if that is impossible: see is_given_unshared_local.
   The others run no code of other crates, apart from the closure that they are given (see is_closure_not_to_inline):
   - NonNull::as_ref and Box::as_ptr are given one shared reference. They read all that it points to, and write nothing.
   - Option::map and unwrap_or_else, and Result::map and map_err, move values and call the closure. KNOWN HOLE (G352): that is not enough. Moving a
     reference requires that it is valid, and this checker does not treat the move of a local as a step. So the closure can return a reference that is
     no longer valid. *)
let fns_not_to_inline_in_original = ["std::boxed::Box::<T, A>::into_inner"; "std::ptr::NonNull::<T>::as_mut"]

(* Whether the block ends with a call that is only given `&mut x`, for a local x whose address is taken nowhere else in the fn. Then the value of x, which
   is older than that reference, cannot be a pointer that may be used to access x. An example is `f().as_mut()`. *)
let is_given_unshared_local (bb: basic_block_info) =
  let borrows_of x =
    bb#fn_statements |> List.filter (fun ({kind}: statement) ->
      match kind with
        Assign {rhs_rvalue=Ref {place={local}}} | Assign {rhs_rvalue=RawPtr {place={local}}} -> local.name = x
      | _ -> false)
  in
  let assignments_to x =
    bb#fn_statements |> List.filter (fun ({kind}: statement) ->
      match kind with
        Assign {lhs_place={local}} -> local.name = x
      | _ -> false)
  in
  match bb#terminator.kind with
    Call {args=[Move {local={name=r}; projection=[]}]} ->
    begin match assignments_to r with
      [{kind=Assign {lhs_place={projection=[]}; rhs_rvalue=Ref {bor_kind=Mut; place={local={name=x}; projection=[]}}}} as borrow] ->
      List.memq borrow bb#statements && List.length (borrows_of x) = 1 && borrows_of r = []
    | _ -> false
    end
  | _ -> false

let ends_with_array_to_slice_coercion (bb: basic_block_info) =
  match bb#terminator.kind with
    Call {is_array_to_slice_coercion} -> is_array_to_slice_coercion
  | _ -> false

(* If the block ends with a call that is not to be inlined in the original program: the fn that is called.
   For as_mut_slice, see check_codepos_refines_codepos. *)
let call_not_to_inline_in_original (bb: basic_block_info) =
  match bb#terminator.kind with
    Call {func=Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name}}}}}} ->
    let fn = canonicalize_item_name name in
    if fn = array_as_mut_slice.def_path then Some fn else
    if List.mem fn fns_not_to_inline_in_original && not (fn = "std::ptr::NonNull::<T>::as_mut" && is_given_unshared_local bb) then Some fn else None
  | _ -> None

(* Calls for which `is_call_not_to_inline` holds are not inlined. It is given the block that ends with the call.
   `has_mapped_fn`: whether the verified crate has a named fn in place of the closure with this path, for Option::map (see closure_fn_marker). Then
   Option::map is inlined, but the call of the closure in it is not. *)
let rec process_commands is_call_not_to_inline has_mapped_fn bodies (local_tys: local_tys) (env: env) opnds (i_bb: basic_block_info) i_s (ss_i: command list) =
  let load_from_lv_path: 'r. local_variable_path -> (string -> 'r) -> (term -> 'r) -> 'r = fun localPath fallback cont ->
    begin match List.assoc localPath env with
      Value v -> cont v
    | Address v -> fallback "Locals whose address is taken"
    end
  in
  let load_from_local: 'r. local_decl_id -> (string -> 'r) -> (term -> 'r) -> 'r = fun local fallback cont ->
    let localPath = {lv_caller=i_bb#id.bb_caller; lv_name=local.name} in
    load_from_lv_path localPath fallback cont
  in
  let eval_operand: 'r. operand -> (string -> 'r) -> (term -> 'r) -> 'r = fun operand fallback cont ->
    match operand with
      Move place | Copy place ->
      begin match place.projection with
        [] -> load_from_local place.local fallback cont
      | [Deref] ->
        load_from_local place.local fallback @@ fun v ->
        begin match v with
          AddressOfNonMutLocal (_, lv_path) when is_known_to_be_live lv_path env ->
          load_from_lv_path lv_path fallback cont
        | _ -> fallback "Dereferences"
        end
      | [Field {index}] ->
        load_from_local place.local fallback @@ fun v ->
        begin match v with
          Closure (_, _, vs) -> cont (List.nth vs (Stdint.Uint32.to_int index))
        | _ -> fallback "Field projections"
        end
      | _ -> fallback "Place projections"
      end
    | Constant {
        const=Val {
          const_value=ZeroSized;
          ty={kind=Tuple []}
        }
      } ->
      cont (Tuple [])
    | Constant constant -> fallback "Constants"
  in
  let rec eval_operands operands fallback cont =
    match operands with
      [] -> cont []
    | operand::operands ->
      eval_operand operand fallback (fun v -> eval_operands operands fallback (fun vs -> cont (v::vs)))
  in
  let inline_call0 funcName generic_params substs call (body: body) =
    let {args; destination; target; unwind_action} = call in
    let args = args |> List.map @@ fun (arg: operand) ->
      match arg with
        Constant constant -> eval_const_operand i_bb#genv constant
      | _ ->
      eval_operand arg (fun msg -> failwith (msg ^ " are not yet supported as arguments of inlined calls")) (fun v -> v)
    in
    let caller = Some i_bb#id in
    check_generic_names_distinct funcName (generic_params |> List.filter_map (fun ({name; kind}: generic_param_def) -> if kind = Lifetime then None else Some name));
    let genv =
      let rec iter lifetimes types consts (generic_params: generic_param_def list) substs =
        match generic_params, substs with
          [], [] -> {lifetimes; types; consts}
        | {name; kind=Lifetime}::generic_params, Lifetime lifetime::substs ->
          iter ((name, lifetime)::lifetimes) types consts generic_params substs
        | {name; kind=Type}::generic_params, Type ty::substs ->
          iter lifetimes ((name, ty)::types) consts generic_params substs
        | {name; kind=Const}::generic_params, Const const::substs ->
          iter lifetimes types ((name, const)::consts) generic_params substs
      in
      iter [] [] [] generic_params substs
    in
    if !verbosity >= verbosity_call then Printf.printf "Entering inlined call of %s with genv=%s\n" funcName (string_of_genv genv);
    let bbs = Array.of_list body.basic_blocks in
    let locals = Array.of_list body.local_decls in
    register_local_tys local_tys caller genv body.local_decls;
    let env = List.mapi (fun i v -> let x = local_name locals (i + 1) in {lv_caller=caller; lv_name=x}, Value v) args @ env in
    let env =
      let storage = initial_storage caller body in
      storage @ List.filter (fun (x, _) -> not (List.mem_assoc x storage)) env
    in
    let caller_info =
      match target with
        Nothing -> failwith "Diverging inlined calls are not yet supported"
      | Something {index} -> Some (locals.(0).id.name, destination, i_bb#sibling (Stdint.Uint32.to_int index))
    in
    let rec bb_info_of predecessors i: basic_block_info =
      let callee_bb_id = {bb_caller=caller; bb_index=i} in
      let cmds = List.concat_map commands_of_statement bbs.(i).statements in
      object
      method id = callee_bb_id
      method predecessors = predecessors
      method genv = genv
      method statements = bbs.(i).statements
      method fn_statements = List.concat_map (fun (bb: basic_block) -> bb.statements) (Array.to_list bbs)
      method commands = cmds
      method terminator = bbs.(i).terminator
      method to_string = string_of_basic_block_path callee_bb_id
      method sibling i' = bb_info_of (i::predecessors) i'
      method caller = caller_info
    end in
    let bb0 = bb_info_of [] 0 in
    process_commands is_call_not_to_inline has_mapped_fn bodies local_tys env [] bb0 0 bb0#commands (* TODO: deal with unwind_action *)
  in
  let inline_call funcName substs call (body: body) =
    inline_call0 funcName body.generics substs call body
  in
  let done_ () = 
    (env, opnds, i_bb, i_s, ss_i)
  in
  match ss_i with
    [] ->
    assert (opnds = []);
    begin match i_bb#terminator.kind with
      Call ({func=Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=funcName}; substs}}}}} as call) ->
      let funcPath = funcName in
      let funcName = canonicalize_item_name funcName in
      let substs = List.map (decode_gen_arg i_bb#genv) substs in
      if funcName = "std::ops::FnOnce::call_once--VeriFast" then
        (* SOUNDNESS: this pattern match fails if, say, Option::map is given a fn instead of a closure. Before that can be supported, the checks of G330
           (see vf_mir_exporter/src/inlined.rs) must be done for fns, too. They are only done for closures. *)
        let [Type (Closure (closureName, closureGenArgs)); Type (Tuple paramTypes)] = substs in
        if has_mapped_fn closureName then done_ () else
        let body = find_body_to_inline bodies closureName in
        if !verbosity >= verbosity_call then Printf.printf "======== Inlined function ========\n%s" (Stringifier.string_of_body body);
        let closureGenArgs = Array.of_list closureGenArgs in
        let closureGenArgs = Array.to_list @@ Array.sub closureGenArgs 0 (Array.length closureGenArgs - 3) in
        inline_call0 closureName (closure_generic_params bodies closureName) closureGenArgs call body
      else if String.ends_with ~suffix:"__VeriFast_wrapper" funcName then
        inline_call funcName substs call (find_body_to_inline bodies funcPath)
      else if call.is_array_to_slice_coercion then
        if is_call_not_to_inline i_bb then done_ () else
        inline_call funcName (List.filter (function (Lifetime _: gen_arg) -> false | _ -> true) substs) call array_as_mut_slice
      else if funcName = "std::option::Option::<T>::map_or" then
        begin match args_of_map_or_err substs, call.args with
          Some substs, [option; default; _] -> inline_call funcName substs {call with args=[option; default]} option_map_or_err
        | _ -> done_ ()
        end
      else begin match List.assoc_opt funcName fns_to_be_inlined, substs with
        Some _, _ when is_call_not_to_inline i_bb -> done_ ()
      | Some body, [t; u; Type (Closure (path, _))]
        when funcName = "std::option::Option::<T>::map" && has_mapped_fn path && not (List.exists (is_closure_not_to_inline bodies) [t; u]) ->
        inline_call funcName substs call body
      | Some _, _ when List.exists (function Type (Closure (path, _)) -> has_mapped_fn path | _ -> false) substs -> done_ ()
      | inlined_fn, _ -> match inlined_fn with
        Some _ when List.exists (is_closure_not_to_inline bodies) substs -> done_ ()
      | Some body -> inline_call funcName substs call body
      | None -> done_ ()
      end
    | Return when i_bb#caller <> None ->
      let Some (returnLocalName, destinationPlace, destinationBb) = i_bb#caller in
      let returnLocalPath = {lv_caller=i_bb#id.bb_caller; lv_name=returnLocalName} in
      if destinationPlace.projection <> [] then failwith "Inlined calls whose destination place has a projection are not yet supported";
      begin match List.assoc returnLocalPath env with
        Value v ->
          let destinationLocalPath = {lv_caller=destinationBb#id.bb_caller; lv_name=destinationPlace.local.name} in
          begin match List.assoc_opt destinationLocalPath env with
            Some (Address _) -> failwith "Locals whose address is taken are not yet supported as return value destinations of inlined calls"
          | _ ->
            let env = end_storage_of_callee i_bb#id.bb_caller (update_env destinationLocalPath (Value v) env) in
            process_commands is_call_not_to_inline has_mapped_fn bodies local_tys env [] destinationBb 0 (List.concat_map commands_of_statement destinationBb#statements)
          end
      | Address _ -> failwith "The scenario where the result variable's address is taken is not yet supported for inlined calls"
      end
    | Goto {index} when not (List.mem (Stdint.Uint32.to_int index) i_bb#predecessors) -> (* Non-looping jump *)
      assert (opnds = []);
      let i_bb = i_bb#sibling (Stdint.Uint32.to_int index) in
      process_commands is_call_not_to_inline has_mapped_fn bodies local_tys env [] i_bb 0 i_bb#commands
    | Drop {place={local; projection=[]}; target={index}}
      when not (List.mem (Stdint.Uint32.to_int index) i_bb#predecessors) &&
           (match Lazy.force (Hashtbl.find local_tys {lv_caller=i_bb#id.bb_caller; lv_name=local.name}) with
              ty -> drop_is_no_op ty
            | exception Failure _ -> false (* A type that is not supported *)) ->
      let i_bb = i_bb#sibling (Stdint.Uint32.to_int index) in
      process_commands is_call_not_to_inline has_mapped_fn bodies local_tys env [] i_bb 0 i_bb#commands
    | _ -> done_ ()
    end
  | s::ss_i_plus_1 ->
    let cont env opnds =
      process_commands is_call_not_to_inline has_mapped_fn bodies local_tys env opnds i_bb (i_s + 1) ss_i_plus_1
    in
    match s with
      Store lhsPlace ->
        let rhsValue::opnds = opnds in
        let lhsProjection = lhsPlace.projection in
        if lhsProjection <> [] then
          done_ ()
        else
          let lhsLocalId = lhsPlace.local in
          let lhsLocalName = lhsLocalId.name in
          let lhsLocalPath = {lv_caller=i_bb#id.bb_caller; lv_name=lhsLocalName} in
          begin match List.assoc_opt lhsLocalPath env with
            Some (Address _) -> done_ ()
          | _ ->
            let env = update_env lhsLocalPath (Value rhsValue) env in
            cont env opnds
          end
    | LoadLocal localId ->
      load_from_local localId (fun msg -> done_ ()) (fun v -> cont env (v::opnds))
    | Constant {const} -> cont env (eval_mir_const i_bb#genv const::opnds)
    | Repeat count ->
      let v::opnds = opnds in
      cont env (RepeatTerm (v, decode_const_expr i_bb#genv count)::opnds)
    | Deref ->
      let v::opnds = opnds in
      begin match v with
        (* SOUNDNESS: if the local might be dead, this might be UB. Then don't look up its value, so that the locals of the two programs get paired
           (see check_storage). *)
        AddressOfNonMutLocal (_, lv_path) when is_known_to_be_live lv_path env ->
        load_from_lv_path lv_path (fun msg -> done_ ()) (fun v -> cont env (v::opnds))
      | _ -> done_ ()
      end
    | Field index ->
      let v::opnds = opnds in
      begin match v with
        StructValue (_, vs) -> cont env (List.nth vs index::opnds)
      | EnumValue (_, variant_id, vs) -> cont env (List.nth vs index::opnds)
      | Tuple vs -> cont env (List.nth vs index::opnds)
      | Closure (_, _, vs) -> cont env (List.nth vs index::opnds)
      | _ -> cont env (FieldTerm (v, index)::opnds)
      end
    | Downcast variant_idx ->
      (* A function of the enum value: two reads of one variant of equal values give equal results. *)
      let v::opnds = opnds in
      cont env (DowncastTerm (v, variant_idx)::opnds)
    | Aggregate (Adt {adt_kind=StructKind; adt_id={name}; gen_args}, n) ->
      let vs, opnds = popn n opnds in
      cont env (StructValue (Adt (canonicalize_item_name name, Struct, List.map (decode_gen_arg i_bb#genv) gen_args), vs)::opnds)
    | Aggregate (Adt {adt_kind=EnumKind; variant_id; adt_id={name}; gen_args}, n) ->
      let vs, opnds = popn n opnds in
      cont env (EnumValue (Adt (canonicalize_item_name name, Enum, List.map (decode_gen_arg i_bb#genv) gen_args), variant_id, vs)::opnds)
    | Aggregate (Tuple, n) ->
      let vs, opnds = popn n opnds in
      cont env (Tuple vs::opnds)
    | Aggregate (Closure {closure_id; gen_args}, n) ->
      let vs, opnds = popn n opnds in
      cont env (Closure (canonicalize_def_path closure_id, List.map (decode_gen_arg i_bb#genv) gen_args, vs)::opnds)
    | RawPtr raw_ptr_data ->
      begin match raw_ptr_data.place.projection with
        [Deref] ->
          let placeLocalPath = {lv_caller=i_bb#id.bb_caller; lv_name=raw_ptr_data.place.local.name} in
          begin match List.assoc placeLocalPath env with
            Value placeValue ->
            cont env (placeValue::opnds)
          | Address _ -> done_ ()
          end
      | _ -> done_ ()
      end
    | Ref {bor_kind=Shared; place={local; local_is_mutable=false; projection=[]}} ->
      let placeLocalPath = {lv_caller=i_bb#id.bb_caller; lv_name=local.name} in
      cont env (AddressOfNonMutLocal (object end, placeLocalPath)::opnds)
    | Ref {bor_kind=Shared; place={local; projection=[Deref]}} ->
      load_from_local local (fun msg -> done_ ()) @@ fun v ->
      begin match v with
        AddressOfNonMutLocal (o, lv_path) ->
        cont env (AddressOfNonMutLocal (o, lv_path)::opnds)
      | _ -> done_ ()
      end
    | SourceInfo sourceInfo ->
      if !verbosity >= verbosity_stmt then Printf.printf "INFO: at %s\n" (string_of_span sourceInfo.span);
      cont env opnds
    | BeginStorage {name} -> cont (begin_storage {lv_caller=i_bb#id.bb_caller; lv_name=name} env) opnds
    | EndStorage {name} -> cont (end_storage {lv_caller=i_bb#id.bb_caller; lv_name=name} env) opnds
    | _ -> done_ ()

(* When this is raised, both variables did not yet have their address taken *)
exception LocalAddressTaken of local_variable_path (* x0 *) * local_variable_path (* x1 *)

let local_address_taken path0 path1 =
  raise (LocalAddressTaken (path0, path1))

let rec values_equal (env0: env) (env1: env) (v0: term) (v1: term): bool =
  match v0, v1 with
  | AddressOfNonMutLocal (_, lv_path0), AddressOfNonMutLocal (_, lv_path1) ->
      begin match List.assoc lv_path0 env0, List.assoc lv_path1 env1 with
        Value v0, Value v1 when values_equal env0 env1 v0 v1 ->
          local_address_taken lv_path0 lv_path1
      | Address a1, Address a2 when values_equal env0 env1 a1 a2 -> true
      | _ -> false
      end
  (* Aggregates of the same type with equal components are equal. E.g. the argument tuple of a closure call `f(&x)`. *)
  | Tuple vs0, Tuple vs1 -> value_lists_equal env0 env1 vs0 vs1
  | StructValue (ty0, vs0), StructValue (ty1, vs1) -> ty0 = ty1 && value_lists_equal env0 env1 vs0 vs1
  | Closure (id0, args0, vs0), Closure (id1, args1, vs1) -> id0 = id1 && args0 = args1 && value_lists_equal env0 env1 vs0 vs1
  | EnumValue (ty0, variant0, vs0), EnumValue (ty1, variant1, vs1) -> ty0 = ty1 && variant0 = variant1 && value_lists_equal env0 env1 vs0 vs1
  | _, _ -> v0 = v1
and value_lists_equal env0 env1 vs0 vs1 =
  List.length vs0 = List.length vs1 && List.for_all2 (values_equal env0 env1) vs0 vs1

let check_place_element_refines_place_element index_locals_equal (elem0: place_elem) (elem1: place_elem) =
  match elem0, elem1 with
  | Index ({local=local0}: place_elem_index_data), Index ({local=local1}: place_elem_index_data) ->
    if not (index_locals_equal local0 local1) then failwith "Index: the index values are not equal"
  | ConstantIndex c0, ConstantIndex c1 ->
    if c0.offset <> c1.offset || c0.min_length <> c1.min_length || c0.from_end <> c1.from_end then
      failwith "ConstantIndex: the constant indices do not match"
  | Deref, Deref -> ()
  | Field field0, Field field1 ->
      let fieldIndex0 = field0.index in
      let fieldIndex1 = field1.index in
      if fieldIndex0 <> fieldIndex1 then failwith "Field indices do not match"
  | BoxAsNonNull _, BoxAsNonNull _ -> ()
  | Subslice, Subslice -> failwith "PlaceElement::Subslice not supported"
  | Downcast variant_idx0, Downcast variant_idx1 ->
    if variant_idx0 <> variant_idx1 then failwith "Variant indices do not match"
  | OpaqueCast, OpaqueCast -> failwith "PlaceElement::OpaqueCast not supported"
  | _ -> failwith "Place elements do not match"

type place =
  Local of local_variable_path (* This place is a local variable whose address is never taken in this function *)
| LocalProjection of local_variable_path (* This place is a projection starting from the given local variable *)
| Nonlocal (* A "nonlocal place" is a place that is disjoint from all local variables whose address is never taken in this function *)

(* Checks that the place expressions either both evaluate to a local whose address is never taken,
   or both perform *the same* projection on local variables whose address is never taken,
   or both evaluate to *the same* "nonlocal place" (see definition above). *)
let check_place_refines_place (env0: env) caller0 place0 (env1: env) caller1 place1 =
  let placeLocalId0 = place0.local in
  let placeLocalName0 = placeLocalId0.name in
  let placeLocalPath0 = {lv_caller=caller0; lv_name=placeLocalName0} in
  let placeLocalId1 = place1.local in
  let placeLocalName1 = placeLocalId1.name in
  let placeLocalPath1 = {lv_caller=caller1; lv_name=placeLocalName1} in
  let placeLocalState0 = List.assoc_opt placeLocalPath0 env0 in
  let placeLocalState1 = List.assoc_opt placeLocalPath1 env1 in
  let placeProjection0 = place0.projection in
  let placeProjection1 = place1.projection in
  if List.length placeProjection0 <> List.length placeProjection1 then
    failwith "The two place expressions have a different number of projection elements";
  let index_locals_equal (local0: local_decl_id) (local1: local_decl_id) =
    match List.assoc_opt {lv_caller=caller0; lv_name=local0.name} env0, List.assoc_opt {lv_caller=caller1; lv_name=local1.name} env1 with
      Some (Value v0), Some (Value v1) -> values_equal env0 env1 v0 v1
    | _ -> false
  in
  List.iter2 (check_place_element_refines_place_element index_locals_equal) placeProjection0 placeProjection1;
  match placeLocalState0, placeLocalState1 with
    Some (Address a1), Some (Address a2) ->
      if not (values_equal env0 env1 a1 a2) then failwith "The addresses of the two places are not equal";
      Nonlocal, Nonlocal
  | Some (Address _), _ | _, Some (Address _) -> failwith "Place expressions do not match"
  | _, _ ->
    (* OK, neither local has its address taken *)
    match placeProjection0 with
      [] -> Local placeLocalPath0, Local placeLocalPath1
    | es when List.mem (Deref: place_elem) es ->
      begin match placeLocalState0, placeLocalState1 with
        Some (Value v0), Some (Value v1) when values_equal env0 env1 v0 v1 -> ()
      | _ -> failwith "The addresses being dereferenced are not equal"
      end;
      Nonlocal, Nonlocal
    | _ ->
      (* if a local is projected, give up trying to track its value *)
      LocalProjection placeLocalPath0, LocalProjection placeLocalPath1

let check_operand_refines_operand i genv0 env0 span0 caller0 operand0 genv1 env1 span1 caller1 operand1 =
  match operand0, operand1 with
    (Move placeExpr0|Copy placeExpr0), (Move placeExpr1|Copy placeExpr1) ->
      begin match check_place_refines_place env0 caller0 placeExpr0 env1 caller1 placeExpr1 with
        (Local x0, Local x1) | (LocalProjection x0, LocalProjection x1) ->
          begin match List.assoc x0 env0, List.assoc x1 env1 with
            Value v0, Value v1 -> if not (values_equal env0 env1 v0 v1) then failwith (Printf.sprintf "The values of the %d'th operand of %s and %s are not equal: %s versus %s" i (string_of_span span0) (string_of_span span1) (string_of_term v0) (string_of_term v1))
          | Address a1, Address a2 -> if not (values_equal env0 env1 a1 a2) then failwith (Printf.sprintf "The addresses of the %d'th operand of %s and %s are not equal" i (string_of_span span0) (string_of_span span1))
          | _ -> failwith "Operand mismatch"
          end
      | Nonlocal, Nonlocal -> ()
        end
  | Constant const_operand_cpn0, Constant const_operand_cpn1 ->
    let term0 = eval_const_operand genv0 const_operand_cpn0 in
    let term1 = eval_const_operand genv1 const_operand_cpn1 in
    if term0 <> term1 then failwith (Printf.sprintf "The constants %s at %s and %s at %s are not equal" (string_of_term term0) (string_of_span span0) (string_of_term term1) (string_of_span span1))
  | Constant const_operand_cpn0, (Move {local={name=x1}; projection=[]}|Copy {local={name=x1}; projection=[]}) ->
    (* E.g. a parameter of an inlined function whose argument is a constant: the local must hold that constant. *)
    let term0 = eval_const_operand genv0 const_operand_cpn0 in
    begin match List.assoc_opt {lv_caller=caller1; lv_name=x1} env1 with
      Some (Value term1) when term0 = term1 -> ()
    | _ -> failwith (Printf.sprintf "The constant %s at %s and the operand at %s are not equal" (string_of_term term0) (string_of_span span0) (string_of_span span1))
    end
  | RuntimeChecks checks0, RuntimeChecks checks1 ->
    begin match checks0, checks1 with
    | UbChecks, UbChecks -> ()
    | ContractChecks, ContractChecks -> ()
    | OverflowChecks, OverflowChecks -> ()
    | _ -> failwith "Operand::RuntimeChecks: checks do not match"
    end
  | _ -> failwith "Operand kinds do not match"

let check_aggregate_kind_refines_aggregate_kind genv0 (aggregate_kind0: aggregate_kind) genv1 (aggregate_kind1: aggregate_kind) =
  match aggregate_kind0, aggregate_kind1 with
    Array elemTy0, Array elemTy1 ->
    let elemTy0 = decode_ty genv0 elemTy0 in
    let elemTy1 = decode_ty genv1 elemTy1 in
    if elemTy0 <> elemTy1 then failwith "Aggregate::Array: element types do not match"
  | Tuple, Tuple -> ()
  | Adt adt_data0, Adt adt_data1 ->
    let adt_id0 = adt_data0.adt_id in
    let adt_id0 = adt_id0.name in
    let adt_id1 = adt_data1.adt_id in
    let adt_id1 = adt_id1.name in
    if adt_id0 <> adt_id1 then failwith "Aggregate::Adt: ADT names do not match";
    let variant_idx0 = adt_data0.variant_idx in
    let variant_idx1 = adt_data1.variant_idx in
    if variant_idx0 <> variant_idx1 then failwith "Aggregate::Adt: variant indices do not match";
    let genArgs0 = adt_data0.gen_args in
    let genArgs1 = adt_data1.gen_args in
    if List.map (decode_gen_arg genv0) genArgs0 <> List.map (decode_gen_arg genv1) genArgs1 then failwith "Aggregate::Adt: generic arguments do not match";
    let union_active_field_idx0 = adt_data0.union_active_field in
    let union_active_field_idx1 = adt_data1.union_active_field in
    if union_active_field_idx0 <> union_active_field_idx1 then failwith "Aggregate::Adt: union active field indices do not match";
    ()
  | Closure _, Closure _ -> failwith "Aggregate::Closure not supported"
  | Coroutine, Coroutine -> failwith "Aggregate::Coroutine not supported"
  | CoroutineClosure, CoroutineClosure -> failwith "Aggregate::CoroutineClosure not supported"
  | RawPtr, RawPtr -> failwith "Aggregate::RawPtr not supported"
  | _ -> failwith "Aggregate kinds do not match"
      
let check_aggregate_refines_aggregate genv0 env0 span0 caller0 aggregate0 genv1 env1 span1 caller1 aggregate1 =
  let operands0 = aggregate0.operands in
  let operands1 = aggregate1.operands in
  if List.length operands0 <> List.length operands1 then failwith "The two aggregate expressions have a different number of operands";
  List.iteri (fun i (operand0, operand1) -> check_operand_refines_operand i genv0 env0 span0 caller0 operand0 genv1 env1 span1 caller1 operand1) (List.combine operands0 operands1);
  let aggregate_kind0 = aggregate0.aggregate_kind in
  let aggregate_kind1 = aggregate1.aggregate_kind in
  check_aggregate_kind_refines_aggregate_kind genv0 aggregate_kind0 genv1 aggregate_kind1

(* The text in Unsize is for error messages only, and has the names that the generic params have in the function itself.
   So the caller must also compare the two operand types and the two target types, decoded with the generic_env of each function. *)
let is_same_cast_kind (kind0: cast_kind) (kind1: cast_kind) =
  match kind0, kind1 with
    Unsize _, Unsize _ -> true
  | _ -> kind0 = kind1

(* Whether this borrow can allow more than an ordinary one of the same kind would. In Stacked Borrows, an ordinary `&mut` is a write, but a two-phase
   one is not: older pointers to the place stay usable, and the new reference stays usable after other accesses (G404). So it only has the original
   program's two-phase borrow as its counterpart. The reverse is fine: an ordinary borrow in the verified program only causes more UB. *)
let allows_more_than_ordinary (ref_data: rvalue_ref_data) = ref_data.is_two_phase && not ref_data.is_same_as_ordinary

let check_bor_kinds_match (ref0: rvalue_ref_data) (ref1: rvalue_ref_data) =
  if ref0.bor_kind <> ref1.bor_kind then failwith "Ref: The bor_kinds do not match";
  if allows_more_than_ordinary ref1 && not ref0.is_two_phase then
    failwith "Ref: The original program has an ordinary `&mut` borrow where the verified program has a two-phase one, which allows more"

(* If the commands start with `x = &..`: the number of reborrows `y = &*x; z = &*y; ..` that follow it directly *)
let rec nb_reborrows (cmds: command list) =
  let rec skip: command list -> command list = function
    (SourceInfo _ | BeginStorage _ | EndStorage _)::cmds -> skip cmds
  | cmds -> cmds
  in
  match cmds with
    Ref _::Store {local={name=x}; projection=[]}::cmds ->
    begin match skip cmds with
      Ref {place={local={name}; projection=[Deref]}}::_ as cmds when name = x -> 1 + nb_reborrows cmds
    | _ -> 0
    end
  | _ -> 0

(* Checks that the two rvalues evaluate to the same value *)
let check_rvalue_refines_rvalue genv0 env0 span0 caller0 rhsRvalue0 genv1 env1 span1 caller1 rhsRvalue1 =
  match rhsRvalue0, rhsRvalue1 with
  Use operand0, Use operand1 ->
    check_operand_refines_operand 0 genv0 env0 span0 caller0 operand0 genv1 env1 span1 caller1 operand1
| Repeat {operand=operand0; count=count0}, Repeat {operand=operand1; count=count1} ->
  failwith "Rvalue::Repeat not supported"
| Ref ref_data_cpn0, Ref ref_data_cpn1 ->
  (* We ignore the region because it does not affect the run-time behavior *)
  check_bor_kinds_match ref_data_cpn0 ref_data_cpn1;
  let placeExpr0 = ref_data_cpn0.place in
  let placeExpr1 = ref_data_cpn1.place in
  begin match check_place_refines_place env0 caller0 placeExpr0 env1 caller1 placeExpr1 with
    (Local x0, Local x1) | (LocalProjection x0, LocalProjection x1) -> local_address_taken x0 x1
  | Nonlocal, Nonlocal -> ()
  end
| ThreadLocalRef, ThreadLocalRef -> failwith "Rvalue::ThreadLocalRef not supported"
| RawPtr raw_ptr_data_cpn0, RawPtr raw_ptr_data_cpn1 -> failwith "Rvalue::RawPtr not supported"
| Cast cast_data_cpn0, Cast cast_data_cpn1 ->
  check_operand_refines_operand 0 genv0 env0 span0 caller0 cast_data_cpn0.operand genv1 env1 span1 caller1 cast_data_cpn1.operand;
  if not (is_same_cast_kind cast_data_cpn0.kind cast_data_cpn1.kind) then failwith "Rvalue::Cast: cast kinds do not match";
  if decode_ty genv0 cast_data_cpn0.operand_ty <> decode_ty genv1 cast_data_cpn1.operand_ty then failwith "Rvalue::Cast: operand types do not match";
  if decode_ty genv0 cast_data_cpn0.ty <> decode_ty genv1 cast_data_cpn1.ty then failwith "Rvalue::Cast: types do not match"
| BinaryOp binary_op_data_cpn0, BinaryOp binary_op_data_cpn1 ->
  let op0 = binary_op_data_cpn0.operator in
  let op1 = binary_op_data_cpn1.operator in
  if op0 <> op1 then failwith "Rvalue::BinaryOp: operators do not match";
  let lhs0 = binary_op_data_cpn0.operandl in
  let lhs1 = binary_op_data_cpn1.operandl in
  check_operand_refines_operand 0 genv0 env0 span0 caller0 lhs0 genv1 env1 span1 caller1 lhs1;
  let rhs0 = binary_op_data_cpn0.operandr in
  let rhs1 = binary_op_data_cpn1.operandr in
  check_operand_refines_operand 1 genv0 env0 span0 caller0 rhs0 genv1 env1 span1 caller1 rhs1
| UnaryOp unary_op_data_cpn0, UnaryOp unary_op_data_cpn1 -> failwith "Rvalue::UnaryOp not supported"
| Aggregate aggregate_data_cpn0, Aggregate aggregate_data_cpn1 ->
  check_aggregate_refines_aggregate genv0 env0 span0 caller0 aggregate_data_cpn0 genv1 env1 span1 caller1 aggregate_data_cpn1
| Discriminant {place=place_cpn0}, Discriminant {place=place_cpn1} ->
  begin match check_place_refines_place env0 caller0 place_cpn0 env1 caller1 place_cpn1 with
    (Local x0, Local x1) | (LocalProjection x0, LocalProjection x1) -> if List.assoc x0 env0 <> List.assoc x1 env1 then failwith "The discriminees of the two rvalues are not equal"
  | Nonlocal, Nonlocal -> ()
  end

type loop_invariant = {
  consts0: (local_variable_path * term) list; (* (lv_path, t) means the value of local `lv_path` of the original program equals t *)
  consts1: (local_variable_path * term) list; (* (lv_path, t) means the value of local `lv_path` of the verified program equals t *)
  eqs: (local_variable_path * local_variable_path list) list (* For each local of the verified program, a list of the locals of the original program that have the same value at each iteration *);
  address_taken: (local_variable_path * local_variable_path) list (* (lv_path0, lv_path1) means the address of local `lv_path0` of the original program equals the address of local `lv_path1` of the verified program *)
}

type basic_block_status =
  Checking of basic_block_path (* i_bb1 *) * loop_invariant (* Candidate loop invariant *)
| Checked of basic_block_path (* i_bb1 *) * loop_invariant (* Loop invariant that was used to verify this loop. *)

exception RecheckLoop of basic_block_path (* i_bb0 *) (* When this is raised, the specified basic block's status has already been updated with a weakened candidate loop invariant *)

let string_of_loop_inv (loopInv: loop_invariant) =
  Printf.sprintf "{consts0: %s; consts1: %s; eqs: %s}"
    (String.concat "; " (List.map (fun (x, t) -> Printf.sprintf "%s: %s" (string_of_lv_path x) (string_of_term t)) loopInv.consts0))
    (String.concat "; " (List.map (fun (x, t) -> Printf.sprintf "%s: %s" (string_of_lv_path x) (string_of_term t)) loopInv.consts1))
    (String.concat "; " (List.map (fun (x, ys) -> Printf.sprintf "%s: [%s]" (string_of_lv_path x) (String.concat ", " (List.map string_of_lv_path ys))) loopInv.eqs))

let havoc_local_var_state = function
  Value _ -> Value (fresh_symbol ())
| Address _ -> Address (fresh_symbol ())

type unification_variable = {mutable unified_with: unification_variable option; mutable value: local_var_state}

let rec unwrap_unif_var x =
  match x.unified_with with
    None -> x
  | Some y -> unwrap_unif_var y

let unify v v' =
  let v = unwrap_unif_var v in
  let v' = unwrap_unif_var v' in
  if v != v' then v.unified_with <- Some v'

(* Produce an environment for the product program that satisfies only the equalities implied by the loop invariant. *)
let produce_loop_inv env0 env1 (loopInv: loop_invariant) =
  let env0 = env0 |> List.map @@ fun (x, v) ->
    let value =
      match List.assoc_opt x loopInv.consts0 with
        None ->
          if List.exists (fun (x0, x1) -> x = x0) loopInv.address_taken then
            Address (fresh_symbol ())
          else
            havoc_local_var_state v
      | Some t -> Value t
    in
    (x, {unified_with=None; value})
  in
  (* Havoc all locals of the verified crate that are not known to be equal to any locals of the original crate *)
  let env1 = List.map2 (fun (x, v) (x, ys) ->
      let v =
        match List.assoc_opt x loopInv.consts1 with
          None -> havoc_local_var_state v
        | Some t -> Value t
      in
      (x, let v = {unified_with=None; value=v} in List.iter (fun y -> unify v (List.assoc y env0)) ys; v)
    ) env1 loopInv.eqs
  in
  let env0 = List.map (fun (x, v) -> (x, (unwrap_unif_var v).value)) env0 in
  let env1 = List.map (fun (x, v) -> (x, (unwrap_unif_var v).value)) env1 in
  env0, env1

(*

Perform a simple dataflow analysis to check refinement. We establish a
one-to-one correspondence between local variables in both programs whose address
is taken. Since the execution of the verified program is angelic, we choose the
addresses of these variables to be the same as in the original program, and
similarly for global and heap-allocated variables. We check that the values
of all corresponding nonlocal (i.e. global or heap-allocated) variables, and the
values of corresponding locals whose address is taken, are equal at all times.
We don't attempt to track the specific values. Only for locals whose address is
not taken, we track the values.

*)

type generic_param_kind = Lifetime | Type | Const

type generic_param = string (* name *) * generic_param_kind

let decode_generic_param (generic_param: generic_param_def) =
  let name = generic_param.name in
  let kind =
    match generic_param.kind with
      Lifetime -> Lifetime
    | Type -> Type
    | Const -> Const
  in
  name, kind

let decode_generic_param_def (generic_param_def: generic_param_def) =
  let name = generic_param_def.name in
  let kind =
    match generic_param_def.kind with
      Lifetime -> Lifetime
    | Type -> Type
    | Const -> Const
  in
  name, kind

let decode_hir_generic_param (hir_generic_param: hir_generics_generic_param) =
  let name =
    match hir_generic_param.name with
      Plain ident -> ident.name.name
    | Fresh k -> Printf.sprintf "'__%s" (Stdint.Uint128.to_string (decode_uint128 k))
  in
  let kind =
    match hir_generic_param.kind with
      Lifetime -> Lifetime
    | Type -> Type
    | Const -> Const
  in
  name, kind

let check_clause_refines_clause genv0 clause0 genv1 clause1 =
  match clause0, clause1 with
    Outlives outlives_clause0, Outlives outlives_clause1 ->
      let region1_0 = outlives_clause0.region1 in
      let region1_1 = outlives_clause1.region1 in
      if region1_0 <> region1_1 then failwith "The two outlives clauses have different regions on the left-hand side";
      let region2_0 = outlives_clause0.region2 in
      let region2_1 = outlives_clause1.region2 in
      if region2_0 <> region2_1 then failwith "The two outlives clauses have different regions on the right-hand side"
  | Trait trait_clause0, Trait trait_clause1 ->
      let trait_id0 = trait_clause0.def_id in
      let trait_id1 = trait_clause1.def_id in
      if trait_id0 <> trait_id1 then failwith "The two trait clauses have different trait IDs";
      let bound_regions_map =
        match List.combine trait_clause0.bound_regions trait_clause1.bound_regions with
          exception Invalid_argument _ -> failwith "The two trait clauses have different numbers of bound regions"
        | map -> map
      in
      let genv0 = {genv0 with lifetimes=List.map (fun (x, y) -> (x, Region y)) bound_regions_map @ genv0.lifetimes} in
      let genv1 = {genv1 with lifetimes=List.map (fun (_, y) -> (y, Region y)) bound_regions_map @ genv1.lifetimes} in
      let generic_args0 = trait_clause0.args in
      let generic_args1 = trait_clause1.args in
      if List.map (decode_gen_arg genv0) generic_args0 <> List.map (decode_gen_arg genv1) generic_args1 then failwith "The two trait clauses have different generic arguments"
  | Projection projection_clause0, Projection projection_clause1 ->
      let proj_term0 = projection_clause0.projection_term in
      let proj_term1 = projection_clause1.projection_term in
      let proj_term_def_id0 = proj_term0.def_id in
      let proj_term_def_id1 = proj_term1.def_id in
      if proj_term_def_id0 <> proj_term_def_id1 then failwith "The two projection clauses have different alias identifiers";
      let bound_regions_map =
        match List.combine projection_clause0.bound_regions projection_clause1.bound_regions with
          exception Invalid_argument _ -> failwith "The two trait clauses have different numbers of bound regions"
        | map -> map
      in
      let genv0 = {genv0 with lifetimes=List.map (fun (x, y) -> (x, Region y)) bound_regions_map @ genv0.lifetimes} in
      let genv1 = {genv1 with lifetimes=List.map (fun (_, y) -> (y, Region y)) bound_regions_map @ genv1.lifetimes} in
      let proj_term_generic_args0 = proj_term0.args in
      let proj_term_generic_args1 = proj_term1.args in
      if List.map (decode_gen_arg genv0) proj_term_generic_args0 <> List.map (decode_gen_arg genv1) proj_term_generic_args1 then failwith "The two projection clauses have different alias generic arguments";
      let rhs0 = projection_clause0.term in
      let rhs1 = projection_clause1.term in
      begin match rhs0, rhs1 with
        Ty ty0, Ty ty1 ->
          if decode_ty genv0 ty0 <> decode_ty genv1 ty1 then failwith "The two projection clauses have different right-hand side types"
      | Const const0, Const const1 ->
          if decode_const_expr genv0 const0 <> decode_const_expr genv1 const1 then failwith "The two projection clauses have different right-hand side constants"
      end
  | ConstArgHasType cahty0, ConstArgHasType cahty1 ->
      if decode_const_expr genv0 cahty0.param <> decode_const_expr genv1 cahty1.param then failwith "The two const-arg-has-type clauses are about different constants";
      if decode_ty genv0 cahty0.ty <> decode_ty genv1 cahty1.ty then failwith "The two const-arg-has-type clauses have different types"
  | _ -> failwith "The two clauses have different kinds"

(* ignore_unneeded_mut_of_params: defined above find_body_to_inline, which uses it too. *)

(* Specialized copies of generic fns (G214)
   A contract cannot say much about a value of a type parameter, such as which values an `R: Iterator` yields. So the verified crate may
   have a copy of a generic fn `f` for particular type arguments, and call the copy where the original calls `f`. The copy has the name
   of `f` followed by `__VeriFast_specialized` and anything, is private, and has the same generic parameters (with the same names), except
   for some type parameters of `f`. What each of those stands for follows from the first parameter of `f` whose type it is: it is the type
   of that parameter of the copy. If there is no such parameter, but `f` returns a reference to that type, it is the type that the copy
   returns a reference to. E.g. `Output` in `fn f<I: SliceIndex<[T], Output = Output>, Output: ?Sized>(&mut self, index: I) -> &mut Output`.
   Each copy's body must refine the body of `f` with those types filled in. A call of `f` matches a call of the copy if its generic
   arguments are the ones that the copy is for. Then the copy does what `f` does with these arguments.
   Soundness: so it does not matter how the types are chosen, as long as it is done in the same way for the body and for the calls. *)
let specialized_marker = "__VeriFast_specialized"

(* `Some f` if this is the name of a specialized copy of `f`. *)
let specialized_fn_of name =
  match Str.search_backward (Str.regexp_string specialized_marker) name (String.length name - 1) with
    i ->
    let rest = String.sub name i (String.length name - i) in
    if String.contains rest ':' then None else Some (String.sub name 0 i)
  | exception Not_found -> None

(* Refuse types with lifetimes in them: these are erased in the bodies of the callers. *)
let rec check_specialized_ty: ty -> unit = function
  Bool | Int _ | UInt _ | Char | Float _ | Param _ -> ()
| Adt (_, _, args) ->
  args |> List.iter (fun (arg: gen_arg) ->
    match arg with
      Type ty -> check_specialized_ty ty
    | Const _ -> ()
    | Lifetime _ -> failwith "Specializing a type parameter to a type with lifetimes is not supported")
| Tuple tys -> List.iter check_specialized_ty tys
| RawPtr (ty, _) | Array (ty, _) -> check_specialized_ty ty
| ty -> failwith (Printf.sprintf "Specializing a type parameter to %s is not supported" (string_of_ty ty))

(* For a type parameter that `f` returns a reference to. It can also be `[T]`, which is what a range gives for `Output` in the example above.
   Soundness: the length of the slice is not part of the type. It is part of the returned reference, so it is compared as a part of that value: the copy must
   get the reference by the same steps as `f`, and the types in each cast are compared, with their element types. *)
let check_specialized_returned_ty: ty -> unit = function
  Slice elem_ty -> check_specialized_ty elem_ty
| ty -> check_specialized_ty ty

(* Named fns in place of closures (G214)
   VeriFast cannot verify a closure in a generic fn. So where the original has `g(a, |x, y| e)`, with `g<F: FnOnce(X, Y) -> R, R>(a: A, result: F) -> R`,
   the verified crate may have a specialized copy of g without the parameter `result`. Where g calls `result(x, y)`, the copy calls a named fn. If
   the closure is the only one in the fn `f`, the named fn is called `f__VeriFast_closure`.
   - The named fn's body must refine the closure's (see check_named_fn_refines_closure). So it does what the closure does.
   - The body of the copy must refine that of g, where F is the closure and R the result type of the copy. Only there does a call of the closure
     match a call of the named fn, and only if they are at the same point of the two bodies and have the same arguments.
   - A call of g matches a call of the copy if it is given this closure, and the generic arguments of the fn around the closure are those that the
     copy gives to the named fn, with the copy's own generic arguments filled in.
   So no call is inlined. That leaves the closure itself and its type. The exporter checks that there is no more to the closure than its code, and that g
   does nothing with it and with F but that one call (see named_closures.rs there).

   The same for Option::map (G330). Where the original has `o.map(|x| e)`, the verified crate may have
   `match o { None => None, Some(x) => Some(f__VeriFast_closure(c, x)) }`. Here the closure may have captures: they are the first parameters of the named fn.
   - Option::map is inlined in the original, up to the call of the closure. That call only matches a call of the named fn, with the captures and the
     closure's argument as its arguments, and with the generic arguments of the fn around the closure.
   - So the call of the closure is not lost, and the references that it is given stay protected until it returns. That is why the closure may do things that
     it may not do if it is inlined itself.
   - The borrows of the captures are steps of the original as always. So the verified version must make them at the same point: before it looks at `o`.
   The exporter checks the closure and what Option::map is given (see mapped_closure_problem). *)
let closure_fn_marker = "__VeriFast_closure"

(* `Some f` if this is the name of the named fn for the closure in `f`. *)
let fn_around_closure_of name =
  if String.ends_with ~suffix:closure_fn_marker name then Some (String.sub name 0 (String.length name - String.length closure_fn_marker)) else None

(* The closure that the named fn with this def path stands for, and its key *)
let closure_of_named_fn bodies0 bodies1 name: string * body =
  match List.find_opt (fun (_, (body1: body)) -> body1.def_path = name) bodies1 with
    None -> failwith (Printf.sprintf "The body of %s is not known" name)
  | Some (key, _) ->
    match fn_around_closure_of key with
      None -> failwith (Printf.sprintf "%s is not a named fn in place of a closure" name)
    | Some fn ->
      (* The closures in a fn are known by their numbers. These shift if one is left out, so there must be no others. *)
      let closures_in_fn bodies = bodies |> List.filter (fun (key, _) -> String.starts_with ~prefix:(fn ^ "::{closure#") key) in
      match closures_in_fn bodies0, closures_in_fn bodies1 with
        [closure], [] when fst closure = fn ^ "::{closure#0}" -> closure
      | _ -> failwith (Printf.sprintf "%s: the original of %s must have exactly one closure, and the verified version none" name fn)

(* The closures for which the verified crate has a named fn that may be called where Option::map calls the closure, and that fn. By their def paths. *)
let mapped_fns bodies0 bodies1: (string * string) list =
  bodies1 |> List.filter_map (fun (key, (body1: body)) ->
    if fn_around_closure_of key = None then None else
    let _, (closure: body) = closure_of_named_fn bodies0 bodies1 body1.def_path in
    if closure.mapped_fn_problem = "" then Some (closure.def_path, body1.def_path) else None)

(* Leave out the lifetimes that are generic arguments of a struct, enum, union or associated type, and if `in_refs` is true, those of shared references. The
   compiled code does not depend on these.
   Soundness: not in other types. E.g. `for<'a> fn(&'a u8)` and `fn(&'static u8)` are different types, also in the compiled code. *)
let rec erase_lifetimes ?(in_refs=false) (ty: ty): ty =
  let erase = erase_lifetimes ~in_refs in
  let erase_arg: gen_arg -> gen_arg = function
    Type ty -> Type (erase ty)
  | Const c -> Const c
  | Lifetime _ -> Lifetime (Region "'<erased>")
  in
  match ty with
    Bool | Int _ | UInt _ | Char | Float _ | Param _ -> ty
  | Adt (name, kind, args) -> Adt (name, kind, List.map erase_arg args)
  | Tuple tys -> Tuple (List.map erase tys)
  | RawPtr (ty, mutability) -> RawPtr (erase ty, mutability)
  | Array (ty, n) -> Array (erase ty, n)
  | Str when in_refs -> Str
  | Slice ty when in_refs -> Slice (erase ty)
  | Ref (_, ty, Not) when in_refs -> Ref (Region "'<erased>", erase ty, Not)
  | AliasProjection (name, args) when in_refs -> AliasProjection (name, List.map erase_arg args)
  | ty -> failwith (Printf.sprintf "A closure with a capture, parameter or result of type %s cannot be replaced by a named fn" (string_of_ty ty))

(* In a specialized copy: the call of a named fn in place of a closure *)
type closure_call = {
  closure_param: string; (* The type parameter F of the original fn *)
  closure_index: int; (* Which parameter of the original fn has type F *)
  closure_path: string;
  named_fn: string;
  named_fn_args: generic_arg list; (* As written in the copy *)
}

let closure_call_of bodies0 bodies1 (body0: body) (body1: body): closure_call option =
  let calls = body1.basic_blocks |> List.filter_map (fun (bb: basic_block) ->
    match bb.terminator.kind with
      Call {func=Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name}; substs}}}}} when fn_around_closure_of name <> None -> Some (name, substs)
    | _ -> None)
  in
  match calls with
    [] -> None
  | [named_fn, named_fn_args] ->
    let _, (closure: body) = closure_of_named_fn bodies0 bodies1 named_fn in
    if closure.named_fn_problem <> "" then
      failwith (Printf.sprintf "%s must not call a named function in place of %s: %s" body1.def_path closure.def_path closure.named_fn_problem);
    let generics1 = body1.impl_block_generics @ body1.generics in
    let candidates =
      body0.inputs |> List.mapi (fun i (ty: Vf_mir_decoder.ty) -> (i, ty)) |> List.filter_map (fun (i, (ty: Vf_mir_decoder.ty)) ->
        match ty.kind with
          Param x when List.mem x body0.only_called_type_params && not (List.mem {name=x; kind=Type} generics1) -> Some (i, x)
        | _ -> None)
    in
    begin match candidates with
      [closure_index, closure_param] -> Some {closure_param; closure_index; closure_path=closure.def_path; named_fn; named_fn_args}
    | _ -> failwith (Printf.sprintf "%s calls %s, but %s does not have exactly one parameter that could be the closure, and that it only calls, in one place" body1.def_path named_fn body0.def_path)
    end
  | _ -> failwith (Printf.sprintf "%s calls named fns in place of closures in more than one place" body1.def_path)

let without_closure_arg closure_call args =
  match closure_call with
    Some {closure_index} -> List.filteri (fun i _ -> i <> closure_index) args
  | None -> args

(* Whether these are the generic arguments of a call of a fn that a call of its specialized copy stands for. For the closure, `expected` has only the
   generic arguments of the fn around it. The other three (its kind, signature and captures) follow from these. *)
let specialized_args_match args expected =
  List.length args = List.length expected &&
  List.for_all2 (fun (arg: gen_arg) (expected: gen_arg) ->
    match arg, expected with
      Type (Closure (closure, args)), Type (Closure (expected_closure, expected_args)) when List.length args >= 3 ->
      let args_of_fn_around = List.filteri (fun i _ -> i < List.length args - 3) args in
      let without_lifetimes = List.filter (function (Lifetime _: gen_arg) -> false | _ -> true) in
      closure = expected_closure && without_lifetimes args_of_fn_around = without_lifetimes expected_args
    | _ -> arg = expected)
    args expected

(* The type that type parameter `x` of `body0` stands for in its specialized copy `body1` *)
let specialized_ty_arg closure_call genv1 (body0: body) (body1: body) x: ty =
  let inputs0 = without_closure_arg closure_call body0.inputs in
  if List.length inputs0 <> List.length body1.inputs then failwith "A fn and its specialized copy have a different number of parameters";
  let rec iter (inputs0: Vf_mir_decoder.ty list) inputs1 =
    match inputs0, inputs1 with
      {kind=Param y}::_, input1::_ when x = y -> let ty = decode_ty genv1 input1 in check_specialized_ty ty; ty
    | _::inputs0, _::inputs1 -> iter inputs0 inputs1
    | _ ->
      match closure_call with
        Some _ when body0.output.kind = Param x -> erase_lifetimes (decode_ty genv1 body1.output)
      | _ ->
        match closure_call, body0.output.kind, body1.output.kind with
          None, Ref {ty={kind=Param y}; mutability=mutability0}, Ref {ty; mutability=mutability1} when x = y && mutability0 = mutability1 ->
          let ty = decode_ty genv1 ty in check_specialized_returned_ty ty; ty
        | _ -> failwith (Printf.sprintf "The fn has no parameter of type %s, and does not return a reference to it, so it is not known what it stands for in the specialized copy" x)
  in
  match closure_call with
    Some {closure_param; closure_path; named_fn_args} when x = closure_param -> Closure (closure_path, List.map (decode_gen_arg genv1) named_fn_args)
  | _ -> iter inputs0 body1.inputs

(* If `func1` is a call of a specialized copy, returns the fn and the generic arguments that the call stands for, and the call of a named fn in place of a
   closure that the copy makes, if any. *)
let unspecialize_callee bodies0 bodies1 genv1 (func1: operand) =
  match func1 with
    Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name}; substs}}}} ->
    begin match specialized_fn_of name with
      None -> None
    | Some _ ->
      (* The def paths are unique; the keys of the bodies are what is compared with each other. *)
      let body1_with_key = List.find_opt (fun (_, (body1: body)) -> body1.def_path = name) bodies1 in
      let body0 = Option.bind body1_with_key (fun (key, _) -> Option.bind (specialized_fn_of key) (fun key0 -> List.assoc_opt key0 bodies0)) in
      match body0, body1_with_key with
        Some (body0: body), Some (_, (body1: body)) ->
        let name0 = body0.def_path in
        let args1 = List.map (decode_gen_arg genv1) substs in
        (* The parameters of the impl block come first, as in the generic arguments of a call. *)
        let generics0 = body0.impl_block_generics @ body0.generics in
        let generics1 = body1.impl_block_generics @ body1.generics in
        if List.length args1 <> List.length generics1 then failwith (Printf.sprintf "Call of %s: unexpected number of generic arguments" name);
        let args1 = List.map2 (fun (param: generic_param_def) arg -> (param, arg)) generics1 args1 in
        let genv =
          let find f = List.filter_map f args1 in
          {
            lifetimes=find (function ({name}, Lifetime r) -> Some (name, r) | _ -> None);
            types=find (function ({name}, Type ty) -> Some (name, ty) | _ -> None);
            consts=find (function ({name}, Const c) -> Some (name, c) | _ -> None)
          }
        in
        let closure_call = closure_call_of bodies0 bodies1 body0 body1 in
        let args0 = generics0 |> List.map (fun (param: generic_param_def) ->
          match List.assoc_opt param args1 with
            Some arg -> arg
          | None when param.kind = Type -> Type (specialized_ty_arg closure_call genv body0 body1 param.name)
          | None -> failwith (Printf.sprintf "Generic parameter %s of %s is missing in %s" param.name name0 name))
        in
        Some (name0, args0, closure_call)
      | _ -> failwith (Printf.sprintf "%s is a specialized copy of a function that is not in the original crate" name)
    end
  | _ -> None

(* `named_fn`: the key of `body1`, if it is a named fn in place of the closure with key `def_path`. Then `is_specialized` is true, too. *)
let check_body_refines_body ?(is_specialized=false) ?named_fn bodies0 bodies1 def_path body0 body1 =
  let closure_call = if is_specialized && named_fn = None then closure_call_of bodies0 bodies1 body0 body1 else None in
  let mapped_fns = mapped_fns bodies0 bodies1 in
  let body0 = ignore_unneeded_mut_of_params body0 in
  let body1 = ignore_unneeded_mut_of_params body1 in
  let error msg =
    Printf.printf "ERROR: %s\n" msg;
    Printf.printf "======== Original body ========\n%s\n" (Stringifier.string_of_body body0);
    Printf.printf "======== Verified body ========\n%s\n" (Stringifier.string_of_body body1);
    raise (RefinementCheckFailure msg)
  in
  if !verbosity >= verbosity_call then Printf.printf "Checking function body %s\n" def_path;
  let visibility0 = body0.visibility in
  let visibility1 = body1.visibility in
  if is_specialized then begin
    if visibility1 <> Restricted then failwith "A specialized copy of a function must be private"
  end else
    if visibility0 <> visibility1 then failwith "The two functions have different visibilities";
  let unsafety0 = body0.unsafety in
  let unsafety1 = body1.unsafety in
  (* We allow private functions to have different unsafety *)
  if not is_specialized && visibility0 = Public && unsafety0 = Safe && unsafety1 = Unsafe then failwith "The two functions have different unsafety";
  (* The body of a closure mentions the generic params of the function it is in. The bodies of the two enclosing functions
     have the same def path, so they are checked against each other too, with their params paired in the same way. *)
  let rec generics_of bodies def_path body =
    let own_generics =
      List.map decode_generic_param_def body.impl_block_generics
      @ List.map decode_hir_generic_param body.hir_generics.params
    in
    match Str.search_backward (Str.regexp_string "::{closure#") def_path (String.length def_path - 1) with
      i when String.index_from def_path i '}' = String.length def_path - 1 ->
      let parent_def_path = String.sub def_path 0 i in
      begin match List.assoc_opt parent_def_path bodies with
        Some parent_body -> generics_of bodies parent_def_path parent_body @ own_generics
      | None -> own_generics
      end
    | _ | exception Not_found -> own_generics
  in
  let generics0 = generics_of bodies0 def_path body0 in
  let generics1 = generics_of bodies1 (Option.value named_fn ~default:def_path) body1 in
  (* The lifetimes in the body of a closure are erased. *)
  let generics0 =
    if named_fn = None then generics0 else
    List.filter (fun (_, kind) -> kind <> Lifetime) generics0 @ List.filter (fun (_, kind) -> kind = Lifetime) generics1
  in
  [generics0; generics1] |> List.iter (fun generics -> check_generic_names_distinct def_path (generics |> List.filter_map (fun (name, kind) -> if kind = Lifetime then None else Some name)));
  let specialized_params, generics0 =
    if is_specialized then generics0 |> List.partition (fun (x, kind) -> kind = Type && not (List.mem (x, kind) generics1)) else [], generics0
  in
  if named_fn <> None && specialized_params <> [] then failwith "A named fn in place of a closure must have the generic parameters of the fn around the closure";
  if is_specialized then begin
    let without_lifetimes = List.filter (fun (_, kind) -> kind <> Lifetime) in
    if without_lifetimes generics0 <> without_lifetimes generics1 then failwith "The generic parameters of the specialized copy are not among those of the function"
  end;
  if List.length generics0 <> List.length generics1 then failwith "The two functions have a different number of generic parameters";
  let lft_params0, generics0 = List.partition (fun (_, kind) -> kind = Lifetime) generics0 in
  let lft_params1, generics1 = List.partition (fun (_, kind) -> kind = Lifetime) generics1 in
  let root_genv0, root_genv1 =
    let rec iter lifetimes0 lifetimes1 types0 types1 consts0 consts1 generics0 generics1 =
      match generics0, generics1 with
        [], [] -> {lifetimes=lifetimes0; types=types0; consts=consts0}, {lifetimes=lifetimes1; types=types1; consts=consts1}
      | (name0, Lifetime)::generics0, (name1, Lifetime)::generics1 ->
        iter ((name0, Region name0)::lifetimes0) ((name1, Region name0)::lifetimes1) types0 types1 consts0 consts1 generics0 generics1
      | (name0, Type)::generics0, (name1, Type)::generics1 ->
        iter lifetimes0 lifetimes1 ((name0, Param name0)::types0) ((name1, Param name0)::types1) consts0 consts1 generics0 generics1
      | (name0, Const)::generics0, (name1, Const)::generics1 ->
        iter lifetimes0 lifetimes1 types0 types1 ((name0, ParamConstExpr name0)::consts0) ((name1, ParamConstExpr name0)::consts1) generics0 generics1
      | _ -> failwith (Printf.sprintf "The two functions have different kinds of generic parameters: %s and %s" (String.concat ", " (List.map fst generics0)) (String.concat ", " (List.map fst generics1)))
    in
    let {lifetimes=lifetimes0}, {lifetimes=lifetimes1} = iter [] [] [] [] [] [] lft_params0 lft_params1 in
    (* The body of a default method of a trait mentions the trait's implicit type parameter `Self`, which is
       neither an impl block generic nor one of the method's own generics. Both bodies belong to the same
       trait method (they have the same def path), so `Self` is the same parameter in both. *)
    iter lifetimes0 lifetimes1 [("Self", Param "Self")] [("Self", Param "Self")] [] [] generics0 generics1
  in
  let root_genv0 =
    {root_genv0 with types=List.map (fun (x, _) -> (x, specialized_ty_arg closure_call root_genv1 body0 body1 x)) specialized_params @ root_genv0.types}
  in
  (* The clauses of a specialized copy need not be the same. It is private, so rustc has checked that they hold at each call. *)
  let clauses0 = if is_specialized then [] else body0.clauses in
  let clauses1 = if is_specialized then [] else body1.clauses in
  if List.length clauses0 <> List.length clauses1 then failwith "The two functions have a different number of clauses";
  let trait_clauses0, clauses0 = List.partition (function Trait _ -> true | _ -> false) clauses0 in
  let trait_clauses1, clauses1 = List.partition (function Trait _ -> true | _ -> false) clauses1 in
  if List.length trait_clauses0 <> List.length trait_clauses1 then failwith "The two functions have a different number of trait clauses";
  List.iter2 (fun clause0 clause1 -> check_clause_refines_clause root_genv0 clause0 root_genv1 clause1) trait_clauses0 trait_clauses1;
  let outlives_clauses0, clauses0 = List.partition (function Outlives _ -> true | _ -> false) clauses0 in
  let outlives_clauses1, clauses1 = List.partition (function Outlives _ -> true | _ -> false) clauses1 in
  if List.length outlives_clauses0 <> List.length outlives_clauses1 then failwith "The two functions have a different number of outlives clauses";
  List.iter2 (fun clause0 clause1 -> check_clause_refines_clause root_genv0 clause0 root_genv1 clause1) outlives_clauses0 outlives_clauses1;
  let projection_clauses0, clauses0 = List.partition (function Projection _ -> true | _ -> false) clauses0 in
  let projection_clauses1, clauses1 = List.partition (function Projection _ -> true | _ -> false) clauses1 in
  if List.length projection_clauses0 <> List.length projection_clauses1 then failwith "The two functions have a different number of projection clauses";
  List.iter2 (fun clause0 clause1 -> check_clause_refines_clause root_genv0 clause0 root_genv1 clause1) projection_clauses0 projection_clauses1;
  let cahty_clauses0, clauses0 = List.partition (function ConstArgHasType _ -> true | _ -> false) clauses0 in
  let cahty_clauses1, clauses1 = List.partition (function ConstArgHasType _ -> true | _ -> false) clauses1 in
  if List.length cahty_clauses0 <> List.length cahty_clauses1 then failwith "The two functions have a different number of const-arg-has-type clauses";
  List.iter2 (fun clause0 clause1 -> check_clause_refines_clause root_genv0 clause0 root_genv1 clause1) cahty_clauses0 cahty_clauses1;
  if clauses0 <> [] || clauses1 <> [] then failwith "Clause kind not supported";
  let inputs0 = body0.inputs in
  let inputs1 = body1.inputs in
  let inputs0 = List.map (decode_ty root_genv0) inputs0 in
  let inputs1 = List.map (decode_ty root_genv1) inputs1 in
  let erase_lifetimes_of_closure ty = if named_fn <> None then erase_lifetimes ~in_refs:true ty else ty in
  if List.map erase_lifetimes_of_closure (without_closure_arg closure_call inputs0) <> List.map erase_lifetimes_of_closure inputs1 then
    failwith "The two functions have different input types";
  let locals0 = Array.of_list body0.local_decls in
  let locals1 = Array.of_list body1.local_decls in
  (* If the output types are written in the same way, with generic params of the same names, they are the same. This
     also covers types decode_ty does not support, such as `impl Trait`. *)
  if not (body0.output = body1.output && lft_params0 = lft_params1 && generics0 = generics1)
     && (let erase ty = if closure_call <> None then erase_lifetimes ty else erase_lifetimes_of_closure ty in
         erase (decode_ty root_genv0 body0.output) <> erase (decode_ty root_genv1 body1.output)) then
    failwith "The two functions have different output types";
  let local_tys0: local_tys = Hashtbl.create 100 in
  let local_tys1: local_tys = Hashtbl.create 100 in
  register_local_tys local_tys0 None root_genv0 body0.local_decls;
  register_local_tys local_tys1 None root_genv1 body1.local_decls;
  (* The type of the returned value, also if the output type is `impl Trait` *)
  check_local_tys_match local_tys0 {lv_caller=None; lv_name=local_name locals0 0} local_tys1 {lv_caller=None; lv_name=local_name locals1 0};
  let inputs = List.map (fun _ -> fresh_symbol ()) inputs0 in
  let rec check_body_refines_body_core address_taken =
    let env0 = List.mapi (fun i v -> let x = {lv_caller=None; lv_name=local_name locals0 (i + 1)} in if List.mem_assoc x address_taken then [] else [x, Value v]) inputs |> List.flatten in
    let env1 = List.mapi (fun i v -> let x = {lv_caller=None; lv_name=local_name locals1 (i + 1)} in if List.exists (fun (x0, x1) -> x1 = x) address_taken then [] else [x, Value v]) (without_closure_arg closure_call inputs) |> List.flatten in
    let address_taken0, address_taken1 = address_taken |> List.map (fun (x0, x1) -> let a = fresh_symbol () in ((x0, Address a), (x1, Address a))) |> List.split in
    let env0 = address_taken0 @ env0 @ initial_storage None body0 in
    let env1 = address_taken1 @ env1 @ initial_storage None body1 in
    let bblocks0_statuses: (basic_block_path, basic_block_status) Hashtbl.t = Hashtbl.create 100 in
    let rec check_basic_block_refines_basic_block (env0: env) (i_bb0: basic_block_info) (env1: env) (i_bb1: basic_block_info) =
      if !verbosity >= verbosity_basic_block then Printf.printf "INFO: In function %s, checking basic block %s against basic block %s, with env0 = [%s] and env1 = [%s]\n" def_path i_bb0#to_string i_bb1#to_string (string_of_env env0) (string_of_env env1);
      match Hashtbl.find_opt bblocks0_statuses i_bb0#id with
        None ->
          let loopInv = {
            consts0=env0 |> List.map (function (x, Value t) -> [(x, t)] | _ -> []) |> List.flatten;
            consts1=env1 |> List.map (function (x, Value t) -> [(x, t)] | _ -> []) |> List.flatten;
            eqs=env1 |> List.map (fun (x, v1) -> (x, env0 |> List.concat_map (fun (y, v0) -> if v1 = v0 then [y] else []) ));
            address_taken=address_taken
          } in
          Hashtbl.replace bblocks0_statuses i_bb0#id (Checking (i_bb1#id, loopInv));
          let rec iter loopInv =
            try
              if !verbosity >= verbosity_basic_block then Printf.printf "Loop invariant = [%s]\n" (string_of_loop_inv loopInv);
              loopInv.address_taken |> List.iter begin fun (x0, x1) ->
                if List.assoc_opt x0 env0 <> List.assoc_opt x1 env1 then
                  failwith (Printf.sprintf "The states of the two locals %s and %s whose address is taken are not equal" (string_of_lv_path x0) (string_of_lv_path x1))
              end;
              (* Havoc all locals of the original crate *)
              let env0, env1 = produce_loop_inv env0 env1 loopInv in
              if !verbosity >= verbosity_basic_block then Printf.printf "INFO: In function %s, checking loop body at basic block %s against basic block %s, with env0 = [%s] and env1 = [%s]\n" def_path i_bb0#to_string i_bb1#to_string (string_of_env env0) (string_of_env env1);
              let cmds0 = List.concat_map commands_of_statement i_bb0#statements in
              let cmds1 = List.concat_map commands_of_statement i_bb1#statements in
              check_codepos_refines_codepos env0 [] i_bb0 0 cmds0 env1 [] i_bb1 0 cmds1;
              let Checking (i_bb1, loopInv) = Hashtbl.find bblocks0_statuses i_bb0#id in
              Hashtbl.replace bblocks0_statuses i_bb0#id (Checked (i_bb1, loopInv))
            with RecheckLoop i_bb0' as e ->
              if i_bb0' <> i_bb0#id then begin
                Hashtbl.remove bblocks0_statuses i_bb0#id;
                raise e
              end else
                let Checking (i_bb1', loopInv) = Hashtbl.find bblocks0_statuses i_bb0#id in
                iter loopInv
          in
          iter loopInv
      | Some (Checking (i_bb1', loopInv)) ->
        if !verbosity >= verbosity_basic_block then Printf.printf "INFO: In function %s, loop detected with head = basic block %s\n" def_path i_bb0#to_string;
        if i_bb1' <> i_bb1#id then failwith (Printf.sprintf "In function %s, loop head %s in the original crate is being checked for refinement against basic block %s in the verified crate, but it is already being checked for refinement against loop head %s in the verified crate" def_path i_bb0#to_string i_bb1#to_string (string_of_basic_block_path i_bb1'));
        let consts0_hold =
          loopInv.consts0 |> List.for_all @@ fun (x, t) ->
            let v = List.assoc x env0 in
            match v with Value t' -> t = t' | Address _ -> false
        in
        let consts1_hold =
          loopInv.consts1 |> List.for_all @@ fun (x, t) ->
            let v = List.assoc x env1 in
            match v with Value t' -> t = t' | Address _ -> false
        in
        let address_taken_ok =
          (* All variables whose address is taken are in loopInv.address_taken *)
          env0 |> List.for_all @@ fun (x, v) ->
            match v with Address a -> List.exists (fun (x0, x1) -> x = x0) loopInv.address_taken | _ -> true
        in
        if consts0_hold && consts1_hold && address_taken_ok && loopInv.eqs |> List.for_all @@ fun (x, ys) ->
          let v = List.assoc x env1 in
          ys |> List.for_all @@ fun y -> List.assoc y env0 = v
        then begin
          if !verbosity >= verbosity_basic_block then Printf.printf "Loop with head %s verified, with loop invariant %s!\n" i_bb0#to_string (string_of_loop_inv loopInv);
          () (* Use the induction hypothesis; this path is done. *)
        end else begin
          if !verbosity >= verbosity_basic_block then Printf.printf "Loop with head %s failed to verify; trying again with weaker invariant\n" i_bb0#to_string;
          (* Forget about the earlier result; try from scratch *)
          let consts0 = loopInv.consts0 |> List.filter @@ fun (x, t) ->
            let v = List.assoc x env0 in
            match v with Value t' -> t' = t | Address _ -> false
          in
          let consts1 = loopInv.consts1 |> List.filter @@ fun (x, t) ->
            let v = List.assoc x env1 in
            match v with Value t' -> t' = t | Address _ -> false
          in
          let eqs = loopInv.eqs |> List.map @@ fun (x, ys) ->
            let v = List.assoc x env1 in
            (x, ys |> List.filter @@ fun y -> List.assoc y env0 = v)
          in
          let address_taken = env0 |> List.concat_map @@ fun (x0, v0) ->
            match v0 with Address _ ->
              let [x1, _] = env1 |> List.filter (fun (x1, v1) -> v1 = v0) in
              [x0, x1]
            | _ -> []
          in
          Hashtbl.replace bblocks0_statuses i_bb0#id (Checking (i_bb1#id, {consts0; consts1; eqs; address_taken})); (* Weaken the candidate loop invariant *)
          raise (RecheckLoop i_bb0#id)
        end
      | Some (Checked (i_bb1', loopInv)) ->
        if i_bb1' = i_bb1#id && 
          let consts0_hold =
            loopInv.consts0 |> List.for_all @@ fun (x, t) ->
              match List.assoc_opt x env0 with Some (Value t') when t' = t -> true | _ -> false
          in
          let consts1_hold =
            loopInv.consts1 |> List.for_all @@ fun (x, t) ->
              match List.assoc_opt x env1 with Some (Value t') when t' = t -> true | _ -> false
          in
          let address_taken_ok =
            (* All variables whose address is taken are in loopInv.address_taken *)
            env0 |> List.for_all @@ fun (x, v) ->
              match v with Address a -> List.exists (fun (x0, x1) -> x = x0) loopInv.address_taken | _ -> true
          in
          consts0_hold && consts1_hold && address_taken_ok &&
          loopInv.eqs |> List.for_all @@ fun (x, ys) ->
          match List.assoc_opt x env1 with None -> false | Some v ->
          ys |> List.for_all @@ fun y -> match List.assoc_opt y env0 with None -> false | Some v' -> v' = v
        then begin
          if !verbosity >= verbosity_basic_block then Printf.printf "Re-reached loop with head %s, that was already verified; path is done.\n" i_bb0#to_string;
          () (* Use the induction hypothesis; this path is done. *)
        end else begin
          (* Forget about the earlier result; try from scratch *)
          Hashtbl.remove bblocks0_statuses i_bb0#id;
          check_basic_block_refines_basic_block env0 i_bb0 env1 i_bb1
        end
    (* Checks whether for each behavior of code position (bb0, s0), code position (bb1, s1) has a matching behavior *)
    and check_codepos_refines_codepos_core env0 opnds0 (i_bb0 : basic_block_info) i_s0 (ss_i0 : command list) env1 opnds1 (i_bb1 : basic_block_info) i_s1 (ss_i1 : command list) =
      if !verbosity >= verbosity_stmt then Printf.printf "INFO: In function %s, checking code position %s:%d against code position %s:%d\n" def_path i_bb0#to_string i_s0 i_bb1#to_string i_s1;
      let caller0 = i_bb0#id.bb_caller in
      let caller1 = i_bb1#id.bb_caller in
      (* Not at steps that do not access memory, so that the order of those and the ends of locals does not matter. And not where the verified
         program has an extra reborrow (see below): the next step of the original program is yet to be compared then. *)
      let check_storage_at_step () =
        let reads_memory: operand -> bool = function
          Copy {projection} | Move {projection} -> List.mem (Deref: place_elem) projection
        | _ -> false
        in
        match ss_i0, i_bb0#terminator.kind with
          (Store _ | LoadLocal _ | Deref | Ref _ | RawPtr _)::_, _ | [], (Call _ | Drop _) -> check_storage env0 env1
        | [], SwitchInt {discr=operand} | [], Assert {cond=operand} when reads_memory operand -> check_storage env0 env1
        | _ -> env0, env1
      in
      let check_terminator_refines_terminator env1 =
        let env0, env1 = check_storage_at_step () in
        let terminator0 = i_bb0#terminator in
        let terminator1 = i_bb1#terminator in
        let span0 = terminator0.source_info.span in
        let span1 = terminator1.source_info.span in
        if !verbosity >= verbosity_basic_block then Printf.printf "INFO: Checking that terminator at %s refines terminator at %s\n" (string_of_span span0) (string_of_span span1);
        let error msg =
          let t0 = Stringifier.string_of_terminator terminator0 in
          let t1 = Stringifier.string_of_terminator terminator1 in
          error (Printf.sprintf "While checking that the terminator of basic block %s in the original program refines the terminator of basic block %s in the verified program: %s\nOriginal: %s\nVerified: %s" i_bb0#to_string i_bb1#to_string msg t0 t1)
        in
        if opnds0 <> [] then failwith "opnds0 <> [] at terminator";
        if opnds1 <> [] then failwith "opnds1 <> [] at terminator";
        let terminatorKind0 = terminator0.kind in
        let terminatorKind1 = terminator1.kind in
        match (terminatorKind0, terminatorKind1) with
          (Goto bb_id0, Goto bb_id1) ->
            let bb_idx0 = Stdint.Uint32.to_int @@ bb_id0.index in
            let bb_idx1 = Stdint.Uint32.to_int @@ bb_id1.index in
            check_basic_block_refines_basic_block env0 (i_bb0#sibling bb_idx0) env1 (i_bb1#sibling bb_idx1)
        | (SwitchInt switch_int_data0, SwitchInt switch_int_data1) ->
          let discr0 = switch_int_data0.discr in
          let discr1 = switch_int_data1.discr in
          check_operand_refines_operand 0 i_bb0#genv env0 span0 caller0 discr0 i_bb1#genv env1 span1 caller1 discr1;
          let branches0, [], [otherwise0] = Stringifier.zip_with_remainder switch_int_data0.values switch_int_data0.targets in
          let branches1, [], [otherwise1] = Stringifier.zip_with_remainder switch_int_data1.values switch_int_data1.targets in
          if List.length branches0 <> List.length branches1 then error "The two switch statements have a different number of branches";
          List.combine branches0 branches1 |> List.iter (fun ((val0, target0), (val1, target1)) ->
            let val0 = decode_uint128 @@ val0 in
            let val1 = decode_uint128 @@ val1 in
            if val0 <> val1 then error "SwitchInt branch values do not match";
            let target0bbid = target0.index in
            let target1bbid = target1.index in
            let target0bbidx = Stdint.Uint32.to_int target0bbid in
            let target1bbidx = Stdint.Uint32.to_int target1bbid in
            check_basic_block_refines_basic_block env0 (i_bb0#sibling target0bbidx) env1 (i_bb1#sibling target1bbidx)
          );
          let target0bbidx = Stdint.Uint32.to_int otherwise0.index in
          let target1bbidx = Stdint.Uint32.to_int otherwise1.index in
          check_basic_block_refines_basic_block env0 (i_bb0#sibling target0bbidx) env1 (i_bb1#sibling target1bbidx)
        | UnwindResume, UnwindResume -> ()
        | UnwindTerminate, UnwindTerminate -> ()
        | (Return, Return) ->
            let retVal0 = List.assoc {lv_caller=None; lv_name=locals0.(0).id.name} env0 in
            let retVal1 = List.assoc {lv_caller=None; lv_name=locals1.(0).id.name} env1 in
            if retVal0 <> retVal1 then
              error (Printf.sprintf "In function %s, at basic block %s in the original crate and basic block %s in the verified crate, the return values %s and %s are not equal" def_path i_bb0#to_string i_bb1#to_string (string_of_local_var_state retVal0) (string_of_local_var_state retVal1))
        | _, Unreachable -> ()
        | (Call call0, Call call1) ->
          let func0 = call0.func in
          let func1 = call1.func in
          (* In the original, the call of the closure that a specialized copy has a named fn for *)
          let is_call_of_closure =
            match closure_call, caller0, caller1, func0, func1 with
              Some {closure_param; named_fn}, None, None,
              Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=name0}; substs={kind=Type {kind=Param x}}::_}}}},
              Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=name1}}}}} ->
              canonicalize_item_name name0 = "std::ops::FnOnce::call_once" && x = closure_param && name1 = named_fn
            | _ -> false
          in
          let value_of genv caller env: operand -> term option = function
            Move {local={name}; projection=[]} | Copy {local={name}; projection=[]} ->
            begin match List.assoc_opt {lv_caller=caller; lv_name=name} env with
              Some (Value v) -> Some v
            | _ -> None
            end
          | Constant const -> Some (eval_const_operand genv const)
          | _ -> None
          in
          let check_args_of_named_fn vs0 =
            if List.length vs0 <> List.length call1.args then error "The closure and the named fn are called with a different number of arguments";
            List.iter2 (fun v0 arg1 ->
              match value_of i_bb1#genv caller1 env1 arg1 with
                Some v1 when values_equal env0 env1 v0 v1 -> ()
              | _ -> error "The closure and the named fn are not called with the same arguments")
              vs0 call1.args
          in
          (* In the original, the call of a closure in Option::map, if the verified crate has a named fn for it *)
          let mapped_closure: ty option =
            match func0 with
              Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name="std::ops::FnOnce::call_once--VeriFast"}; substs=closure::_}}}} ->
              begin match decode_gen_arg i_bb0#genv closure with
                Type ty -> Some ty
              | _ -> error "Unexpected generic arguments of FnOnce::call_once"
              end
            | _ -> None
          in
          if mapped_closure <> None then begin
            (* The body of Option::map in fns_to_be_inlined calls `call_once--VeriFast(f, x)`, against `named_fn(captures.., x)` *)
            begin match mapped_closure, caller1, func1 with
              Some (Closure (path, _) as closure), None, Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=name1}; substs=substs1}}}}
              when List.assoc_opt path mapped_fns = Some name1 ->
              if not (specialized_args_match [Type closure] [Type (Closure (path, List.map (decode_gen_arg i_bb1#genv) substs1))]) then
                error "The named fn does not have the generic arguments of the fn around the closure"
            | _ -> error "The original calls a closure in Option::map, but the verified version does not call the named fn in its place"
            end;
            match List.map (value_of i_bb0#genv caller0 env0) call0.args with
              [Some (Closure (_, _, captures)); Some arg] -> check_args_of_named_fn (captures @ [arg])
            | _ -> error "The closure or its argument is not known"
          end else if is_call_of_closure then begin
            (* `call_once(f, (x, y))` against `named_fn(x, y)` *)
            match call0.args with
              [_; args0] ->
              begin match value_of i_bb0#genv caller0 env0 args0 with
                Some (Tuple vs0) -> check_args_of_named_fn vs0
              | _ -> error "The arguments of the closure are not known"
              end
            | _ -> error "Unexpected arguments of FnOnce::call_once"
          end else begin
            let args0 =
              match unspecialize_callee bodies0 bodies1 i_bb1#genv func1 with
                None -> check_operand_refines_operand 0 i_bb0#genv env0 span0 caller0 func0 i_bb1#genv env1 span1 caller1 func1; call0.args
              | Some (name, args, closure_call) ->
                match func0 with
                  Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=name0}; substs}}}}
                  when name0 = name && specialized_args_match (List.map (decode_gen_arg i_bb0#genv) substs) args -> without_closure_arg closure_call call0.args
                | _ -> error (Printf.sprintf "The verified version calls a copy of %s specialized to [%s], but the original does not make the corresponding call" name (String.concat "; " (List.map string_of_gen_arg args)))
            in
            if List.length args0 <> List.length call1.args then error "The two calls have a different number of arguments";
            let args1 = call1.args in
            List.combine args0 args1 |> List.iteri (fun i (arg0, arg1) ->
              check_operand_refines_operand (i + 1) i_bb0#genv env0 span0 caller0 arg0 i_bb1#genv env1 span1 caller1 arg1
            )
          end;
          let dest0 = call0.destination in
          let dest1 = call1.destination in
          begin match call0.target, call1.target with
            Nothing, Nothing -> ()
          | Something tgt0, Something tgt1 ->
            let dest0PlaceExpr = dest0 in
            let dest1PlaceExpr = dest1 in
            let dest0bbid = tgt0 in
            let dest1bbid = tgt1 in
            let dest0bbidx = Stdint.Uint32.to_int dest0bbid.index in
            let dest1bbidx = Stdint.Uint32.to_int dest1bbid.index in
            let result = fresh_symbol () in
            begin match check_place_refines_place env0 caller0 dest0PlaceExpr env1 caller1 dest1PlaceExpr with
              Local x0, Local x1 ->
              let env0 = update_env x0 (Value result) env0 in
              let env1 = update_env x1 (Value result) env1 in
              check_basic_block_refines_basic_block env0 (i_bb0#sibling dest0bbidx) env1 (i_bb1#sibling dest1bbidx)
            | LocalProjection x0, LocalProjection x1 -> local_address_taken x0 x1
            | Nonlocal, Nonlocal ->
              check_basic_block_refines_basic_block env0 (i_bb0#sibling dest0bbidx) env1 (i_bb1#sibling dest1bbidx)
            end
          end
          (* TODO: Check that unwindAction0 refines unwindAction1 *)
        | Drop drop_data0, Drop drop_data1 ->
          begin match check_place_refines_place env0 caller0 drop_data0.place env1 caller1 drop_data1.place with
            Local x0, Local x1 ->
            if List.assoc x0 env0 <> List.assoc x1 env1 then error "The two drop terminators drop different values";
            check_local_tys_match local_tys0 x0 local_tys1 x1; (* The type determines the drop glue *)
            (* SOUNDNESS: `drop` gets a reference to the local, and can store its address. So from here on, the two locals must be each other's
               counterparts. *)
            local_address_taken x0 x1
          | Nonlocal, Nonlocal -> ()
          end;
          let i_bb_target0 = i_bb0#sibling (Stdint.Uint32.to_int drop_data0.target.index) in
          let i_bb_target1 = i_bb1#sibling (Stdint.Uint32.to_int drop_data1.target.index) in
          (* Todo: follow unwind path *)
          check_basic_block_refines_basic_block env0 i_bb_target0 env1 i_bb_target1
        | TailCall, TailCall -> error "TailCall not supported"
        | Assert assert0, Assert assert1 ->
          check_operand_refines_operand 0 i_bb0#genv env0 span0 caller0 assert0.cond i_bb1#genv env1 span1 caller1 assert1.cond;
          if assert0.expected <> assert1.expected then error "The two assert terminators expect different values";
          if assert0.omitted <> assert1.omitted then error "One assert terminator is executed and the other is not (an overflow check in a build without overflow checks)";
          let i_bb_target0 = i_bb0#sibling (Stdint.Uint32.to_int assert0.target.index) in
          let i_bb_target1 = i_bb1#sibling (Stdint.Uint32.to_int assert1.target.index) in
          (* Todo: follow unwind path *)
          check_basic_block_refines_basic_block env0 i_bb_target0 env1 i_bb_target1
        | Yield, Yield -> error "Yield not supported"
        | CoroutineDrop, CoroutineDrop -> error "CoroutineDrop not supported"
        | FalseEdge, FalseEdge -> error "FalseEdge not supported"
        | InlineAsm, InlineAsm -> error "InlineAsm not supported"
        | _ -> error "Terminator kinds do not match"
      in
      let check_command_refines_command () =
        let env0, env1 = check_storage_at_step () in
        let error msg =
          let bb0 = Printf.sprintf "======== Commands of basic block %s of original program ========\n%s\n" i_bb0#to_string (String.concat "\n" (List.mapi (fun i c -> Printf.sprintf "%3d: %s" i (string_of_command c)) i_bb0#commands)) in
          let bb1 = Printf.sprintf "======== Commands of basic block %s of verified program ========\n%s\n" i_bb1#to_string (String.concat "\n" (List.mapi (fun i c -> Printf.sprintf "%3d: %s" i (string_of_command c)) i_bb1#commands)) in
          error (Printf.sprintf "While checking that the command at %s:%d in the original program refines the command at %s:%d in the verified program: %s\n%s\n%s" i_bb0#to_string i_s0 i_bb1#to_string i_s1 msg bb0 bb1)
        in
        let stmt0::ss_i0_plus_1 = ss_i0 in
        let stmt1::ss_i1_plus_1 = ss_i1 in
        let consume_operand opnds0 opnds1 =
          let v0::opnds0 = opnds0 in
          let v1::opnds1 = opnds1 in
          if not (values_equal env0 env1 v0 v1) then 
            error (Printf.sprintf "In function %s, at command %d of basic block %s in the original crate and command %d of basic block %s in the verified crate, the values %s and %s are not equal" def_path i_s0 i_bb0#to_string i_s1 i_bb1#to_string (string_of_term v0) (string_of_term v1));
          v0, opnds0, opnds1
        in
        let consume_operands n opnds0 opnds1 =
          let vs0, opnds0 = popn n opnds0 in
          let vs1, opnds1 = popn n opnds1 in
          if not (List.for_all2 (values_equal env0 env1) vs0 vs1) then
            error (Printf.sprintf "In function %s, at command %d of basic block %s in the original crate and command %d of basic block %s in the verified crate, the values %s and %s are not equal" def_path i_s0 i_bb0#to_string i_s1 i_bb1#to_string (string_of_terms vs0) (string_of_terms vs1));
          vs0, opnds0, opnds1
        in
        let cont env0 opnds0 env1 opnds1 =
          check_codepos_refines_codepos env0 opnds0 i_bb0 (i_s0 + 1) ss_i0_plus_1 env1 opnds1 i_bb1 (i_s1 + 1) ss_i1_plus_1
        in
        match stmt0, stmt1 with
          Store lhsPlace0, Store lhsPlace1 ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            begin match check_place_refines_place env0 caller0 lhsPlace0 env1 caller1 lhsPlace1 with
              Local x0, Local x1 ->
              let env0 = update_env x0 (Value v) env0 in
              let env1 = update_env x1 (Value v) env1 in
              cont env0 opnds0 env1 opnds1
            | LocalProjection x0, LocalProjection x1 -> local_address_taken x0 x1
            | Nonlocal, Nonlocal ->
              cont env0 opnds0 env1 opnds1
            end
        | LoadLocal {name=local0}, LoadLocal {name=local1} ->
            let localState0 = List.assoc {lv_caller=caller0; lv_name=local0} env0 in
            let localState1 = List.assoc {lv_caller=caller1; lv_name=local1} env1 in
            let v0, v1 =
              match localState0, localState1 with
                Address a1, Address a2 ->
                  if not (values_equal env0 env1 a1 a2) then error "LoadLocal: The addresses of the two locals are not equal";
                  let v = fresh_symbol () in
                  v, v
              | (Address _, _) | (_, Address _) ->
                error "LoadLocal: The address of exactly one of the locals is taken"
              | Value v0, Value v1 ->
                  v0, v1
            in
            cont env0 (v0::opnds0) env1 (v1::opnds1)
        | Deref, Deref ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Field i0, Field i1 ->
            if i0 <> i1 then error "Field: The field indices do not match";
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | BoxAsPtr, BoxAsPtr ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Downcast i0, Downcast i1 ->
            if i0 <> i1 then error "Downcast: The variant indices do not match";
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Index {name=local0}, Index {name=local1} ->
            (* Equal aggregates (checked by consume_operand) at equal indices hold equal elements. *)
            let localState0 = List.assoc_opt {lv_caller=caller0; lv_name=local0} env0 in
            let localState1 = List.assoc_opt {lv_caller=caller1; lv_name=local1} env1 in
            begin match localState0, localState1 with
              Some (Value i0), Some (Value i1) when values_equal env0 env1 i0 i1 -> ()
            | _ -> error "Index: The index values are not equal"
            end;
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | ConstantIndex c0, ConstantIndex c1 ->
            if c0.offset <> c1.offset || c0.min_length <> c1.min_length || c0.from_end <> c1.from_end then
              error "ConstantIndex: The constant indices do not match";
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Constant c0, Constant c1 ->
            let v0 = eval_const_operand i_bb0#genv c0 in
            let v1 = eval_const_operand i_bb1#genv c1 in
            if not (values_equal env0 env1 v0 v1) then
              error "Constant: The constant values do not match";
            cont env0 (v0::opnds0) env1 (v1::opnds1)
        | Ref ref0, Ref ref1 ->
            check_bor_kinds_match ref0 ref1;
            begin match check_place_refines_place env0 caller0 ref0.place env1 caller1 ref1.place with
              (Local x0, Local x1) | (LocalProjection x0, LocalProjection x1) -> local_address_taken x0 x1
            | Nonlocal, Nonlocal ->
              let v = fresh_symbol () in
              cont env0 (v::opnds0) env1 (v::opnds1)
            end
        | RawPtr raw_ptr0, RawPtr raw_ptr1 ->
            (* `&raw const/mut place` evaluates to the address of `place`, like `&place`
               but without creating a reference. *)
            if raw_ptr0.mutability <> raw_ptr1.mutability then error "RawPtr: The mutabilities do not match";
            begin match check_place_refines_place env0 caller0 raw_ptr0.place env1 caller1 raw_ptr1.place with
              (Local x0, Local x1) | (LocalProjection x0, LocalProjection x1) -> local_address_taken x0 x1
            | Nonlocal, Nonlocal ->
              let v = fresh_symbol () in
              cont env0 (v::opnds0) env1 (v::opnds1)
            end
        | Cast (kind0, operand_ty0, ty0), Cast (kind1, operand_ty1, ty1) ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            (* E.g. `x as f32` versus `transmute::<u32, f32>(x)` *)
            if not (is_same_cast_kind kind0 kind1) then error "Cast: The kinds of cast do not match";
            (* The result can depend on the operand's type in a way the target type does not show: which vtable (unsizing),
               which closure (coercion to a function pointer), which layout (transmute), sign extension. *)
            let operand_ty0 = decode_ty i_bb0#genv operand_ty0 in
            let operand_ty1 = decode_ty i_bb1#genv operand_ty1 in
            if operand_ty0 <> operand_ty1 then
              error (Printf.sprintf "Cast: The operand types do not match: %s versus %s" (string_of_ty operand_ty0) (string_of_ty operand_ty1));
            if decode_ty i_bb0#genv ty0 <> decode_ty i_bb1#genv ty1 then
              error "Cast: The types do not match";
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | BinaryOp op0, BinaryOp op1 ->
            let [vlhs; vrhs], opnds0, opnds1 = consume_operands 2 opnds0 opnds1 in
            if op0 <> op1 then error "BinaryOp: The operators do not match";
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | RuntimeChecks checks0, RuntimeChecks checks1 ->
            begin match checks0, checks1 with
              | UbChecks, UbChecks -> ()
              | ContractChecks, ContractChecks -> ()
              | OverflowChecks, OverflowChecks -> ()
            end;
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | UnaryOp op0, UnaryOp op1 ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            if op0 <> op1 then error "UnaryOp: The operators do not match";
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Aggregate (kind0, n0), Aggregate (kind1, n1) ->
            if n0 <> n1 then error "Aggregate: The number of elements do not match";
            check_aggregate_kind_refines_aggregate_kind i_bb0#genv kind0 i_bb1#genv kind1;
            let vs, opnds0, opnds1 = consume_operands n0 opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Discriminant, Discriminant ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            let v = fresh_symbol () in
            cont env0 (v::opnds0) env1 (v::opnds1)
        | Assume, Assume ->
            let v, opnds0, opnds1 = consume_operand opnds0 opnds1 in
            cont env0 opnds0 env1 opnds1
        | _ -> error "Command kinds do not match"
      in
      match ss_i0, ss_i1 with
      | _, [] ->
        begin match i_bb1#terminator with
          {kind=Call ({func=Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name=("core::hint::unreachable_unchecked"|"std::hint::unreachable_unchecked")}}}}}} as call)} ->
            () (* Anything refines a call of unreachable_unchecked *)
        | _ ->
          if ss_i0 = [] then
            check_terminator_refines_terminator env1
          else
            error (Printf.sprintf "In function %s, cannot prove that statement %d of basic block %s in the original version refines the terminator of basic block %s in the verified version" def_path i_s0 i_bb0#to_string i_bb1#to_string)
        end
      | Ref {bor_kind=bor_kind0; place={projection=[Deref]; local={name=x0}}; is_two_phase=is_two_phase0}::_, _
        when
          (* If the verified program's next command is a reborrow of another kind or of another pointer, it is not the
             counterpart of this one but an inserted one: see the next case. This one still needs a counterpart.
             The same if this one is two-phase, and the verified program has an ordinary one that is reborrowed more often: then the counterpart
             is among those.
             ACCEPTED by Tony 2026-12-11 04:30 (G404), because Ch28 needs it. This accepts a pair that 48221f74 refuses: a copy that borrows once more and uses that borrow twice
             (`p.set(); p.set();` against `let a = &mut *p; a.set(); a.set();`; both clean in Miri). It stays because Ch28's proof needs it:
             without it, num::imp::flt2dec::to_exact_exp_str is refused (statement 15 of basic block 47 of the verified version). *)
          begin match ss_i1 with
            Ref {bor_kind=bor_kind1; place={projection=[Deref]; local={name=x1}}; is_two_phase=is_two_phase1}::_ ->
            bor_kind0 = bor_kind1 &&
            begin match List.assoc_opt {lv_caller=caller0; lv_name=x0} env0, List.assoc_opt {lv_caller=caller1; lv_name=x1} env1 with
              Some (Value v0), Some (Value v1) ->
              values_equal env0 env1 v0 v1 && not (is_two_phase0 && not is_two_phase1 && nb_reborrows ss_i1 > nb_reborrows ss_i0)
            | _ -> true
            end
          | _ -> true
          end ->
        check_command_refines_command ()
      | _, Ref ({place={projection=[Deref]; local={name=rhsPlaceLocalName1}}} as ref1)::ss_i1_plus_1 ->
        (* Process assignments of the form `x = &*y;` where x and y are locals whose address is not taken.
          * We are here using the property that inserting such statements can only cause a program to have more UB, so if it verifies, the original program is also safe.
          * That is not so for each two-phase borrow: x can stay usable where y does not.
          *)
        if allows_more_than_ordinary ref1 then
          error (Printf.sprintf "In function %s, the statement at position %d of basic block %s in the verified version is a two-phase reborrow that the original version does not have, and that allows more than the use of the reference itself" def_path i_s1 i_bb1#to_string);
        let rhsPlaceLocalPath1 = {lv_caller=caller1; lv_name=rhsPlaceLocalName1} in
        let fail () = error (Printf.sprintf "In function %s, cannot prove that code position %d of basic block %s in the original version refines the statement at position %d of basic block %s in the verified version" def_path i_s0 i_bb0#to_string i_s1 i_bb1#to_string) in
        begin match List.assoc_opt rhsPlaceLocalPath1 env1 with
          Some (Value rhsValue) ->
            check_codepos_refines_codepos env0 opnds0 i_bb0 i_s0 ss_i0 env1 (rhsValue::opnds1) i_bb1 (i_s1 + 1) ss_i1_plus_1
        | _ -> fail ()
        end
      | [], _ ->
        let t0 = Stringifier.string_of_terminator i_bb0#terminator in
        let bb1 = Printf.sprintf "======== Commands of basic block %s of verified program ========\n%s\n" i_bb1#to_string (String.concat "\n" (List.mapi (fun i c -> Printf.sprintf "%3d: %s" i (string_of_command c)) i_bb1#commands)) in
        error (Printf.sprintf "In function %s, cannot prove that the terminator of basic block %s in the original version refines statement %d of basic block %s in the verified version\nTerminator: %s\n%s" def_path i_bb0#to_string i_s1 i_bb1#to_string t0 bb1)
      | _ -> check_command_refines_command ()
    and check_codepos_refines_codepos env0 opnds0 i_bb0 i_s0 ss_i0 env1 opnds1 i_bb1 i_s1 ss_i1 =
      let unprocessed1 = (env1, opnds1, i_bb1, i_s1, ss_i1) in
      let (env0, opnds0, i_bb0, i_s0, ss_i0) = process_commands (fun bb -> call_not_to_inline_in_original bb <> None) (fun path -> List.mem_assoc path mapped_fns) bodies0 local_tys0 env0 opnds0 i_bb0 i_s0 ss_i0 in
      (* If the original program is at such a call, then that only refines the same call. Otherwise, the verified program may inline it: that only loses
         checks that the verified program passes. *)
      let call0 = if ss_i0 = [] then call_not_to_inline_in_original i_bb0 else None in
      let is_same_call (bb: basic_block_info) =
        match call0, bb#terminator.kind with
          Some fn, Call {func=Constant {const=Val {const_value=ZeroSized; ty={kind=FnDef {id={name}}}}}} -> canonicalize_item_name name = fn
        | _ -> false
      in
      (* SOUNDNESS: a call of as_mut_slice in the verified program is never replaced by a coercion. *)
      let is_call_not_to_inline1 bb = is_same_call bb || ends_with_array_to_slice_coercion bb in
      let (env1, opnds1, i_bb1, i_s1, ss_i1) = process_commands is_call_not_to_inline1 (fun _ -> false) bodies1 local_tys1 env1 opnds1 i_bb1 i_s1 ss_i1 in
      if ss_i0 = [] && ends_with_array_to_slice_coercion i_bb0 && not (is_same_call i_bb1) then
        (* The verified program does not make this call of as_mut_slice next, so it must have the coercion. *)
        let is_call_not_to_inline0 (bb: basic_block_info) = bb#id <> i_bb0#id && call_not_to_inline_in_original bb <> None in
        let (env0, opnds0, i_bb0, i_s0, ss_i0) = process_commands is_call_not_to_inline0 (fun path -> List.mem_assoc path mapped_fns) bodies0 local_tys0 env0 opnds0 i_bb0 i_s0 ss_i0 in
        let (env1, opnds1, i_bb1, i_s1, ss_i1) = unprocessed1 in
        check_codepos_refines_codepos env0 opnds0 i_bb0 i_s0 ss_i0 env1 opnds1 i_bb1 i_s1 ss_i1
      else
      let rec iter env0 env1 =
        try
          check_codepos_refines_codepos_core env0 opnds0 i_bb0 i_s0 ss_i0 env1 opnds1 i_bb1 i_s1 ss_i1
        with LocalAddressTaken (x0, x1) ->
          (* From here on, the locals are accessed through pointers, so their layouts matter *)
          check_local_tys_match local_tys0 x0 local_tys1 x1;
          if List.assoc x0 env0 <> List.assoc x1 env1 then failwith (Printf.sprintf "The states of the two locals %s and %s whose address is taken are not equal" (string_of_lv_path x0) (string_of_lv_path x1));
          if !verbosity >= verbosity_basic_block then Printf.printf "Caught LocalAddressTaken (%s, %s); restarting codepos check\n" (string_of_lv_path x0) (string_of_lv_path x1);
          let a = fresh_symbol () in
          let env0 = update_env x0 (Address a) env0 in
          let env1 = update_env x1 (Address a) env1 in
          iter env0 env1
      in
      iter env0 env1
    in
    try
      let bbs0 = Array.of_list (Guard_refs.read_guard_refs body0) in
      let bbs1 = Array.of_list (Guard_refs.read_guard_refs body1) in
      check_basic_block_refines_basic_block env0 (basic_block_info_of root_genv0 bbs0 [] 0) env1 (basic_block_info_of root_genv1 bbs1 [] 0)
    with LocalAddressTaken (x0, x1) ->
      let address_taken = (x0, x1) :: address_taken in
      if !verbosity >= verbosity_basic_block then Printf.printf "Caught LocalAddressTaken; restarting with address_taken = %s\n" (String.concat ", " (List.map (fun (x0, x1) -> Printf.sprintf "%s = %s" (string_of_lv_path x0) (string_of_lv_path x1)) address_taken));
      check_body_refines_body_core address_taken
  in
  check_body_refines_body_core []

(* The body of a closure, with its captures as its first parameters. The first parameter of a closure's body is the closure itself. The exporter has checked
   that all that the body does with it is `x = copy (closure.i)` (see is_copy_of_capture there). Anything else would be an unknown local here. *)
let with_captures_as_params closure (body: body): body =
  match body.inputs, body.local_decls with
    {kind=Closure {substs}}::inputs, result::this::local_decls ->
    let capture_tys: Vf_mir_decoder.ty list =
      match List.rev substs with
        {kind=Type {kind=Tuple tys}}::_ -> tys
      | _ -> failwith (Printf.sprintf "The captures of closure %s are not known" closure)
    in
    let capture_name i = Printf.sprintf "capture%d" i in
    let captures: local_decl list = List.mapi (fun i ty -> {this with id={name=capture_name i}; ty; mutability=Not}) capture_tys in
    let rewrite_statement (statement: statement): statement =
      match statement.kind with
        Assign {lhs_place; rhs_rvalue=Use (Copy ({local={name}; projection=[Field {index}]} as place))} when name = this.id.name ->
        let place = {place with local={name=capture_name (Stdint.Uint32.to_int index)}; projection=[]; local_is_mutable=false} in
        {statement with kind=Assign {lhs_place; rhs_rvalue=Use (Copy place)}}
      | _ -> statement
    in
    {body with
      inputs=capture_tys @ inputs;
      local_decls=result::captures @ local_decls;
      basic_blocks=List.map (fun (bb: basic_block) -> {bb with statements=List.map rewrite_statement bb.statements}) body.basic_blocks}
  | _ -> failwith (Printf.sprintf "Closure %s does not have itself as its first parameter" closure)

(* Checks that the named fn `fn` does what the closure with key `closure` does. *)
let check_named_fn_refines_closure bodies0 bodies1 closure (closure_body: body) fn (fn_body: body) =
  check_body_refines_body ~is_specialized:true ~named_fn:fn bodies0 bodies1 closure (with_captures_as_params closure closure_body) fn_body
