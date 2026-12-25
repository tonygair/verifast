module AstAux = Ast_aux
module D = Vf_mir_decoder

module RustBelt = Rustbelt
module LocAux = Src_loc_aux

module DecoderAux = Decoder_aux

(* Whether a callee is the identity method that the preprocessor uses to tag a ghost command after
   a tail expression (VF_GHOST_TAIL_PREFIX in vf_mir_exporter/src/preprocessor.rs). *)
let is_ghost_tail_fn_name (name : string) =
  let pat = "VeriFast_ghost_tail_" in
  let n = String.length name and m = String.length pat in
  let rec go i = i + m <= n && (String.sub name i m = pat || go (i + 1)) in
  go 0

(* G43: def paths of the crate's Drop::drop impls that have an explicit spec. Only drops of such types are
   translated as direct calls of `drop`; other drops keep std::ptr::drop_in_place. *)
let explicit_drop_fn_paths : string list ref = ref []

(* SOUNDNESS (G338, scratch candidate): set when a shared slice is borrowed through create_slice_ref_for_len, which asked for the
   elements and a valid pointer. The exporter (is_only_for_slice_len) guarantees that the next call, which ends the same basic block, is
   `<[T]>::len` or `<[T]>::is_empty` with that temporary as its only argument. That call clears it. *)
let slice_len_temp_pending : bool ref = ref false

(* Def paths of the closures whose bodies are verified in this run (see `closure_bodies_to_verify`) *)
let verified_closure_paths : string list ref = ref []

(* K1: VfMir.ownedAssocConsts (vf_mir.capnp). A use of such a const that rustc leaves unevaluated is translated to
   std::verifast::unevaluated_constant_owned, which gives its own. *)
let owned_assoc_consts : string list ref = ref []

(* Def paths of the verified closures whose arguments or output mention a lifetime (other than that of the environment
   reference). SOUNDNESS: the contract generated for such a closure gives its body [q]lifetime_token('r) for each such
   lifetime 'r, but nothing that can call a closure asks its caller for these tokens: `Fn::call`, `FnMut::call_mut` and
   `FnOnce::call_once` ask only for `<Args>.own(t, args)`, and neither do the std functions whose specs take an `F`
   (fold, map, ...) for lifetimes that are in a type argument. A caller could then pass a reference whose lifetime has
   ended (use after free, tests/rust/closure_dead_lifetime/). So a call whose generic arguments mention such a closure
   is accepted only if it is a call of a function of a crate with specs (std), not of this crate, whose generic
   arguments name no type of this crate (`ty_is_std_only`), and then only while the caller holds back a part of the
   token of every lifetime in the callee's generic arguments for the whole call (`Ast.rust_calls_holding_lifetimes`,
   checked by verify_call). Every other such call is rejected (see `translate_fn_call_rexpr`). *)
let closures_with_lifetimes_paths : string list ref = ref []

(* Def paths of the `__VeriFast_wrapper` fns of this crate that hand each argument whose type mentions a type parameter on, unchanged,
   only to calls of functions of a crate with specs (std) whose generic arguments name no type of this crate other than through the
   wrapper's type parameters (see `body_is_passthrough_wrapper`). SOUNDNESS: such a wrapper may be passed a closure of
   `closures_with_lifetimes_paths`, like a std function: it can neither call the closure itself nor keep it (no other local, nor its
   result, has a type that mentions a type parameter), so every call of the closure is made by one of those std calls, during the
   wrapper's call. The caller holds a part of the token of each lifetime in the wrapper's generic arguments for the whole call
   (`Ast.rust_calls_holding_lifetimes`), and each of those std calls in the wrapper holds a part of the token of each lifetime in its own
   generic arguments for its call, as for a std call that is passed such a closure directly (see `translate_fn_call_rexpr`). *)
let passthrough_wrapper_paths : string list ref = ref []

(* The names of the crates whose specs are given (std, and those of -extern_spec). The path of an item of this crate never
   starts with one of them (see `check_not_in_other_crate`). *)
let spec_crate_names : string list ref = ref []

(* For each verified closure: the lifetimes of the items around it that its signature names (the exporter's
   `closureSigParentLifetimes`); see `closures_with_lifetimes_paths` *)
let closure_sig_parent_lifetimes : (string * string list) list ref = ref []

(* SOUNDNESS: the verified closures with a region that rustc inferred (`'<call>:…` in `closure_sig_parent_lifetimes`) that a call has
   already been accepted for. Such a closure is accepted only at the one call of which its expression is an argument, which the mark
   names by its span. But two instances of one macro put two calls at one span; a closure of the first instance can reach the second
   (in a value whose type mentions it). So each such closure is accepted at one call only: a second call with that span is refused. *)
let inferred_closures_accepted : string list ref = ref []

(* The def path of the item (fn or closure) whose body a closure is in *)
let closure_parent_path (def_path : string) =
  let suffix = "::{closure#" in
  let n = String.length suffix in
  let rec find i =
    if i < 0 then None
    else if String.sub def_path i n = suffix then Some (String.sub def_path 0 i)
    else find (i - 1)
  in
  find (String.length def_path - n)

(* The first segments of the paths of this crate's modules, traits and fn bodies (see `is_spec_crate_path`) *)
let local_root_names : string list ref = ref []

let string_contains (s : string) (sub : string) =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

(* G43: a Drop::drop contract written against the opened form `*self |-> ?v &*& own(v)` (it does not mention
   full_borrow_content). Contracts written against the older `Ty_full_borrow_content(t, self)` template keep
   the old behaviour (template check against that form; drops via std::ptr::drop_in_place). *)
let drop_contract_is_opened (raw_annots : string list) =
  raw_annots <> [] && not (List.exists (fun a -> string_contains a "full_borrow_content") raw_annots)

module IntAux = struct
  module Make (StdintMod : sig
    type t

    val zero : t
    val max_int : t
    val min_int : t
    val ( - ) : t -> t -> t
    val ( + ) : t -> t -> t
    val div : t -> t -> t
    val rem : t -> t -> t
    val to_int : t -> int
    val of_int : int -> t
    val to_string : t -> string
  end) =
  struct
    open StdintMod

    let try_add (a : t) (b : t) =
      if a >= zero then
        if b <= max_int - a then Ok (a + b) else Error (`IntAuxAdd "Overflow")
      else if b >= min_int - a then Ok (a + b)
      else Error (`IntAuxAdd "Underflow")

    let try_to_int (a : t) =
      let i = to_int a in
      if a = of_int i then Ok i else Error `IntAuxToInt

    let rec to_big_int (a : t) = Big_int.big_int_of_string (to_string a)
  end

  module Int8 = Make (Stdint.Int8)
  module Int16 = Make (Stdint.Int16)
  module Int32 = Make (Stdint.Int32)
  module Int64 = Make (Stdint.Int64)
  module Int128 = Make (Stdint.Int128)
  module Uint8 = Make (Stdint.Uint8)
  module Uint16 = Make (Stdint.Uint16)
  module Uint32 = Make (Stdint.Uint32)
  module Uint64 = Make (Stdint.Uint64)
  module Uint128 = Make (Stdint.Uint128)
end

module SizeAux : sig
  (* These types have the invariant of holding a meaningful number of bits, bytes, etc. *)
  type sz_bits
  type sz_bytes

  val sz_bits_of_int :
    int -> (sz_bits, [> `SizeAuxSzBitsOfInt of string ]) result

  val sz_bytes_of_int :
    int -> (sz_bytes, [> `SizeAuxSzBytesOfInt of string ]) result

  val sz_bytes_of_sz_bits : sz_bits -> sz_bytes
  val int_of_sz_bytes : sz_bytes -> int
end = struct
  type sz_bits = int
  type sz_bytes = int

  let sz_bits_of_int bits =
    if bits = 0 then Ok bits
    else
      let n = Float.log2 @@ float_of_int @@ bits in
      let n_is_int_and_bits_gt_zero =
        FP_zero == Float.classify_float @@ fst @@ Float.modf @@ n
      in
      if not (n_is_int_and_bits_gt_zero && int_of_float n >= 3) then
        Error
          (`SizeAuxSzBitsOfInt
            "The number of bits should be 0 or 2^n such that n is an integer \
             and n>=3")
      else Ok bits

  let sz_bytes_of_int bytes =
    if bytes < 0 then
      Error
        (`SizeAuxSzBytesOfInt
          "The number of bytes should be a non-negative integer")
    else Ok bytes

  let sz_bytes_of_sz_bits n = n / 8
  let int_of_sz_bytes sb = sb
end

module Hir = struct
  type generic_param = GenParamLifetime | GenParamType | GenParamConst
end

module Mir = struct
  type mutability = Mut | Not

  type generic_arg =
    | GenArgLifetime of string
    | GenArgType of ty_info
    | GenArgConst of Ast.type_expr

  and ty_info = { vf_ty : Ast.type_expr; interp : RustBelt.ty_interp }

  type annot = { span : Ast.loc; raw : string }

  type local_decl = {
    mutability : mutability;
    id : string;
    ty : ty_info Lazy.t;
    loc : Ast.loc;
  }

  type source_info = { span : Ast.loc; scope : unit }

  type terminator =
    | GotoTerminator of Ast.loc * string
    | EncodedTerminator (* The terminator is encoded into the statements *)

  type bb_walk_state = NotSeen | Walking of int * basic_block list | Exhausted

  and basic_block = {
    id : string;
    mutable statements : Ast.stmt list;
    mutable terminator_stmts : Ast.stmt list;
    mutable terminator : terminator;
    mutable successors : string list;
    mutable external_predecessor_count : int;
        (* Number of non-descendant predecessors (i.e. that jump to the start of the loop) *)
    mutable internal_predecessor_count : int;
        (* Number of descendant predecessors (i.e. that jump to the end of the loop body) *)
    mutable walk_state : bb_walk_state;
    mutable is_block_head : bool;
    mutable parent : basic_block option;
        (* If this BB is inside a block (i.e. not the head), points to the innermost containing block's block head *)
    mutable children : basic_block list;
  }

  type fn_call_dst_data = {
    dst : Ast.expr * bool (* place is mutable *);
    dst_bblock_id : string;
  }

  type int_ty = ISize | I8 | I16 | I32 | I64 | I128

  let int_ty_to_string (it : int_ty) =
    match it with
    | ISize -> "isize"
    | I8 -> "i8"
    | I16 -> "i16"
    | I32 -> "i32"
    | I64 -> "i64"
    | I128 -> "i128"

  let int_ty_bits_len (it : int_ty) =
    match it with
    | ISize ->
        Error
          (`UIntTyBitsLen
            "The number of bits of a isize value is not specified by Rust")
    | I8 -> Ok 8
    | I16 -> Ok 16
    | I32 -> Ok 32
    | I64 -> Ok 64
    | I128 -> Ok 128

  type u_int_ty = USize | U8 | U16 | U32 | U64 | U128

  let u_int_ty_to_string (uit : u_int_ty) =
    match uit with
    | USize -> "usize"
    | U8 -> "u8"
    | U16 -> "u16"
    | U32 -> "u32"
    | U64 -> "u64"
    | U128 -> "u128"

  let u_int_ty_bits_len (uit : u_int_ty) =
    match uit with
    | USize ->
        Error
          (`UIntTyBitsLen
            "The number of bits of a usize value is not specified by Rust")
    | U8 -> Ok 8
    | U16 -> Ok 16
    | U32 -> Ok 32
    | U64 -> Ok 64
    | U128 -> Ok 128

  type var_debug_info_internal = VdiiPlace of { id : string } | VdiiConstant

  type var_debug_info = {
    internal : var_debug_info_internal;
    surf_name : string;
  }

  type debug_info = { id : Ast.loc; info : var_debug_info list }
  type visibility = Public | Restricted
  type adt_kind = Struct | Enum | Union

  let decl_mir_adt_kind (d : Ast.decl) =
    match d with
    | Ast.Struct _ -> Ok Struct
    | Ast.Inductive _ -> Ok Enum
    | Ast.Union _ -> failwith "Todo: Unsupported ADT"
    | _ -> failwith "decl_mir_adt_kind: Not an ADT"

  type aggregate_kind =
    | AggKindArray of ty_info
    | AggKindAdt of {
        adt_kind : adt_kind;
        adt_name : string;
        variant_name : string;
        fields : D.aggregate_kind_adt_data_field_info list;
      }
    | AggKindTuple
    | AggKindClosure of Ast.type_expr

  type field_def_tr = {
    name : string;
    ty : ty_info;
    vis : visibility;
    loc : Ast.loc;
    needs_drop : bool; (* rustc's `needs_drop` for the field type *)
  }

  type variant_def_tr = {
    loc : Ast.loc;
    name : string;
    fields : field_def_tr list;
  }

  type adt_def_tr = {
    loc : Ast.loc;
    name : string;
    tparams : string list;
    lft_params : string list;
    (* The fields of the Rust struct, minus those fields F such that that sizeof(F) = 0 && F.ty.OWN = True *)
    fds_no_zst : field_def_tr list;
    def : Ast.decl;
    aux_decls : Ast.decl list;
    full_bor_content : Ast.decl option;
    proof_obligs : Ast.decl list;
    delayed_proof_obligs : (adt_def_tr list -> Ast.decl) list;
  }
end

module TrTyTuple = struct
  let tuple0_name = "std_tuple_0_"
  let make_tuple_type_name arity = Printf.sprintf "std_tuple_%d_" arity
end

module TrTyInt = struct
  let calc_rank (bytes : SizeAux.sz_bytes) =
    let open SizeAux in
    int_of_float @@ Float.log2 @@ float_of_int @@ int_of_sz_bytes @@ bytes
end

module TrTyRawPtr = struct
  type ty_raw_ptr_info = {
    mutability : Mir.mutability;
    pointee_ty_info : Mir.ty_info;
  }
end

module TrName = struct
  let tag_internal (n : string) = "$" ^ n

  let translate_def_path (dp : string) =
    (*
    let open Str in
    let r = regexp {|::|} in
    global_replace r "_" dp
    *)
    dp

  let make_tmp_var_name base_name = tag_internal "temp_var_" ^ base_name

  let lft_name_without_apostrophe n =
    if String.starts_with ~prefix:"'" n then String.sub n 1 (String.length n - 1)
    else
      failwith
        ("Encountered a lifetime name that does not start with an apostrophe: "
       ^ n)

  let is_from_std_lib path = String.starts_with ~prefix:"std::" path

  let split_def_path mod_path def_path =
    let open String in
    let rel_def_path =
      (* e.g. mod_path = "ptr" && def_path = "ptr::NonNull::<T>::as_ptr" *)
      if starts_with ~prefix:(mod_path ^ "::") def_path then
        sub def_path
          (length mod_path + 2)
          (length def_path - length mod_path - 2)
      else
        (*
        - Empty module path => crate root
          - e.g. mod_path = "" && def_path = "foo"
          - e.g. mod_path = "" && def_path = "<impl std::clone::Clone for ptr::NonNull<T>>::clone"
        - The module path does not apear at the start of the path for trait implementations inside the module:
          - e.g. mod_path = "ptr" && def_path = "<ptr::NonNull<T> as std::clone::Clone>::clone"
        *)
        def_path
    in
    (mod_path, rel_def_path)
end

let split_item_name n =
  match String.rindex_opt n ':' with
  | None -> ("", n)
  | Some i ->
      let pac = String.sub n 0 (i - 1) in
      let item = String.sub n (i + 1) (String.length n - i - 1) in
      (pac, item)

let qualified_derived_name format name =
  let package, name = split_item_name name in
  if package = "" then Printf.sprintf format name
  else package ^ "::" ^ Printf.sprintf format name

let padding_pred_name sn = qualified_derived_name "struct_%s_padding" sn

module type VF_MIR_TRANSLATOR_ARGS = sig
  val data_model_opt : Ast.data_model option
  val report_should_fail : string -> Ast.loc0 -> unit
  val report_range : Lexer.range_kind -> Ast.loc0 -> unit
  val report_macro_call : Ast.loc0 -> Ast.loc0 -> unit
  val verbose_flags : string list
  val skip_specless_fns : bool
  val allow_ignore_ref_creation : bool
  val ignore_ref_creation : bool
  val ignore_unwind_paths : bool
  val wrapping_arithmetic : bool
  val trusted_fns : string list
  val track_raw_ref_mut : bool
  val track_ref_mut : bool
  val rocq_writer : Rocq_writer.rocq_writer
end

module Make (Args : VF_MIR_TRANSLATOR_ARGS) = struct
  open Ocaml_aux
  module VfMirAnnotParser = Vf_mir_annot_parser.Make (Args)
  module VfMirCapnpAlias = Vf_mir_capnp_alias
  module VfMirRd = VfMirCapnpAlias.VfMirRd
  open VfMirCapnpAlias

  module CapnpAux = struct
    open Stdint

    let int128_get (i_cpn : Int128Rd.t) : Int128.t =
      let open Int128Rd in
      let open Int128 in
      let h = h_get i_cpn in
      let l = l_get i_cpn in
      let r = of_int64 h in
      let r = shift_left r 64 in
      let r = add r (of_uint64 l) in
      r

    let uint128_get (ui_cpn : UInt128Rd.t) : Uint128.t =
      let open UInt128Rd in
      let open Uint128 in
      let h = h_get ui_cpn in
      let l = l_get ui_cpn in
      let r = of_uint64 h in
      let r = shift_left r 64 in
      let r = add r (of_uint64 l) in
      r

    let rec ind_list_get_list (il_cpn : IndListRd.t) =
      let open IndListRd in
      match get il_cpn with
      | Nil -> Ok []
      | Cons cons_cpn ->
          let open Cons in
          let h_cpn = VfMirRd.of_pointer (h_get cons_cpn) in
          let t_cpn = t_get cons_cpn in
          let* t_cpn = ind_list_get_list t_cpn in
          Ok (h_cpn :: t_cpn)
      | Undefined _ ->
          Error (`CapnpIndListGetList "Unknown inductive list constructor")
  end

  let prelude_path =
    Filename.concat (Filename.dirname Sys.executable_name) "rust/prelude.rsspec"

  let parse_prelude () =
    let prelude_name = Filename.basename prelude_path in
    let decls =
      let ds = VfMirAnnotParser.parse_rsspec_file prelude_path in
      let pos = (prelude_path, 1, 1) in
      let loc = Ast.Lexed (pos, pos) in
      [ Ast.PackageDecl (loc, "", [], ds) ]
    in
    let header =
      ( Ast.dummy_loc,
        (Lexer.AngleBracketInclude, prelude_name, prelude_path),
        [],
        decls )
    in
    [ header ]

  (* [includes]: the headers whose declarations this one can use, besides the prelude. *)
  let parse_header (includes : string list) (crateName : string) (header_path : string) =
    let header_name = Filename.basename header_path in
    let decls =
      if not (Filename.check_suffix header_name ".rsspec") then
        failwith
          (Printf.sprintf "Bad header name '%s': should end with .rsspec"
             header_name);
      let ds = VfMirAnnotParser.parse_rsspec_file header_path in
      let pos = (header_path, 1, 1) in
      let loc = Ast.Lexed (pos, pos) in
      Rust_parser.flatten_module_decls loc []
        [ Ast.ModuleDecl (loc, crateName, [], ds) ]
    in
    let header =
      ( Ast.dummy_loc,
        (Lexer.AngleBracketInclude, header_name, header_path),
        prelude_path :: includes,
        decls )
    in
    [ header ]

  module VF0 = Verifast0

  let translate_real_file_name (real_fname : D.real_file_name) =
    match real_fname with
    | LocalPath path -> Ok path
    | Remapped {local_path=local_path_opt_cpn; virtual_name} ->
        match local_path_opt_cpn with
        | Nothing -> Ok ("/RUSTC_VIRTUAL_PATH" ^ virtual_name)
        | Something {text} ->
            Ok text

  let translate_file_name (fname : D.file_name) =
    match fname with
    | Real real_fname -> translate_real_file_name real_fname
    | QuoteExpansion _ -> failwith "Todo: FileName QuoteExpansion"

  let translate_source_file ({name} : D.source_file) =
    translate_file_name name

  let translate_char_pos ({pos} : D.char_pos) =
    (* Make it 1-based *)
    let cpos = IntAux.Uint64.try_add pos Stdint.Uint64.one in
    cpos

  let translate_loc ({file; line; col} : D.loc) =
    let* file = translate_source_file file in
    let* col = translate_char_pos col in
    let* line = IntAux.Uint64.try_to_int line in
    let* col = IntAux.Uint64.try_to_int col in
    let src_pos = (file, line, col) in
    Ok src_pos

  let translate_decoded_span_data (spanData : D.span_data) =
    match spanData with
      Dummy -> Ok Ast.dummy_loc
    | Regular {lo; hi} ->
      let* lo = translate_loc lo in
      let* hi = translate_loc hi in
      Ok (Ast.Lexed (lo, hi))
  
  let translate_span_data (span_data_cpn: SpanDataRd.t) =
    translate_decoded_span_data (D.decode_span_data span_data_cpn)

  let translate_source_info (src_info_cpn : SourceInfoRd.t) =
    let open SourceInfoRd in
    let span_cpn = span_get src_info_cpn in
    let* span = translate_span_data span_cpn in
    let src_info : Mir.source_info = { span; scope = () } in
    Ok src_info

  let translate_annotation (annot_cpn : AnnotationRd.t) =
    let open AnnotationRd in
    let raw = raw_get annot_cpn in
    let span_cpn = span_get annot_cpn in
    let* span = translate_span_data span_cpn in
    let (Ast.Lexed ((sf_name, sl, sc), (ef_name, el, ec))) = span in
    let* sl = IntAux.Uint64.try_to_int (start_line_get annot_cpn) in
    let* sc = IntAux.Uint64.try_to_int (start_col_get annot_cpn) in
    let* el = IntAux.Uint64.try_to_int (end_line_get annot_cpn) in
    let* ec = IntAux.Uint64.try_to_int (end_col_get annot_cpn) in
    let span = Ast.Lexed ((sf_name, sl, sc), (ef_name, el, ec)) in
    let annot : Mir.annot = { span; raw } in
    Ok annot

  let translate_annot_to_vf_parser_inp ({ span; raw } : Mir.annot) =
    let spos, epos = Ast.lexed_loc span in
    (spos, raw)

  let translate_contract (contract_cpn : ContractRd.t) =
    let open ContractRd in
    let span_cpn = span_get contract_cpn in
    let* loc = translate_span_data span_cpn in
    let* contract_opt =
      let annots_cpn = annotations_get_list contract_cpn in
      if ListAux.is_empty annots_cpn then Ok None
      else
        let* annots = ListAux.try_map translate_annotation annots_cpn in
        let annots = List.map translate_annot_to_vf_parser_inp annots in
        Ok (Some (VfMirAnnotParser.parse_func_contract loc annots))
    in
    Ok (loc, contract_opt)

  let translate_ghost_stmt (gs_cpn : AnnotationRd.t) =
    let open AnnotationRd in
    let* gs = translate_annotation gs_cpn in
    let gs = translate_annot_to_vf_parser_inp gs in
    Ok (VfMirAnnotParser.parse_ghost_stmt gs)

  let translate_ghost_decl_batch (gh_decl_batch_cpn : AnnotationRd.t) =
    let* gh_decl_b = translate_annotation gh_decl_batch_cpn in
    let gh_decl_b = translate_annot_to_vf_parser_inp gh_decl_b in
    Ok (VfMirAnnotParser.parse_ghost_use_decl_or_decl_batch gh_decl_b)

  let translate_ghost_decl_block (gdb_cpn : BodyRd.GhostDeclBlock.t) =
    let open BodyRd.GhostDeclBlock in
    let open AnnotationRd in
    let* gh_decl_b = translate_annotation (start_get gdb_cpn) in
    let gh_decl_b_parser_input = translate_annot_to_vf_parser_inp gh_decl_b in
    let ghost_decls =
      VfMirAnnotParser.parse_ghost_decl_batch gh_decl_b_parser_input
    in
    let ghost_decls =
      if Args.ignore_unwind_paths then
        List.map Rust_parser.result_decl_of_outcome_decl ghost_decls
      else ghost_decls
    in
    let* closeBraceSpan = translate_span_data (close_brace_span_get gdb_cpn) in
    let ghost_decl_block =
      Ast.BlockStmt (gh_decl_b.span, ghost_decls, [], closeBraceSpan, ref [])
    in
    Ok ghost_decl_block

  let translate_loop_spec_block (lsb_cpn : BodyRd.LoopSpecBlock.t) =
    let open BodyRd.LoopSpecBlock in
    let open AnnotationRd in
    let* loop_spec_annot = translate_annotation (start_get lsb_cpn) in
    let loop_spec_parser_input = translate_annot_to_vf_parser_inp loop_spec_annot in
    let loop_spec =
      VfMirAnnotParser.parse_ghost_stmt loop_spec_parser_input
    in
    let* closeBraceSpan = translate_span_data (close_brace_span_get lsb_cpn) in
    let loop_spec_block =
      Ast.BlockStmt (loop_spec_annot.span, [], [loop_spec], closeBraceSpan, ref [])
    in
    Ok loop_spec_block

  let translate_mutability (mutability_cpn : MutabilityRd.t) =
    match MutabilityRd.get mutability_cpn with
    | Mut -> Ok Mir.Mut
    | Not -> Ok Mir.Not
    | Undefined _ ->
        Error (`TrMutability "Unknown Mir mutability discriminator")

  let translate_symbol (sym_cpn : SymbolRd.t) = SymbolRd.name_get sym_cpn

  let translate_ident (i_cpn : IdentRd.t) =
    let open IdentRd in
    let name_cpn = name_get i_cpn in
    let name = translate_symbol name_cpn in
    let span_cpn = span_get i_cpn in
    let* loc = translate_span_data span_cpn in
    Ok (name, loc)

  let translate_region (reg_cpn : RegionRd.t) = RegionRd.id_get reg_cpn

  let vf_ty_arg_of_region loc (reg : string) =
    match reg with
    | "'static" -> Ast.ManifestTypeExpr (loc, StaticLifetime)
    | "'<erased>" -> Ast.InferredTypeExpr loc
    | x when String.starts_with ~prefix:"'<tied" x -> Ast.TiedLifetimeTypeExpr (loc, x)
    (* A lifetime that a fn pointer type binds itself, as in `for<'x> fn(&'x u8)`: a number (see fn_ptrs.rs in the exporter). *)
    | x when String.starts_with ~prefix:"'<bound" x -> Ast.LiteralConstTypeExpr (loc, Z.of_int (int_of_string (String.sub x 7 (String.length x - 8))))
    (* A lifetime that a where-clause binds itself (see clause_lifetimes.rs in the exporter, and translate_projection_clause). *)
    | x when String.starts_with ~prefix:"'<clause" x -> Ast.InferredTypeExpr loc
    | x -> Ast.IdentTypeExpr (loc, None, x)

  (* The lifetime argument of a call. The lifetimes that MIR erases are chosen by the type checker or in ghost code; the others
     are those for which a trait is implemented (see trait_args.rs in the exporter). *)
  let targ_of_region loc (reg : string) =
    match reg with
    | "'erased" -> Ast.InferredTypeExpr loc
    | _ -> vf_ty_arg_of_region loc reg

  let translate_region_expr loc (reg_cpn : D.region) =
    vf_ty_arg_of_region loc reg_cpn.id

  (* The general type predicates, applied to the type's typeid. For a type without a `type_pred_def` these are
     abstract: they mean what RustBelt says they mean for the type, and a proof can use them only through the
     general lemmas (`share_full_borrow`, `open_full_borrow_content`, ...). *)
  let general_shr loc vf_ty lft tid l =
    let open Ast in
    Ok
      (CoefAsn
         ( loc,
           DummyPat,
           ExprCallExpr
             ( loc,
               TypePredExpr (loc, vf_ty, "share"),
               [ LitPat lft; LitPat tid; LitPat l ] ) ))

  let general_fbc loc vf_ty tid l =
    let open Ast in
    Ok
      (ExprCallExpr
         ( loc,
           TypePredExpr (loc, vf_ty, "full_borrow_content"),
           [ LitPat tid; LitPat l ] ))

  let int_size_rank = Ast.PtrRank

  let simple_shr ?(targs = []) loc fbc_name lft tid l =
    Ok
      (Ast.CoefAsn
         ( loc,
           DummyPat,
           CallExpr
             ( loc,
               "frac_borrow",
               [],
               [],
               [
                 LitPat lft;
                 LitPat
                   (CallExpr
                      (loc, fbc_name, targs, [], [ LitPat tid; LitPat l ], Static));
               ],
               Static ) ))

  let simple_shr_pred loc fbc_name =
    Ok
      (Ast.CallExpr
         (loc, "simple_share", [], [], [ LitPat (Var (loc, fbc_name)) ], Static))

  let translate_int_ty (int_ty_cpn : D.int_ty) (loc : Ast.loc) =
    let open Ast in
    let sz_rank_name i =
      let open SizeAux in
      let* bits = Mir.int_ty_bits_len i in
      let* sz_bits = sz_bits_of_int bits in
      let sz_bytes = sz_bytes_of_sz_bits sz_bits in
      let sz_expr =
        IntLit
          ( loc,
            Big_int.big_int_of_int @@ int_of_sz_bytes @@ sz_bytes,
            (*decimal*) true,
            (*U suffix*) true,
            NoLSuffix )
      in
      let rank = FixedWidthRank (TrTyInt.calc_rank sz_bytes) in
      Ok (sz_expr, rank, Mir.int_ty_to_string i)
    in
    let* sz_expr, rank, ty_name =
      match int_ty_cpn with
      | ISize ->
          (* isize is pointer-sized *)
          let ptr_sz_expr =
            SizeofExpr (loc, TypeExpr (ManifestTypeExpr (loc, PtrType Void)))
          in
          Ok (ptr_sz_expr, int_size_rank, Mir.int_ty_to_string Mir.ISize)
      | I8 -> sz_rank_name Mir.I8
      | I16 -> sz_rank_name Mir.I16
      | I32 -> sz_rank_name Mir.I32
      | I64 -> sz_rank_name Mir.I64
      | I128 -> sz_rank_name Mir.I128
    in
    let own tid vs = Ok (True loc) in
    let fbc_name = ty_name ^ "_full_borrow_content" in
    let full_bor_content = RustBelt.simple_fbc loc fbc_name in
    let points_to tid l vid_op =
      (* Todo: The size and bounds of the integer that this assertion is specifying will depend on the pointer `l` type
         which is error-prone. It is helpful if we add a sanity-check or use elevated `integer_(...)` predicates with bound infos *)
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    let ty_info =
      {
        Mir.vf_ty = ManifestTypeExpr (loc, Int (Signed, rank));
        interp =
          RustBelt.
            {
              size = sz_expr;
              own;
              shr = simple_shr loc fbc_name;
              full_bor_content;
              points_to;
              pointee_fbc = None;
            };
      }
    in
    Ok ty_info

  let translate_u_int_ty (u_int_ty_cpn : D.uint_ty) (loc : Ast.loc) =
    let open Ast in
    let sz_rank_name ui =
      let open SizeAux in
      let* bits = Mir.u_int_ty_bits_len ui in
      let* sz_bits = sz_bits_of_int bits in
      let sz_bytes = sz_bytes_of_sz_bits sz_bits in
      let sz_expr =
        IntLit
          ( loc,
            Big_int.big_int_of_int @@ int_of_sz_bytes @@ sz_bytes,
            (*decimal*) true,
            (*U suffix*) true,
            NoLSuffix )
      in
      let rank = FixedWidthRank (TrTyInt.calc_rank sz_bytes) in
      Ok (sz_expr, rank, Mir.u_int_ty_to_string ui)
    in
    let* sz_expr, rank, ty_name =
      match u_int_ty_cpn with
      | USize ->
          (* usize is pointer-sized *)
          let ptr_sz_expr =
            SizeofExpr (loc, TypeExpr (ManifestTypeExpr (loc, PtrType Void)))
          in
          Ok (ptr_sz_expr, int_size_rank, Mir.u_int_ty_to_string Mir.USize)
      | U8 -> sz_rank_name Mir.U8
      | U16 -> sz_rank_name Mir.U16
      | U32 -> sz_rank_name Mir.U32
      | U64 -> sz_rank_name Mir.U64
      | U128 -> sz_rank_name Mir.U128
    in
    let own tid vs = Ok (True loc) in
    let fbc_name = ty_name ^ "_full_borrow_content" in
    let full_bor_content = RustBelt.simple_fbc loc fbc_name in
    let points_to tid l vid_op =
      (* Todo: The size and bounds of the integer that this assertion is specifying will depend on the pointer `l` type
         which is error-prone. It is helpful if we add a sanity-check or use elevated `integer_(...)` predicates with bound infos *)
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    let ty_info =
      {
        Mir.vf_ty = ManifestTypeExpr (loc, Int (Unsigned, rank));
        interp =
          RustBelt.
            {
              size = sz_expr;
              own;
              shr = simple_shr loc fbc_name;
              full_bor_content;
              points_to;
              pointee_fbc = None;
            };
      }
    in
    Ok ty_info

  let translate_scalar_int (scalar_int_cpn : D.scalar_int) (ty : Ast.type_expr)
      (loc : Ast.loc) =
    let open VfMirRd.ScalarInt in
    let value =
      IntAux.Uint128.to_big_int (DecoderAux.uint128_get scalar_int_cpn.data)
    in
    let mk_const v =
      let open Ast in
      let lit =
        IntLit (loc, v, (*decimal*) true, (*U suffix*) false, LLSuffix)
      in
      Ok (CastExpr (loc, ty, lit))
    in
    let mk_signed_const width =
      let v =
        if Big_int.sign_big_int value >= 0 then value
        else
          Big_int.sub_big_int value
            (Big_int.shift_left_big_int Big_int.unit_big_int (8 * width))
      in
      mk_const v
    in
    match (ty, scalar_int_cpn.size) with
    | ManifestTypeExpr (_, Bool), _ ->
        Ok
          (if Big_int.sign_big_int value <> 0 then Ast.True loc
           else Ast.False loc)
    | ManifestTypeExpr (_, RustChar), 4 ->
        let open Ast in
        Ok
          (CastExpr
             ( loc,
               ManifestTypeExpr (loc, RustChar),
               IntLit (loc, value, true, true, LLSuffix) ))
    | ManifestTypeExpr (_, Ast.Int (Signed, _)), size -> mk_signed_const size
    | ManifestTypeExpr (_, Ast.Int (Unsigned, _)), size -> mk_const value
    | ty, _ ->
      let value = Ast.IntLit (loc, value, (*decimal*) true, (*U suffix*) false, LLSuffix) in
      Ok (Ast.CallExpr (loc, "transmute_uint", [ty], [], [ LitPat value ], Static))

  let substring_eq (s1 : string) (start: int) (s2 : string) =
    let len1 = String.length s1 in
    let len2 = String.length s2 in
    if start < 0 || start + len2 > len1 then false
    else
      let rec iter i =
        i < 0 || (s1.[start + i] = s2.[i] && iter (i - 1))
      in
      iter (len2 - 1)
  
  let rec canonicalize_item_name (name : string) =
    match String.index_opt name '<' with
    | Some i when substring_eq name (i - 2) "::<impl core::" ->
      canonicalize_item_name
        (String.sub name 0 (i - 2)
        ^ "::<impl std::"
        ^ String.sub name (i + 12) (String.length name - i - 12))
    | _ ->
      if String.starts_with ~prefix:"core::" name then
        "std::" ^ String.sub name 6 (String.length name - 6)
      else if String.starts_with ~prefix:"<[" name then
        (* rustc prints the items of an inherent impl on a slice `[M::X<T>]` that is in X's own module without the
           impl's module: `<[M::X<T>]>::f`. Spec files declare them in module M, as `M::<impl [X<T>]>::f`. *)
        match Str.search_forward (Str.regexp {|^<\[\([A-Za-z0-9_:]+\)::\([A-Za-z0-9_]+<[A-Za-z0-9_, ]*>\)\]>::|}) name 0 with
        | exception Not_found -> name
        | _ ->
          let m = Str.matched_group 1 name in
          let x = Str.matched_group 2 name in
          let rest = Str.string_after name (Str.match_end ()) in
          let m = if String.starts_with ~prefix:"core::" m then "std::" ^ String.sub m 6 (String.length m - 6) else m in
          m ^ "::<impl [" ^ x ^ "]>::" ^ rest
      else name

  let translate_adt_def_id (adt_def_id_cpn : D.adt_def_id) =
    canonicalize_item_name @@ adt_def_id_cpn.name

  (* `UnsafeCell<te>`, which VeriFast checks as `CellType` (G266 stage 3) *)
  let unsafe_cell_ty_expr loc te = Ast.ConstructedTypeExpr (loc, "std::cell::UnsafeCell", [ te ])

  let rec translate_adt_ty (adt_ty_cpn : D.ty_kind_adt_ty) (loc : Ast.loc) =
    let open AdtTyRd in
    let open Ast in
    let def_path = translate_adt_def_id @@ adt_ty_cpn.id in
    let kind = adt_ty_cpn.kind in
    let substs_cpn = adt_ty_cpn.substs in
    let name = def_path in
    match kind with
    | StructKind | UnionKind -> (
        match def_path, substs_cpn with
        | "std::cell::UnsafeCell", [ arg_cpn ] ->
            (* SOUNDNESS (G266 stage 3, G284): a type of its own, with its own typeid, so that no fact about T, or about W<T>, holds for
               UnsafeCell<T>, or for W<UnsafeCell<T>>. Its values and its points_to chunks are those of T (see CellType in ast.ml). Its own,
               share and full_borrow_content are its type predicates; general.rsspec defines own and full_borrow_content as T's, and leaves
               the share abstract. *)
            let* (Mir.GenArgType arg_ty) = translate_generic_arg arg_cpn loc in
            let vf_ty = unsafe_cell_ty_expr loc arg_ty.vf_ty in
            (* TRUSTED (G266 stage 3, approved by Tony 2026-12-11): the own of UnsafeCell<T> is T's (general.rsspec,
               UnsafeCell_own_def). Taking T's own here makes chunks under T's literal own predicate match. *)
            Ok { Mir.vf_ty; interp = { (type_pred_ty_interp vf_ty loc) with own = arg_ty.interp.own } }
        | "std::mem::ManuallyDrop", [ arg_cpn ] ->
            (* SOUNDNESS (G266 stage 5): a type of its own, with its own typeid, as UnsafeCell<T> above: a trait can have different impls
               for ManuallyDrop<T> and T, so no fact about T, or about W<T>, may hold for ManuallyDrop<T> or W<ManuallyDrop<T>> just
               because they were the same type. Its values and points_to chunks are T's (see ManuallyDropType in ast.ml). Its own, share
               and full_borrow_content are its own type predicates; facts relating them to T's are trusted text, not in this file. *)
            let* (Mir.GenArgType arg_ty) = translate_generic_arg arg_cpn loc in
            let vf_ty = Ast.ConstructedTypeExpr (loc, "std::mem::ManuallyDrop", [ arg_ty.vf_ty ]) in
            (* TRUSTED (approved by Tony 2026-12-12): the own of ManuallyDrop<T> is T's (general.rsspec,
               ManuallyDrop_own_def). Taking T's own here makes chunks under T's literal own predicate match. *)
            Ok { Mir.vf_ty; interp = { (type_pred_ty_interp vf_ty loc) with own = arg_ty.interp.own } }
        | _ ->
            let* gen_args =
              ListAux.try_map
                (fun gen_arg_cpn -> translate_generic_arg gen_arg_cpn loc)
                substs_cpn
            in
            let targs =
              gen_args
              |> Util.flatmap @@ function
                 | Mir.GenArgType arg_ty -> [ arg_ty.vf_ty ]
                 | Mir.GenArgConst ty_expr -> [ ty_expr ]
                 | _ -> []
            in
            let lft_args =
              gen_args
              |> Util.flatmap @@ function
                 | Mir.GenArgLifetime name -> [ vf_ty_arg_of_region loc name ]
                 | _ -> []
            in
            let vf_targs = lft_args @ targs in
            let vf_ty = StructTypeExpr (loc, Some name, None, [], vf_targs) in
            let sz_expr = SizeofExpr (loc, TypeExpr vf_ty) in
            let own tid v =
              let args = List.map (fun x -> LitPat x) [ tid; v ] in
              Ok
                (CallExpr
                   ( loc,
                     name ^ "_own",
                     (*type arguments*) vf_targs,
                     (*indices*) [],
                     args,
                     if vf_targs = [] then PredFamCall else PredCtorCall ))
            in
            let shr lft tid l =
              Ok
                (CoefAsn
                   ( loc,
                     DummyPat,
                     CallExpr
                       ( loc,
                         name ^ "_share",
                         (*type arguments*) vf_targs,
                         (*indices*) [],
                         (*arguments*)
                         List.map (fun e -> LitPat e) [ lft; tid; l ],
                         if vf_targs = [] then PredFamCall else PredCtorCall )
                   ))
            in
            let full_bor_content =
              if lft_args = [] then
                RustBelt.simple_fbc loc (name ^ "_full_borrow_content")
              else fun tid l ->
                Ok
                  (CallExpr
                     ( loc,
                       name ^ "_full_borrow_content",
                       lft_args @ targs,
                       [],
                       List.map (fun e -> LitPat e) [ tid; l ],
                       Static ))
            in
            let points_to tid l vid_op =
              let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
              Ok (PointsTo (loc, l, RegularPointsTo, pat))
            in
            let interp =
              RustBelt.
                {
                  size = sz_expr;
                  own;
                  shr;
                  full_bor_content;
                  points_to;
                  pointee_fbc = None;
                }
            in
            let ty_info = { Mir.vf_ty; interp } in
            Ok ty_info)
    | EnumKind ->
        let* targs =
          ListAux.try_map
            (fun targ_cpn -> translate_generic_arg targ_cpn loc)
            substs_cpn
        in
        let targs =
          targs
          |> List.map @@ function
             (* The inductive type of an enum takes its lifetime parameters first, then its type and const
                parameters (see `vf_tparams` where AdtDefs are translated), which is also rustc's order. *)
             | Mir.GenArgLifetime region -> vf_ty_arg_of_region loc region
             | Mir.GenArgType arg_ty -> arg_ty.vf_ty
             | Mir.GenArgConst ty_expr -> ty_expr
        in
        let vf_ty = ConstructedTypeExpr (loc, name, targs) in
        let sz_expr = SizeofExpr (loc, TypeExpr vf_ty) in
        let own tid v =
          Ok
            (ExprCallExpr
               (loc, TypePredExpr (loc, vf_ty, "own"), [ LitPat tid; LitPat v ]))
        in
        let shr = general_shr loc vf_ty in
        let full_bor_content = general_fbc loc vf_ty in
        (* Todo: Nested structs *)
        let points_to tid l vid_op =
          let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
          Ok (PointsTo (loc, l, RegularPointsTo, pat))
        in
        let interp =
          RustBelt.
            {
              size = sz_expr;
              own;
              shr;
              full_bor_content;
              points_to;
              pointee_fbc = None;
            }
        in
        let ty_info = { Mir.vf_ty; interp } in
        Ok ty_info

  and translate_tuple_ty (tys_cpn : D.ty list) (loc : Ast.loc) =
    let open Ast in
    let* tys =
      ListAux.try_map (fun ty_cpn -> translate_ty ty_cpn loc) tys_cpn
    in
    let name = TrTyTuple.make_tuple_type_name (List.length tys) in
    let tys = List.map (fun { Mir.vf_ty } -> vf_ty) tys in
    let vf_ty =
      if tys = [] then ManifestTypeExpr (loc, StructType (name, []))
      else StructTypeExpr (loc, Some name, None, [], tys)
    in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own t v =
      if tys = [] then Ok (True loc)
      else
        Ok
          (CallExpr (loc, name ^ "_own", tys, [], [ LitPat t; LitPat v ], Static))
    in
    let fbc_name = name ^ "_full_borrow_content" in
    let full_bor_content = RustBelt.simple_fbc loc fbc_name in
    let shr lft tid l =
      Ok
        (CallExpr
           ( loc,
             name ^ "_share",
             tys,
             [],
             [ LitPat lft; LitPat tid; LitPat l ],
             Static ))
    in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    let ty_info =
      {
        Mir.vf_ty;
        interp =
          RustBelt.
            { size; own; shr; full_bor_content; points_to; pointee_fbc = None };
      }
    in
    Ok ty_info

  and bool_ty_info loc =
    let open Ast in
    let vf_ty = ManifestTypeExpr (loc, Bool) in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own _ _ = Ok (True loc) in
    let fbc_name = "bool_full_borrow_content" in
    let full_bor_content = RustBelt.simple_fbc loc fbc_name in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          {
            size;
            own;
            shr = simple_shr loc fbc_name;
            full_bor_content;
            points_to;
            pointee_fbc = None;
          };
    }

  (* f16, f32, f64 (Ch28 F1): f32 is VeriFast's `float`, f64 its `double`, f16 the opaque struct `std::f16::F16` (std/lib.rsspec); f128 is not
     supported. SOUNDNESS: every bit pattern is a valid value of these types and none has a safety invariant, so own is true (as for the
     integer types); share is the plain fractured borrow of the value (rust_belt/general.rsspec, f32_share etc.). The values are opaque:
     a float constant is `transmute_uint` of its bits (translate_scalar_int), and no float operation is modelled: VeriFast refuses arithmetic,
     comparisons and casts on `float` and `double` (verifast1.ml, floating_point_fun_call_expr) and on std::f16::F16 (operation_expr);
     negation needs a signed integer (tests/rust/float_op_*.rs). Sharing an f16 is not supported (no fractured-borrow content for it). *)
  and float_ty_info (float_ty : D.float_ty) loc =
    let open Ast in
    let* name, vf_ty =
      match float_ty with
      | D.F16 -> Ok ("f16", StructTypeExpr (loc, Some "std::f16::F16", None, [], []))
      | D.F32 -> Ok ("f32", ManifestTypeExpr (loc, Float))
      | D.F64 -> Ok ("f64", ManifestTypeExpr (loc, Double))
      | D.F128 -> Ast.static_error loc "The type f128 is not yet supported" None
    in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own _ _ = Ok (True loc) in
    let fbc_name = name ^ "_full_borrow_content" in
    let full_bor_content, shr =
      if float_ty = D.F16 then
        ( (fun _ _ -> Error "Expressing the full borrow content of an f16 is not yet supported"),
          fun _ _ _ -> Error "Expressing the shared ownership of an f16 is not yet supported" )
      else (RustBelt.simple_fbc loc fbc_name, simple_shr loc fbc_name)
    in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    Ok
      {
        Mir.vf_ty;
        interp =
          RustBelt.
            {
              size;
              own;
              shr;
              full_bor_content;
              points_to;
              pointee_fbc = None;
            };
      }

  and char_ty_info loc =
    let open Ast in
    let vf_ty =
      ManifestTypeExpr (loc, RustChar)
      (* https://doc.rust-lang.org/reference/types/textual.html *)
    in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid c =
      Ok
        (CallExpr
           ( loc,
             "char_own",
             (*type arguments*) [],
             (*indices*) [],
             [ LitPat tid; LitPat c ],
             Static ))
      (* Todo: According to https://doc.rust-lang.org/reference/types/textual.html,
         "It is immediate Undefined Behavior to create a char that falls outside this (0 <= v && v <= 0xD7FF || 0xE000 <= v && v <= 0x10FFFF) range".
         So it is not enough to check char ranges in function boundaries. Miri warns about UB when reading an out-of-range character.
         A proposal is to translate char-ptr/ref dereferences to calls to a function with a contract that checks for the range. *)
    in
    let shr = Ok (Var (loc, "char_share")) in
    let fbc_name = "char_full_borrow_content" in
    let full_bor_content = RustBelt.simple_fbc loc fbc_name in
    let points_to tid l vid_op =
      match vid_op with
      | Some vid when vid != "" ->
          let var_pat = VarPat (loc, vid) in
          let var_expr = Var (loc, vid) in
          let* own = own tid var_expr in
          Ok (Sep (loc, PointsTo (loc, l, RegularPointsTo, var_pat), own))
      | _ -> Error "char points_to needs a value id"
    in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          {
            size;
            own;
            shr = simple_shr loc fbc_name;
            full_bor_content;
            points_to;
            pointee_fbc = None;
          };
    }

  and never_ty_info loc =
    let open Ast in
    let vf_ty = ManifestTypeExpr (loc, UnionType "std_empty_") in
    let size =
      IntLit
        ( loc,
          Big_int.zero_big_int,
          (*decimal*) false,
          (*U suffix*) true,
          NoLSuffix )
    in
    let own _ _ = Ok (False loc) in
    let shr lft tid l =
      Error
        "Expressing the shared ownership of the never type is not yet supported"
    in
    let full_bor_content tid l =
      Error
        "Expressing the full borrow content of the never type is not yet \
         supported"
    in
    let points_to _ _ _ = Ok (False loc) in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          { size; own; shr; full_bor_content; points_to; pointee_fbc = None };
    }

  and translate_alias_ty ({kind; def_id; args}: D.ty_kind_alias_ty) loc =
    let open Ast in
    let self_ty, args =
      match args with
      | {kind=Type self_ty}::args -> self_ty, args
      | _ ->
        (* For example an `impl Trait` in a place without type parameters. An associated type has the implementing type as its first argument. *)
        static_error loc (Printf.sprintf "This type is not yet supported: %s" def_id) None
    in
    let* self_ty = translate_ty self_ty loc in
    let* gen_args = ListAux.try_map (fun arg -> translate_generic_arg arg loc) args in
    let targs =
      gen_args
      |> Util.flatmap @@ function
          | Mir.GenArgType arg_ty -> [ arg_ty.vf_ty ]
          | _ -> []
    in
    let lft_args =
      gen_args
      |> Util.flatmap @@ function
          | Mir.GenArgLifetime name -> [ vf_ty_arg_of_region loc name ]
          | _ -> []
    in
    let vf_targs = lft_args @ targs in
    let def_id_separator = String.rindex def_id ':' in
    let trait_name = String.sub def_id 0 (def_id_separator - 1) in
    let trait_name = canonicalize_item_name trait_name in
    let alias_name = String.sub def_id (def_id_separator + 1) (String.length def_id - def_id_separator - 1) in
    (* SOUNDNESS (G411): the `::` says that the name is complete. Otherwise VeriFast would first look for it in the current module, which can
       have a trait `std::iter::Iterator` of its own. *)
    let vf_ty = ProjectionTypeExpr (loc, self_ty.vf_ty, "::" ^ trait_name, vf_targs, alias_name) in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    (* As for a type parameter (see translate_param_ty), the type predicates
       of a projection type are the general ones, applied to its typeid. *)
    let own tid vs =
      Ok
        (ExprCallExpr
           (loc, TypePredExpr (loc, vf_ty, "own"), [ LitPat tid; LitPat vs ]))
    in
    let shr lft tid l =
      Ok
        (CoefAsn
           ( loc,
             DummyPat,
             ExprCallExpr
               ( loc,
                 TypePredExpr (loc, vf_ty, "share"),
                 [ LitPat lft; LitPat tid; LitPat l ] ) ))
    in
    let full_bor_content tid l =
      Ok
        (ExprCallExpr
           ( loc,
             TypePredExpr (loc, vf_ty, "full_borrow_content"),
             [ LitPat tid; LitPat l ] ))
    in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    Ok {
      Mir.vf_ty;
      interp =
        RustBelt.
          { size; own; shr; full_bor_content; points_to; pointee_fbc = None };
    }

  and str_ref_ty_info loc lft mut =
    let open Ast in
    let lft_expr = Rust_parser.expr_of_lft_param_expr loc lft in
    let str_ty_expr = ManifestTypeExpr (loc, Str) in
    let vf_ty = RustRefTypeExpr (loc, lft, (match mut with Mir.Not -> Shared | Mir.Mut -> Mutable), str_ty_expr) in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid v =
      match mut with
      | Mir.Not ->
        Ok
          (CoefAsn
             ( loc,
               DummyPat,
               ExprCallExpr
                 ( loc,
                   TypePredExpr (loc, str_ty_expr, "share"),
                   [ LitPat lft_expr; LitPat tid; LitPat v ] ) ))
      | Mir.Mut ->
        (* Same shape as for `&mut T` and `&mut [T]`: a full borrow of the pointee's full borrow content. *)
        Ok
          (CallExpr
             ( loc,
               "full_borrow",
               (*type arguments*) [],
               (*indices*) [],
               (*arguments*)
               [
                 LitPat lft_expr;
                 LitPat
                   (ExprCallExpr
                      ( loc,
                        TypePredExpr (loc, str_ty_expr, "full_borrow_content"),
                        [ LitPat tid; LitPat v ] ));
               ],
               Static ))
    in
    (* For a `&mut str` in-out parameter of a generated contract (see `gen_contract`): a valid address, the
       bytes and their UTF-8 validity, i.e. the body of `str_full_borrow_content` in
       bin/rust/prelude_core.rsspec. Keep the two in sync. *)
    let pointee_fbc =
      match mut with
      | Mir.Not -> None
      | Mir.Mut ->
        Some (fun tid l suffix ->
          let value_id = Printf.sprintf "_v%s_%s" suffix l in
          let u8_ty_expr = ManifestTypeExpr (loc, Int (Unsigned, FixedWidthRank 0)) in
          let bytes_ptr = CastExpr (loc, PtrTypeExpr (loc, u8_ty_expr), Var (loc, l)) in
          let len = CallExpr (loc, "ptr_len", [], [], [ LitPat (Var (loc, l)) ], Static) in
          let valid =
            ExprAsn
              ( loc,
                CallExpr (loc, "slice_ptr_valid", [ u8_ty_expr ], [], [ LitPat bytes_ptr; LitPat len ], Static) )
          in
          Ok
            (Sep
               ( loc,
                 valid,
                 Sep
                   ( loc,
                     CallExpr
                       ( loc,
                         "array",
                         [ u8_ty_expr ],
                         [],
                         [ LitPat bytes_ptr; LitPat len; VarPat (loc, value_id) ],
                         Static ),
                     Operation
                       ( loc,
                         Eq,
                         [
                           CallExpr (loc, "is_valid_utf8", [], [], [ LitPat (Var (loc, value_id)) ], Static);
                           True loc;
                         ] ) ) )))
    in
    let shr = general_shr loc vf_ty in
    let full_bor_content = general_fbc loc vf_ty in
    (* As for `&[T]` (see `slice_ref_ty_info`): a place holding a `&str`/`&mut str` holds a fat pointer
       (address + length), and its points-to is the plain `*l |-> v`; it says nothing about the bytes. *)
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          { size; own; shr; full_bor_content; points_to; pointee_fbc };
    }

  (* `*const pointee_ty` or `*mut pointee_ty`. These are two types, with two typeids (G266). *)
  and raw_ptr_ty_expr loc mutability pointee_ty =
    match mutability with
    | Mir.Not -> Ast.PtrTypeExpr (loc, Ast.ConstTypeExpr (loc, pointee_ty))
    | Mir.Mut -> Ast.PtrTypeExpr (loc, pointee_ty)

  and str_ptr_ty_info loc mutability = (* *const/mut str *)
    let open Ast in
    let vf_ty =
      raw_ptr_ty_expr loc mutability (ManifestTypeExpr (loc, Str))
    in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid vs =
      Error "Expressing ownership of *const/mut str values is not yet supported"
    in
    let shr lft tid l =
      Error "Expressing shared ownership of *const/mut str values is not yet supported"
    in
    let full_bor_content tid l =
      Error
        "Expressing the full borrow content of *const/mut str values is not yet supported"
    in
    let points_to tid l vid_op =
      Error
        "Expressing a points-to assertion for a *const/mut str object is not yet \
         supported"
    in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          { size; own; shr; full_bor_content; points_to; pointee_fbc = None };
    }

  and slice_ptr_ty_info loc mutability elem_ty_info = (* *const/mut [T] *)
    let open Ast in
    let vf_ty =
      raw_ptr_ty_expr loc mutability (SliceTypeExpr (loc, elem_ty_info.Mir.vf_ty))
    in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid vs =
      Ok (True loc) (* As for other raw pointers: a raw pointer owns nothing. *)
    in
    let shr lft tid l =
      Error "Expressing shared ownership of *const/mut [_] values is not yet supported"
    in
    let full_bor_content tid l =
      Error
        "Expressing the full borrow content of *const/mut [_] values is not yet supported"
    in
    (* As for `&[T]` (see `slice_ref_ty_info`): a place holding a `*mut [T]` holds a fat pointer, and its points-to is
       the plain `*l |-> v`; it says nothing about the elements. *)
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          { size; own; shr; full_bor_content; points_to; pointee_fbc = None };
    }

  and slice_ref_ty_info loc lft mut elem_ty_info =
    let open Ast in
    let lft_expr = Rust_parser.expr_of_lft_param_expr loc lft in
    let slice_ty_expr = SliceTypeExpr (loc, elem_ty_info.Mir.vf_ty) in
    let rust_mut = mut in
    let mut = match mut with Mir.Not -> Shared | Mir.Mut -> Mutable in
    let vf_ty =
      RustRefTypeExpr (loc, lft, mut, slice_ty_expr)
    in
    let size = SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid v =
      match rust_mut with
      | Mir.Not ->
        Ok
          (CoefAsn
             ( loc,
               DummyPat,
               ExprCallExpr
                 ( loc,
                   TypePredExpr (loc, slice_ty_expr, "share"),
                   [ LitPat lft_expr; LitPat tid; LitPat v ] ) ))
      | Mir.Mut ->
        (* Same shape as for `&mut T`: a full borrow of the pointee's full borrow content. *)
        Ok
          (CallExpr
             ( loc,
               "full_borrow",
               (*type arguments*) [],
               (*indices*) [],
               (*arguments*)
               [
                 LitPat lft_expr;
                 LitPat
                   (ExprCallExpr
                      ( loc,
                        TypePredExpr (loc, slice_ty_expr, "full_borrow_content"),
                        [ LitPat tid; LitPat v ] ));
               ],
               Static ))
    in
    let shr = general_shr loc vf_ty in
    let full_bor_content = general_fbc loc vf_ty in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    (* For a `&mut [T]` in-out parameter of a generated contract (see `gen_contract`): the elements
       and their ownership, i.e. the body of `slice_full_borrow_content` in
       bin/rust/prelude_core.rsspec, with the same spelling of the element pointer. Keep the two in sync. *)
    let pointee_fbc =
      match rust_mut with
      | Mir.Not -> None
      | Mir.Mut ->
        Some (fun tid l suffix ->
          let value_id = Printf.sprintf "_v%s_%s" suffix l in
          let elem_ty_expr = elem_ty_info.Mir.vf_ty in
          let elems_ptr =
            CastExpr
              ( loc,
                PtrTypeExpr (loc, elem_ty_expr),
                CallExpr
                  ( loc,
                    "strip_pointer_metadata",
                    [],
                    [],
                    [ LitPat (CastExpr (loc, ManifestTypeExpr (loc, InductiveType ("pointer", [])), Var (loc, l))) ],
                    Static ) )
          in
          let valid =
            ExprAsn
              ( loc,
                CallExpr
                  ( loc,
                    "slice_ptr_valid",
                    [ elem_ty_expr ],
                    [],
                    [
                      LitPat elems_ptr;
                      LitPat (CallExpr (loc, "ptr_len", [], [], [ LitPat (Var (loc, l)) ], Static));
                    ],
                    Static ) )
          in
          Ok
            (Sep
               ( loc,
                 valid,
                 Sep
               ( loc,
                 CallExpr
                   ( loc,
                     "array",
                     [ elem_ty_expr ],
                     [],
                     [
                       LitPat elems_ptr;
                       LitPat (CallExpr (loc, "ptr_len", [], [], [ LitPat (Var (loc, l)) ], Static));
                       VarPat (loc, value_id);
                     ],
                     Static ),
                 CallExpr
                   ( loc,
                     "foreach",
                     [],
                     [],
                     [
                       LitPat (Var (loc, value_id));
                       LitPat (CallExpr (loc, "own", [ elem_ty_expr ], [], [ LitPat tid ], Static));
                     ],
                     Static ) ))))
    in
    {
      Mir.vf_ty;
      interp =
        RustBelt.
          { size; own; shr; full_bor_content; points_to; pointee_fbc };
    }

  and translate_generic_arg (gen_arg_cpn : D.generic_arg) (loc : Ast.loc) =
    let kind_cpn = gen_arg_cpn.kind in
    let open GenArgKindRd in
    match kind_cpn with
    | Lifetime region_cpn ->
        let region = region_cpn.id in
        Ok (Mir.GenArgLifetime region)
    | Type ty_cpn ->
        let* ty_info = translate_ty ty_cpn loc in
        Ok (Mir.GenArgType ty_info)
    | Const ty_const_cpn ->
      let ty_expr =
        match ty_const_cpn.kind with
        (* A const generic parameter used as a const generic argument; it is a
           VeriFast type parameter, just like a type parameter is. *)
        | Param {name} -> Ast.IdentTypeExpr (loc, None, name)
        | Value {ty; val_tree; fieldless_enum_index} ->
          begin match val_tree with
          | Leaf {data; size} ->
              let v = DecoderAux.uint128_get data in
              begin match ty, size with
                {kind=UInt _}, _ ->
                  Ast.LiteralConstTypeExpr (loc, Z.of_uint128 v)
              | {kind=Bool}, 1 ->
                  Ast.LiteralConstTypeExpr (loc, Z.of_uint128 v)
              | {kind=Int _}, _ ->
                  (* Sign-extend the [size]-byte two's-complement value. *)
                  let bits = 8 * size in
                  let i = Stdint.Int128.of_uint128 v in
                  let i =
                    if bits < 128 then
                      Stdint.Int128.shift_right (Stdint.Int128.shift_left i (128 - bits)) (128 - bits)
                    else i
                  in
                  Ast.LiteralConstTypeExpr (loc, Z.of_int128 i)
              | _ ->
                  failwith "Unsupported constant type or size"
              end
          (* A fieldless enum variant whose discriminant equals its index, e.g.
             `AtomicOrdering::Relaxed`: rustc encodes it as a branch holding the index, and the
             exporter has checked the rest (see `fieldlessEnumIndex` in vf_mir.capnp). It becomes
             that index, which is then also its discriminant. *)
          | Branch [ { kind = Value { val_tree = Leaf { data; _ }; _ } } ] when fieldless_enum_index ->
              Ast.LiteralConstTypeExpr (loc, Z.of_uint128 (DecoderAux.uint128_get data))
          | Branch _ ->
              failwith "Unsupported const generic argument: of the ADT values, only fieldless enum variants whose discriminant equals their index are supported"
          | _ ->
              failwith "Unsupported constant value tree"
          end
        | _ -> 
            failwith "Unsupported constant kind"
      in
      Ok (Mir.GenArgConst ty_expr)

  and decode_generic_param (gen_param_cpn : VfMirRd.GenericParamDef.t) =
    let open VfMirRd.GenericParamDef in
    let open VfMirRd.GenericParamDefKind in
    let name = name_get gen_param_cpn in
    match get (kind_get gen_param_cpn) with
    | Type -> `Type name
    | Lifetime -> `Lifetime name
    | Const -> failwith "Const generic parameters are not yet supported"

  and decode_generic_arg (gen_arg_cpn : D.generic_arg) =
    let kind_cpn = gen_arg_cpn.kind in
    match kind_cpn with
    | Lifetime region -> `Lifetime region.id
    | Type ty_cpn -> `Type (decode_ty ty_cpn)
    | Const _ -> `Const

  and string_of_generic_arg arg =
    match arg with
    | `Lifetime r -> r
    | `Type ty -> string_of_decoded_type ty
    | `Const -> "(const)"
    | _ -> "(unknown)"

  and extract_implicit_outlives_clauses_from_generic_arg regions arg =
    match arg with
    | `Lifetime region -> List.map (fun r -> (region, r)) regions
    | `Type ty -> extract_implicit_outlives_clauses regions ty
    | _ -> []

  and translate_fn_name (name : string) (substs_cpn : D.generic_arg list) =
    match (name, substs_cpn) with
    | ( ("std::ops::Deref::deref"|"core::ops::Deref::deref"),
        [
          {
            kind =
              Type { kind = Adt { id = { name = "std::mem::ManuallyDrop"|"core::mem::ManuallyDrop" } } };
          };
        ] ) ->
        "std::mem::ManuallyDrop::deref"
    | ( ("std::ops::DerefMut::deref_mut"|"core::ops::DerefMut::deref_mut"),
        [
          {
            kind =
              Type { kind = Adt { id = { name = "std::mem::ManuallyDrop"|"core::mem::ManuallyDrop" } } };
          };
        ] ) ->
        "std::mem::ManuallyDrop::deref_mut"
    | _ -> name

  and translate_fn_def_ty (fn_def_ty_cpn : D.ty_kind_fn_def_ty) (loc : Ast.loc)
      =
    let id_cpn = fn_def_ty_cpn.id in
    let id = id_cpn.name in
    let name = TrName.translate_def_path id in
    let late_bound_generic_param_count =
      fn_def_ty_cpn.late_bound_generic_param_count
    in
    let substs_cpn = fn_def_ty_cpn.substs in
    let* substs =
      ListAux.try_map
        (fun subst_cpn -> translate_generic_arg subst_cpn loc)
        substs_cpn
    in
    let substs =
      substs
      @ List.init late_bound_generic_param_count (fun i ->
            Mir.GenArgLifetime "'erased")
    in
    (* SOUNDNESS (G367): each instance of a generic fn has a type of its own. The hash tells them apart, and also two fns with the same path. It leaves out the
       lifetimes, so this type must not get a typeid (see typeid_of_core_core). Type parameters are not instantiated in it: such a type is only used inside the
       fn whose parameters they are, since a signature cannot have it. No fn_type can have this name. *)
    let vf_ty =
      Ast.ManifestTypeExpr
        (loc, Ast.FuncType (Printf.sprintf "fn item %s #%s" (translate_fn_name name substs_cpn) fn_def_ty_cpn.type_hash))
    in
    if substs = [] then Ok { Mir.vf_ty; interp = RustBelt.emp_ty_interp loc }
    else Ok { Mir.vf_ty; interp = RustBelt.emp_ty_interp loc }

  and translate_fn_ptr_ty (fn_ptr_ty_cpn : D.ty_kind_fn_ptr_ty) (loc : Ast.loc)
      =
    let output_cpn = fn_ptr_ty_cpn.output in
    let* { Mir.vf_ty = output_ty } = translate_ty output_cpn loc in
    let rt =
      if Args.ignore_unwind_paths then output_ty
      else ConstructedTypeExpr (loc, "fn_outcome", [ output_ty ])
    in
    (* A call only needs the return type. The rest is for the typeid (G266, G313, G357): the header and the places of the type's own lifetimes, as the number
       that their bytes spell, so that different texts have different numbers, then the output type and the input types. *)
    let header =
      let add_byte n c = Big_int.add_int_big_int (Char.code c) (Big_int.mult_int_big_int 256 n) in
      let text = fn_ptr_ty_cpn.header ^ fn_ptr_ty_cpn.bound_places in
      Ast.LiteralConstTypeExpr (loc, Z.of_big_int (String.fold_left add_byte Big_int.unit_big_int text))
    in
    let* signature = ListAux.try_map (fun ty_cpn -> let* { Mir.vf_ty } = translate_ty ty_cpn loc in Ok vf_ty) fn_ptr_ty_cpn.signature in
    Ok
      {
        Mir.vf_ty = FuncTypeExpr (loc, rt, List.map (fun te -> (te, "")) (header :: signature));
        interp = RustBelt.emp_ty_interp loc;
      }

  and translate_raw_ptr_ty (raw_ptr_ty_cpn : D.ty_kind_raw_ptr_ty)
      (loc : Ast.loc) =
    let open Ast in
    let mut_cpn = raw_ptr_ty_cpn.mutability in
    let mutability = match mut_cpn with Mut -> Mir.Mut | Not -> Mir.Not in
    let ty_cpn = raw_ptr_ty_cpn.ty in
    match ty_cpn with
      {kind=Slice elem_ty_cpn} ->
      let* elem_ty_info = translate_ty elem_ty_cpn loc in
      Ok (slice_ptr_ty_info loc mutability elem_ty_info)
    | {kind=Str} ->
      Ok (str_ptr_ty_info loc mutability)
    | _ ->
    let* pointee_ty_info = translate_ty ty_cpn loc in
    let pointee_ty = pointee_ty_info.vf_ty in
    let vf_ty = raw_ptr_ty_expr loc mutability pointee_ty in
    let size_expr = SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid vs = Ok (True loc) in
    let fbc_name = "raw_ptr_full_borrow_content" in
    let full_bor_content = RustBelt.simple_fbc ~targs:[ pointee_ty ] loc fbc_name in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (PointsTo (loc, l, RegularPointsTo, pat))
    in
    let ty_info =
      {
        Mir.vf_ty;
        interp =
          RustBelt.
            {
              size = size_expr;
              own;
              shr = simple_shr ~targs:[ pointee_ty ] loc fbc_name;
              full_bor_content;
              points_to;
              pointee_fbc = None;
            };
      }
    in
    Ok ty_info

  and translate_ref_ty (ref_ty_cpn : D.ty_kind_ref_ty) (loc : Ast.loc) =
    let open Ast in
    let region_cpn = ref_ty_cpn.region in
    let region = translate_region_expr loc region_cpn in
    let lft = Rust_parser.expr_of_lft_param_expr loc region in
    let mut_cpn = ref_ty_cpn.mutability in
    let mut = match mut_cpn with Mut -> Mir.Mut | Not -> Mir.Not in
    let ty_cpn = ref_ty_cpn.ty in
    match ty_cpn.kind with
    | Str -> Ok (str_ref_ty_info loc region mut)
    | Slice elem_ty_cpn ->
        let* elem_ty_info = translate_ty elem_ty_cpn loc in
        Ok (slice_ref_ty_info loc region mut elem_ty_info)
    | _ ->
        let* pointee_ty_info = translate_ty ty_cpn loc in
        let pointee_ty = pointee_ty_info.vf_ty in
        let rust_ref_kind = match mut with Mut -> Mutable | Not -> Shared in
        let vf_ty = RustRefTypeExpr (loc, region, rust_ref_kind, pointee_ty) in
        let sz_expr = SizeofExpr (loc, TypeExpr vf_ty) in
        let RustBelt.
              {
                size = ptee_sz;
                own = ptee_own;
                shr = ptee_shr;
                full_bor_content = ptee_fbc;
                points_to = ptee_points_to;
              } =
          pointee_ty_info.interp
        in
        let* own, shr, full_bor_content, points_to, pointee_fbc =
          match mut with
          | Mir.Mut ->
              let own tid l =
                let* ptee_fbc = ptee_fbc tid l in
                Ok
                  (CallExpr
                     ( loc,
                       "full_borrow",
                       (*type arguments*) [],
                       (*indices*) [],
                       (*arguments*)
                       [ LitPat lft; LitPat ptee_fbc ],
                       Static ))
              in
              let shr lft tid l =
                Error
                  "Calling a function with a mutable reference type as a \
                   generic type argument is not yet supported"
              in
              let full_bor_content tid l =
                (* This will need to add a definition for each mut reference type in the program because the body of the predicate will need to mention
                   [[&mut T]].own which depends on T. Another solution is to make VeriFast support Higher order predicates with non-predicate arguments *)
                Error
                  "Expressing the full borrow content of a mutable reference \
                   type is not yet supported"
                (* CallExpr
                   ( loc,
                     "mut_ref_full_borrow_content",
                     (*type arguments*) [],
                     (*indices*) [],
                     (*arguments*)
                     [ LitPat tid; LitPat l ],
                     Static ) *)
              in
              let points_to tid l vid_op =
                let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
                Ok (PointsTo (loc, l, RegularPointsTo, pat))
              in
              let pointee_fbc tid l suffix =
                let value_id = Printf.sprintf "_v%s_%s" suffix l in
                let* pointee_own = ptee_own tid (Var (loc, value_id)) in
                Ok
                  (Sep
                     ( loc,
                       PointsTo
                         ( loc,
                           Deref (loc, Var (loc, l)),
                           RegularPointsTo,
                           VarPat (loc, value_id) ),
                       pointee_own ))
              in
              Ok (own, shr, full_bor_content, points_to, Some pointee_fbc)
          | Mir.Not ->
              let own tid l = ptee_shr lft tid l in
              let shr lft tid l =
                Error
                  "Calling a function with a shared reference type as a \
                   generic type argument is not yet supported"
              in
              let full_bor_content tid l =
                Error
                  "Expressing the full borrow content of a shared reference \
                   type is not yet supported"
              in
              let points_to tid l vid_op =
                let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
                Ok (PointsTo (loc, l, RegularPointsTo, pat))
              in
              Ok (own, shr, full_bor_content, points_to, None)
        in
        let ty_info =
          {
            Mir.vf_ty;
            interp =
              RustBelt.
                {
                  size = sz_expr;
                  own;
                  shr;
                  full_bor_content;
                  points_to;
                  pointee_fbc;
                };
          }
        in
        Ok ty_info

  and decode_adt_ty (adt_ty_cpn : D.ty_kind_adt_ty) =
    let def_path = translate_adt_def_id adt_ty_cpn.id in
    let kind = adt_ty_cpn.kind in
    let substs_cpn = adt_ty_cpn.substs in
    (def_path, kind, List.map decode_generic_arg substs_cpn)

  and decode_ref_ty (ref_ty_cpn : D.ty_kind_ref_ty) =
    let region_cpn = ref_ty_cpn.region in
    let region = region_cpn.id in
    let mut_cpn = ref_ty_cpn.mutability in
    let mut = match mut_cpn with Mut -> true | Not -> false in
    let ty_cpn = ref_ty_cpn.ty in
    let ty = decode_ty ty_cpn in
    (region, mut, ty)

  and decode_ty (ty_cpn : D.ty) =
    let kind_cpn = ty_cpn.kind in
    match kind_cpn with
    | Bool -> `Bool
    | Int int_ty_cpn -> `Int int_ty_cpn
    | UInt u_int_ty_cpn -> `Uint u_int_ty_cpn
    | Char -> `Char
    | Float float_ty -> `Float float_ty
    | Adt adt_ty_cpn -> `Adt (decode_adt_ty adt_ty_cpn)
    | Foreign -> `Foreign
    | RawPtr raw_ptr_ty_cpn -> `RawPtr
    | Ref ref_ty_cpn -> `Ref (decode_ref_ty ref_ty_cpn)
    | FnDef fn_def_ty_cpn -> `FnDef fn_def_ty_cpn
    | FnPtr fn_ptr_ty_cpn -> `FnPtr
    | Dynamic trait -> `Dynamic trait
    | Closure _ -> `Closure
    | CoroutineClosure -> `CoroutineClosure
    | Coroutine -> `Coroutine
    | CoroutineWitness -> `CoroutineWitness
    | Never -> `Never
    | Tuple substs_cpn -> `Tuple (List.map decode_ty substs_cpn)
    | Alias _ -> `Alias
    | Param name -> `Param name
    | Bound -> `Bound
    | Placeholder -> `Placeholder
    | Infer -> `Infer
    | Error -> `Error
    | Str -> `Str
    | Array array_ty_cpn -> `Array
    | Pattern -> `Pattern
    | Slice elem_ty_cpn -> `Slice (decode_ty elem_ty_cpn)

  and string_of_decoded_type ty =
    match ty with
    | `Bool -> "bool"
    | `Never -> "!"
    | `Adt (name, kind, args) ->
        if args = [] then name
        else
          Printf.sprintf "%s<%s>" name
            (String.concat ", " (List.map string_of_generic_arg args))
    | `Int D.I8 -> "i8"
    | `Int D.I16 -> "i16"
    | `Int D.I32 -> "i32"
    | `Int D.I64 -> "i64"
    | `Int D.I128 -> "i128"
    | `Int D.ISize -> "isize"
    | `Uint D.U8 -> "u8"
    | `Uint D.U16 -> "u16"
    | `Uint D.U32 -> "u32"
    | `Uint D.U64 -> "u64"
    | `Uint D.U128 -> "u128"
    | `Uint D.USize -> "usize"
    | _ -> "(type)"

  and extract_implicit_outlives_clauses regions ty =
    match ty with
    | `Ref (r, mut, ty) ->
        List.map (fun r' -> (r, r')) regions
        @ extract_implicit_outlives_clauses (r :: regions) ty
    | `Adt (name, kind, args) ->
        args
        |> Util.flatmap
             (extract_implicit_outlives_clauses_from_generic_arg regions)
    | _ -> []

  (* Whether a closure whose body is not verified, or a function item, occurs in a type. (A verified closure whose
     signature mentions a lifetime: see `ty_has_lifetime_closure`.) *)
  and ty_has_unverified_fn ({ kind } : D.ty) =
    match kind with
    | Closure { def_id } -> not (List.mem def_id !verified_closure_paths)
    | FnDef _ -> true
    | Adt { substs } -> List.exists generic_arg_has_unverified_fn substs
    | Alias { args } -> List.exists generic_arg_has_unverified_fn args
    | RawPtr { ty } -> ty_has_unverified_fn ty
    | Ref { ty } -> ty_has_unverified_fn ty
    | Slice ty -> ty_has_unverified_fn ty
    | Array { elem_ty } -> ty_has_unverified_fn elem_ty
    | Tuple tys -> List.exists ty_has_unverified_fn tys
    | FnPtr { output; erased_inputs_and_output } -> List.exists ty_has_unverified_fn (output :: erased_inputs_and_output)
    | _ -> false

  and generic_arg_has_unverified_fn (arg : D.generic_arg) =
    match arg.kind with Type ty -> ty_has_unverified_fn ty | Lifetime _ | Const _ -> false

  (* Whether a verified closure whose signature mentions a lifetime (`closures_with_lifetimes_paths`) occurs in a type *)
  and ty_has_lifetime_closure ({ kind } : D.ty) =
    match kind with
    | Closure { def_id } -> List.mem def_id !closures_with_lifetimes_paths
    | Adt { substs } -> List.exists generic_arg_has_lifetime_closure substs
    | Alias { args } -> List.exists generic_arg_has_lifetime_closure args
    | RawPtr { ty } -> ty_has_lifetime_closure ty
    | Ref { ty } -> ty_has_lifetime_closure ty
    | Slice ty -> ty_has_lifetime_closure ty
    | Array { elem_ty } -> ty_has_lifetime_closure elem_ty
    | Tuple tys -> List.exists ty_has_lifetime_closure tys
    | FnPtr { output; erased_inputs_and_output } -> List.exists ty_has_lifetime_closure (output :: erased_inputs_and_output)
    | _ -> false

  and generic_arg_has_lifetime_closure (arg : D.generic_arg) =
    match arg.kind with Type ty -> ty_has_lifetime_closure ty | Lifetime _ | Const _ -> false

  (* The def paths of the closures of `closures_with_lifetimes_paths` that occur in a generic argument *)
  and lifetime_closures_in_generic_arg (arg : D.generic_arg) =
    let rec in_ty ({ kind } : D.ty) =
      match kind with
      | Closure { def_id } -> if List.mem def_id !closures_with_lifetimes_paths then [ def_id ] else []
      | Adt { substs } -> List.concat_map lifetime_closures_in_generic_arg substs
      | Alias { args } -> List.concat_map lifetime_closures_in_generic_arg args
      | RawPtr { ty } | Ref { ty } | Slice ty -> in_ty ty
      | Array { elem_ty } -> in_ty elem_ty
      | Tuple tys -> List.concat_map in_ty tys
      | FnPtr { output; erased_inputs_and_output } -> List.concat_map in_ty (output :: erased_inputs_and_output)
      | _ -> []
    in
    match arg.kind with Type ty -> in_ty ty | Lifetime _ | Const _ -> []

  (* Whether a type is built only from primitive types, references, raw pointers, tuples, arrays, slices, ADTs of a crate
     with specs (std) and verified closures. Not from type parameters, associated types, ADTs of this crate, fn items, fn
     pointers or trait objects. A std function called with such generic arguments reaches no code of this crate other than
     those closures: an impl of this crate could be selected only for a type of this crate (orphan rule). *)
  and ty_is_std_only ({ kind } : D.ty) =
    match kind with
    | Bool | Int _ | UInt _ | Char | Float _ | Str | Never -> true
    | Closure { def_id } -> List.mem def_id !verified_closure_paths
    | Adt { id = { name }; substs } -> is_spec_crate_path name && List.for_all generic_arg_is_std_only substs
    | RawPtr { ty } | Ref { ty } | Slice ty -> ty_is_std_only ty
    | Array { elem_ty } -> ty_is_std_only elem_ty
    | Tuple tys -> List.for_all ty_is_std_only tys
    | _ -> false

  and generic_arg_is_std_only (arg : D.generic_arg) =
    match arg.kind with Type ty -> ty_is_std_only ty | Lifetime _ | Const _ -> true

  (* Whether a type may mention a type parameter (see `passthrough_wrapper_paths`). True for the kinds of types it does not look into. *)
  and ty_mentions_param ({ kind } : D.ty) =
    match kind with
    | Bool | Int _ | UInt _ | Char | Float _ | Str | Never -> false
    | Param _ -> true
    | Adt { substs } -> List.exists generic_arg_mentions_param substs
    | Alias { args } -> List.exists generic_arg_mentions_param args
    | RawPtr { ty } | Ref { ty } | Slice ty -> ty_mentions_param ty
    | Array { elem_ty } -> ty_mentions_param elem_ty
    | Tuple tys -> List.exists ty_mentions_param tys
    | FnPtr { output; erased_inputs_and_output } -> List.exists ty_mentions_param (output :: erased_inputs_and_output)
    | _ -> true

  and generic_arg_mentions_param (arg : D.generic_arg) =
    match arg.kind with Type ty -> ty_mentions_param ty | Lifetime _ | Const _ -> false

  (* `ty_is_std_only`, where a type parameter counts as std only: in a wrapper of `passthrough_wrapper_paths`, whose callers' generic
     arguments are std only. *)
  and ty_is_std_only_mod_params ({ kind } as ty : D.ty) =
    match kind with
    | Param _ -> true
    | Adt { id = { name }; substs } -> is_spec_crate_path name && List.for_all generic_arg_is_std_only_mod_params substs
    | RawPtr { ty } | Ref { ty } | Slice ty -> ty_is_std_only_mod_params ty
    | Array { elem_ty } -> ty_is_std_only_mod_params elem_ty
    | Tuple tys -> List.for_all ty_is_std_only_mod_params tys
    | _ -> ty_is_std_only ty

  and generic_arg_is_std_only_mod_params (arg : D.generic_arg) =
    match arg.kind with Type ty -> ty_is_std_only_mod_params ty | Lifetime _ | Const _ -> true

  (* SOUNDNESS (see `passthrough_wrapper_paths`): whether a body is that of a `__VeriFast_wrapper` fn whose arguments of types that mention
     a type parameter are used only as whole moved arguments of calls of functions of a crate with specs whose generic arguments are std
     only up to type parameters, or dropped; and in which no other local (the result included) has a type that mentions a type parameter.
     Any statement or terminator of another kind than those below makes it not such a body. *)
  and body_is_passthrough_wrapper (body : D.body) =
    String.ends_with ~suffix:"__VeriFast_wrapper" body.def_path &&
    (* A free fn only (attack w2: a trait fn's default body is not the body that runs for an impl that overrides it; nor is an
       impl's fn the only body that a call of a trait fn can reach). *)
    body.def_kind = Fn && body.impl_self_ty = D.Nothing && not body.is_trait_fn && body.implemented_trait_fn = "" &&
    let n_inputs = List.length body.inputs in
    let locals = List.mapi (fun i (decl : D.local_decl) -> (i, decl.id.name, decl.ty)) body.local_decls in
    let passed0 = locals |> List.filter_map (fun (i, x, ty) -> if 1 <= i && i <= n_inputs && ty_mentions_param ty then Some x else None) in
    (* `x = move y` (rustc moves an argument into a temporary before a call): x is handed on like y. *)
    let move_of (s : D.statement) =
      match s.kind with
      | Assign { lhs_place = { local = x; projection = [] }; rhs_rvalue = Use (Move { local = y; projection = [] }) } -> Some (x.name, y.name)
      | _ -> None
    in
    let moves = body.basic_blocks |> List.concat_map (fun (bb : D.basic_block) -> List.filter_map move_of bb.statements) in
    let rec close_passed passed =
      let passed' = List.sort_uniq compare (passed @ List.filter_map (fun (x, y) -> if List.mem y passed then Some x else None) moves) in
      if List.length passed' = List.length passed then passed else close_passed passed'
    in
    let passed = close_passed (List.sort_uniq compare passed0) in
    let others_ok = locals |> List.for_all (fun (i, x, ty) -> if i = 0 then not (List.mem x passed) && not (ty_mentions_param ty) else List.mem x passed || not (ty_mentions_param ty)) in
    let is_handing_move (s : D.statement) = match move_of s with Some (_, y) -> List.mem y passed | None -> false in
    let place_mentions (place : D.place) =
      List.mem place.local.name passed ||
      place.projection |> List.exists (function D.Index { local } -> List.mem local.name passed | _ -> false)
    in
    let operand_mentions (op : D.operand) =
      match op with Copy place | Move place -> place_mentions place | Constant _ | RuntimeChecks _ -> false
    in
    let rvalue_mentions (rv : D.rvalue) =
      match rv with
      | Use op -> operand_mentions op
      | Ref { place } -> place_mentions place
      | RawPtr { place } -> place_mentions place
      | Cast { operand } -> operand_mentions operand
      | BinaryOp { operandl; operandr } -> operand_mentions operandl || operand_mentions operandr
      | Aggregate { operands } -> List.exists operand_mentions operands
      | UnaryOp { operand } -> operand_mentions operand
      | Discriminant { place } -> place_mentions place
      | Repeat { operand } -> operand_mentions operand
      | ThreadLocalRef -> false
    in
    let statement_ok (s : D.statement) =
      match s.kind with
      | Assign _ when is_handing_move s -> true
      | Assign { lhs_place; rhs_rvalue } -> not (place_mentions lhs_place) && not (rvalue_mentions rhs_rvalue)
      | Nop | StorageLive _ | StorageDead _ -> true
      | PlaceMention place -> not (place_mentions place)
      | Assume op -> not (operand_mentions op)
      | SetDiscriminant | CopyNonOverlapping -> false
    in
    let terminator_ok (t : D.terminator) =
      match t.kind with
      | Goto _ | UnwindResume | Return | Unreachable | UnwindTerminate -> true
      | SwitchInt { discr } -> not (operand_mentions discr)
      | Assert { cond } -> not (operand_mentions cond)
      (* A drop runs no code of this crate either: only of a whole local whose type is std only up to type parameters. *)
      | Drop { place } ->
        place.projection = [] &&
        (match List.find_opt (fun (_, x, _) -> x = place.local.name) locals with
         | Some (_, _, ty) -> ty_is_std_only_mod_params ty
         | None -> false)
      | Call { func; args; destination; real_substs } ->
        not (operand_mentions func) && not (place_mentions destination) &&
        let handed_on (op : D.operand) =
          match op with Move { local; projection = [] } -> List.mem local.name passed | _ -> false
        in
        args |> List.for_all (fun op -> not (operand_mentions op) || handed_on op) &&
        (* EVERY call (not only those that are handed such an argument; attack w1: a generic fn of this crate called with the
           type parameter in its generic arguments and the closure's address) is of a function item (no fn pointer, no dyn)
           of a crate with specs whose generic arguments are std only up to type parameters, so no code of this crate runs
           in it; or the tag of a ghost command (`crate::VeriFast_ghost_command()`, an empty fn that the preprocessor adds). *)
        (match func with
         | Constant { const = Val { ty = { kind = FnDef { id = { name }; substs } } } } ->
           (name = "VeriFast_ghost_command" && args = [] && substs = []) ||
           (* Not a direct call of the closure (Fn::call, FnMut::call_mut, FnOnce::call_once): that is refused when the closure is
              passed directly too (G242). *)
           let cname = canonicalize_item_name name in
           not (List.exists (fun s -> String.ends_with ~suffix:s cname) [ "::FnOnce::call_once"; "::FnMut::call_mut"; "::Fn::call" ]) &&
           is_spec_crate_path name && List.for_all generic_arg_is_std_only_mod_params (substs @ real_substs)
         | _ -> false)
      | TailCall | Yield | CoroutineDrop | FalseEdge | InlineAsm -> false
    in
    others_ok &&
    body.basic_blocks |> List.for_all (fun (bb : D.basic_block) -> List.for_all statement_ok bb.statements && terminator_ok bb.terminator)

  (* Whether a path is that of an item of a crate with specs: std (VeriFast reads `core::` as `std::`, see canonicalize_item_name), or a
     crate of -extern_spec. Not if the first segment of the path is also that of an item of this crate (e.g. a module `core`). *)
  and is_spec_crate_path (name : string) =
    let first = match String.index_opt name ':' with Some i -> String.sub name 0 i | None -> name in
    not (List.mem first !local_root_names) &&
    let name = canonicalize_item_name name in
    List.exists (fun c -> String.starts_with ~prefix:(c ^ "::") name) !spec_crate_names

  (* Whether a kind of type that is not listed here occurs in the type of a field as it is written. (G284 asked this of UnsafeCell too; since
     G266 stage 4 an UnsafeCell counts as any struct.) What an associated type stands for is not looked at here: the exporter does that
     (alias_may_have_unsafe_cell). *)
  and ty_has_unlisted_kind ({ kind } : D.ty) =
    let in_args =
      List.exists (fun (arg : D.generic_arg) -> match arg.kind with Type ty -> ty_has_unlisted_kind ty | Lifetime _ | Const _ -> false)
    in
    match kind with
    | Bool | Int _ | UInt _ | Char | Float _ | Param _ | Never | Str -> false
    | Adt { substs } -> in_args substs
    | Alias _ -> false
    | FnPtr _ -> false (* Always Send and Sync *)
    | RawPtr { ty } -> ty_has_unlisted_kind ty
    | Ref { ty } -> ty_has_unlisted_kind ty
    | Slice ty -> ty_has_unlisted_kind ty
    | Array { elem_ty } -> ty_has_unlisted_kind elem_ty
    | Tuple tys -> List.exists ty_has_unlisted_kind tys
    | _ -> true


  (* The interpretation of a type of which nothing is known but its type predicates *)
  and type_pred_ty_interp (vf_ty : Ast.type_expr) (loc : Ast.loc) : RustBelt.ty_interp =
    let open Ast in
    {
      size = SizeofExpr (loc, TypeExpr vf_ty);
      own =
        (fun t v ->
          Ok
            (Ast.ExprCallExpr
               (loc, TypePredExpr (loc, vf_ty, "own"), [ LitPat t; LitPat v ])));
      shr =
        (fun k t l ->
          Ok
            (CoefAsn
               ( loc,
                 DummyPat,
                 ExprCallExpr
                   ( loc,
                     TypePredExpr (loc, vf_ty, "share"),
                     [ LitPat k; LitPat t; LitPat l ] ) )));
      full_bor_content =
        (fun tid l ->
          Ok
            (ExprCallExpr
               ( loc,
                 TypePredExpr (loc, vf_ty, "full_borrow_content"),
                 [ LitPat tid; LitPat l ] )));
      points_to =
        (fun t l vid ->
          let rhs =
            match vid with None -> DummyPat | Some vid -> VarPat (loc, vid)
          in
          Ok (Ast.PointsTo (loc, l, RegularPointsTo, rhs)));
      pointee_fbc = None;
    }

  and translate_param_ty (name : string) (loc : Ast.loc) =
    let vf_ty = Ast.IdentTypeExpr (loc, None, name) in
    Ok { Mir.vf_ty; interp = type_pred_ty_interp vf_ty loc }

  and translate_ty_const_kind (ck_cpn : D.const_kind) (loc : Ast.loc) =
    let open VfMirRd.ConstKind in
    match ck_cpn with
    | Param _ -> Ast.static_error loc "Todo: ConstKind::Param" None
    | Infer -> Ast.static_error loc "Todo: ConstKind::Infer" None
    | Bound -> Ast.static_error loc "Todo: ConstKind::Bound" None
    | Placeholder -> Ast.static_error loc "Todo: ConstKind::Placeholder" None
    | Alias -> Ast.static_error loc "Todo: ConstKind::Alias" None
    | Value v_cpn -> (
        let open VfMirRd.Value in
        let* ty = translate_ty v_cpn.ty loc in
        let val_tree = v_cpn.val_tree in
        let open VfMirRd.ValTree in
        match val_tree with
        | Leaf scalar_int_cpn ->
            translate_scalar_int scalar_int_cpn ty.vf_ty loc
        | Branch _ -> failwith "Todo: ConstKind::ValTree::Branch")
    | Error -> Ast.static_error loc "Todo: ConstKind::Error" None
    | Expr -> Ast.static_error loc "Todo: ConstKind::Expr" None

  and translate_ty_const (ty_const_cpn : D.ty_const) (loc : Ast.loc) =
    translate_ty_const_kind ty_const_cpn.kind loc

  and translate_array_ty (array_ty_cpn : D.ty_kind_array_ty) (loc : Ast.loc) =
    let elem_ty_cpn = array_ty_cpn.elem_ty in
    let* elem_ty_info = translate_ty elem_ty_cpn loc in
    let elem_ty = elem_ty_info.vf_ty in
    let len_cpn = array_ty_cpn.size in
    let* len_ty =
      match len_cpn.kind with
      (* A const generic parameter as the length (e.g. [T; N]): a const
         parameter is a VeriFast type parameter, as in a const generic
         argument. *)
      | Param { name } -> Ok (Ast.IdentTypeExpr (loc, None, name))
      | _ ->
          let* (CastExpr (_, _, IntLit (_, len, _, _, _))) =
            translate_ty_const len_cpn loc
          in
          Ok (Ast.LiteralConstTypeExpr (loc, Z.of_big_int len))
    in
    (* The length as a ghost integer (for a const parameter N: int_of_const(typeid(N))). *)
    let len_expr =
      match len_ty with
      | Ast.LiteralConstTypeExpr (_, n) ->
          Ast.IntLit (loc, Z.to_big_int n, true, false, NoLSuffix)
      | _ ->
          Ast.CallExpr
            ( loc,
              "int_of_const",
              [],
              [],
              [ LitPat (Typeid (loc, TypeExpr len_ty)) ],
              Static )
    in
    let vf_ty = Ast.StaticArrayTypeExpr (loc, elem_ty, len_ty) in
    let size = Ast.SizeofExpr (loc, TypeExpr vf_ty) in
    (* `<[T; N]>.own`, which bin/rust/prelude_core.rsspec defines (TRUSTED, type_pred_def) as `Array_own`: owning each element.
       The same predicate that a user annotation `<[T; N]>.own(t, v)` denotes, so no new meaning is given here. *)
    let own tid vs =
      Ok
        (Ast.ExprCallExpr
           (loc, TypePredExpr (loc, vf_ty, "own"), [ LitPat tid; LitPat vs ]))
    in
    let full_bor_content t l =
      Error
        "Expressing the full borrow content of an array is not yet supported"
    in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (Ast.PointsTo (loc, l, RegularPointsTo, pat))
    in
    let interp =
      RustBelt.
        {
          size;
          own;
          shr =
            (* The shared ownership of an array is that of each of its
               elements, at the element's address (`array_share` in
               bin/rust/prelude_core.rsspec, as for slices). *)
            (fun k t l ->
              Ok
                (Ast.CoefAsn
                   ( loc,
                     DummyPat,
                     CallExpr
                       ( loc,
                         "array_share",
                         [ elem_ty ],
                         [],
                         [
                           LitPat k;
                           LitPat t;
                           LitPat (CastExpr (loc, PtrTypeExpr (loc, elem_ty), l));
                           LitPat len_expr;
                         ],
                         Static ) )));
          full_bor_content;
          points_to;
          pointee_fbc = None;
        }
    in
    Ok { Mir.vf_ty; interp }

  and translate_slice_ty (elem_ty_cpn : D.ty) (loc : Ast.loc) =
    let* elem_ty_info = translate_ty elem_ty_cpn loc in
    let elem_ty = elem_ty_info.vf_ty in
    let vf_ty = Ast.SliceTypeExpr (loc, elem_ty) in
    let size = Ast.SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid vs =
      Error "Expressing ownership of a slice is not yet supported"
    in
    let full_bor_content t l =
      Error
        "Expressing the full borrow content of a slice is not yet supported"
    in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (Ast.PointsTo (loc, l, RegularPointsTo, pat))
    in
    let interp =
      RustBelt.
        {
          size;
          own;
          shr =
            (fun k t l ->
              Error
                "Expressing the shared ownership of a slice is not yet \
                 supported");
          full_bor_content;
          points_to;
          pointee_fbc = None;
        }
    in
    Ok { Mir.vf_ty; interp }

  (* The unsized type `str` itself (not `&str`), e.g. as a generic argument as
     in `<str as Index<RangeFrom<usize>>>::index`. As for slices, its
     ownership is not yet expressible. *)
  and translate_str_ty (loc : Ast.loc) =
    let vf_ty = Ast.ManifestTypeExpr (loc, Str) in
    let size = Ast.SizeofExpr (loc, TypeExpr vf_ty) in
    let own tid vs =
      Error "Expressing ownership of a str is not yet supported"
    in
    let full_bor_content t l =
      Error "Expressing the full borrow content of a str is not yet supported"
    in
    let points_to tid l vid_op =
      let* pat = RustBelt.Aux.vid_op_to_var_pat vid_op loc in
      Ok (Ast.PointsTo (loc, l, RegularPointsTo, pat))
    in
    let interp =
      RustBelt.
        {
          size;
          own;
          shr =
            (fun k t l ->
              Error "Expressing the shared ownership of a str is not yet supported");
          full_bor_content;
          points_to;
          pointee_fbc = None;
        }
    in
    Ok { Mir.vf_ty; interp }

  and translate_ty (ty_cpn : D.ty) (loc : Ast.loc) =
    let open Ast in
    let kind_cpn = ty_cpn.kind in
    match kind_cpn with
    | Bool -> Ok (bool_ty_info loc)
    | Int int_ty_cpn -> translate_int_ty int_ty_cpn loc
    | UInt u_int_ty_cpn -> translate_u_int_ty u_int_ty_cpn loc
    | Char -> Ok (char_ty_info loc)
    | Float float_ty -> float_ty_info float_ty loc
    | Adt adt_ty_cpn -> translate_adt_ty adt_ty_cpn loc
    | Foreign -> Ast.static_error loc "Foreign types are not yet supported" None
    | RawPtr raw_ptr_ty_cpn -> translate_raw_ptr_ty raw_ptr_ty_cpn loc
    | Ref ref_ty_cpn -> translate_ref_ty ref_ty_cpn loc
    | FnDef fn_def_ty_cpn -> translate_fn_def_ty fn_def_ty_cpn loc
    | FnPtr fn_ptr_ty_cpn -> translate_fn_ptr_ty fn_ptr_ty_cpn loc
    | Dynamic _ -> Ast.static_error loc "Dynamic types are not yet supported" None
    | Closure { def_id; substs } ->
        (* Each closure has a type of its own: if two closures, or a closure and `()`, had the same type, then so would
           e.g. `<F as FnOnce<()>>::Output`, for both (G230). *)
        let closure_ty name args =
          Ast.StructTypeExpr (loc, Some name, None, [], Rust_parser.closure_id_type_expr loc def_id :: args)
        in
        if List.mem def_id !verified_closure_paths then
          (* The closure captures nothing and is not inside an item with type or const parameters (see `closure_bodies_to_verify`), so it is a
             zero-sized value with trivial ownership, like `()`; sharing it (`&{closure}`, the environment of an `Fn`
             closure) gives nothing to read, so its sharing predicate is `True`. *)
          let vf_ty = closure_ty "std_closure_" [] in
          let interp = type_pred_ty_interp vf_ty loc in
          Ok
            {
              Mir.vf_ty;
              interp = { interp with own = (fun _ _ -> Ok (True loc)); shr = (fun _ _ _ -> Ok (True loc)) };
            }
        else
          (* The body is not verified, so the closure is not known to be a well-typed value: an opaque type, whose
             ownership cannot be made (G231). So it cannot be passed on in a way that lets the callee call it, and it
             cannot be dropped if its captures need drop (G232).
             SOUNDNESS (G257): its size depends on the type and const arguments of the items that it is in, so these are
             part of the type. Its size does not depend on their lifetime arguments. *)
          let rec parent_args = function
            | [ _kind; _sig; _upvars ] -> Ok []
            | arg :: args ->
                let* arg = translate_generic_arg arg loc in
                let* args = parent_args args in
                Ok
                  (match arg with
                  | Mir.GenArgLifetime _ -> args
                  | Mir.GenArgType { vf_ty } -> vf_ty :: args
                  | Mir.GenArgConst ty -> ty :: args)
            | [] -> Ast.static_error loc "The type of a closure must have a kind, a signature and captures" None
          in
          let* args = parent_args substs in
          let args =
            List.fold_right
              (fun arg args -> Ast.StructTypeExpr (loc, Some "std_closure_args_", None, [], [ arg; args ]))
              args
              (Ast.StructTypeExpr (loc, Some "std_tuple_0_", None, [], []))
          in
          let vf_ty = closure_ty "std_opaque_closure_" [ args ] in
          Ok { Mir.vf_ty; interp = type_pred_ty_interp vf_ty loc }
    | CoroutineClosure ->
        Ast.static_error loc "Coroutine closure types are not yet supported"
          None
    | Coroutine ->
        Ast.static_error loc "Coroutine types are not yet supported" None
    | CoroutineWitness ->
        Ast.static_error loc "Coroutine witness types are not yet supported"
          None
    | Never -> Ok (never_ty_info loc)
    | Tuple tys_cpn -> translate_tuple_ty tys_cpn loc
    | Alias alias_ty_cpn -> translate_alias_ty alias_ty_cpn loc
    | Param name -> translate_param_ty name loc
    | Bound -> Ast.static_error loc "Bound types are not yet supported" None
    | Placeholder ->
        Ast.static_error loc "Placeholder types are not yet supported" None
    | Infer -> Ast.static_error loc "Infer types are not yet supported" None
    | Error -> Ast.static_error loc "Error types are not yet supported" None
    | Str -> translate_str_ty loc
    | Array array_ty_cpn -> translate_array_ty array_ty_cpn loc
    | Pattern -> Ast.static_error loc "Pattern types are not yet supported" None
    | Slice ty_cpn -> translate_slice_ty ty_cpn loc

  let translate_decoded_ty = translate_ty

  let translate_ty (ty_cpn : TyRd.t) (loc : Ast.loc) =
    translate_ty (D.decode_ty ty_cpn) loc

  type body_tr_defs_ctx = {
    adt_defs : Mir.adt_def_tr list;
    directives : Mir.annot list;
    fn_specializer : string -> D.generic_arg list -> string * D.generic_arg list;
    concrete_projection_eq_stmts : Ast.stmt list;
    trait_fns_with_contract : string list; (* The required fns of this crate's traits that have a contract in this run *)
    freeze_trait_fns : string list; (* The required fns of this crate's traits that demand `Self: Freeze` (Trait.selfIsFreeze) *)
  }

  type var_id_trs_entry = { id : string; internal_name : string }
  type var_id_trs_map = var_id_trs_entry list

  module TranslatorArgs = Args

  module TrBody (Args : sig
    val var_id_trs_map_ref : var_id_trs_map ref
    val ghost_stmts : Ast.stmt list
    val ghost_stmt_tag_positions : (Ast.stmt * (int * int)) list
    val body_imp_loc : Ast.loc
    val body_tr_defs_ctx : body_tr_defs_ctx
  end) =
  struct
    module State = struct
      let var_id_trs_map_ref = Args.var_id_trs_map_ref
      let ghost_stmts = ref Args.ghost_stmts
      let body_imp_loc = Args.body_imp_loc

      (* The ghost commands that a ghost tag (`crate::VeriFast_ghost_command()` or a ghost-tail method call) has
         already been matched with. A tag is matched with a ghost command on its line by line only (the tags shift the
         columns of the preprocessed source), so several ghost ranges on one line are matched in order: each tag takes
         the first command on its line that no tag has taken yet (G60; before, every tag on the line took the first,
         so the others never ran). Each ghost command is run once, by one tag. *)
      let tagged_ghost_stmts : Ast.stmt list ref = ref []

      (* The locals for which the body has a StorageLive, and those of type (). See storage_stmts. *)
      let storage_live_locals : string list ref = ref []
      let unit_locals : string list ref = ref []

      (* A tag is matched with the ghost command whose tag it is by position, in the text that rustc saw (the positions in
         ghost_stmt_tag_positions). A statement tag `crate::VeriFast_ghost_command()` starts where its ghost command's tag is
         (`Stmt_tag_at`); a ghost-tail tag `e.VeriFast_ghost_tail_n()` ends just before its ghost command (`Tail_tag_ending_at`),
         so its ghost command is the last one on that line whose tag starts before that point. (Before, by line only, taking
         the first command in the list: the starts of blocks with ghost decls, then their ends, then the others. With a
         statement-scoped let_lft, the end of one block and a ghost command or the start of another block can be on one
         line, in either order.) If no command is found that way, the first one on the line left, as before. *)
      let take_tagged_ghost_stmt (tag_loc : Ast.loc) (tag : [ `Stmt_tag_at of int * int | `Tail_tag_ending_at of int * int ]) =
        let line = match tag with `Stmt_tag_at (l, _) | `Tail_tag_ending_at (l, _) -> l in
        let untaken = List.filter (fun gs -> not (List.memq gs !tagged_ghost_stmts)) !ghost_stmts in
        let tag_pos gs = List.find_map (fun (gs', pos) -> if gs' == gs then Some pos else None) Args.ghost_stmt_tag_positions in
        let by_position =
          match tag with
          | `Stmt_tag_at pos -> List.find_opt (fun gs -> tag_pos gs = Some pos) untaken
          | `Tail_tag_ending_at (l, c) ->
            List.fold_left
              (fun best gs ->
                 match tag_pos gs, best with
                 | Some (l', c'), _ when l' <> l || c' >= c -> best
                 | Some (_, c'), Some (_, best_c) when c' <= best_c -> best
                 | Some (_, c'), _ -> Some (gs, c')
                 | None, _ -> best)
              None untaken
            |> Option.map fst
        in
        let line_of gs = let (_, gs_line, _), _ = Ast.(gs |> stmt_loc |> lexed_loc) in gs_line in
        let take gs =
          tagged_ghost_stmts := gs :: !tagged_ghost_stmts;
          (* T5, Approved 2026-12-15: an `on_unwind` block does nothing where it is written; see `on_unwind_stmts_for_site`. *)
          begin match Rust_parser.on_unwind_block_body gs with
          | Some _ -> let l = Ast.stmt_loc gs in Ast.PureStmt (l, Ast.BlockStmt (l, [], [], l, ref []))
          | None -> gs
          end
        in
        match by_position with
        | Some gs -> take gs
        | None ->
        match List.find_opt (fun gs -> line_of gs = line) untaken with
        | Some gs -> take gs
        | None ->
            (* Before, an uncaught Failure. *)
            Ast.static_error tag_loc
              (Printf.sprintf "No ghost command (left) on line %d for this ghost tag: the code here is reached more than once in the compiled program (for example, a ghost command in a macro that is used more than once, or in a match guard with several patterns). Move the ghost command out of the macro or guard" line)
              None

      (* T5, Approved 2026-12-15. A ghost command `//@ on_unwind { S }` (or `/*@ on_unwind { S } @*/`) in a fn body, whose closing brace is
         on the line just before a call, an `assert!` or a statement with a drop: if that call (or assert, or drop) unwinds, S is run on the path
         after the panic once that path has left the `let_lft` blocks it is in, and before the unwind action (cleanup blocks, freeing the
         locals, `on_unwind_ens`, the leak check). To that end the unwinding branch of the site jumps to a basic block of its own (an "on_unwind
         block" `ouN`, see `on_unwind_branch`) that runs S and then the unwind action. That block is on no cycle through the head of a ghost
         declaration block (it leads only to cleanup blocks or out of the fn), so `find_blocks` puts it outside the ghost declaration blocks,
         and the jump to it leaves them: VeriFast's own rule for leaving such a block gives back the part of each `let_lft` token that the
         block held, and the ghost variables declared in the block are not in scope in S. If the block is still inside a ghost declaration
         block (which a loop around the site can cause), the fn is refused (`check_on_unwind_blocks_placed`). S is an ordinary ghost command
         there (`PureStmt`: no writes to real memory or real locals). The call's result is bound only in the `returning` arm, not in S.
         With -ignore_unwind_paths there is no such path, so S is not run (it is parsed only).
         A site is a terminator that may unwind (unwind action `Continue` or `Cleanup`, as MIR says, in both runs): a call that VeriFast models
         with an outcome (not a ghost tag), a drop, or an `Assert` (`assert!` is a call of a panic fn). A call that VeriFast evaluates itself
         has no unwinding branch: it is not a site. Refused (`check_on_unwind_blocks`): a block with no site on the next line (with its own
         message if a call that VeriFast evaluates itself is there), a block with more than one site on the next line, and two blocks for the
         same line. An `on_unwind` block inside other ghost code is refused by the parser. *)
      type on_unwind_block = { ou_loc : Ast.loc; ou_path : string; ou_line : int; ou_body : Ast.stmt; ou_sites : Ast.loc list ref }

      let on_unwind_blocks : on_unwind_block list =
        Args.ghost_stmts |> List.filter_map @@ fun gs ->
          match Rust_parser.on_unwind_block_body gs with
          | None -> None
          | Some (Ast.BlockStmt (_, _, _, close_brace_loc, _) as body) ->
            (* The block's last line: that of the end of its ghost range (just after `@*/`; the range of a `//@` line ends at the start of
               the next line, column 1), and at least that of the closing brace of S. *)
            let _, (path, brace_line, _) = Ast.lexed_loc close_brace_loc in
            let _, (_, end_line, end_col) = Ast.lexed_loc (Ast.stmt_loc gs) in
            let end_line = if end_col <= 1 then end_line - 1 else end_line in
            Some { ou_loc = Ast.stmt_loc gs; ou_path = path; ou_line = max brace_line end_line + 1; ou_body = body; ou_sites = ref [] }

      let on_unwind_line_of (b : on_unwind_block) (loc : Ast.loc) =
        let (path, line, _), _ = Ast.lexed_loc loc in
        b.ou_path = path && b.ou_line = line

      (* The variables that ghost statement `s` uses (`Var`) and the ones it declares (`let`, `?x` patterns, parameters of a produced
         fn or lemma pointer chunk), with their locations. For the statement forms of Rust ghost code (Rust_parser.parse_stmt). *)
      let on_unwind_names (s : Ast.stmt) : (Ast.loc * string) list * (Ast.loc * string) list =
        let used = ref [] and bound = ref [] in
        let rec pat_binders p =
          match p with
          | Ast.VarPat (l, x) -> bound := (l, x) :: !bound
          | Ast.CtorPat (_, _, ps) -> List.iter pat_binders ps
          | Ast.LitPat e -> expr e
          | _ -> ()
        and expr e =
          e |> Ast.expr_iter @@ function
            | Ast.Var (l, x) -> used := (l, x) :: !used
            | Ast.CallExpr (_, _, _, ps0, ps, _) -> List.iter pat_binders (ps0 @ ps)
            | Ast.ExprCallExpr (_, _, ps) -> List.iter pat_binders ps
            | Ast.PointsTo (_, _, _, p) | Ast.MatchAsn (_, _, p) -> pat_binders p
            | Ast.PredAsn (_, _, _, ps0, ps, _) -> List.iter pat_binders (ps0 @ ps)
            | Ast.PredExprAsn (_, _, ps) -> List.iter pat_binders ps
            | Ast.CoefAsn (_, p, _) -> pat_binders p
            | _ -> ()
        in
        let stmt_exprs (s : Ast.stmt) =
          match s with
          | Ast.ExprStmt e | Ast.Assert (_, e) | Ast.Leak (_, e) | Ast.InvariantStmt (_, e) | Ast.MergeFractionsStmt (_, e)
          | Ast.ReturnStmt (_, Some e) | Ast.IfStmt (_, e, _, _) -> expr e
          | Ast.SpecStmt (_, req, ens, unwind_post) -> expr req; expr ens; Option.iter expr unwind_post
          | Ast.DeclStmt (_, ds) ->
            ds |> List.iter (fun (lx, _, x, init, _) -> Option.iter expr init; bound := (lx, x) :: !bound)
          | Ast.Open (_, target, _, _, ps0, ps, coef) | Ast.Close (_, target, _, _, ps0, ps, coef) ->
            Option.iter expr target; List.iter pat_binders (ps0 @ ps); Option.iter pat_binders coef
          | Ast.SwitchStmt (_, e, cs) ->
            expr e;
            cs |> List.iter (function Ast.SwitchStmtClause (_, p, _) -> expr p | _ -> ())
          | Ast.WhileStmt (_, e, spec, decr, _, _) ->
            expr e; Option.iter expr decr;
            begin match spec with
            | Some (Ast.LoopInv p) -> expr p
            | Some (Ast.LoopSpec (pre, post, unwind_post)) -> expr pre; expr post; Option.iter expr unwind_post
            | None -> ()
            end
          | Ast.ProduceLemmaFunctionPointerChunkStmt (_, e_opt, ft_opt, _) ->
            Option.iter expr e_opt;
            ft_opt |> Option.iter (fun (_, _, args, params, _, _, _) ->
              List.iter expr args; List.iter (fun (l, x) -> bound := (l, x) :: !bound) params)
          | Ast.ProduceFunctionPointerChunkStmt (_, _, fpe, _, args, params, _, _, _) ->
            expr fpe; List.iter expr args; List.iter (fun (l, x) -> bound := (l, x) :: !bound) params
          | _ -> ()
        in
        Ast.stmt_iter stmt_exprs s;
        (!used, !bound)

      (* The source ranges of the ghost declaration blocks of this body that declare a `let_lft` lifetime. *)
      let let_lft_block_ranges =
        Args.ghost_stmts |> List.filter_map @@ function
          | Ast.BlockStmt (l, decls, [ ExprStmt (CallExpr (_, "#ghost_decl_block_start", [], [], [], Static)) ], close_brace_loc, _)
            when List.exists (function Ast.TypeWithTypeidDecl _ -> true | _ -> false) decls ->
            let start, _ = Ast.lexed_loc l in
            let _, end_ = Ast.lexed_loc close_brace_loc in
            Some (start, end_)
          | _ -> None

      let pos_within ((path, line, col) : Ast.srcpos) (((path0, line0, col0), (path1, line1, col1)) : Ast.srcpos * Ast.srcpos) =
        path = path0 && path = path1 && (line, col) >= (line0, col0) && (line, col) <= (line1, col1)

      (* Ghost variables declared inside the let_lft blocks around a site are not in scope in S. (VeriFast keeps them in its
         environment when a path jumps out of such a block, so this is checked here, by name: S may not use a name that a ghost
         command inside one of those blocks declares.) *)
      let check_on_unwind_scope (b : on_unwind_block) (site : Ast.loc) =
        let site_pos, _ = Ast.lexed_loc site in
        let ranges = let_lft_block_ranges |> List.filter (pos_within site_pos) in
        if ranges <> [] then begin
          let declared_inside =
            Args.ghost_stmts |> List.concat_map @@ fun gs ->
              let gs_pos, _ = Ast.lexed_loc (Ast.stmt_loc gs) in
              if Rust_parser.on_unwind_block_body gs = None && List.exists (pos_within gs_pos) ranges then
                List.map snd (snd (on_unwind_names gs))
              else []
          in
          let used, _ = on_unwind_names b.ou_body in
          used |> List.iter @@ fun (l, x) ->
            if List.mem x declared_inside then
              Ast.static_error l (Printf.sprintf "'%s' is a ghost variable declared inside a let_lft block around this site; it is not in scope in the on_unwind block, which runs after the path after the panic has left that block." x) None
        end

      (* The S of the `on_unwind` block for the site at `loc`, if any (records the site). *)
      let on_unwind_stmts_for_site (loc : Ast.loc) =
        on_unwind_blocks |> List.filter_map @@ fun b ->
          if on_unwind_line_of b loc then begin
            b.ou_sites := loc :: !(b.ou_sites);
            (* With -ignore_unwind_paths, S is only parsed. *)
            if not TranslatorArgs.ignore_unwind_paths then check_on_unwind_scope b loc;
            Some (Ast.PureStmt (b.ou_loc, b.ou_body))
          end else None

      (* The locations of the calls that VeriFast evaluates itself (no unwinding branch); only for the message of a refusal. *)
      let self_evaluated_calls : Ast.loc list ref = ref []

      let check_on_unwind_blocks () =
        on_unwind_blocks |> List.iter @@ fun b ->
          if List.exists (fun b' -> b' != b && b'.ou_path = b.ou_path && b'.ou_line = b.ou_line) on_unwind_blocks then
            Ast.static_error b.ou_loc "There is another on_unwind block for the same line. Write one block." None;
          match !(b.ou_sites) with
          | [ _ ] -> ()
          | [] when List.exists (on_unwind_line_of b) !self_evaluated_calls ->
            Ast.static_error b.ou_loc "The only call on the next line is one that VeriFast evaluates itself; it cannot unwind, so this on_unwind block is for nothing." None
          | [] -> Ast.static_error b.ou_loc "This on_unwind block has no call, assert! or drop that may unwind on the next line." None
          | _ -> Ast.static_error b.ou_loc "There is more than one call, assert! or drop that may unwind on the next line. An on_unwind block must be for one of them only." None

      (* The basic blocks made for on_unwind ghost steps, in the order made: `u<N>` for a block written directly after a call (Part C;
         see translate_fn_call) and `ou<N>` for a `//@ on_unwind { S }` command before a site (T5; see `on_unwind_branch`). *)
      let on_unwind_bblocks : Mir.basic_block list ref = ref []

      (* ch16 G-B. The indices of this body's cleanup blocks (MIR's `is_cleanup`): the blocks that only the path after a panic
         reaches. Their labels, and those of the on_unwind blocks (`ouN`, `uN`), start with `unwind_` (`unwind_label`), so that
         the verifier can tell a jump out of a requires/ensures loop into the path after a panic from an ordinary exit
         (the req/ens WhileStmt case in verifast.ml). *)
      let cleanup_bblock_indices : string list ref = ref []

      (* After `find_blocks`: no on_unwind block, of either form, is inside a ghost declaration block (such as that of a `let_lft`). *)
      let check_on_unwind_blocks_placed () =
        !on_unwind_bblocks |> List.iter @@ fun (bb : Mir.basic_block) ->
          let rec iter (p : Mir.basic_block option) =
            match p with
            | None -> ()
            | Some p ->
              begin match p.terminator_stmts with
              | [ Ast.BlockStmt (_, _, [ ExprStmt (CallExpr (_, "#ghost_decl_block_start", [], [], [], Static)) ], _, _) ] ->
                let Ast.PureStmt (l, _) :: _ = bb.statements in
                Ast.static_error l "Not supported: the path after the panic of this site does not leave the let_lft (or other ghost declaration) block around it before the on_unwind block would run (a loop around the site can cause this)." None
              | _ -> ()
              end;
              iter p.parent
          in
          iter bb.parent

      let body_tr_defs_ctx = Args.body_tr_defs_ctx

      (* -track_raw_ref_mut: when the first local (MIR name) goes out of scope, end_ref_mut is called for the reference in the second. And the `&mut` locals from which a reborrow is not tracked. See find_ref_mut_ends. *)
      let raw_ref_mut_ends : (string * string) list ref = ref []

      let handed_on_refs : string list ref = ref []

      (* The parameters of the body that are not `mut`: their value is the argument for the whole body. An argument cannot be
         the address of a local of this body, so a reborrow `&*x` of such a parameter is never one of a local of this body whose
         block has ended (G247, G339). *)
      let immutable_params : string list ref = ref []
      (* In a verified closure body: the parameters of type `&'r T`, with T a bool, char or integer type, as (parameter, 'r
         without its apostrophe, the name of T's full borrow content). A closure has no place for ghost code (often it is in
         the arguments of a macro, such as `debug_assert!`), so a read `*x` of such a parameter in an assignment is wrapped in
         the ghost steps that a function would need: open the fractured borrow `[_]frac_borrow('r, T_fbc(_t, x))`, which is
         the parameter's ownership in the generated contract, with the fraction `_q_r` of 'r's token of that contract, and
         close it after the assignment. These steps are lemma calls and open/close, verified as any ghost code is, so they
         cannot make a proof unsound: if the chunks are not there, the closure is refused. See `wrap_closure_shared_reads`. *)
      let closure_shared_scalar_params : (string * string * string) list ref = ref []

      let fetch_ghost_stmts_before (l : Ast.loc0) =
        let* gs_before, gs_rem =
          ListAux.try_partition
            (fun g ->
              let lg = Ast.lexed_loc (Ast.stmt_loc g) in
              let* cmp = LocAux.try_compare_loc lg l in
              Ok (cmp < 0))
            !ghost_stmts
        in
        ghost_stmts := gs_rem;
        Ok gs_before

      let get_adt_def adt_name =
        Ok
          (List.find_opt
             (fun ({ name } : Mir.adt_def_tr) -> name = adt_name)
             body_tr_defs_ctx.adt_defs)
    end

    let translate_local_decl_id_ (name : string) =
      let id = TrName.tag_internal name in
      match
        List.find_opt
          (fun ({ id = id1; _ } : var_id_trs_entry) -> id = id1)
          !State.var_id_trs_map_ref
      with
      | None -> id
      | Some { id; internal_name } -> internal_name

    let translate_local_decl_id (local_decl_id_cpn : LocalDeclIdRd.t) =
      translate_local_decl_id_ (LocalDeclIdRd.name_get local_decl_id_cpn)
    
    let translate_local_decl (local_decl_cpn : LocalDeclRd.t) =
      let open LocalDeclRd in
      let mutability_cpn = mutability_get local_decl_cpn in
      let* mutability = translate_mutability mutability_cpn in
      let id_cpn = id_get local_decl_cpn in
      let id = translate_local_decl_id id_cpn in
      let src_info_cpn = source_info_get local_decl_cpn in
      let* { Mir.span = loc; Mir.scope } = translate_source_info src_info_cpn in
      let ty_cpn = ty_get local_decl_cpn |> D.decode_ty in
      Rocq_writer.rocq_print_tuple TranslatorArgs.rocq_writer begin fun () ->
        Rocq_writer.rocq_print_tuple_element TranslatorArgs.rocq_writer begin fun () ->
          Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer id
        end;
        Rocq_writer.rocq_print_tuple_element TranslatorArgs.rocq_writer begin fun () ->
          Rocq_writer.rocq_print_small_record TranslatorArgs.rocq_writer begin fun () ->
            Rocq_writer.rocq_print_small_record_field TranslatorArgs.rocq_writer "mutability" begin fun () ->
              Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer
                begin match mutability with
                | Mir.Mut -> "Mut"
                | Mir.Not -> "Not"
                end
            end;
            Rocq_writer.rocq_print_small_record_field TranslatorArgs.rocq_writer "ty" begin fun () ->
              Rocq_writer.rocq_print_data TranslatorArgs.rocq_writer Vf_mir_rocq.rocq_print_ty ty_cpn
            end;
          end
        end
      end;
      let ty_info =
        lazy
          (match translate_decoded_ty ty_cpn loc with
          | Ok ty -> ty
          | _ ->
              Ast.static_error loc
                "The type of this local variable is not yet supported" None)
      in
      let local_decl : Mir.local_decl = { mutability; id; ty = ty_info; loc } in
      Ok local_decl

    (* SOUNDNESS (G247, verifast#947). Where the storage of a local begins or ends. See storage_live in verifast.ml. A local of type () has no bytes, and MIR has one
       for each ghost command, so these are left out: they live for the whole function. *)
    let storage_stmts name local loc =
      if List.mem local !State.unit_locals then Ok []
      else Ok [ Ast.ExprStmt (CallExpr (loc, name, [], [], [ LitPat (Var (loc, local)) ], Static)) ]

    let translate_to_vf_local_decl loc
        ({ mutability = mut; id; ty = (lazy ty_info) } : Mir.local_decl) =
      let ty = ty_info.vf_ty in
      Ast.DeclStmt
        ( loc,
          [
            ( loc,
              Some (match mut with Mut -> ty | Not -> ConstTypeExpr (loc, ty)),
              id,
              None,
              ( (* indicates whether address is taken *) ref false,
                (* pointer to enclosing block's list of variables whose address is taken *)
                ref None ) );
          ] )

    type place_element =
      | Deref
      | Field of string option * int
      | Downcast of int
      | BoxAsNonNull
      | Index of string (* the index local *) * Ast.type_expr (* element type *)
      | ConstantIndex of int (* offset *) * bool (* from_end *) * Ast.type_expr (* element type *)

    let decode_place_element (loc : Ast.loc) (place_elm : PlaceElementRd.t) : place_element =
      let open PlaceElementRd in
      let translate_elem_ty ty_cpn =
        match translate_ty ty_cpn loc with
        | Ok ty_info -> ty_info.vf_ty
        | Error _ -> Ast.static_error loc "Could not translate the element type of an index projection" None
      in
      match get place_elm with
      | Index index_data_cpn ->
        let open IndexData in
        Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "Index";
        Index (translate_local_decl_id (local_get index_data_cpn), translate_elem_ty (elem_ty_get index_data_cpn))
      | ConstantIndex data_cpn ->
        let open ConstantIndexData in
        Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "ConstantIndex";
        let offset =
          match Stdint.Uint64.to_int (offset_get data_cpn) with
          | n when n >= 0 -> n
          | _ -> Ast.static_error loc "ConstantIndex offset out of range" None
        in
        ConstantIndex (offset, from_end_get data_cpn, translate_elem_ty (elem_ty_get data_cpn))
      | Deref ->
        Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "Deref";
        Deref
      | BoxAsNonNull _ ->
        Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "BoxAsNonNull";
        BoxAsNonNull
      | Field field_data_cpn ->
          let open FieldData in
          let index = index_get field_data_cpn in
          let name_cpn = name_get field_data_cpn in
          let name =
            match OptionRd.get name_cpn with
            | Nothing -> None
            | Something name_cpn ->
                Some (SymbolRd.name_get (VfMirRd.of_pointer name_cpn))
          in
          Field (name, Stdint.Uint32.to_int index)
      | Downcast variant_index -> Downcast (Stdint.Uint32.to_int variant_index)

    let translate_projection ?(value_read = false) (loc : Ast.loc) (elems : place_element list)
        (e : Ast.expr) (e_is_mutable : bool) :
        Ast.expr * bool (* result is mutable *) =
      let rec iter elems =
        match elems with
        | Field (name, field_idx) :: ((Index _ | ConstantIndex _) :: _ as elems) when value_read ->
            (* Approved 2026-12-15 (statics): a Copy operand `P[i].f`: the field of the element's value (see #array_elem_value in verifast1.ml) *)
            let name = match name with Some name -> name | None -> string_of_int field_idx in
            let e1, e1_is_mutable = iter elems in
            (Ast.Select (loc, Ast.CallExpr (loc, "#array_elem_value", [], [], [ LitPat e1 ], Static), name), e1_is_mutable)
        | [] -> (e, e_is_mutable)
        | Deref :: elems ->
            let e1, e1_is_mutable = iter elems in
            (Ast.Deref (loc, e1), true)
        | Field (_, field_idx) :: Downcast variant_idx :: elems ->
            let e1, e1_is_mutable = iter elems in
            ( Ast.CallExpr
                ( loc,
                  "#inductive_projection",
                  [],
                  [],
                  [
                    LitPat e1;
                    LitPat (WIntLit (loc, Big_int.big_int_of_int variant_idx));
                    LitPat (WIntLit (loc, Big_int.big_int_of_int field_idx));
                  ],
                  Static ),
              e1_is_mutable )
        | Field (name, field_idx) :: elems ->
            let name = match name with Some name -> name | None -> string_of_int field_idx in
            let e1, e1_is_mutable = iter elems in
            (Ast.Select (loc, e1, name), e1_is_mutable)
        | (Index _ | ConstantIndex _ as elem) :: elems ->
            (* `P[i]` with P of type `[T]` or `[T; N]` is translated to `(&P as *T)[i]`.
               The bounds check that rustc emits before the projection (an `Assert` terminator,
               `i < len(P)`) is translated separately; independently of it, the dereference
               requires a points-to chunk for element i, which a chunk for `P` provides only if
               `i` is in bounds. *)
            let e1, _ = iter elems in
            let elem_ty, index_expr =
              match elem with
              | Index (local, elem_ty) -> (elem_ty, Ast.Var (loc, local))
              | ConstantIndex (offset, from_end, elem_ty) ->
                let offset_expr = Ast.IntLit (loc, Big_int.big_int_of_int offset, true, false, NoLSuffix) in
                if from_end then
                  ( elem_ty,
                    Ast.Operation
                      ( loc,
                        Sub,
                        [ Ast.CallExpr (loc, "ptr_len", [], [], [ LitPat (Ast.AddressOf (loc, e1)) ], Static);
                          offset_expr ] ) )
                else (elem_ty, offset_expr)
            in
            let elem_ptr = Ast.CallExpr (loc, "#elems_ptr", [elem_ty], [], [LitPat (Ast.AddressOf (loc, e1))], Static) in
            (* `ReadArray` (rather than `Deref (elem_ptr + i)`) so that VeriFast can take the
               element from an `array` chunk (and update it on a write), as for C arrays. *)
            (Ast.ReadArray (loc, elem_ptr, index_expr), true)
        | Downcast _ :: _ -> failwith "Not yet supported: Downcast _::_"
        | BoxAsNonNull :: _ -> Ast.EmpAsn loc, false (* Dummy result; never used *)
      in
      iter elems

    let translate_place ?(value_read = false) (place_cpn : PlaceRd.t) (loc : Ast.loc) :
        (Ast.expr * bool (* the place is mutable *), _) result =
      let open PlaceRd in
      Rocq_writer.rocq_print_tuple TranslatorArgs.rocq_writer @@ fun () ->
      let id_cpn = local_get place_cpn in
      let local_is_mutable = local_is_mutable_get place_cpn in
      let id = translate_local_decl_id id_cpn in
      Rocq_writer.rocq_print_tuple_element TranslatorArgs.rocq_writer begin fun () ->
        Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer id
      end;
      let projection_cpn = projection_get_list place_cpn in
      let place_elems =
        Rocq_writer.rocq_print_tuple_element TranslatorArgs.rocq_writer @@ fun () ->
          Rocq_writer.rocq_print_small_list TranslatorArgs.rocq_writer @@ fun () ->
            projection_cpn |> List.map @@ fun pe_cpn ->
              Rocq_writer.rocq_print_small_list_element TranslatorArgs.rocq_writer @@ fun () ->
                decode_place_element loc pe_cpn
      in
      Ok
        (translate_projection ~value_read loc (List.rev place_elems)
           (Ast.Var (loc, id))
           local_is_mutable)

    let result_of_outcome loc expr =
      if TranslatorArgs.ignore_unwind_paths then expr
      else
        Ast.CallExpr
          (loc, "fn_outcome_result", [], [], [ LitPat expr ], Static)

    (* Approved 2026-12-15 (T1 fix): t1 and t2 are the same type, for the types that a static value can have (see hasStaticValue in vf_mir.capnp):
       integers, bool, char, arrays of a literal length, tuples. Source locations are ignored. Any other type: false. *)
    let rec same_static_value_ty (t1 : Ast.type_expr) (t2 : Ast.type_expr) =
      match t1, t2 with
      | Ast.ManifestTypeExpr (_, (Ast.Int _ | Ast.Bool | Ast.RustChar as t1)), Ast.ManifestTypeExpr (_, t2) -> t1 = t2
      | Ast.StaticArrayTypeExpr (_, elem_ty1, Ast.LiteralConstTypeExpr (_, n1)), Ast.StaticArrayTypeExpr (_, elem_ty2, Ast.LiteralConstTypeExpr (_, n2)) ->
          n1 = n2 (* Z.t is a canonical decimal text *) && same_static_value_ty elem_ty1 elem_ty2
      | Ast.StructTypeExpr (_, Some name1, None, [], tys1), Ast.StructTypeExpr (_, Some name2, None, [], tys2) ->
          name1 = name2 && name1 = TrTyTuple.make_tuple_type_name (List.length tys1)
          && List.length tys1 = List.length tys2 && List.for_all2 same_static_value_ty tys1 tys2
      | _ -> false

    let translate_scalar (s_cpn : D.scalar) (ty : Ast.type_expr) (loc : Ast.loc)
        =
      let open ScalarRd in
      match s_cpn with
      | Int scalar_int_cpn -> translate_scalar_int scalar_int_cpn ty loc
      | Ptr { provenance = { has_static_value = true; static_value; static_elem_size; static_ty; _ }; offset }
        when Stdint.Uint64.to_int offset = 0
             && (match ty with
                 | Ast.RustRefTypeExpr (_, _, Shared, pointee_ty) ->
                     (* Approved 2026-12-15 (T1 fix): only if the reference's pointee type is exactly the static's own type. A pointer to the
                        static can have another type (`std::array::from_ref(&S)`, a pointer cast in a `const`); the value and the
                        element size are those of the static's type, so at another type they would be false. Otherwise the
                        reference is translated as any other constant reference (below), with no value. *)
                     (match translate_decoded_ty static_ty loc with
                      | Ok { Mir.vf_ty = static_vf_ty } -> same_static_value_ty static_vf_ty pointee_ty
                      | Error _ -> false)
                 | _ -> false) ->
          (* Approved 2026-12-15 (statics): a shared reference to a `static` that nothing can write (see hasStaticValue in vf_mir.capnp). The
             value is the one rustc evaluated. For an array, the elements as an array chunk, so that `S[i]` can be read. *)
          let Ast.RustRefTypeExpr (_, _, Shared, pointee_ty) = ty in
          let rec value_expr (v : D.static_value) (vty : Ast.type_expr) =
            match v, vty with
            | Leaf scalar_int, _ -> translate_scalar_int scalar_int vty loc
            | Fields vs, Ast.StaticArrayTypeExpr (_, elem_ty, len_ty) ->
                let* es = ListAux.try_map (fun v -> value_expr v elem_ty) vs in
                Ok (Ast.CallExpr (loc, "Array_of_elems", [ elem_ty; len_ty ], [], [ LitPat (Ast.CallExpr (loc, "#list", [], [], List.map (fun e -> Ast.LitPat e) es, Static)) ], Static))
            | Fields vs, Ast.StructTypeExpr (_, Some _, None, [], field_tys) when List.length vs = List.length field_tys ->
                let* es = ListAux.try_map (fun (v, fty) -> value_expr v fty) (List.combine vs field_tys) in
                Ok (Ast.CastExpr (loc, vty, Ast.InitializerList (loc, List.map (fun e -> (None, e)) es)))
            | _ -> Ast.static_error loc "DRAFT (statics): this type of static value is not supported" None
          in
          let* expr =
            match pointee_ty, static_value with
            | Ast.StaticArrayTypeExpr (_, elem_ty, _), Fields vs ->
                let* es = ListAux.try_map (fun v -> value_expr v elem_ty) vs in
                Ok (Ast.CallExpr (loc, "std::verifast::produce_static_array_ref", [ pointee_ty; elem_ty ], [],
                  [ LitPat (Ast.CallExpr (loc, "#list", [], [], List.map (fun e -> Ast.LitPat e) es, Static));
                    LitPat (Ast.IntLit (loc, Big_int.big_int_of_int (List.length vs), true, false, NoLSuffix));
                    LitPat (Ast.IntLit (loc, Big_int.big_int_of_int (Stdint.Uint64.to_int static_elem_size), true, false, NoLSuffix)) ], Static))
            | _ ->
                let* value = value_expr static_value pointee_ty in
                Ok (Ast.CallExpr (loc, "std::verifast::produce_static_ref", [ pointee_ty ], [], [ LitPat value ], Static))
          in
          Ok (result_of_outcome loc expr)
      | Ptr _ ->
          match ty with
          | Ast.RustRefTypeExpr (_, _, Shared, pointee_ty) ->
            let expr = Ast.CallExpr (loc, "std::verifast::produce_const_ref", [pointee_ty], [], [], Static) in
            let expr = result_of_outcome loc expr in
            Ok expr
          | _ -> Ast.static_error loc "TODO: Scalar::Ptr with non-ref type" None

    let mk_unit_expr loc =
      Ast.CastExpr
        ( loc,
          StructTypeExpr (loc, Some TrTyTuple.tuple0_name, None, [], []),
          InitializerList (loc, []) )

    let translate_unit_constant (loc : Ast.loc) = Ok `TrUnitConstant

    let translate_const_value (cv_cpn : D.const_value) (ty_cpn : D.ty)
        (loc : Ast.loc) =
      let open ConstValueRd in
      let* ty_info = translate_decoded_ty ty_cpn loc in
      let ty = ty_info.vf_ty in
      match cv_cpn with
      | Scalar scalar_cpn ->
          let* expr = translate_scalar scalar_cpn ty loc in
          Ok (`TrTypedConstantScalar expr)
      | ZeroSized -> (
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
            Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "ZeroSized"
          end;
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
            Rocq_writer.rocq_print_data TranslatorArgs.rocq_writer Vf_mir_rocq.rocq_print_ty ty_cpn
          end;
          match ty with
          | Ast.ManifestTypeExpr (_, Ast.StructType (sn, _))
            when sn = TrTyTuple.tuple0_name ->
              translate_unit_constant loc
          | Ast.StructTypeExpr (_, Some "std_closure_", _, _, _) ->
              Ok (`TrTypedConstantScalar (Ast.CastExpr (loc, ty, InitializerList (loc, []))))
          | _ -> failwith "Todo: ConstValue::ZeroSized")
      | Slice _ -> failwith "Todo: ConstValue::Slice"
      | Indirect | IndirectBytes _ ->
          (* As for an unevaluated constant: some value of the type *)
          let expr = Ast.CallExpr (loc, "std::verifast::unevaluated_constant", [ty], [], [], Static) in
          Ok (`TrTypedConstantScalar (result_of_outcome loc expr))

    let translate_mir_ty_const (ty_const_cpn : VfMirRd.MirConst.TyData.t)
        (loc : Ast.loc) =
      let open VfMirRd.MirConst.TyData in
      let ty_cpn = ty_get ty_const_cpn in
      let ty = decode_ty (D.decode_ty ty_cpn) in
      match ty with
      | `Tuple [] -> translate_unit_constant loc
      | `FnDef fn_def_ty_cpn -> Ok (`TrTypedConstantFn fn_def_ty_cpn)
      | `Int _ | `Uint _ | `Bool -> (
          let const = D.decode_ty_const (const_get ty_const_cpn) in
          match (const.kind, ty) with
          | Param { name }, (`Int _ | `Uint _) ->
              (* A const parameter N of an integer type, used as a value: int_of_const(typeid(N)), as in specs. The cast gives it its Rust type.
                 VeriFast checks that cast. #produce_const_param_limits, at the start of the body, says that the value is within the limits. *)
              let* ty_info = translate_ty ty_cpn loc in
              let param = Ast.IdentTypeExpr (loc, None, name) in
              let value =
                Ast.CallExpr (loc, "int_of_const", [], [], [ LitPat (Typeid (loc, TypeExpr param)) ], Static)
              in
              Ok (`TrTypedConstantScalar (Ast.CastExpr (loc, ty_info.vf_ty, value)))
          | Param _, _ ->
              Ast.static_error loc "Using a const parameter that is not of an integer type as a value is not yet supported" None
          | _ ->
              let* e = translate_ty_const const loc in
              Ok (`TrTypedConstantScalar e))
      | _ -> Ast.static_error loc "Constants of this type are not yet supported here" None

    let translate_mir_const (constant_kind_cpn : VfMirRd.MirConst.t)
        (loc : Ast.loc) =
      let open VfMirRd.MirConst in
      match get constant_kind_cpn with
      | Ty ty_const_cpn -> translate_mir_ty_const ty_const_cpn loc
      | Val val_cpn -> (
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Val" @@ fun () ->
          let open VfMirRd.MirConst.Val in
          let ty_cpn = D.decode_ty (ty_get val_cpn) in
          let ty = decode_ty ty_cpn in
          match ty with
          | `FnDef fn_def_ty_cpn ->
              Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
                Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "ZeroSized"
              end;
              Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
                Rocq_writer.rocq_print_data TranslatorArgs.rocq_writer Vf_mir_rocq.rocq_print_ty ty_cpn
              end;
              Ok (`TrTypedConstantFn fn_def_ty_cpn)
          | `Ref (_, _, `Str) -> (
              match ConstValueRd.get @@ const_value_get val_cpn with
              | Slice bytes ->
                  Ok
                    (`TrTypedConstantScalar
                      (Ast.StringLit (loc, bytes)))
              | _ -> failwith "TODO")
          | _ ->
              translate_const_value
                (D.decode_const_value (const_value_get val_cpn))
                ty_cpn loc)
      | Unevaluated _ ->
        let Unevaluated {def; args; ty} = D.decode_mir_const constant_kind_cpn in
        let* args = ListAux.try_map (fun arg -> translate_generic_arg arg loc) args in
        begin match def, args with
        (* With unwind paths, a call's value is a `fn_outcome`. Taking its result with `fn_outcome_result` is sound only for a
           callee that never unwinds (on the unwinding path it gives `default_value` and skips the unwind path), as for
           byte_sub below: the specs of std::mem::IS_ZST and std::alloc::Layout::new (bin/rust/std/lib.rsspec) say
           `on_unwind_ens false`, so the call itself rules out the unwinding outcome. *)
          "core::mem::SizedTypeProperties::IS_ZST", [ Mir.GenArgType ty ] ->
          Ok (`TrTypedConstantScalar (result_of_outcome loc (Ast.CallExpr (loc, "std::mem::IS_ZST", [ty.Mir.vf_ty], [], [], Static))))
        | "core::mem::SizedTypeProperties::LAYOUT", [ Mir.GenArgType ty ] ->
          Ok (`TrTypedConstantScalar (result_of_outcome loc (Ast.CallExpr (loc, "std::alloc::Layout::new", [ty.Mir.vf_ty], [], [], Static))))
        (* The spec of std::mem::MAX_SLICE_LEN has no `on_unwind_ens false`: with unwind paths its result cannot be taken
           this way, so that case is refused. *)
        | "core::mem::SizedTypeProperties::MAX_SLICE_LEN", [ Mir.GenArgType _ ] when not TranslatorArgs.ignore_unwind_paths ->
          Ast.static_error loc
            "T::MAX_SLICE_LEN is supported only with -ignore_unwind_paths (the spec of std::mem::MAX_SLICE_LEN does not say on_unwind_ens false)"
            None
        | "core::mem::SizedTypeProperties::MAX_SLICE_LEN", [ Mir.GenArgType ty ] ->
          Ok (`TrTypedConstantScalar (Ast.CallExpr (loc, "std::mem::MAX_SLICE_LEN", [ty.Mir.vf_ty], [], [], Static)))
        | _ ->
          let* ty_info = translate_decoded_ty ty loc in
          (* K1: see owned_assoc_consts. Not for a promoted part of a fn (its path ends in `{promoted#i}`, which is never in the list). *)
          let callee =
            if List.mem def !owned_assoc_consts then "std::verifast::unevaluated_constant_owned"
            else "std::verifast::unevaluated_constant"
          in
          let expr = Ast.CallExpr (loc, callee, [ty_info.vf_ty], [], [], Static) in
          Ok (`TrTypedConstantScalar (result_of_outcome loc expr))
        end
      | Undefined _ -> Error (`TrConstantKind "Unknown ConstantKind")

    let translate_const_operand (constant_cpn : ConstOperandRd.t) =
      let open ConstOperandRd in
      let span_cpn = span_get constant_cpn in
      let* loc = translate_span_data span_cpn in
      let const_cpn = const_get constant_cpn in
      translate_mir_const const_cpn loc

    let translate_operand (operand_cpn : OperandRd.t) (loc : Ast.loc) =
      let open OperandRd in
      (* Todo @Nima: Move and Copy are ignored for now. It is checked by the Rust compiler that
         - Only Places of type Copy get used for Operand::Copy
         - Places used by Operand::Move will never get used again (obviously raw pointers are not tracked)
      *)
      match get operand_cpn with
      | Copy place_cpn ->
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Copy" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
          let* place, place_is_mutable = translate_place ~value_read:true place_cpn loc in
          Ok (`TrOperandCopy place)
      | Move place_cpn ->
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Move" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
          let* place, place_is_mutable = translate_place place_cpn loc in
          Ok (`TrOperandMove (place, place_is_mutable))
      | Constant constant_cpn ->
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Constant" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
          translate_const_operand constant_cpn
      | RuntimeChecks checks_cpn ->
          begin match VfMirRd.RuntimeChecks.get checks_cpn with
            UbChecks ->
              let expr = Ast.CallExpr (loc, "std::intrinsics::ub_checks", [], [], [], Static) in
              let expr =
                if TranslatorArgs.ignore_unwind_paths then
                  expr
                else
                  Ast.CallExpr (loc, "fn_outcome_result", [], [], [ LitPat expr ], Static)
              in
              Ok (`TrOperandCopy expr)
          | _ ->
              Ast.static_error loc
                "Nullary operations are not yet supported" None
          end
      | Undefined _ -> Error (`TrOperand "Unknown Mir Operand kind")

    let translate_operands_core (is_variable_length : bool) (oprs : (OperandRd.t * Ast.loc) list) =
      (* We want to preserve Rust's left to right argument evaluation *)
      let tmp_rvalue_binders = ref [] in
      let translate_opr ((opr_cpn, loc) : OperandRd.t * Ast.loc) =
        let* opr = translate_operand opr_cpn loc in
        match opr with
        | `TrOperandCopy operand_expr
        | `TrOperandMove (operand_expr, _ (*place_is_mutable*)) ->
            Ok operand_expr
        | `TrTypedConstantRvalueBinderBuilder rvalue_binder_builder ->
            let tmp_var_cnt = List.length !tmp_rvalue_binders in
            let tmp_var_name =
              TrName.make_tmp_var_name (Int.to_string tmp_var_cnt)
            in
            let rvalue_binder = rvalue_binder_builder tmp_var_name in
            tmp_rvalue_binders := !tmp_rvalue_binders @ [ rvalue_binder ];
            Ok (Ast.Var (loc, tmp_var_name))
        | `TrTypedConstantFn _ ->
            Ast.static_error loc
              "Function items as operands are not yet supported" None
        | `TrTypedConstantScalar expr -> Ok expr
      in
      let* oprs =
        if is_variable_length then
          Rocq_writer.rocq_print_small_list TranslatorArgs.rocq_writer @@ fun () ->
          oprs |> ListAux.try_map @@ fun opr ->
            Rocq_writer.rocq_print_small_list_element TranslatorArgs.rocq_writer @@ fun () ->
            translate_opr opr
        else
          ListAux.try_map translate_opr oprs
      in
      Ok (!tmp_rvalue_binders, oprs)

    let translate_operands (oprs : (OperandRd.t * Ast.loc) list) =
      translate_operands_core false oprs
    
    let translate_ghost_generic_arg_list (ggal_cpn : AnnotationRd.t) =
      let* ggal = translate_annotation ggal_cpn in
      let ggal = translate_annot_to_vf_parser_inp ggal in
      Ok (VfMirAnnotParser.parse_ghost_generic_arg_list ggal)

    type fn_call_result =
      | FnCallResult of Ast.expr
      | FnCallOutcome of Ast.expr (* 'returning(result)' or 'unwinding' *)

    let translate_fn_call_rexpr (callee_cpn : OperandRd.t)
        (args_cpn : OperandRd.t list) (call_loc : Ast.loc) (fn_loc : Ast.loc)
        (ghost_generic_arg_list_opt_cpn : OptionRd.t) (real_substs : D.generic_arg list) (trait_args_unknown : bool) (bounds_unknown : bool) =
      let has_closure_substs =
        match D.decode_operand callee_cpn with
          Constant {const = Val {ty = {kind = FnDef { id = { name }; substs }}}} ->
            Printf.printf "%s\n" (String.concat ", " (List.map (fun arg -> string_of_generic_arg (decode_generic_arg arg)) substs));
            (* A closure may be passed only if its body is verified in this run against the contract generated
               for a safe function with its signature (see `closure_bodies_to_verify`). Such a closure is a
               semantically well-typed value of its (capture-less, zero-sized) type, so a callee may use it
               as its spec allows.
               A function item (a zero-sized value of its own `FnDef` type) passed for a generic parameter is
               treated like an unverified closure: the callee may call it through `Fn*`, which VeriFast does not
               yet support, so the call is rejected.
               The same goes for a closure or function item inside a type argument, as in `({closure},)` or
               `&mut {closure}`: the callee can get it out (G231). *)
            List.exists generic_arg_has_unverified_fn substs
        | _ -> false
      in
      (* SOUNDNESS: a verified closure whose signature mentions a lifetime (`closures_with_lifetimes_paths`) gets the tokens
         of those lifetimes from its contract, which no caller of `call_once`, `call_mut` or `call` is asked for. It may be
         passed or called only by a call of a std function (real Rust code, not code verified against those trusted specs)
         whose generic arguments name no type of this crate (`ty_is_std_only`): then every lifetime with which that call
         can call the closure is one of its generic arguments (perhaps inside a type argument, or a late-bound one), or one
         of its own, which it keeps alive while it uses it. verify_call then holds back a part of the token of each
         lifetime in the generic arguments for the whole call (`Ast.rust_calls_holding_lifetimes`), so each is alive
         whenever the call calls the closure. A call that can call it later gets it back in a value whose type mentions
         it, and so is again such a call.
         But VeriFast's type of the closure leaves out the lifetimes of the items around it (G200), and its signature can name
         them (`|x: &'e u8|` in `impl<'e>`), while the generic arguments need not (`Iter<'static, u8>`): rustc then passes a
         reference of another lifetime as `&'e u8`. The closure's contract gives its body the token of 'e too. So these
         lifetimes (`closure_sig_parent_lifetimes`) are held as well: the call must be in the closure's parent, where they are
         lifetime parameters of the caller. A region of the signature that has no name here ("?") is refused.
         A region that rustc inferred has no name and cannot be held. It is accepted only at the one call of which the closure
         expression is an argument (`'<call>:…`), and only if the closure names no lifetime of the items around it (the
         exporter refuses it otherwise): then that region is constrained only at that call, by the lifetimes in its generic
         arguments, which are held. *)
      let lifetime_closure_call =
        match D.decode_operand callee_cpn with
          Constant {const = Val {ty = {kind = FnDef { id = { name }; substs }}}}
          when List.exists generic_arg_has_lifetime_closure (substs @ real_substs) ->
            let closures = List.sort_uniq compare (List.concat_map lifetime_closures_in_generic_arg (substs @ real_substs)) in
            let parent_lfts =
              closures
              |> List.concat_map (fun c -> Option.value ~default:[ "?" ] (List.assoc_opt c !closure_sig_parent_lifetimes))
              |> List.sort_uniq compare
            in
            (* `'<call>:L:C:L':C'`: the closure's signature has a lifetime that rustc inferred, and the closure expression is an
               argument of the call with that span; accepted only at that call (see closure_sig_parent_lifetimes in the exporter). *)
            let call_marks, parent_lfts = List.partition (String.starts_with ~prefix:"'<call>") parent_lfts in
            let mark_of = function
              | Ast.Lexed ((_, l1, c1), (_, l2, c2)) -> Some (Printf.sprintf "'<call>:%d:%d:%d:%d" l1 c1 l2 c2)
              | _ -> None
            in
            let is_this_call m = Some m = mark_of call_loc || Some m = mark_of fn_loc in
            let in_parent c = closure_parent_path c = !Rust_parser.enclosing_fn_path in
            let parent_lfts_ok =
              not (List.mem "?" parent_lfts) && (parent_lfts = [] || List.for_all in_parent closures)
              && List.for_all is_this_call call_marks
            in
            (* The closures accepted here because of a `'<call>` mark: each only once (see `inferred_closures_accepted`). *)
            let inferred_closures =
              List.filter
                (fun c -> List.exists (String.starts_with ~prefix:"'<call>") (Option.value ~default:[] (List.assoc_opt c !closure_sig_parent_lifetimes)))
                closures
            in
            let inferred_once = not (List.exists (fun c -> List.mem c !inferred_closures_accepted) inferred_closures) in
            if call_loc <> Ast.DummyLoc && (is_spec_crate_path name || List.mem name !passthrough_wrapper_paths)
               && List.for_all generic_arg_is_std_only (substs @ real_substs)
               && parent_lfts_ok && inferred_once && !Rust_parser.enclosing_fn_path <> None
            then begin
              inferred_closures_accepted := inferred_closures @ !inferred_closures_accepted;
              `Held parent_lfts
            end
            else `Refused
        (* In a wrapper of `passthrough_wrapper_paths`: a call whose generic arguments mention a type parameter (one of those that
           can be passed a closure of `closures_with_lifetimes_paths`) holds the tokens of the lifetimes in them, as above. *)
        | Constant {const = Val {ty = {kind = FnDef { substs }}}}
          when (match !Rust_parser.enclosing_fn_path with Some p -> List.mem p !passthrough_wrapper_paths | None -> false)
               && List.exists generic_arg_mentions_param (substs @ real_substs) ->
            if call_loc <> Ast.DummyLoc then `Held [] else `Refused
        | _ -> `None
      in
      begin match lifetime_closure_call, !Rust_parser.enclosing_fn_path with
        `Held parent_lfts, Some fn_path ->
        (* SOUNDNESS: keyed by the calling body and the location (see `Ast.rust_calls_holding_lifetimes`); two calls at one location
           in one body get the union of their lists. *)
        let key = (TrName.translate_def_path fn_path, call_loc) in
        let old = Option.value ~default:[] (List.assoc_opt key !Ast.rust_calls_holding_lifetimes) in
        Ast.rust_calls_holding_lifetimes :=
          (key, List.sort_uniq compare (old @ parent_lfts)) :: List.remove_assoc key !Ast.rust_calls_holding_lifetimes
      | _ -> ()
      end;
      if has_closure_substs || lifetime_closure_call = `Refused then
        Ok
          ( [],
            FnCallResult
              (Ast.CallExpr
                  ( fn_loc,
                    (if has_closure_substs then "#verifast_call_with_closure_genargs" else "#verifast_call_with_lifetime_closure"),
                    [],
                    [],
                    [],
                    Static )) )
      else
      (* Todo @Nima: There should be a way to get separated source spans for args *)
      let args = List.map (fun arg_cpn -> (arg_cpn, fn_loc)) args_cpn in
      let* tmp_rvalue_binders, args =
        Rocq_writer.rocq_print_big_record_field TranslatorArgs.rocq_writer "args" @@ fun () ->
        translate_operands_core true args
      in
      let translate_regular_fn_call substs fn_name =
        let targs =
          substs
          |> Util.flatmap @@ function
             | Mir.GenArgType ty -> [ ty.vf_ty ]
             | Mir.GenArgLifetime region ->
                 [ targ_of_region call_loc region ]
             | Mir.GenArgConst ty -> [ ty ]
        in
        let* targs =
          match OptionRd.get ghost_generic_arg_list_opt_cpn with
          | Nothing -> Ok targs
          | Something ptr_cpn ->
              let ghost_generic_arg_list_cpn = VfMirRd.of_pointer ptr_cpn in
              let* ghost_targs = translate_ghost_generic_arg_list ghost_generic_arg_list_cpn in
              let is_placeholder = function Ast.InferredTypeExpr _ -> true | _ -> false in
              if List.length ghost_targs <> List.length targs then
                Ast.static_error call_loc (Printf.sprintf "A ghost generic argument list must have all %d arguments" (List.length targs)) None
              else
                (* `_`: the argument that MIR has. Any other argument must be the one that MIR has, up to its lifetimes; the
                   type checker checks that. *)
                Ok (List.map2 (fun targ ghost_targ ->
                  if is_placeholder ghost_targ then targ
                  else Ast.GhostGenericArgTypeExpr (Ast.type_expr_loc ghost_targ, targ, ghost_targ)) targs ghost_targs)
        in
        let args = List.map (fun expr -> Ast.LitPat expr) args in
        let call_expr =
          Ast.CallExpr
            ( call_loc,
              fn_name,
              targs (*type arguments*),
              [] (*indices, in case this is really a predicate assertion*),
              args,
              Ast.Static (*method_binding*) )
        in
        Ok (tmp_rvalue_binders, FnCallOutcome call_expr)
      in
      let* callee =
        Rocq_writer.rocq_print_big_record_field TranslatorArgs.rocq_writer "func" @@ fun () ->
        translate_operand callee_cpn call_loc
      in
      match callee with
      | `TrOperandMove ((Var _ as fn_ptr), place_is_mutable) ->
          (* Not a CallExpr, which is a call of the fn with that name *)
          Ok
            ( tmp_rvalue_binders,
              FnCallOutcome
                (Ast.ExprCallExpr
                   (call_loc, fn_ptr, List.map (fun arg -> Ast.LitPat arg) args)) )
      | `TrTypedConstantFn fn_def_ty_cpn
        when is_ghost_tail_fn_name fn_def_ty_cpn.id.name -> (
          (* The preprocessor's tag for a ghost command after a tail expression: an identity method
             (see VF_GHOST_TAIL_PREFIX in vf_mir_exporter/src/preprocessor.rs). Its result is its argument;
             `translate_fn_call` adds the ghost command. *)
          match args with
          | [ arg ] ->
              Ok
                ( tmp_rvalue_binders,
                  FnCallResult
                    (Ast.CallExpr
                       (call_loc, "#VeriFast_ghost_tail", [], [], [ Ast.LitPat arg ], Ast.Static)) )
          | _ -> Error (`TrFnCall "VeriFast_ghost_tail: expected one argument"))
      | `TrTypedConstantFn fn_def_ty_cpn -> (
          let fn_name = fn_def_ty_cpn.id.name in
          let substs_cpn = if real_substs <> [] then real_substs else fn_def_ty_cpn.substs in
          let fn_name = translate_fn_name fn_name substs_cpn in
          let substs_cpn =
            substs_cpn
            @ List.init fn_def_ty_cpn.late_bound_generic_param_count
                (fun i : D.generic_arg ->
                  { kind = Lifetime { id = "'erased" } })
          in
          let fn_name, substs_cpn =
            Args.body_tr_defs_ctx.fn_specializer fn_name substs_cpn
          in
          (* G284's refusal of calls with an UnsafeCell in their generic arguments is retired (G266 stage 4): UnsafeCell<T> has a typeid
             of its own, so the callee's contract is about the real type. *)
          (* Soundness (G242): the impl that runs is checked against the trait fn's contract only for the lifetimes for which the
             trait is implemented. *)
          if trait_args_unknown && canonicalize_item_name fn_name = canonicalize_item_name fn_def_ty_cpn.id.name then
            Ok
              ( [],
                FnCallResult
                  (Ast.CallExpr (fn_loc, "#verifast_call_with_unknown_trait_args", [], [], [], Static)) )
          (* Soundness (G302): the callee is verified only for the lifetimes for which its trait bounds hold. *)
          else if bounds_unknown then
            Ok
              ( [],
                FnCallResult
                  (Ast.CallExpr (fn_loc, "#verifast_call_with_unknown_bounds", [], [], [], Static)) )
          else
          let* substs =
            ListAux.try_map
              (fun arg -> translate_generic_arg arg call_loc)
              substs_cpn
          in
          if substs = [] then translate_regular_fn_call [] fn_name
          else
            match fn_name with
            (* Todo @Nima: For cases where we inline an expression instead of a function call,
               there is a problem with extending the implementation for clean-up paths *)
            | "VeriFast_alloc" ->
                let [ Mir.GenArgType ty_info ] = substs in
                Ok
                  ( [],
                    FnCallResult
                      (Ast.CallExpr
                         ( fn_loc,
                           "malloc",
                           [],
                           [],
                           [ LitPat (SizeofExpr (fn_loc, TypeExpr ty_info.vf_ty)) ],
                           Static )) )
            | "VF_free" ->
                let [ Mir.GenArgType ty_info ] = substs in
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (Ast.CallExpr
                         ( fn_loc,
                           "std::alloc::VeriFast_dealloc",
                           [],
                           [],
                           [ LitPat (CastExpr (fn_loc, PtrTypeExpr (fn_loc, ty_info.vf_ty), arg)) ],
                           Static )) )
            | "std::ptr::mut_ptr::<impl *mut T>::is_null" -> (
                match (substs, args_cpn) with
                | [ Mir.GenArgType gen_arg_ty_info ], [ arg_cpn ] ->
                    let [ arg ] = args in
                    (* SOUNDNESS (G395). As in std, only the thin pointer is compared. `arg == 0` would compare the metadata too, so a
                       slice pointer with address 0 and a length would not be null. If T is Sized, the cast changes nothing. *)
                    let arg =
                      Ast.CastExpr
                        (fn_loc, PtrTypeExpr (fn_loc, ManifestTypeExpr (fn_loc, Int (Unsigned, FixedWidthRank 0))), arg)
                    in
                    Ok
                      ( tmp_rvalue_binders,
                        FnCallResult
                          (Ast.Operation
                             ( fn_loc,
                               Ast.Eq,
                               [
                                 arg;
                                 IntLit
                                   ( fn_loc,
                                     Big_int.zero_big_int,
                                     (*decimal*) true,
                                     (*U suffix*) false,
                                     (*int literal*) Ast.NoLSuffix );
                               ] )) )
                | _ ->
                    Error
                      (`TrFnCallRExpr
                        "Invalid (generic) arg(s) for std::ptr::mut_ptr::<impl \
                         *mut T>::is_null"))
            (* `byte_sub` is an inherent method of the raw pointer types; its spec is that of `std::ptr::byte_sub` in
               std/lib.rsspec. *)
            | "std::ptr::const_ptr::<impl *const T>::byte_sub"
            | "std::ptr::mut_ptr::<impl *mut T>::byte_sub" ->
                let [ Mir.GenArgType gen_arg_ty_info ] = substs in
                let [ arg1; arg2 ] = args in
                let call =
                  Ast.CallExpr
                    ( fn_loc,
                      "std::ptr::byte_sub",
                      [ gen_arg_ty_info.vf_ty ],
                      [],
                      [ LitPat arg1; LitPat arg2 ],
                      Static )
                in
                (* byte_sub never unwinds (its spec has `on_unwind_ens false`) *)
                let result =
                  if TranslatorArgs.ignore_unwind_paths then call
                  else
                    Ast.CallExpr
                      (fn_loc, "fn_outcome_result", [], [], [ LitPat call ], Static)
                in
                Ok (tmp_rvalue_binders, FnCallResult result)
            (* The inherent impl for slices of MaybeUninit, for which std/lib.rsspec cannot have an impl block with this name.
               In a no_std crate, rustc writes `core` here. *)
            | "<[std::mem::MaybeUninit<T>]>::assume_init_ref" | "<[core::mem::MaybeUninit<T>]>::assume_init_ref"
            (* What canonicalize_item_name makes of both *)
            | "std::mem::<impl [MaybeUninit<T>]>::assume_init_ref" ->
                translate_regular_fn_call substs "std::mem::slice_assume_init_ref"
            (* Soundness: only for a usize index. For the other index types the result is a slice. *)
            | "std::ptr::const_ptr::<impl *const [T]>::get_unchecked"
            | "std::ptr::mut_ptr::<impl *mut [T]>::get_unchecked_mut" -> (
                match (substs, args) with
                | ( [
                      Mir.GenArgType elem_ty_info;
                      Mir.GenArgType
                        { vf_ty = Ast.ManifestTypeExpr (_, Int (Unsigned, PtrRank)) };
                    ],
                    [ arg1; arg2 ] ) ->
                    let call =
                      Ast.CallExpr
                        ( fn_loc,
                          "std::ptr::slice_get_unchecked_usize",
                          [ elem_ty_info.vf_ty ],
                          [],
                          [ LitPat arg1; LitPat arg2 ],
                          Static )
                    in
                    (* It never unwinds (its spec has `on_unwind_ens false`) *)
                    let result =
                      if TranslatorArgs.ignore_unwind_paths then call
                      else
                        Ast.CallExpr
                          (fn_loc, "fn_outcome_result", [], [], [ LitPat call ], Static)
                    in
                    Ok (tmp_rvalue_binders, FnCallResult result)
                | _ ->
                    Ast.static_error fn_loc
                      (Printf.sprintf "%s is supported only for an index of type usize" fn_name)
                      None)
            | "std::ptr::const_ptr::<impl *const T>::cast"
            | "std::ptr::mut_ptr::<impl *mut T>::cast" ->
                let [ _; Mir.GenArgType gen_arg_ty_info ], [ arg_cpn ] =
                  (substs, args_cpn)
                in
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (Ast.CastExpr
                         ( fn_loc,
                           PtrTypeExpr (fn_loc, gen_arg_ty_info.vf_ty),
                           arg )) )
            (* `p.cast_const()` and `p.cast_mut()` are `p as *const T` and `p as *mut T`: the same pointer. *)
            | "std::ptr::mut_ptr::<impl *mut T>::cast_const"
            | "std::ptr::const_ptr::<impl *const T>::cast_mut" ->
                let [ arg ] = args in
                Ok (tmp_rvalue_binders, FnCallResult arg)
            (* `p.addr()`: the address of p, as for `p as usize` (which also exposes the provenance; VeriFast does not
               model that). *)
            | "std::ptr::const_ptr::<impl *const T>::addr"
            | "std::ptr::mut_ptr::<impl *mut T>::addr" ->
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (Ast.CastExpr
                         ( fn_loc,
                           ManifestTypeExpr (fn_loc, Int (Unsigned, PtrRank)),
                           arg )) )
            (* `p.cast_slice(n)` is defined as `slice_from_raw_parts_mut(p, n)`. *)
            | "std::ptr::const_ptr::<impl *const T>::cast_slice"
            | "std::ptr::mut_ptr::<impl *mut T>::cast_slice" ->
                let [ Mir.GenArgType gen_arg_ty_info ] = substs in
                let [ arg1; arg2 ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (Ast.CallExpr
                         ( fn_loc,
                           "std::ptr::slice_from_raw_parts_mut",
                           [ gen_arg_ty_info.vf_ty ],
                           [],
                           [ LitPat arg1; LitPat arg2 ],
                           Static )) )
            | "std::ptr::const_ptr::<impl *const T>::offset"
            | "std::ptr::mut_ptr::<impl *mut T>::offset" -> (
                match (substs, args_cpn) with
                | [ Mir.GenArgType gen_arg_ty_info ], [ arg1_cpn; arg2_cpn ] ->
                    let [ arg1; arg2 ] = args in
                    Ok
                      ( tmp_rvalue_binders,
                        FnCallResult
                          (Ast.Operation (fn_loc, Ast.Add, [ arg1; arg2 ])) )
                | _ ->
                    Error
                      (`TrFnCallRExpr
                        (Printf.sprintf "Invalid (generic) arg(s) for %s"
                           fn_name)))
            | "std::ptr::const_ptr::<impl *const T>::offset_from"
            | "std::ptr::mut_ptr::<impl *mut T>::offset_from" -> (
                match (substs, args_cpn) with
                | [ Mir.GenArgType gen_arg_ty_info ], [ arg1_cpn; arg2_cpn ] ->
                    let [ arg1; arg2 ] = args in
                    Ok
                      ( tmp_rvalue_binders,
                        FnCallOutcome
                          (Ast.CallExpr
                             ( fn_loc,
                               "std::intrinsics::ptr_offset_from",
                               [ gen_arg_ty_info.vf_ty ],
                               [],
                               [ LitPat arg1; LitPat arg2 ],
                               Static )) )
                | _ ->
                    Error
                      (`TrFnCallRExpr
                        (Printf.sprintf "Invalid (generic) arg(s) for %s"
                           fn_name)))
            | "std::ptr::const_ptr::<impl *const T>::add"
            | "std::ptr::mut_ptr::<impl *mut T>::add" -> (
                match (substs, args_cpn) with
                | [ Mir.GenArgType gen_arg_ty_info ], [ arg1_cpn; arg2_cpn ] ->
                    let [ arg1; arg2 ] = args in
                    Ok
                      ( tmp_rvalue_binders,
                        FnCallResult
                          (Ast.Operation
                             ( fn_loc,
                               Ast.Add,
                               [
                                 arg1;
                                 arg2
                               ] )) )
                | _ ->
                    Error
                      (`TrFnCallRExpr
                        (Printf.sprintf "Invalid (generic) arg(s) for %s"
                           fn_name)))
            | "std::ptr::const_ptr::<impl *const T>::sub"
            | "std::ptr::mut_ptr::<impl *mut T>::sub" -> (
                match (substs, args_cpn) with
                | [ Mir.GenArgType gen_arg_ty_info ], [ arg1_cpn; arg2_cpn ] ->
                    let [ arg1; arg2 ] = args in
                    Ok
                      ( tmp_rvalue_binders,
                        FnCallResult
                          (Ast.Operation
                             ( fn_loc,
                               Ast.Sub,
                               [
                                 arg1;
                                 CastExpr
                                   ( fn_loc,
                                     ManifestTypeExpr
                                       (fn_loc, Int (Signed, PtrRank)),
                                     arg2 );
                               ] )) )
                | _ ->
                    Error
                      (`TrFnCallRExpr
                        (Printf.sprintf "Invalid (generic) arg(s) for %s"
                           fn_name)))
            (* Wrapping pointer arithmetic never has UB, so it is not checked against the pointer's limits; it is
               the abstract ptr_wrapping_add/ptr_wrapping_sub of the prelude (prelude_core.rsspec), which equals
               ordinary pointer arithmetic when the result is within limits. *)
            | "std::ptr::const_ptr::<impl *const T>::wrapping_add"
            | "std::ptr::mut_ptr::<impl *mut T>::wrapping_add"
            | "std::ptr::const_ptr::<impl *const T>::wrapping_sub"
            | "std::ptr::mut_ptr::<impl *mut T>::wrapping_sub" -> (
                match (substs, args_cpn) with
                | [ Mir.GenArgType gen_arg_ty_info ], [ arg1_cpn; arg2_cpn ] ->
                    let [ arg1; arg2 ] = args in
                    let fix_name =
                      if String.ends_with ~suffix:"::wrapping_add" fn_name then
                        "ptr_wrapping_add"
                      else "ptr_wrapping_sub"
                    in
                    Ok
                      ( tmp_rvalue_binders,
                        FnCallResult
                          (Ast.CallExpr
                             ( fn_loc,
                               fix_name,
                               [],
                               [],
                               [ LitPat arg1; LitPat arg2 ],
                               Static )) )
                | _ ->
                    Error
                      (`TrFnCallRExpr
                        (Printf.sprintf "Invalid (generic) arg(s) for %s"
                           fn_name)))
            | "std::ptr::null_mut" ->
                Ok
                  ( [],
                    FnCallResult
                      (IntLit
                         ( fn_loc,
                           Big_int.zero_big_int,
                           (*decimal*) true,
                           (*U suffix*) false,
                           (*int literal*) Ast.NoLSuffix )) )
            | "std::ptr::read" | "std::ptr::mut_ptr::<impl *mut T>::read"
            | "std::ptr::const_ptr::<impl *const T>::read" ->
                let [ src_cpn ] = args_cpn in
                let [ src ] = args in
                Ok (tmp_rvalue_binders, FnCallResult (Ast.Deref (fn_loc, src)))
            | "std::ptr::write" | "std::ptr::mut_ptr::<impl *mut T>::write" ->
                let [ dst_cpn; src_cpn ] = args_cpn in
                let [ dst; src ] = args in
                Ok
                  ( tmp_rvalue_binders
                    @ [
                        Ast.ExprStmt
                          (AssignExpr
                             (fn_loc, Deref (fn_loc, dst), Mutation, src));
                      ],
                    FnCallResult (mk_unit_expr fn_loc) )
            | "std::cell::UnsafeCell::<T>::new"
            | "std::mem::ManuallyDrop::<T>::new" ->
                let [ arg_cpn ] = args_cpn in
                let [ arg ] = args in
                Ok (tmp_rvalue_binders, FnCallResult arg)
            | "std::mem::ManuallyDrop::deref"
            | "std::mem::ManuallyDrop::deref_mut" ->
                (* `arg as &T` (or `&mut T`): the same place, with the ManuallyDrop mark of the pointee dropped (G266 stage 5). The body in
                   std is `&self.value` (`&mut self.value`), and ManuallyDrop<T> is #[repr(transparent)]. *)
                let [ arg ] = args in
                let target_ty =
                  match List.filter_map (function Mir.GenArgType ty_info -> Some ty_info.vf_ty | _ -> None) substs with
                  | [ Ast.ConstructedTypeExpr (_, "std::mem::ManuallyDrop", [ t ]) ] -> t
                  | _ -> Ast.static_error fn_loc "ManuallyDrop::deref: expected Self to be ManuallyDrop<T>" None
                in
                let kind = if fn_name = "std::mem::ManuallyDrop::deref" then Ast.Shared else Ast.Mutable in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult (Ast.CastExpr (fn_loc, Ast.RustRefTypeExpr (fn_loc, Ast.ManifestTypeExpr (fn_loc, StaticLifetime), kind, target_ty), arg)) )
            | "std::cell::UnsafeCell::<T>::get" ->
                (* `ref_origin(arg) as *mut T`: the cast drops the UnsafeCell mark of the pointee (G266 stage 3). The place is the same, and
                   its chunk is T's. *)
                let [ arg_cpn ] = args_cpn in
                let [ arg ] = args in
                let gen_arg_ty_info =
                  match List.filter_map (function Mir.GenArgType ty_info -> Some ty_info | _ -> None) substs with
                  | [ ty_info ] -> ty_info
                  | _ -> Ast.static_error fn_loc "UnsafeCell::get: expected one type argument" None
                in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (CastExpr
                         ( fn_loc,
                           PtrTypeExpr (fn_loc, gen_arg_ty_info.vf_ty),
                           CallExpr
                             (fn_loc, "ref_origin", [], [], [ LitPat arg ], Static) ))
                  )
            | "std::cell::UnsafeCell::<T>::into_inner" ->
                let [ arg ] = args in Ok (tmp_rvalue_binders, FnCallResult arg)
            | "std::str::<impl str>::as_ptr" | "std::str::<impl str>::as_mut_ptr" ->
                let [ arg_cpn ] = args_cpn in
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult (CastExpr (fn_loc, PtrTypeExpr (fn_loc, ManifestTypeExpr (fn_loc, Int (Unsigned, FixedWidthRank 0))), arg)) )
            | "std::slice::<impl [T]>::as_ptr" ->
                let [ Mir.GenArgType gen_arg_ty_info; _ ] = substs in
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult (Ast.CastExpr (fn_loc, PtrTypeExpr (fn_loc, gen_arg_ty_info.vf_ty), arg)) )
            (* TRUSTED (G282): the body is `self as *mut T`. Only the method of raw pointers. *)
            | "std::ptr::mut_ptr::<impl *mut [T]>::as_mut_ptr" ->
                let [ Mir.GenArgType gen_arg_ty_info ] = substs in
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult (Ast.CastExpr (fn_loc, PtrTypeExpr (fn_loc, gen_arg_ty_info.vf_ty), arg)) )
            (* SOUNDNESS (G338, scratch candidate): only on the temporary of create_slice_ref_for_len, which already asked for
               the elements. Any other `is_empty` goes through its spec. *)
            | "std::slice::<impl [T]>::is_empty" when !slice_len_temp_pending ->
                slice_len_temp_pending := false;
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (Operation
                         ( fn_loc,
                           Eq,
                           [ CallExpr (fn_loc, "ptr_len", [], [], [LitPat arg], Static);
                             IntLit (fn_loc, Big_int.zero_big_int, true, false, NoLSuffix) ] )) )
            | "std::str::<impl str>::len" | "std::slice::<impl [T]>::len" | "std::ptr::const_ptr::<impl *const [T]>::len" | "std::ptr::mut_ptr::<impl *mut [T]>::len" ->
                slice_len_temp_pending := false;
                let [ arg ] = args in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult (CallExpr (fn_loc, "ptr_len", [], [], [LitPat arg], Static)) )
            | "std::str::<impl str>::as_bytes" ->
                let [ arg ] = args in
                let slice_u8_ref_ty =
                  Ast.RustRefTypeExpr
                    ( fn_loc,
                      ManifestTypeExpr (fn_loc, StaticLifetime),
                      Shared,
                      SliceTypeExpr
                        ( fn_loc,
                           ManifestTypeExpr
                             (fn_loc, Int (Unsigned, FixedWidthRank 0))))
                in
                Ok
                  ( tmp_rvalue_binders,
                    FnCallResult
                      (Ast.CastExpr
                         ( fn_loc,
                           slice_u8_ref_ty,
                           arg )) )
            | _ -> translate_regular_fn_call substs fn_name)
      | _ ->
          Error (`TrFnCallRExpr "Invalid function definition type translation")

    (* ch16 G-B: see `State.cleanup_bblock_indices`. *)
    let unwind_label id = "unwind_" ^ id

    let translate_basic_block_id (bblock_id_cpn : BasicBlockIdRd.t) =
      let index = Stdint.Uint32.to_string (BasicBlockIdRd.index_get bblock_id_cpn) in
      if List.mem index !State.cleanup_bblock_indices then unwind_label index else index

    let translate_unwind_action (unwind_action_cpn : UnwindActionRd.t)
        (loc : Ast.loc) =
      let open UnwindActionRd in
      match get unwind_action_cpn with
      | Continue ->
          ( [
              Ast.ReturnStmt
                (loc, Some (Ast.CallExpr (loc, "unwinding", [], [], [], Static)));
            ],
            [] )
      | Unreachable -> ([ Ast.Assert (loc, Ast.False loc) ], [])
      | Terminate ->
          ( [
              Ast.ExprStmt
                (CallExpr (loc, "std::process::abort", [], [], [], Static));
            ],
            [] )
      | Cleanup bblock_id_cpn ->
          let bblock_id = translate_basic_block_id bblock_id_cpn in
          ([ Ast.GotoStmt (loc, bblock_id) ], [ bblock_id ])

    (* The binder of a ghost command `|x| S` (see Rust_parser.parse_stmt): the placeholder declaration that starts it. *)
    let ghost_tail_binder (s : Ast.stmt) =
      match s with
      | Ast.PureStmt (_, Ast.BlockStmt (_, [], Ast.DeclStmt (_, [ (_, None, x, Some (Ast.CallExpr (_, "#ghost_tail_value", [], [], [], Ast.Static)), _) ]) :: _, _, _)) -> Some x
      | _ -> None

    let bind_ghost_tail_value (s : Ast.stmt) (value : Ast.expr) =
      match s with
      | Ast.PureStmt (pl, Ast.BlockStmt (bl, [], Ast.DeclStmt (dl, [ (lx, None, x, Some (Ast.CallExpr (_, "#ghost_tail_value", [], [], [], Ast.Static)), r) ]) :: ss, cl, lf)) ->
          Ast.PureStmt (pl, Ast.BlockStmt (bl, [], Ast.DeclStmt (dl, [ (lx, None, x, Some value, r) ]) :: ss, cl, lf))
      | s -> s

    (* T5, Approved 2026-12-15. Whether a terminator with this unwind action is a site for an `on_unwind` block (see
       `State.on_unwind_stmts_for_site`): its unwinding continues in this body or in the caller. *)
    let unwind_action_may_unwind (unwind_action_cpn : UnwindActionRd.t) =
      let open UnwindActionRd in
      match get unwind_action_cpn with
      | Continue | Cleanup _ -> true
      | _ -> false

    (* T5, Approved 2026-12-15. The unwinding branch of a site with the S of its `on_unwind` block (`on_unwind_stmts`, from
       `State.on_unwind_stmts_for_site`): a jump to a new basic block that runs S and then the unwind action (`unwind_stmts`, to
       `unwind_targets`). See `State.on_unwind_blocks`. Without S, the unwind action itself. *)
    let on_unwind_branch (loc : Ast.loc) (on_unwind_stmts : Ast.stmt list) ((unwind_stmts, unwind_targets) : Ast.stmt list * string list) =
      match on_unwind_stmts with
      | [] -> (unwind_stmts, unwind_targets)
      | _ ->
          let id = unwind_label (Printf.sprintf "ou%d" (List.length !State.on_unwind_bblocks)) in
          let bb : Mir.basic_block =
            {
              id;
              statements = on_unwind_stmts;
              terminator_stmts = unwind_stmts;
              terminator = EncodedTerminator;
              successors = unwind_targets;
              external_predecessor_count = 0;
              internal_predecessor_count = 0;
              walk_state = NotSeen;
              is_block_head = false;
              parent = None;
              children = [];
            }
          in
          State.on_unwind_bblocks := !State.on_unwind_bblocks @ [ bb ];
          ([ Ast.GotoStmt (loc, id) ], [ id ])

    let translate_fn_call (fn_call_data_cpn : FnCallDataRd.t) (loc : Ast.loc) =
      let open FnCallDataRd in
      Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Call" @@ fun () ->
      Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
      Rocq_writer.rocq_print_big_record TranslatorArgs.rocq_writer @@ fun () ->
      let func_cpn = func_get fn_call_data_cpn in
      let fn_span_cpn = call_span_get fn_call_data_cpn in
      let* fn_loc = translate_span_data fn_span_cpn in
      (* SOUNDNESS (G258): the memory can be gone, and the contract of as_ref does not ask for it. *)
      if is_as_ref_of_cells_get fn_call_data_cpn then
        Ast.static_error fn_loc
          "NonNull::as_ref is not supported for a type that is or has an UnsafeCell, because its contract does not ask \
           for the memory. Write `&*p.as_ptr()` instead of `p.as_ref()`."
          None;
      let args_cpn = args_get_list fn_call_data_cpn in
      let ghost_generic_arg_list_opt_cpn =
        ghost_generic_arg_list_get fn_call_data_cpn
      in
      let* fn_call_tmp_rval_ctx, fn_call_rexpr =
        translate_fn_call_rexpr func_cpn args_cpn loc fn_loc
          ghost_generic_arg_list_opt_cpn (List.map D.decode_generic_arg (real_substs_get_list fn_call_data_cpn)) (trait_args_unknown_get fn_call_data_cpn)
          (bounds_unknown_get fn_call_data_cpn)
      in
      (* T5, Approved 2026-12-15: the S of an `on_unwind` block for this call, on its unwinding branch (see `on_unwind_branch`). *)
      let on_unwind_stmts =
        match fn_call_rexpr with
        | FnCallOutcome (Ast.CallExpr (_, "VeriFast_ghost_command", [], [], [], Ast.Static)) -> []
        | FnCallOutcome _ when unwind_action_may_unwind (unwind_action_get fn_call_data_cpn) ->
            State.on_unwind_stmts_for_site loc
        | FnCallOutcome _ -> []
        | FnCallResult (Ast.CallExpr (_, "#VeriFast_ghost_tail", _, _, _, _)) -> []
        | FnCallResult _ -> State.self_evaluated_calls := loc :: !State.self_evaluated_calls; []
      in
      let unwind_stmts, unwind_targets =
        if TranslatorArgs.ignore_unwind_paths then ([], [])
        else on_unwind_branch loc on_unwind_stmts (translate_unwind_action (unwind_action_get fn_call_data_cpn) loc)
      in
      (* Part C: `f(..) /*@ on_unwind { S } @*/`. On the path where the call unwinds, the unwind action U (return unwinding,
         or goto the cleanup block) becomes `goto u<N>`, and a new basic block u<N> holds `S; U`. u<N> cannot reach the end of
         any block with ghost decls nor any loop's back edge, so find_blocks puts it outside every let_lft region and loop body
         the call is in: S runs after the jump out of them has given back their held-back lifetime tokens, and before the
         cleanup blocks and the unwind postcondition. With -ignore_unwind_paths no unwind path is checked, so on_unwind is an
         error (S would not be checked at all). *)
      let* on_unwind_ghost =
        match OptionRd.get (on_unwind_ghost_get fn_call_data_cpn) with
        | Nothing -> Ok None
        | Something ptr_cpn ->
            let* annot = translate_annotation (VfMirRd.of_pointer ptr_cpn) in
            Ok (Some (VfMirAnnotParser.parse_on_unwind_ghost (translate_annot_to_vf_parser_inp annot)))
      in
      let unwind_stmts, unwind_targets =
        match on_unwind_ghost with
        | Some s when TranslatorArgs.ignore_unwind_paths ->
            (* With -ignore_unwind_paths no unwind path is checked, so S would be neither run nor even type-checked (VeriFast
               checks ghost code by running it). Refuse rather than drop it unchecked. *)
            Ast.static_error (Ast.stmt_loc s)
              "on_unwind is not supported with -ignore_unwind_paths: no unwind path is checked, so these ghost steps would not be checked at all. Verify without -ignore_unwind_paths"
              None
        | Some s when on_unwind_stmts <> [] ->
            (* Merged release 2026-12-17: one call, two on_unwind blocks (one directly after it, one on the line before it). Both
               would run, in an order the text does not show; refuse. *)
            Ast.static_error (Ast.stmt_loc s)
              "This call also has a //@ on_unwind { .. } block on the line before it. Write one on_unwind block for a call."
              None
        | Some s ->
            let id = unwind_label (Printf.sprintf "u%d" (List.length !State.on_unwind_bblocks)) in
            let bb : Mir.basic_block =
              {
                id;
                statements = [ s ];
                terminator_stmts = unwind_stmts;
                terminator = Mir.EncodedTerminator;
                successors = unwind_targets;
                external_predecessor_count = 0;
                internal_predecessor_count = 0;
                walk_state = NotSeen;
                is_block_head = false;
                parent = None;
                children = [];
              }
            in
            State.on_unwind_bblocks := !State.on_unwind_bblocks @ [ bb ];
            ([ Ast.GotoStmt (loc, id) ], [ id ])
        | _ -> (unwind_stmts, unwind_targets)
      in
      let* dst, dst_is_mutable =
        Rocq_writer.rocq_print_big_record_field TranslatorArgs.rocq_writer "destination" @@ fun () ->
        translate_place (destination_get fn_call_data_cpn) loc
      in
      let* call_stmts, terminator, targets =
        Rocq_writer.rocq_print_big_record_field TranslatorArgs.rocq_writer "target" @@ fun () ->
        match OptionRd.get (target_get fn_call_data_cpn) with
        | Nothing ->
            Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "None";
            (*Diverging call*)
            let call_expr =
              match fn_call_rexpr with
              | FnCallResult e -> e
              | FnCallOutcome e -> e
            in
            Ok
              ( [ Ast.ExprStmt call_expr ] @ unwind_stmts,
                Mir.EncodedTerminator,
                [] )
        | Something ptr_cpn ->
            let target_cpn = VfMirRd.of_pointer ptr_cpn in
            let dst_bblock_id = translate_basic_block_id target_cpn in
            Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Some" begin fun () ->
              Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
                Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer dst_bblock_id
              end
            end;
            let assignment e =
              Ast.ExprStmt
                (Ast.AssignExpr
                   ( loc,
                     dst,
                     (if dst_is_mutable then Mutation else Initialization),
                     e ))
            in
            let call_stmt =
              match fn_call_rexpr with
              | FnCallResult
                  (Ast.CallExpr (_, "#VeriFast_ghost_tail", [], [], [ Ast.LitPat arg ], _)) ->
                  assignment arg
              | FnCallResult e -> assignment e
              | FnCallOutcome e ->
                  if TranslatorArgs.ignore_unwind_paths then assignment e
                  else
                    Ast.SwitchStmt
                      ( loc,
                        e,
                        [
                          Ast.SwitchStmtClause
                            ( loc,
                              CallExpr
                                ( loc,
                                  "returning",
                                  [],
                                  [],
                                  [ LitPat (Var (loc, "__result")) ],
                                  Static ),
                              [ assignment (Ast.Var (loc, "__result")) ] );
                          Ast.SwitchStmtClause
                            ( loc,
                              CallExpr (loc, "unwinding", [], [], [], Static),
                              unwind_stmts );
                        ] )
            in
            Ok
              ( [ call_stmt ],
                Mir.GotoTerminator (loc, dst_bblock_id),
                [ dst_bblock_id ] )
        | Undefined _ -> Error (`TrFnCall "Unknown Option kind")
      in
      let full_call_stmts, targets =
        match fn_call_rexpr with
        | FnCallOutcome
            (Ast.CallExpr
              ( call_loc,
                "VeriFast_ghost_command",
                [] (*type arguments*),
                [] (*indices, in case this is really a predicate assertion*),
                [],
                Ast.Static (*method_binding*) )) ->
            let get_start_loc loc =
              let (_, ln, col), _ = loc in
              (ln, col)
            in
            let tag_pos = get_start_loc (Ast.lexed_loc fn_loc) in
            let ghost_stmt = State.take_tagged_ghost_stmt fn_loc (`Stmt_tag_at tag_pos) in
            if ghost_tail_binder ghost_stmt <> None then
              Ast.static_error (Ast.stmt_loc ghost_stmt) "A ghost command with a binder |x| must directly follow an expression (x is bound to its value)" None;
            ([ ghost_stmt ], targets)
        | FnCallResult _ when on_unwind_ghost <> None && not TranslatorArgs.ignore_unwind_paths ->
            (* VeriFast models this call without an unwind path, so S would never run: refuse rather than drop it. *)
            Ast.static_error fn_loc "on_unwind: VeriFast models this call as one that cannot unwind, so these ghost steps would never run" None
        | FnCallResult (Ast.CallExpr (call_loc, "#VeriFast_ghost_tail", _, _, _, _)) ->
            (* The call ends on the line of its ghost command (the tag is inserted just before it);
               it starts with the tail expression, possibly on an earlier line. *)
            let _, (_, end_line, end_col) = Ast.lexed_loc fn_loc in
            let ghost_stmt = State.take_tagged_ghost_stmt fn_loc (`Tail_tag_ending_at (end_line, end_col)) in
            (* `e /*@ |x| S @*/`: x is bound to the value of e, which the assignment above has put in dst (Part B). *)
            let ghost_stmt = bind_ghost_tail_value ghost_stmt dst in
            let call_stmts =
              if ListAux.is_empty fn_call_tmp_rval_ctx then call_stmts
              else [ Ast.BlockStmt (loc, [], fn_call_tmp_rval_ctx @ call_stmts, loc, ref []) ]
            in
            (call_stmts @ [ ghost_stmt ], targets)
        | _ ->
            ( (if ListAux.is_empty fn_call_tmp_rval_ctx then call_stmts
               else
                 [
                   Ast.BlockStmt
                     ( loc,
                       (*decl list*) [],
                       fn_call_tmp_rval_ctx @ call_stmts,
                       loc,
                       ref [] );
                 ]),
              targets @ unwind_targets )
      in
      Ok (full_call_stmts, terminator, targets)

    let translate_sw_int (sw_int_data_cpn : SwitchIntDataRd.t) (loc : Ast.loc) =
      let open SwitchIntDataRd in
      Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "SwitchInt" @@ fun () ->
      let discr_cpn = discr_get sw_int_data_cpn in
      let* tmp_rvalue_binders, [ discr ] =
        Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
        translate_operands [ (discr_cpn, loc) ]
      in
      let discr_ty_cpn = discr_ty_get sw_int_data_cpn in
      let* discr_ty = translate_ty discr_ty_cpn loc in
      let values = values_get_list sw_int_data_cpn |> List.map D.decode_uint128 in
      Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
        Rocq_writer.rocq_print_small_list TranslatorArgs.rocq_writer @@ fun () ->
        values |> List.iter @@ fun v ->
          Rocq_writer.rocq_print_small_list_element TranslatorArgs.rocq_writer @@ fun () ->
            Rocq_writer.rocq_print_data TranslatorArgs.rocq_writer Vf_mir_rocq.rocq_print_u128 v
      end;
      let targets = targets_get_list sw_int_data_cpn |> List.map translate_basic_block_id in
      Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
        Rocq_writer.rocq_print_small_list TranslatorArgs.rocq_writer @@ fun () ->
        targets |> List.iter @@ fun t ->
          Rocq_writer.rocq_print_small_list_element TranslatorArgs.rocq_writer @@ fun () ->
            Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer t
      end;
      let* main_stmt, targets =
        let rec unwrap_const = function
          | Ast.ConstTypeExpr (_, te) -> unwrap_const te
          | te -> te
        in
        match unwrap_const discr_ty.vf_ty with
        | Ast.ManifestTypeExpr ((*loc*) _, Ast.Bool) -> (
            match (values, targets) with
            | [ v ], [ false_tgt; true_tgt ] when Stdint.Uint128.(zero = DecoderAux.uint128_get v)
              ->
                Ok
                  ( Ast.IfStmt
                      ( loc,
                        discr,
                        [ Ast.GotoStmt (loc, true_tgt) ],
                        [ Ast.GotoStmt (loc, false_tgt) ] ),
                    [ true_tgt; false_tgt ] )
            | _ ->
                Error
                  (`TrSwInt "Invalid SwitchTargets for a boolean discriminant"))
        | Ast.ManifestTypeExpr (_, tp) ->
            let intTp, width =
              match tp with
              | Ast.Int (signed, rank) ->
                  tp,
                  begin match rank with
                  | PtrRank -> let Some {ptr_width} = TranslatorArgs.data_model_opt in ptr_width
                  | FixedWidthRank w -> w
                  end
              | Ast.RustChar -> Ast.Int (Unsigned, FixedWidthRank 2), 2
              | _ -> failwith (Printf.sprintf "Todo: SwitchInt TerminatorKind for discriminant type %s" (Verifast0.rust_string_of_type tp))
            in
            let size = 1 lsl width in
            let branches, [], [ otherwise_target ] = Util.zip_with_remainder values targets in
            let* clauses =
              branches
              |> ListAux.try_map @@ fun (data, target) ->
                 let* v = translate_scalar_int {data; size} (Ast.ManifestTypeExpr (loc, intTp)) loc in
                 Ok (
                  Ast.SwitchStmtClause
                   ( loc,
                     v,
                     [ Ast.GotoStmt (loc, target) ] ))
            in
            let default_clause =
              [
                Ast.SwitchStmtDefaultClause
                  (loc, [ Ast.GotoStmt (loc, otherwise_target) ]);
              ]
            in
            Ok (Ast.SwitchStmt (loc, discr, clauses @ default_clause), targets)
        | _ ->
            Ast.static_error loc "Todo: SwitchInt for this discriminant type" None
      in
      if ListAux.is_empty tmp_rvalue_binders then Ok (main_stmt, targets)
      else
        Ok
          ( Ast.BlockStmt
              ( loc,
                (*decl list*) [],
                tmp_rvalue_binders @ [ main_stmt ],
                loc,
                ref [] ),
            targets )

    let translate_terminator_kind (ret_place_id : string)
        (tkind_cpn : TerminatorKindRd.t) (loc : Ast.loc) =
      let open TerminatorKindRd in
      match get tkind_cpn with
      | Goto bblock_id_cpn ->
          let bb_id = translate_basic_block_id bblock_id_cpn in
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Goto" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
            Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer bb_id
          end;
          Ok ([], Mir.GotoTerminator (loc, bb_id), [ bb_id ])
      | SwitchInt sw_int_data_cpn ->
          let* sw_stmt, targets = translate_sw_int sw_int_data_cpn loc in
          Ok ([ sw_stmt ], Mir.EncodedTerminator, targets)
      | Return ->
          Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "Return";
          let result = Ast.Var (loc, ret_place_id) in
          let result =
            if TranslatorArgs.ignore_unwind_paths then result
            else
              Ast.CallExpr (loc, "returning", [], [], [ LitPat result ], Static)
          in
          Ok ([ Ast.ReturnStmt (loc, Some result) ], EncodedTerminator, [])
      | Unreachable ->
          Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "Unreachable";
          Ok ([ Ast.Assert (loc, False loc) ], EncodedTerminator, [])
      | Call fn_call_data_cpn -> translate_fn_call fn_call_data_cpn loc
      | Drop drop_data_cpn ->
          let open DropData in
          let place_cpn = place_get drop_data_cpn in
          let* place, place_is_mutable = translate_place place_cpn loc in
          let target_cpn = target_get drop_data_cpn in
          let target = translate_basic_block_id target_cpn in
          (* T5, Approved 2026-12-15: the S of an `on_unwind` block for this drop, on its unwinding branch (see `on_unwind_branch`). *)
          let on_unwind_stmts =
            if unwind_action_may_unwind (unwind_action_get drop_data_cpn) then State.on_unwind_stmts_for_site loc else []
          in
          let unfreeze_stmts, freeze_stmts =
            if place_is_mutable then ([], [])
            else
              ( [
                  Ast.ExprStmt
                    (CallExpr
                       ( loc,
                         "std::mem::verifast::unfreeze",
                         [],
                         [],
                         [ LitPat (AddressOf (loc, place)) ],
                         Static ));
                ],
                [
                  Ast.ExprStmt
                    (CallExpr
                       ( loc,
                         "std::mem::verifast::freeze",
                         [],
                         [],
                         [ LitPat (AddressOf (loc, place)) ],
                         Static ));
                ] )
          in
          (* Soundness: like any other call, a drop returns or unwinds. If it unwinds, control goes where this terminator says: in
             a cleanup block, that is an abort. Either way, the place keeps its storage, and the callee's contract gives that back. *)
          let call_drop fn_name targs =
            let call = Ast.CallExpr (loc, fn_name, targs, [], [ LitPat (AddressOf (loc, place)) ], Static) in
            if TranslatorArgs.ignore_unwind_paths then (Ast.ExprStmt call, [])
            else
              let unwind_stmts, unwind_targets =
                on_unwind_branch loc on_unwind_stmts (translate_unwind_action (unwind_action_get drop_data_cpn) loc)
              in
              ( Ast.SwitchStmt
                  ( loc,
                    call,
                    [
                      Ast.SwitchStmtClause
                        ( loc,
                          CallExpr (loc, "returning", [], [], [ LitPat (Var (loc, "__result")) ], Static),
                          [] );
                      Ast.SwitchStmtClause
                        ( loc,
                          CallExpr (loc, "unwinding", [], [], [], Static),
                          (* These statements leave the clause, so they skip the freeze_stmts after the switch. *)
                          freeze_stmts @ unwind_stmts );
                    ] ),
                unwind_targets )
          in
          (* G43: dropping a struct of this crate with a Drop impl and no field that needs drop is exactly a call of
             that impl's `drop`, verified against its explicit spec. Any other drop is a call of std::ptr::drop_in_place. *)
          let* drop_stmt, unwind_targets =
            (* Soundness (G302): a Drop impl is verified only for the lifetimes for which the trait bounds of the type hold. *)
            let* real_targs =
              match OptionRd.get (real_ty_get drop_data_cpn) with
              | Nothing -> Ok []
              | Something ptr_cpn ->
                  let* ty_info = translate_decoded_ty (D.decode_ty (VfMirRd.of_pointer ptr_cpn)) loc in
                  Ok [ ty_info.Mir.vf_ty ]
            in
            let generic_drop () = call_drop "std::ptr::drop_in_place" real_targs in
            if bounds_unknown_get drop_data_cpn then
              Ok (Ast.ExprStmt (CallExpr (loc, "#verifast_call_with_unknown_bounds", [], [], [], Static)), [])
            else if has_local_drop_fn_get drop_data_cpn then
              match (D.decode_ty (local_drop_fn_get drop_data_cpn)).kind with
              | FnDef fn_def_ty when List.mem fn_def_ty.id.name !explicit_drop_fn_paths ->
                  let fn_name = translate_fn_name fn_def_ty.id.name fn_def_ty.substs in
                  let substs_cpn =
                    fn_def_ty.substs
                    @ List.init fn_def_ty.late_bound_generic_param_count
                        (fun _ : D.generic_arg -> { kind = Lifetime { id = "'erased" } })
                  in
                  let fn_name, substs_cpn =
                    Args.body_tr_defs_ctx.fn_specializer fn_name substs_cpn
                  in
                  let* substs =
                    ListAux.try_map (fun arg -> translate_generic_arg arg loc) substs_cpn
                  in
                  let targs =
                    substs
                    |> Util.flatmap (function
                         | Mir.GenArgType ty -> [ ty.vf_ty ]
                         | Mir.GenArgLifetime region -> [ targ_of_region loc region ]
                         | Mir.GenArgConst ty -> [ ty ])
                  in
                  Ok (call_drop fn_name targs)
              | _ -> Ok (generic_drop ())
            else Ok (generic_drop ())
          in
          Ok
            ( unfreeze_stmts @ [ drop_stmt ] @ freeze_stmts,
              Mir.GotoTerminator (loc, target),
              target :: unwind_targets )
      | Assert assert_data_cpn when AssertData.omitted_get assert_data_cpn ->
          (* ch16 G-A. An overflow check (of a fn with `#[rustc_inherit_overflow_checks]`) in a build without overflow checks:
             rustc does not execute it, so the program goes on at `target` with the wrapped result. *)
          let target = translate_basic_block_id (AssertData.target_get assert_data_cpn) in
          Ok ([], Mir.GotoTerminator (loc, target), [ target ])
      | Assert assert_data_cpn ->
          (* `Assert { cond, expected, target, unwind }`: continue at `target` if `cond == expected`,
             otherwise panic (i.e. unwind). With -ignore_unwind_paths the panicking branch is
             modelled as an abort, as the `Terminate` unwind action is. *)
          let open AssertData in
          let* tmp_rvalue_binders, [ cond ] =
            translate_operands [ (cond_get assert_data_cpn, loc) ]
          in
          let expected = expected_get assert_data_cpn in
          let target = translate_basic_block_id (target_get assert_data_cpn) in
          (* T5, Approved 2026-12-15: the S of an `on_unwind` block for this assert, on its unwinding branch (see `on_unwind_branch`). *)
          let on_unwind_stmts =
            if unwind_action_may_unwind (unwind_action_get assert_data_cpn) then State.on_unwind_stmts_for_site loc else []
          in
          let fail_stmts, fail_targets =
            if TranslatorArgs.ignore_unwind_paths then
              ( [
                  Ast.ExprStmt
                    (Ast.CallExpr (loc, "std::process::abort", [], [], [], Ast.Static));
                ],
                [] )
            else on_unwind_branch loc on_unwind_stmts (translate_unwind_action (unwind_action_get assert_data_cpn) loc)
          in
          let goto_target = [ Ast.GotoStmt (loc, target) ] in
          let if_stmt =
            if expected then Ast.IfStmt (loc, cond, goto_target, fail_stmts)
            else Ast.IfStmt (loc, cond, fail_stmts, goto_target)
          in
          Ok
            ( [ Ast.BlockStmt (loc, [], tmp_rvalue_binders @ [ if_stmt ], loc, ref []) ],
              Mir.EncodedTerminator,
              target :: fail_targets )
      | UnwindResume ->
          Ok
            ( [
                Ast.ReturnStmt
                  ( loc,
                    Some (Ast.CallExpr (loc, "unwinding", [], [], [], Static))
                  );
              ],
              EncodedTerminator,
              [] )
      | UnwindTerminate ->
          Ok
            ( [
                Ast.ExprStmt
                  (CallExpr (loc, "std::process::abort", [], [], [], Static));
              ],
              EncodedTerminator,
              [] )

    let translate_terminator (ret_place_id : string)
        (terminator_cpn : TerminatorRd.t) =
      let open TerminatorRd in
      let src_info_cpn = source_info_get terminator_cpn in
      let* { Mir.span = loc; Mir.scope } = translate_source_info src_info_cpn in
      let terminator_kind_cpn = kind_get terminator_cpn in
      translate_terminator_kind ret_place_id terminator_kind_cpn loc

    let translate_bin_op (bin_op_cpn : BinOpRd.t) =
      let open BinOpRd in
      match get bin_op_cpn with
      | Add -> Ok Ast.Add
      | Sub -> Ok Ast.Sub
      | Mul -> Ok Ast.Mul
      | Div -> Ok Ast.Div
      | Rem -> Ok Ast.Mod
      | BitXor -> Ok Ast.BitXor
      | BitAnd -> Ok Ast.BitAnd
      | BitOr -> Ok Ast.BitOr
      | Shl -> Ok Ast.ShiftLeft
      | Shr -> Ok Ast.ShiftRight
      | Eq -> Ok Ast.Eq
      | Lt -> Ok Ast.Lt
      | Le -> Ok Ast.Le
      | Ne -> Ok Ast.Neq
      | Ge -> Ok Ast.Ge
      | Gt -> Ok Ast.Gt
      | Offset -> failwith "Todo: BinOp::Offset"
      (* `intrinsics::unchecked_{add,sub,mul}`: overflow is UB, so unlike for the plain operators, which wrap or panic,
         it is checked also under -disable_overflow_check. *)
      | AddUnchecked -> Ok (Ast.Unchecked Ast.Add)
      | SubUnchecked -> Ok (Ast.Unchecked Ast.Sub)
      | MulUnchecked -> Ok (Ast.Unchecked Ast.Mul)
      | AddWithOverflow | SubWithOverflow | MulWithOverflow -> Error (`TrBinOp "A checked operator is translated by translate_rvalue")
      | Undefined _ -> Error (`TrBinOp "Unknown binary operator")

    (* ch16 G-A. The operator of `AddWithOverflow`, `SubWithOverflow` or `MulWithOverflow`, if the operator is one of them. *)
    let with_overflow_bin_op (bin_op_cpn : BinOpRd.t) =
      let open BinOpRd in
      match get bin_op_cpn with
      | AddWithOverflow -> Some Ast.Add
      | SubWithOverflow -> Some Ast.Sub
      | MulWithOverflow -> Some Ast.Mul
      | _ -> None

    let translate_un_op (un_op_cpn : UnOpRd.t) =
      let open UnOpRd in
      match get un_op_cpn with
      | Not -> Ok Ast.Not
      | Neg -> Ok Ast.Sub
      | PtrMetadata -> Error (`TrUnOp "PtrMetadata is translated by translate_rvalue")
      | Undefined _ -> Error (`TrUnOp "Unknown unary operator")

    let translate_binary_operation (bin_op_data_cpn : BinaryOpDataRd.t)
        (loc : Ast.loc) =
      let open BinaryOpDataRd in
      let operator_cpn = operator_get bin_op_data_cpn in
      let* operator = translate_bin_op operator_cpn in
      let operandl_cpn = operandl_get bin_op_data_cpn in
      let* operandl = translate_operand operandl_cpn loc in
      let operandr_cpn = operandr_get bin_op_data_cpn in
      let* operandr = translate_operand operandr_cpn loc in
      Ok (operator, operandl, operandr)

    let translate_unary_operation (un_op_data_cpn : UnaryOpDataRd.t)
        (loc : Ast.loc) =
      let open UnaryOpDataRd in
      let operator_cpn = operator_get un_op_data_cpn in
      let* operator = translate_un_op operator_cpn in
      let operand_cpn = operand_get un_op_data_cpn in
      let* operand = translate_operand operand_cpn loc in
      Ok (operator, operand)

    let translate_aggregate_kind (agg_kind_cpn : AggregateKindRd.t)
        (loc : Ast.loc) =
      let open AggregateKindRd in
      match get agg_kind_cpn with
      | Array es_ty_cpn ->
          let* elem_ty = translate_ty es_ty_cpn loc in
          Ok (Mir.AggKindArray elem_ty)
      | Tuple -> Ok Mir.AggKindTuple
      | Adt adt_data_cpn ->
          let open AdtData in
          let adt_id_cpn = adt_id_get adt_data_cpn in
          let adt_def_path =
            translate_adt_def_id (D.decode_adt_def_id adt_id_cpn)
          in
          let adt_name = TrName.translate_def_path adt_def_path in
          let adt_kind =
            match AdtKindRd.get (adt_kind_get adt_data_cpn) with
            | StructKind -> Mir.Struct
            | EnumKind -> Mir.Enum
            | UnionKind -> Mir.Union
          in
          let variant_idx_cpn = variant_idx_get adt_data_cpn in
          let variant_name = variant_id_get adt_data_cpn in
          let substs_cpn = gen_args_get_list adt_data_cpn in
          let fields = fields_get_list adt_data_cpn |> List.map D.decode_aggregate_kind_adt_data_field_info in
          Ok Mir.(AggKindAdt { adt_kind; adt_name; variant_name; fields })
      | Closure closure_data_cpn ->
          let def_id = VfMirRd.AggregateKind.ClosureData.closure_id_get closure_data_cpn in
          let substs = List.map D.decode_generic_arg (VfMirRd.AggregateKind.ClosureData.gen_args_get_list closure_data_cpn) in
          let* { Mir.vf_ty } = translate_decoded_ty { kind = Closure { def_id; substs } } loc in
          Ok (Mir.AggKindClosure vf_ty)
      | Coroutine -> failwith "Todo: AggregateKind::Coroutine"
      | CoroutineClosure -> failwith "Todo: AggregateKind::CoroutineClosure"
      | RawPtr -> failwith "Todo: AggregateKind::RawPtr"
      | Undefined _ -> Error (`TrAggregateKind "Unknown AggregateKind")

    (* Soundness (G225): `P = []` writes no elements, but P has to be aligned. This checks just that. (A read of P would
       also ask that P is not null (G253), which Rust does not for a write of no bytes.) *)
    let write_empty_array (loc : Ast.loc) (lhs_place : Ast.expr) =
      [ Ast.ExprStmt (CallExpr (loc, "#rust_write_empty_array", [], [], [ LitPat lhs_place ], Static)) ]

    let translate_aggregate (agg_data_cpn : AggregateDataRd.t) (loc : Ast.loc) =
      let open AggregateDataRd in
      let operands_cpn = operands_get_list agg_data_cpn in
      let operands_cpn = List.map (fun op -> (op, loc)) operands_cpn in
      let* tmp_rvalue_binders, operand_exprs =
        translate_operands operands_cpn
      in
      let agg_kind_cpn = aggregate_kind_get agg_data_cpn in
      let* agg_kind = translate_aggregate_kind agg_kind_cpn loc in
      match agg_kind with
      | AggKindArray elem_ty ->
          let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
            if operand_exprs = [] then write_empty_array loc lhs_place else
            List.mapi
              (fun i operand_expr ->
                let open Ast in
                ExprStmt
                  (AssignExpr
                     ( loc,
                       ReadArray
                         ( loc,
                           Deref (loc, AddressOf (loc, lhs_place)) (* Puts an array parameter in memory *),
                           IntLit
                             ( loc,
                               Big_int.big_int_of_int i,
                               true,
                               false,
                               NoLSuffix ) ),
                       (if lhs_place_is_mutable then Mutation
                        else Initialization),
                       operand_expr )))
              operand_exprs
          in
          Ok (`TrRvalueAggregate init_stmts_builder)
      | AggKindTuple ->
          let tuple_struct_name =
            TrTyTuple.make_tuple_type_name (List.length operands_cpn)
          in
          let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
            let field_init_stmts =
              List.mapi
                (fun i init_expr ->
                  let open Ast in
                  ExprStmt
                    (AssignExpr
                       ( loc,
                         Select (loc, lhs_place, string_of_int i),
                         (if lhs_place_is_mutable then Mutation
                          else Initialization),
                         init_expr )))
                operand_exprs
            in
            tmp_rvalue_binders @ field_init_stmts
          in
          Ok (`TrRvalueAggregate init_stmts_builder)
      | AggKindClosure closure_ty ->
          (* The captures are not modelled. The value of a verified closure, which has none, is the only one of its type;
             that of another closure is unknown. *)
          let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
            let value =
              match closure_ty with
              | Ast.StructTypeExpr (_, Some "std_closure_", _, _, _) -> Ast.CastExpr (loc, closure_ty, InitializerList (loc, []))
              | _ -> result_of_outcome loc (Ast.CallExpr (loc, "std_opaque_closure_value_", [ closure_ty ], [], [], Static))
            in
            tmp_rvalue_binders
            @ [
                Ast.ExprStmt
                  (AssignExpr (loc, lhs_place, (if lhs_place_is_mutable then Mutation else Initialization), value));
              ]
          in
          Ok (`TrRvalueAggregate init_stmts_builder)
      | AggKindAdt { adt_kind; adt_name; variant_name; fields } -> (
          match adt_kind with
          | Enum ->
              let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
                let arg_pats = List.map (fun e -> Ast.LitPat e) operand_exprs in
                let assignment =
                  Ast.ExprStmt
                    (AssignExpr
                       ( loc,
                         lhs_place,
                         (if lhs_place_is_mutable then Mutation
                          else Initialization),
                         CallExpr
                           ( loc,
                             adt_name ^ "::" ^ variant_name,
                             [],
                             [],
                             arg_pats,
                             Static ) ))
                in
                tmp_rvalue_binders @ [ assignment ]
              in
              Ok (`TrRvalueAggregate init_stmts_builder)
          | Union -> failwith "Todo: Unsupported Adt kind for aggregate"
          | Struct ->
              if List.length operands_cpn <> List.length fields then
                Error
                  (`TrAggregate
                    "The number of struct fields and initializing operands are \
                     different")
              else
                let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
                  let field_init_stmts =
                    List.concat_map
                      (fun (({name; is_zero_size}: D.aggregate_kind_adt_data_field_info), init_expr) ->
                        if is_zero_size then [] else [
                        let open Ast in
                        ExprStmt
                          (AssignExpr
                             ( loc,
                               Select (loc, lhs_place, name),
                               (if lhs_place_is_mutable then Mutation
                                else Initialization),
                               init_expr ))
                        ])
                      (List.combine fields operand_exprs)
                  in
                  tmp_rvalue_binders @ field_init_stmts
                in
                Ok (`TrRvalueAggregate init_stmts_builder))

    (* -track_raw_ref_mut (G235): `&mut E`, where E is a single value that is reached through a raw pointer. The permission for E moves to the
       new reference (create_ref_mut), and end_ref_mut gives it back. With -ignore_ref_creation, neither is done.
       -track_ref_mut (second trial): also if E is reached through a `&mut`, except if that `&mut` is only handed on (find_ref_mut_ends). *)
    let is_tracked_raw_ref_mut (ref_data_cpn : RvalueRd.RefData.t) =
      let open RvalueRd.RefData in
      let place_cpn = place_get ref_data_cpn in
      TranslatorArgs.track_raw_ref_mut
      && not TranslatorArgs.ignore_ref_creation
      && (match BorrowKind.get (bor_kind_get ref_data_cpn) with Mut -> true | _ -> false)
      && (place_through_raw_ptr_get ref_data_cpn
         || TranslatorArgs.track_ref_mut
            (* rustc doesn't allow `&mut` through a `&`, so a dereference that isn't of a raw pointer is of a `&mut`. *)
            && List.exists
                 (fun elem -> match PlaceElementRd.get elem with PlaceElementRd.Deref -> true | _ -> false)
                 (PlaceRd.projection_get_list place_cpn)
            && not (List.mem (LocalDeclIdRd.name_get (PlaceRd.local_get place_cpn)) !State.handed_on_refs)
            (* Approved by Tony 2026-12-07 23:30 (Ch18). `&mut []` is a borrow from a constant of rustc's own, an array of length 0. It has no bytes, so there is no permission to move,
               and a proof can't have a chunk for it. Only that borrow: see is_promoted_empty_array in the MIR exporter. *)
            && not (place_is_promoted_empty_array_get ref_data_cpn))
      &&
      match decode_ty (D.decode_ty (place_ty_get ref_data_cpn)) with
      | `Str | `Slice _ -> false
      | _ -> true

    (* -track_raw_ref_mut (G235): `&mut *p`, where p is a raw pointer to a slice. The permission for the elements moves to the new slice
       (create_slice_ref_mut), and only the proof ends it (end_slice_mut, end_ref_mut): find_ref_mut_ends doesn't look at slices. Not if the last
       dereference is of a reference, also if that one is reached through a raw pointer, and not for a part of `*p`. *)
    let is_tracked_raw_slice_ref_mut (ref_data_cpn : RvalueRd.RefData.t) =
      let open RvalueRd.RefData in
      let place_cpn = place_get ref_data_cpn in
      TranslatorArgs.track_raw_ref_mut
      && not TranslatorArgs.ignore_ref_creation
      && (match BorrowKind.get (bor_kind_get ref_data_cpn) with Mut -> true | _ -> false)
      && (match VfMirRd.PlaceKind.get (PlaceRd.kind_get place_cpn) with Other -> true | _ -> false)
      && (match List.rev (PlaceRd.projection_get_list place_cpn) with
         | last :: _ -> ( match PlaceElementRd.get last with PlaceElementRd.Deref -> true | _ -> false)
         | [] -> false)
      && match decode_ty (D.decode_ty (place_ty_get ref_data_cpn)) with `Slice _ -> true | _ -> false

    (* Whether a value of this type could hold the reference that was passed to the call that returned it, or a pointer made from it. Only used to choose
       where to insert an end. "No" only for types without a lifetime, a pointer or a type parameter. The fields of a struct or enum are not looked at,
       so for those the answer is "yes", except for the two that hold nothing but their type arguments. *)
    let rec ty_may_hold_ref ({ kind } : D.ty) =
      match kind with
      | Bool | Int _ | UInt _ | Char | Float _ | Never -> false
      | Adt { id = { name = "std::option::Option" | "core::option::Option" | "std::result::Result" | "core::result::Result" }; substs } ->
          List.exists
            (fun (arg : D.generic_arg) -> match arg.kind with Type ty -> ty_may_hold_ref ty | Lifetime _ -> true | Const _ -> false)
            substs
      | Array { elem_ty } -> ty_may_hold_ref elem_ty
      | Tuple tys -> List.exists ty_may_hold_ref tys
      | _ -> true

    (* Where to call end_ref_mut for the proof: (local that goes out of scope, local that holds the tracked reference). A tracked
       reference is followed through the locals that it is moved or reborrowed into: in MIR, `let r = &mut *p;` is a tracked borrow into a temporary
       and a reborrow of that into r, and the temporary goes out of scope at once. If each of them has one assignment and no other use, and the last
       one is only used in place (`*r` is read or written), then the reference ends where the last one goes out of scope. With -track_ref_mut, the last
       one may also be borrowed from, if those references end too, or passed to a call whose result cannot hold it. In all other cases the proof has to
       end the reference.
       That part of this search need not be complete or right: end_ref_mut is an ordinary lemma call, which is checked.

       It also sets State.handed_on_refs, and THAT has to be right: a reborrow from one of these is not tracked. A `&mut` r is only handed on if its only
       assignment is `r = &mut ...`, the next statement of the same basic block is `s = &mut *r` (or of a part of *r), and r has no other use. So no memory
       is accessed between the two, and only s is used after that. Locals may go out of scope between the two, but only ones whose address is never taken:
       r can't point to those. (It is not enough that the borrow is the only use of r: r can be moved from a variable
       that a raw pointer was made from, or ghost code can end r and the memory be written before the borrow. See round 68's whole_moved.rs and
       whole_ended.rs.) *)
    let find_ref_mut_ends (local_decls_cpn : LocalDeclRd.t list) (bblocks_cpn : BasicBlockRd.t list) : (string * string) list =
      let uses = Hashtbl.create 100 in
      let assignments = Hashtbl.create 100 in
      let refs = ref [] in
      let dead = ref [] in
      (* The local that the statement before this one assigned a `&mut` to, and the locals that went out of scope since *)
      let just_borrowed = ref None in
      let borrowed_from_at_once = ref [] in
      let address_taken = ref [] in
      let local_of place = LocalDeclIdRd.name_get (PlaceRd.local_get place) in
      let elems_of place = List.map PlaceElementRd.get (PlaceRd.projection_get_list place) in
      let is_deref elem = match elem with PlaceElementRd.Deref -> true | _ -> false in
      let add_use place use = Hashtbl.add uses (local_of place) use in
      let take_address place = if not (List.exists is_deref (elems_of place)) then address_taken := local_of place :: !address_taken in
      let access place =
        (* The index in `a[i]` is an integer, so it doesn't matter here *)
        match elems_of place with
        | PlaceElementRd.Deref :: _ -> add_use place `InPlace
        | _ -> add_use place `Other
      in
      let assign place =
        match elems_of place with
        | [] -> Hashtbl.add assignments (local_of place) ()
        | _ -> access place
      in
      let operand operand_cpn =
        match OperandRd.get operand_cpn with
        | Copy place | Move place -> access place
        | _ -> ()
      in
      let rvalue rvalue_cpn =
        let open RvalueRd in
        match get rvalue_cpn with
        | Use operand_cpn -> operand operand_cpn
        | Repeat data -> operand (RepeatData.operand_get data)
        | Ref data -> add_use (RefData.place_get data) `Other
        | RawPtr data -> add_use (RawPtrData.place_get data) `Other
        | Cast data -> operand (CastData.operand_get data)
        | BinaryOp data ->
            operand (BinaryOpData.operandl_get data);
            operand (BinaryOpData.operandr_get data)
        | UnaryOp data -> operand (UnaryOpData.operand_get data)
        | Aggregate data -> List.iter operand (AggregateData.operands_get_list data)
        | Discriminant data -> access (DiscriminantData.place_get data)
        | ThreadLocalRef | Undefined _ -> ()
      in
      let statement statement_cpn =
        let before = !just_borrowed in
        (match StatementKindRd.get (StatementRd.kind_get statement_cpn) with
        | StorageLive _ | Nop -> ()
        | StorageDead local_cpn ->
            just_borrowed := Option.map (fun (local, gone) -> (local, LocalDeclIdRd.name_get local_cpn :: gone)) before
        | Assign data -> (
            just_borrowed := None;
            match RvalueRd.get (StatementKindRd.AssignData.rhs_rvalue_get data) with
            | Ref data -> take_address (RvalueRd.RefData.place_get data)
            | RawPtr data -> take_address (RvalueRd.RawPtrData.place_get data)
            | _ -> ())
        | _ -> just_borrowed := None);
        match StatementKindRd.get (StatementRd.kind_get statement_cpn) with
        | Assign data -> (
            let lhs = StatementKindRd.AssignData.lhs_place_get data in
            let rhs = StatementKindRd.AssignData.rhs_rvalue_get data in
            assign lhs;
            match (elems_of lhs, RvalueRd.get rhs) with
            | [], Ref data -> (
                let place = RvalueRd.RefData.place_get data in
                let borrow_kind = RvalueRd.RefData.BorrowKind.get (RvalueRd.RefData.bor_kind_get data) in
                let borrowed_from () =
                  (match before with
                  | Some (local, gone) when local = local_of place -> borrowed_from_at_once := (local, gone) :: !borrowed_from_at_once
                  | _ -> ());
                  add_use place (`BorrowedFrom (local_of lhs))
                in
                refs := (local_of lhs, data) :: !refs;
                (match borrow_kind with Mut -> just_borrowed := Some (local_of lhs, []) | _ -> ());
                match (borrow_kind, elems_of place) with
                | Mut, [ PlaceElementRd.Deref ] -> borrowed_from ()
                | Mut, PlaceElementRd.Deref :: elems when TranslatorArgs.track_ref_mut && not (List.exists is_deref elems) -> borrowed_from ()
                | _ -> rvalue rhs)
            | [], Use operand_cpn -> (
                match OperandRd.get operand_cpn with
                | Move place when elems_of place = [] -> add_use place (`MovedTo (local_of lhs))
                | _ -> rvalue rhs)
            | _ -> rvalue rhs)
        | StorageDead local_cpn -> dead := LocalDeclIdRd.name_get local_cpn :: !dead
        | Assume operand_cpn -> operand operand_cpn
        | _ -> ()
      in
      let may_hold_ref place =
        elems_of place <> []
        ||
        match List.find_opt (fun decl -> LocalDeclIdRd.name_get (LocalDeclRd.id_get decl) = local_of place) local_decls_cpn with
        | Some decl -> ty_may_hold_ref (D.decode_ty (LocalDeclRd.ty_get decl))
        | None -> true
      in
      let terminator terminator_cpn =
        let open TerminatorKindRd in
        match get (TerminatorRd.kind_get terminator_cpn) with
        | SwitchInt data -> operand (SwitchIntData.discr_get data)
        | Call data ->
            let destination = FnCallData.destination_get data in
            operand (FnCallData.func_get data);
            FnCallData.args_get_list data
            |> List.iter (fun arg ->
                   match OperandRd.get arg with
                   | Move place when TranslatorArgs.track_ref_mut && elems_of place = [] && not (may_hold_ref destination) ->
                       add_use place `PassedToCall
                   | _ -> operand arg);
            assign destination
        | Drop data ->
            take_address (DropData.place_get data);
            access (DropData.place_get data)
        | Assert data -> operand (AssertData.cond_get data)
        | _ -> ()
      in
      bblocks_cpn
      |> List.iter (fun bblock_cpn ->
             just_borrowed := None;
             List.iter statement (BasicBlockRd.statements_get_list bblock_cpn);
             terminator (BasicBlockRd.terminator_get bblock_cpn));
      (* Returning is a use of the return place, the first local. *)
      (match local_decls_cpn with
      | ret_place :: _ -> Hashtbl.add uses (LocalDeclIdRd.name_get (LocalDeclRd.id_get ret_place)) `Other
      | [] -> ());
      State.handed_on_refs :=
        if not TranslatorArgs.track_ref_mut then []
        else
          !borrowed_from_at_once
          |> List.filter_map (fun (local, gone) ->
                 if
                   List.length (Hashtbl.find_all uses local) = 1
                   && List.length (Hashtbl.find_all assignments local) = 1
                   && not (List.exists (fun local' -> List.mem local' !address_taken) gone)
                 then Some local
                 else None);
      let rec holder visited local =
        if List.mem local visited || List.length (Hashtbl.find_all assignments local) <> 1 then None
        else
          let ends use =
            match use with
            | `InPlace | `PassedToCall -> true
            | `MovedTo local' | `BorrowedFrom local' -> holder (local :: visited) local' <> None
            | `Other -> false
          in
          match Hashtbl.find_all uses local with
          | [ `MovedTo local' ] -> holder (local :: visited) local'
          (* Otherwise the new reference is tracked: it ends first, and then this one, where it goes out of scope itself *)
          | [ `BorrowedFrom local' ] when not TranslatorArgs.track_ref_mut || List.mem local !State.handed_on_refs -> holder (local :: visited) local'
          | uses when List.for_all (fun use -> use = `InPlace) uses && List.mem local !dead -> Some local
          | uses when TranslatorArgs.track_ref_mut && List.for_all ends uses && List.mem local !dead -> Some local
          | _ -> None
      in
      !refs
      |> List.filter (fun (_, data) -> is_tracked_raw_ref_mut data)
      |> List.filter_map (fun (local, _) -> Option.map (fun last -> (last, local)) (holder [] local))

    let translate_rvalue (rvalue_cpn : RvalueRd.t) (loc : Ast.loc) =
      let open RvalueRd in
      let tr_operand operand =
        match operand with
        | `TrOperandCopy expr
        | `TrOperandMove (expr, _ (*place_is_mutable*))
        | `TrTypedConstantScalar expr ->
            Ok (`TrRvalueExpr expr)
        | `TrTypedConstantRvalueBinderBuilder rvalue_binder_builder ->
            Ok (`TrRvalueRvalueBinderBuilder rvalue_binder_builder)
        | `TrUnitConstant -> Ok `TrRvalueUnitConstant
        | `TrTypedConstantFn _ ->
            Error (`TrRvalue "Invalid operand translation for Rvalue")
      in
      match get rvalue_cpn with
      | Use operand_cpn ->
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Use" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
          let* operand = translate_operand operand_cpn loc in
          tr_operand operand
      | Repeat repeat_data_cpn ->
          (* `[x; N]` with a literal length N: assign the (Copy) operand to each of the N elements, as for an
             array aggregate `[x, x, ..., x]`. *)
          let open RepeatData in
          let* count_expr = translate_ty_const (D.decode_ty_const (count_get repeat_data_cpn)) loc in
          let* count =
            match count_expr with
            | Ast.CastExpr (_, _, Ast.IntLit (_, n, _, _, _)) -> Ok (Big_int.int_of_big_int n)
            | Ast.IntLit (_, n, _, _, _) -> Ok (Big_int.int_of_big_int n)
            | _ ->
                Ast.static_error loc
                  "Array repeat expressions whose length is not a literal are not yet supported" None
          in
          let* tmp_rvalue_binders, operand_exprs =
            translate_operands [ (operand_get repeat_data_cpn, loc) ]
          in
          let operand_expr = List.hd operand_exprs in
          let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
            tmp_rvalue_binders
            @ (if count = 0 then write_empty_array loc lhs_place else [])
            @ List.init count (fun i ->
                  let open Ast in
                  ExprStmt
                    (AssignExpr
                       ( loc,
                         ReadArray
                           ( loc,
                             Deref (loc, AddressOf (loc, lhs_place)) (* Puts an array parameter in memory *),
                             IntLit
                               ( loc,
                                 Big_int.big_int_of_int i,
                                 true,
                                 false,
                                 NoLSuffix ) ),
                         (if lhs_place_is_mutable then Mutation
                          else Initialization),
                         operand_expr )))
          in
          Ok (`TrRvalueAggregate init_stmts_builder)
      | Ref ref_data_cpn ->
          let open RefData in
          let region_cpn = region_get ref_data_cpn in
          let bor_kind_cpn = bor_kind_get ref_data_cpn in
          let bor_kind = BorrowKind.get bor_kind_cpn in
          let place_cpn = place_get ref_data_cpn in
          let place_does_not_need_drop = place_does_not_need_drop_get ref_data_cpn in
          (* SOUNDNESS (G316): a closure that changes `*r` borrows r itself as if by `&mut r`, also if r is immutable. *)
          if bor_kind = Mut && place_in_labelled_immutable_local_get ref_data_cpn then
            Ast.static_error loc
              "A mutable borrow (by a closure) of an immutable variable with a ~mut label is not supported"
              None;
          let* place_expr, place_is_mutable = translate_place place_cpn loc in
          let (path, line, _), _ = Ast.lexed_loc loc in
          let is_tracked_slice = is_tracked_raw_slice_ref_mut ref_data_cpn in
          let is_tracked = is_tracked_slice || is_tracked_raw_ref_mut ref_data_cpn in
          let ignore_ref_creation =
            bor_kind = Mut && not is_tracked
            ||
            not is_tracked && not place_is_mutable && place_does_not_need_drop
            ||
            (* ignore &mut E for now, unless -track_raw_ref_mut *)
            if TranslatorArgs.ignore_ref_creation then true
            else
              let directives =
                Util.flatmap
                  (fun { Mir.span; raw } ->
                    if
                      raw = "ignore_ref_creation"
                      &&
                      let (path', line', _), _ = Ast.lexed_loc span in
                      path' = path && line' = line
                    then [ span ]
                    else [])
                  Args.body_tr_defs_ctx.directives
              in
              match directives with
              | directive_span :: _ ->
                  if not TranslatorArgs.allow_ignore_ref_creation then
                    Ast.static_error directive_span
                      "Ignoring reference creation is not allowed; specify \
                       -allow_ignore_ref_creation on the command line to allow"
                      None;
                  true
              | [] -> false
          in
          if ignore_ref_creation then
            Ok (`TrRvalueExpr (Ast.AddressOf (loc, place_expr)))
          else
            let place_ty =
              decode_ty (D.decode_ty (place_ty_get ref_data_cpn))
            in
            let is_implicit = is_implicit_get ref_data_cpn in
            let place_kind =
              VfMirRd.PlaceKind.get (VfMirRd.Place.kind_get place_cpn)
            in
            (*
            Printf.printf "ref creation at %s: place_ty=%s, bor_kind=%s, place_kind=%s, is_implicit=%b\n"
              (Ast.string_of_loc loc)
              (string_of_decoded_type place_ty)
              (match bor_kind with Mut -> "Mut" | Shared -> "Shared")
              (match place_kind with MutableRef -> "MutableRef" | SharedRef -> "SharedRef" | _ -> "Other")
              is_implicit;
            *)
            let fn_name =
              match (place_ty, bor_kind, place_kind, is_implicit) with
              | _ when is_tracked_slice -> "create_slice_ref_mut"
              | _ when is_tracked -> "create_ref_mut"
              | `Str, Shared, SharedRef, _ -> "reborrow_str_ref"
              | `Str, Shared, _, _ -> "create_str_ref"
              | `Slice _, Shared, SharedRef, _ -> "reborrow_slice_ref"
              | `Slice _, Shared, _, _ when only_for_slice_len_get ref_data_cpn ->
                  (slice_len_temp_pending := true; "create_slice_ref_for_len")
              | `Slice _, Shared, _, _ when place_through_raw_ptr_get ref_data_cpn && place_is_cell_struct_get ref_data_cpn ->
                  (* SOUNDNESS (G258): as for create_ref_cell_struct_raw below. *)
                  "create_slice_ref_cells_raw"
              | `Slice _, Shared, _, _ -> "create_slice_ref"
              | `Adt ("std::cell::UnsafeCell", _, _), Shared, _, _
                when place_through_raw_ptr_get ref_data_cpn ->
                  (* SOUNDNESS (G233): the memory can be gone. *)
                  "create_ref_UnsafeCell_raw"
              | `Adt ("std::cell::UnsafeCell", _, _), Shared, _, _ ->
                  "create_ref_UnsafeCell"
              | _, Shared, _, _ when place_through_raw_ptr_get ref_data_cpn && place_is_cell_struct_get ref_data_cpn ->
                  (* SOUNDNESS (G258): the memory can be gone, and ref_initialized does not show that it is there. *)
                  "create_ref_cell_struct_raw"
              | _, Mut, MutableRef, true -> "reborrow_ref_mut_implicit"
              | _, Mut, MutableRef, _ -> "reborrow_ref_mut"
              | _, Mut, _, _ -> "create_ref_mut"
              | _, Shared, SharedRef, true -> "reborrow_ref_implicit"
              | _, Shared, SharedRef, _ -> "reborrow_ref"
              | _, Shared, _, _ -> "create_ref"
            in
            let call fn_name =
              Ast.CallExpr
                ( loc,
                  fn_name,
                  [],
                  [],
                  [ LitPat (AddressOf (loc, place_expr)) ],
                  Static )
            in
            let with_outcome expr =
              if TranslatorArgs.ignore_unwind_paths then expr
              else
                Ast.CallExpr
                  (loc, "fn_outcome_result", [], [], [ LitPat expr ], Static)
            in
            let expr =
              match fn_name with
              | ("reborrow_ref" | "reborrow_ref_implicit")
                when not (place_is_cell_struct_get ref_data_cpn)
                     && (match place_expr with
                         | Ast.Deref (_, Ast.Var (_, x)) -> List.mem x !State.immutable_params
                         | _ -> false) ->
                  (* `&*r`, for a shared reference r, is the same operation as `&*(r as *const T)`, for which create_ref is the
                     rule. So if the proof has precreated a reference for the place (`precreate_ref(r)`), create_ref is used, as
                     for the raw pointer: it then needs ref_initialized of the new reference, not of r, which a proof cannot make
                     for a reference it receives (a parameter). Otherwise the reborrow rule is used, as before. Nothing new is
                     trusted: the verifier picks one of the two existing contracts (verify_expr.ml, #reborrow_ref_or_create_ref).
                     Not for a struct with an UnsafeCell (G258): through a raw pointer that is create_ref_cell_struct_raw, which
                     asks for more.
                     Only for r an immutable parameter (State.immutable_params). For a local r, it would also accept `&*r` where r
                     is the address of a local whose block has ended, since VeriFast keeps that local's memory (G247): the shape of
                     G339, which the reborrow rule refuses. *)
                  Ast.CallExpr
                    ( loc,
                      "#reborrow_ref_or_create_ref",
                      [],
                      [],
                      [ Ast.LitPat (Ast.AddressOf (loc, place_expr));
                        Ast.LitPat (with_outcome (call "create_ref"));
                        Ast.LitPat (with_outcome (call fn_name)) ],
                      Static )
              | "reborrow_slice_ref" | "reborrow_str_ref" ->
                  (* SOUNDNESS (reborrow-req). `&*x`, for a shared slice or str x: the elements have to be there. The verifier picks the
                     contract by what the proof holds (verify_expr.ml, #reborrow_unsized): a part of the memory; else, for a slice,
                     slice_alive or whole_slice (std/lib.rsspec), elems_or_empty, or the array_share of the elements; else the share.
                     Each of them is in aliasing.rsspec, rust_belt/aliasing.rsspec or std/lib.rsspec; this only picks one.
                     For a slice whose elements are or have UnsafeCells (placeIsCellStruct, from the exporter): only the memory. A share
                     of such a type need not keep any memory (G258), so the share forms (and slice_alive's and whole_slice's shared
                     cases) do not show that the elements are there. *)
                  let alts =
                    if fn_name = "reborrow_slice_ref" then
                      if place_is_cell_struct_get ref_data_cpn then
                        [ "reborrow_slice_ref"; "std::slice::reborrow_slice_ref_elems" ]
                      else
                        [ "reborrow_slice_ref"; "std::slice::reborrow_slice_ref_alive"; "std::slice::reborrow_slice_ref_whole";
                          "std::slice::reborrow_slice_ref_elems"; "reborrow_slice_ref_array_share"; "reborrow_slice_ref_shared" ]
                    else [ "reborrow_str_ref"; "reborrow_str_ref_shared" ]
                  in
                  Ast.CallExpr
                    ( loc,
                      "#reborrow_unsized",
                      [],
                      [],
                      Ast.LitPat (Ast.AddressOf (loc, place_expr))
                      :: List.map (fun f -> Ast.LitPat (with_outcome (call f))) alts,
                      Static )
              | _ -> with_outcome (call fn_name)
            in
            Ok (`TrRvalueExpr expr)
      | ThreadLocalRef ->
          Ast.static_error loc
            "Thread-local static references are not yet supported" None
      | RawPtr raw_ptr_data_cpn ->
          let open RawPtrData in
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "RawPtr_" @@ fun () ->
          let mut_cpn = mutability_get raw_ptr_data_cpn in
          let place_cpn = place_get raw_ptr_data_cpn in
          (* SOUNDNESS (G316): the label gives the proof all of the permission for the variable, but Rust does not allow
             changing it. A shared reference to it is tracked, so it cannot be used to change it; a raw pointer is not. *)
          if place_in_labelled_immutable_local_get raw_ptr_data_cpn then
            Ast.static_error loc
              "A raw borrow of an immutable variable with a ~mut label is not supported, unless the variable is an \
               UnsafeCell"
              None;
          let* place_expr, place_is_mutable =
            Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
            translate_place place_cpn loc
          in
          let expr = Ast.AddressOf (loc, place_expr) in
          Ok (`TrRvalueExpr expr)
      | Cast cast_data_cpn -> (
          let cast_data = D.decode_rvalue_cast_data cast_data_cpn in
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Cast" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
            Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer
              begin match cast_data.kind with
              | PointerExposeProvenance -> "PointerExposeProvenance"
              | PointerWithExposedProvenance -> "PointerWithExposedProvenance"
              | PointerCoercion | Unsize _ -> "PointerCoercion"
              | IntToInt -> "IntToInt"
              | FloatToInt -> "FloatToInt"
              | FloatToFloat -> "FloatToFloat"
              | IntToFloat -> "IntToFloat"
              | PtrToPtr -> "PtrToPtr"
              | FnPtrToPtr -> "FnPtrToPtr"
              | Transmute -> "Transmute"
              | Subtype -> "Subtype"
              end
          end;
          let open CastData in
          let operand_cpn = operand_get cast_data_cpn in
          let* operand =
            Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
            translate_operand operand_cpn loc
          in
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer begin fun () ->
            Rocq_writer.rocq_print_data TranslatorArgs.rocq_writer Vf_mir_rocq.rocq_print_ty
              cast_data.ty
          end;
          (* An unsizing coercion from a pointer or reference to an array `[T; N]` (literal N) to one to the slice `[T]`:
             the same address and provenance, with length N (`ptr_unsize_array` in bin/rust/prelude_core.rsspec). *)
          let pointee (t : D.ty) = match t.kind with
            | RawPtr { ty } -> Some ty
            | Ref { ty } -> Some ty
            | _ -> None
          in
          let array_len (t : D.ty) = match t.kind with
            | Array { elem_ty; size = { kind = Value { val_tree = Leaf { data } } } } -> Some (elem_ty, data)
            | _ -> None
          in
          let unsize_array =
            match pointee cast_data.operand_ty, pointee cast_data.ty with
            | Some src, Some { kind = Slice _ } -> array_len src
            | _ -> None
          in
          match cast_data with
          | { kind = Unsize types } ->
              begin match unsize_array, operand with
              | Some (elem_ty, len),
                (`TrOperandCopy expr | `TrOperandMove (expr, _)) ->
                  let* elem_ty_info = translate_decoded_ty elem_ty loc in
                  let len = IntAux.Uint128.to_big_int (DecoderAux.uint128_get len) in
                  Ok
                    (`TrRvalueExpr
                       (Ast.CallExpr
                          ( loc,
                            "ptr_unsize_array",
                            [ elem_ty_info.vf_ty ],
                            [],
                            [
                              LitPat (Ast.CastExpr (loc, Ast.ManifestTypeExpr (loc, Ast.InductiveType ("pointer", [])), expr));
                              LitPat (Ast.IntLit (loc, len, true, false, Ast.NoLSuffix));
                            ],
                            Static )))
              | _ ->
                  (* SOUNDNESS (G372): the coercion adds a length or a vtable to the pointer. A plain cast would not, so that two results would have the
                     same one, whatever they were made from. The verifier reports an error if it gets here. *)
                  Ok (`TrRvalueExpr (Ast.CallExpr (loc, "#verifast_unsupported_unsizing", [], [], [ LitPat (Ast.StringLit (loc, types)) ], Static)))
              end
          | {operand=Copy {local; projection=[BoxAsNonNull _]}} ->
            let id = translate_local_decl_id_ local.name in
            let e =
              ( Ast.CallExpr
                ( loc,
                  "std::boxed::Box::<T, A>::as_mut_ptr",
                  [],
                  [],
                  [ LitPat (AddressOf (loc, Var (loc, id))) ],
                  Static ))
            in
            Ok (`TrRvalueExpr e)
          | { transmute_validity = Unknown } ->
              (* SOUNDNESS (G259). The verifier reports an error if it gets here. *)
              Ok (`TrRvalueExpr (Ast.CallExpr (loc, "#verifast_unchecked_transmute", [], [], [], Static)))
          | _ ->
          (* `transmute::<*const T, NonNull<T>>(p)` (and `*mut T`): NonNull<T> is `repr(transparent)` over `*const T`, and
             null is its only invalid value. So the result is NonNull::new_unchecked(p), and producing it is undefined
             behavior exactly if p is null, which is new_unchecked's precondition. *)
          let transmute_to_nonnull =
            match cast_data.kind, cast_data.operand_ty.kind, cast_data.ty.kind with
            | Transmute, RawPtr { ty = pointee_ty },
              Adt { id = { name = "std::ptr::NonNull" | "core::ptr::NonNull" }; substs = [ { kind = Type arg_ty } ] }
              when decode_ty pointee_ty = decode_ty arg_ty -> Some arg_ty
            | _ -> None
          in
          match transmute_to_nonnull, operand with
          | Some arg_ty, (`TrOperandCopy expr | `TrOperandMove (expr, _)) ->
              let* arg_ty_info = translate_decoded_ty arg_ty loc in
              let expr =
                Ast.CallExpr
                  ( loc,
                    "std::ptr::NonNull::<T>::new_unchecked",
                    [ arg_ty_info.vf_ty ],
                    [],
                    [ LitPat expr ],
                    Static )
              in
              let expr =
                if TranslatorArgs.ignore_unwind_paths then expr
                else
                  Ast.CallExpr
                    (loc, "fn_outcome_result", [], [], [ LitPat expr ], Static)
              in
              Ok (`TrRvalueExpr expr)
          | _ ->
          let* ty_info = translate_decoded_ty cast_data.ty loc in
          let ty = ty_info.vf_ty in
          match operand with
          | `TrOperandCopy expr
          | `TrOperandMove (expr, _ (*place_is_mutable*))
          | `TrTypedConstantScalar expr ->
              let expr =
                let checked spec_fn = result_of_outcome loc (Ast.CallExpr (loc, spec_fn, [], [], [ LitPat expr ], Static)) in
                match cast_data.transmute_validity with
                | IfUnicodeScalarValue -> checked "std_transmute_u32_to_char_"
                | IfNotNull -> checked "std_transmute_ptr_to_fn_ptr_"
                | _ -> expr
              in
              let cast_expr = Ast.CastExpr (loc, ty, expr) in
              (* Rust's `as` between integer types never fails: it wraps (truncates, sign- or
                 zero-extends, reinterprets), so it is marked truncating rather than checked.
                 The type checker drops the mark when the source is not an integer (e.g. bool)
                 or the cast is a definite upcast. *)
              let cast_expr =
                match cast_data.kind with
                | IntToInt -> Ast.TruncatingExpr (loc, cast_expr)
                | _ -> cast_expr
              in
              Ok (`TrRvalueExpr cast_expr)
          | `TrTypedConstantRvalueBinderBuilder rvalue_binder_builder ->
              failwith "Todo: Rvalue::Cast"
              (*Todo @Nima: We need a better design (refactor) for passing different results of operand translation*)
          | `TrTypedConstantFn fn_def_ty_cpn ->
              let fn_name = fn_def_ty_cpn.id.name in
              (* The prefix keeps a local variable with the same name from being taken for the fn. *)
              let fn_item = Ast.Var (loc, Verifast0.rust_fn_item_prefix ^ fn_name) in
              let is_lifetime (arg : D.generic_arg) = match arg.kind with Lifetime _ -> true | Type _ | Const _ -> false in
              if List.for_all is_lifetime fn_def_ty_cpn.substs then
                Ok (`TrRvalueExpr (Ast.CastExpr (loc, ty, fn_item)))
              else
                (* SOUNDNESS (G371): the instances of a generic fn have different addresses, and even one instance can have more than one. So the
                   address is unknown, each time. Nothing else is lost: fn pointer chunks are not supported for generic fns. *)
                let unknown =
                  result_of_outcome loc
                    (Ast.CallExpr (loc, "std::verifast::unevaluated_constant", [ ty ], [], [], Static))
                in
                Ok (`TrRvalueExpr (Ast.CallExpr (loc, Verifast0.rust_fn_instance_address, [], [], [ LitPat fn_item; LitPat unknown ], Static))))
      | BinaryOp bin_op_data_cpn
        when with_overflow_bin_op (BinaryOpDataRd.operator_get bin_op_data_cpn) <> None ->
          (* ch16 G-A. `P = AddWithOverflow(a, b)` (also Sub, Mul), in a fn with `#[rustc_inherit_overflow_checks]`: P is the pair
             (`a + b` wrapped to the type, whether `a + b` is outside the type). The verifier evaluates the two markers
             (`#overflowing_result`, `#overflowing_flag`; see verifast1.ml) without an overflow check: the overflow `Assert`
             that follows decides what an overflow does (a panic, or nothing in a build without overflow checks). *)
          let open BinaryOpDataRd in
          let operator = Option.get (with_overflow_bin_op (operator_get bin_op_data_cpn)) in
          let* tmp_rvalue_binders, [ exprl; exprr ] =
            translate_operands [ (operandl_get bin_op_data_cpn, loc); (operandr_get bin_op_data_cpn, loc) ]
          in
          let marker name = Ast.CallExpr (loc, name, [], [], [ LitPat (Ast.Operation (loc, operator, [ exprl; exprr ])) ], Static) in
          let init_stmts_builder (lhs_place, lhs_place_is_mutable) =
            tmp_rvalue_binders
            @ List.mapi
                (fun i value ->
                  Ast.ExprStmt
                    (AssignExpr
                       ( loc,
                         Select (loc, lhs_place, string_of_int i),
                         (if lhs_place_is_mutable then Mutation else Initialization),
                         value )))
                [ marker "#overflowing_result"; marker "#overflowing_flag" ]
          in
          Ok (`TrRvalueAggregate init_stmts_builder)
      | BinaryOp bin_op_data_cpn ->
          let* operator, operandl, operandr =
            translate_binary_operation bin_op_data_cpn loc
          in
          let* operandl = tr_operand operandl in
          let* operandr = tr_operand operandr in
          Ok (`TrRvalueBinaryOp (operator, operandl, operandr))
      | UnaryOp un_op_data_cpn
        when (match UnOpRd.get (UnaryOpDataRd.operator_get un_op_data_cpn) with
              | PtrMetadata -> true
              | _ -> false) ->
          (* `PtrMetadata(p)`: the length of a slice or str pointer/reference, as `p.len()`.
             For other unsized pointees (e.g. trait objects) the result type of ptr_len (usize)
             does not match the destination's type, so the program is rejected by the type checker. *)
          let operand_cpn = UnaryOpDataRd.operand_get un_op_data_cpn in
          let* operand = translate_operand operand_cpn loc in
          let* operand = tr_operand operand in
          begin match operand with
          | `TrRvalueExpr e ->
            Ok (`TrRvalueExpr (Ast.CallExpr (loc, "ptr_len", [], [], [ LitPat e ], Static)))
          | _ -> Ast.static_error loc "PtrMetadata: unsupported operand" None
          end
      | UnaryOp un_op_data_cpn ->
          let* operator, operand =
            translate_unary_operation un_op_data_cpn loc
          in
          let* operand = tr_operand operand in
          Ok (`TrRvalueUnaryOp (operator, operand))
      | Aggregate agg_data_cpn -> translate_aggregate agg_data_cpn loc
      | Discriminant discriminant_data_cpn ->
          let place_cpn = DiscriminantData.place_get discriminant_data_cpn in
          let* place_expr, place_is_mutable = translate_place place_cpn loc in
          let (discriminant_ty: D.ty), size =
            match DiscriminantData.discriminant_ty_get discriminant_data_cpn |> D.decode_integer_type with
              Signed intTy ->
              {kind=Int intTy},
              begin match intTy with
                I8 -> 1
              | I16 -> 2
              | I32 -> 4
              | I64 -> 8
              | I128 -> 16
              | ISize -> let Some {ptr_width} = TranslatorArgs.data_model_opt in 1 lsl ptr_width
              end
            | Unsigned uintTy ->
              {kind=UInt uintTy},
              begin match uintTy with
                U8 -> 1
              | U16 -> 2
              | U32 -> 4
              | U64 -> 8
              | U128 -> 16
              | USize -> let Some {ptr_width} = TranslatorArgs.data_model_opt in 1 lsl ptr_width
              end
          in
          let* discriminant_ty = translate_decoded_ty discriminant_ty loc in
          let* discriminant_values =
            DiscriminantData.discriminant_values_get_list discriminant_data_cpn
            |> List.map D.decode_uint128
            |> ListAux.try_map (fun data -> translate_scalar_int {data; size} discriminant_ty.vf_ty loc)
          in
          Ok
            (`TrRvalueExpr
              (Ast.CallExpr
                 ( loc,
                   "#inductive_discriminant",
                   [discriminant_ty.vf_ty],
                   [],
                   List.map (fun v -> Ast.LitPat v) (place_expr :: discriminant_values),
                   Static )))
      | Undefined _ -> Error (`TrRvalue "Unknown Rvalue kind")

    let translate_statement_kind (statement_kind_cpn : StatementKindRd.t)
        (loc : Ast.loc) =
      let open StatementKindRd in
      match get statement_kind_cpn with
      | Assign assign_data_cpn -> (
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "Assign" @@ fun () ->
          let lhs_place_cpn = AssignData.lhs_place_get assign_data_cpn in
          let* lhs_place, lhs_place_is_mutable =
            Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
            translate_place lhs_place_cpn loc
          in
          let rhs_rvalue_cpn = AssignData.rhs_rvalue_get assign_data_cpn in
          let* rhs_rvalue =
            Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
            translate_rvalue rhs_rvalue_cpn loc
          in
          match rhs_rvalue with
          | `TrRvalueExpr rhs_expr ->
              let assign_stmt =
                Ast.ExprStmt
                  (Ast.AssignExpr
                     ( loc,
                       lhs_place,
                       (if lhs_place_is_mutable then Mutation
                        else Initialization),
                       rhs_expr ))
              in
              Ok [ assign_stmt ]
          | `TrRvalueUnitConstant -> Ok []
          | `TrRvalueRvalueBinderBuilder rvalue_binder_builder ->
              (* Todo @Nima: Is this correct to use `loc` for subparts of the block that represents the assignment statement *)
              let tmp_var_name = TrName.make_tmp_var_name "" in
              let rvalue_binder_stmt = rvalue_binder_builder tmp_var_name in
              let assign_stmt =
                Ast.ExprStmt
                  (Ast.AssignExpr
                     ( loc,
                       lhs_place,
                       (if lhs_place_is_mutable then Mutation
                        else Initialization),
                       Ast.Var (loc, tmp_var_name) ))
              in
              let block_stmt =
                Ast.BlockStmt
                  ( loc,
                    (*decl list*) [],
                    [ rvalue_binder_stmt; assign_stmt ],
                    loc,
                    ref [] )
              in
              Ok [ block_stmt ]
          | `TrRvalueUnaryOp (operator, operand) -> (
              let rvalue_binder_stmts, expr =
                match operand with
                | `TrRvalueExpr expr -> ([], expr)
                | `TrRvalueRvalueBinderBuilder rvalue_binder_builder ->
                    let tmp_var_name = TrName.make_tmp_var_name "operand" in
                    let rvalue_binder_stmt =
                      rvalue_binder_builder tmp_var_name
                    in
                    ([ rvalue_binder_stmt ], Ast.Var (loc, tmp_var_name))
              in
              let assign_stmt =
                Ast.ExprStmt
                  (Ast.AssignExpr
                     ( loc,
                       lhs_place,
                       (if lhs_place_is_mutable then Mutation
                        else Initialization),
                       match operator with
                       | Ast.Sub ->
                           (* `0 - expr`, with 0 of the operand's type (see verifast1.ml) *)
                           let e = Ast.CallExpr (loc, "#rust_neg", [], [], [ LitPat expr ], Static) in
                           if TranslatorArgs.wrapping_arithmetic then TruncatingExpr (loc, e) else e
                       | _ -> Ast.Operation (loc, operator, [ expr ]) ))
              in
              match rvalue_binder_stmts with
              | [] -> Ok [ assign_stmt ]
              | _ ->
                  let block_stmt =
                    Ast.BlockStmt
                      ( loc,
                        (*decl list*) [],
                        rvalue_binder_stmts @ [ assign_stmt ],
                        loc,
                        ref [] )
                  in
                  Ok [ block_stmt ])
          | `TrRvalueBinaryOp (operator, operandl, operandr) -> (
              let rvalue_binder_stmts, exprl, exprr =
                match (operandl, operandr) with
                | `TrRvalueExpr exprl, `TrRvalueExpr exprr -> ([], exprl, exprr)
                | ( `TrRvalueExpr exprl,
                    `TrRvalueRvalueBinderBuilder rvalue_binder_builderr ) ->
                    let tmp_var_name = TrName.make_tmp_var_name "right" in
                    let rvalue_binder_stmt =
                      rvalue_binder_builderr tmp_var_name
                    in
                    ([ rvalue_binder_stmt ], exprl, Ast.Var (loc, tmp_var_name))
                | ( `TrRvalueRvalueBinderBuilder rvalue_binder_builderl,
                    `TrRvalueExpr exprr ) ->
                    let tmp_var_name = TrName.make_tmp_var_name "left" in
                    let rvalue_binder_stmt =
                      rvalue_binder_builderl tmp_var_name
                    in
                    ([ rvalue_binder_stmt ], Ast.Var (loc, tmp_var_name), exprr)
                | ( `TrRvalueRvalueBinderBuilder rvalue_binder_builderl,
                    `TrRvalueRvalueBinderBuilder rvalue_binder_builderr ) ->
                    let tmp_vl, tmp_vr =
                      ( TrName.make_tmp_var_name "left",
                        TrName.make_tmp_var_name "right" )
                    in
                    let rvbl, rvbr =
                      ( rvalue_binder_builderl tmp_vl,
                        rvalue_binder_builderr tmp_vr )
                    in
                    ( [ rvbl; rvbr ],
                      Ast.Var (loc, tmp_vl),
                      Ast.Var (loc, tmp_vr) )
              in
              let assign_stmt =
                Ast.ExprStmt
                  (Ast.AssignExpr
                     ( loc,
                       lhs_place,
                       (if lhs_place_is_mutable then Mutation
                        else Initialization),
                       let e = Ast.Operation (loc, operator, [ exprl; exprr ]) in
                       match operator with
                       (* Rust's `<<` drops the bits shifted out (it does
                          not overflow), so the result is truncated to the
                          type. Both shifts still require the shift amount
                          to be less than the bit width (rustc checks this
                          as overflow; MIR's Shl/Shr would mask it). *)
                       | Ast.ShiftLeft -> Ast.TruncatingExpr (loc, e)
                       (* -wrapping_arithmetic: MIR's Add, Sub, Mul, Shl and Shr wrap around (or mask the shift
                          amount). A build with overflow checks panics instead: see -ignore_unwind_paths in rust_fe.ml. The Unchecked
                          operators are UB on overflow and keep their checks. *)
                       | Ast.Add | Sub | Mul | ShiftRight when TranslatorArgs.wrapping_arithmetic -> Ast.TruncatingExpr (loc, e)
                       | _ -> e ))
              in
              match rvalue_binder_stmts with
              | [] -> Ok [ assign_stmt ]
              | _ ->
                  let block_stmt =
                    Ast.BlockStmt
                      ( loc,
                        (*decl list*) [],
                        rvalue_binder_stmts @ [ assign_stmt ],
                        loc,
                        ref [] )
                  in
                  Ok [ block_stmt ])
          | `TrRvalueAggregate init_stmts_builder ->
              Ok (init_stmts_builder (lhs_place, lhs_place_is_mutable)))
      | SetDiscriminant -> failwith "TODO: StatementKind::SetDiscriminant"
      | StorageLive local ->
          let local = translate_local_decl_id local in
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "StorageLive" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
          Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer local;
          if not (List.mem local !State.storage_live_locals) then State.storage_live_locals := local :: !State.storage_live_locals;
          storage_stmts "#storage_live" local loc
      | StorageDead local_cpn -> (
          let local = translate_local_decl_id local_cpn in
          Rocq_writer.rocq_print_application TranslatorArgs.rocq_writer "StorageDead" @@ fun () ->
          Rocq_writer.rocq_print_argument TranslatorArgs.rocq_writer @@ fun () ->
          Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer local;
          (* The list has the last reference first, and that one has to end first. These ghost commands run before the local's memory is
             taken (see storage_dying in verifast.ml). *)
          let* ends =
            List.filter (fun (last, _) -> last = LocalDeclIdRd.name_get local_cpn) !State.raw_ref_mut_ends
            |> ListAux.try_map (fun (_, holder) ->
                   (* No type is written here. rustc erases the lifetimes in MIR's types, so a type written here could not name them. VeriFast takes the
                      type, lifetimes included, from the variable, as it did for create_ref_mut's result, which is in that variable. *)
                   let reference = Ast.Var (loc, translate_local_decl_id_ holder) in
                   Ok (Ast.PureStmt (loc, ExprStmt (CallExpr (loc, "end_ref_mut", [], [], [ LitPat reference ], Static)))))
          in
          let* storage = storage_stmts "#storage_dead" local loc in
          Ok (ends @ storage))
      | PlaceMention _ -> failwith "TODO: StatementKind::PlaceMention"
      | Assume operand_cpn ->
          let* operand = translate_operand operand_cpn loc in
          let expr =
            match operand with
            | `TrOperandCopy e
            | `TrOperandMove (e, _ (*place_is_mutable*)) -> e
            | _ ->
                failwith "TODO: StatementKind::Assume"
          in
          let assert_unchecked_call =
            Ast.ExprStmt
              (Ast.CallExpr
                 ( loc,
                   "std::hint::assert_unchecked",
                   [],
                   [],
                   [ LitPat expr ],
                   Static ))
          in
          Ok [ assert_unchecked_call ]
      | Nop ->
          Rocq_writer.rocq_print_ident TranslatorArgs.rocq_writer "Nop";
          Ok []
      | Undefined _ -> Error (`TrStatementKind "Unknown StatementKind")

    (* See `State.closure_shared_scalar_params`. For each such parameter x that the assignment's translation reads as `*x`:
         { let f = open_frac_borrow('r, T_fbc(_t, x), _q_r); open [f]T_fbc(_t, x)();
           <assignment>
           close [f]T_fbc(_t, x)(); close_frac_borrow(f, T_fbc(_t, x)); }
       Nothing here is assumed: the steps are checked like ghost code that the user wrote. *)
    let wrap_closure_shared_reads (loc : Ast.loc) (stmts : Ast.stmt list) =
      let reads x =
        let found = ref false in
        let check_expr e =
          try Ast.expr_iter (function Ast.Deref (_, Ast.Var (_, y)) when y = x -> found := true | _ -> ()) e
          with _ -> ()
        in
        let rec check_stmt (s : Ast.stmt) =
          match s with
          | ExprStmt e -> check_expr e
          | DeclStmt (_, ds) -> List.iter (fun (_, _, _, init, _) -> Option.iter check_expr init) ds
          | BlockStmt (_, _, ss, _, _) -> List.iter check_stmt ss
          | _ -> ()
        in
        List.iter check_stmt stmts;
        !found
      in
      List.fold_left
        (fun stmts (x, lft, fbc) ->
          if not (reads x) then stmts
          else
            let open Ast in
            let f = "closure_shared_read_frac#" ^ x in
            let fbc_args = [ LitPat (Var (loc, "_t")); LitPat (Var (loc, x)) ] in
            let fbc_call = CallExpr (loc, fbc, [], [], fbc_args, Static) in
            let call g args = ExprStmt (CallExpr (loc, g, [], [], List.map (fun e -> LitPat e) args, Static)) in
            let open_frac =
              DeclStmt
                ( loc,
                  [
                    ( loc,
                      None,
                      f,
                      Some
                        (CallExpr
                           ( loc,
                             "open_frac_borrow",
                             [],
                             [],
                             [
                               LitPat (Rust_parser.expr_of_lft_param loc ("'" ^ lft));
                               LitPat fbc_call;
                               LitPat (Var (loc, "_q_" ^ lft));
                             ],
                             Static )),
                      (ref false, ref None) );
                  ] )
            in
            let pre =
              [ PureStmt (loc, open_frac); PureStmt (loc, Open (loc, None, fbc, [], fbc_args, [], Some (LitPat (Var (loc, f))))) ]
            in
            let post =
              [
                PureStmt (loc, Close (loc, None, fbc, [], fbc_args, [], Some (LitPat (Var (loc, f)))));
                PureStmt (loc, call "close_frac_borrow" [ Var (loc, f); fbc_call ]);
              ]
            in
            [ BlockStmt (loc, [], pre @ stmts @ post, loc, ref []) ])
        stmts !State.closure_shared_scalar_params

    let translate_statement (statement_cpn : StatementRd.t) =
      let open StatementRd in
      let src_info_cpn = source_info_get statement_cpn in
      let* { Mir.span = loc; Mir.scope } = translate_source_info src_info_cpn in
      (* Todo @Nima: The following `loc` substitution is due to deal with statements with their location equal to the whole body of the function.
         They prevent us from embedding ghost statements into the MIR statements. The ghost embedding approach should be changed.
         After that this `loc` changing and the `body_imp_loc` in the State are not necessary anymore. *)
      let loc =
        if loc = State.body_imp_loc then
          let spos, _ = Ast.lexed_loc State.body_imp_loc in
          Ast.Lexed (spos, spos)
        else loc
      in
      let kind_cpn = kind_get statement_cpn in
      let* stmts = translate_statement_kind kind_cpn loc in
      match StatementKindRd.get kind_cpn with
      | Assign _ -> Ok (wrap_closure_shared_reads loc stmts)
      | _ -> Ok stmts

    let translate_basic_block (ret_place_id : string)
        (bblock_cpn : BasicBlockRd.t) =
      let open BasicBlockRd in
      let id_cpn = id_get bblock_cpn in
      let id = translate_basic_block_id id_cpn in
      if is_cleanup_get bblock_cpn && TranslatorArgs.ignore_unwind_paths then
        (* Todo @Nima: For now we are ignoring cleanup basic-blocks *)
        Ok None
      else
        Rocq_writer.rocq_print_big_list_element TranslatorArgs.rocq_writer @@ fun () ->
        Rocq_writer.rocq_print_tuple TranslatorArgs.rocq_writer @@ fun () ->
        Rocq_writer.rocq_print_tuple_element TranslatorArgs.rocq_writer begin fun () ->
          Rocq_writer.rocq_print_string_literal TranslatorArgs.rocq_writer id
        end;
        Rocq_writer.rocq_print_tuple_element TranslatorArgs.rocq_writer @@ fun () ->
        Rocq_writer.rocq_print_big_record TranslatorArgs.rocq_writer @@ fun () ->
        let statements_cpn = statements_get_list bblock_cpn in
        slice_len_temp_pending := false;
        let* statements =
          Rocq_writer.rocq_print_big_record_field TranslatorArgs.rocq_writer "statements" @@ fun () ->
            Rocq_writer.rocq_print_big_list TranslatorArgs.rocq_writer @@ fun () ->
              statements_cpn |> ListAux.try_map @@ fun statement_cpn ->
                Rocq_writer.rocq_print_big_list_element TranslatorArgs.rocq_writer @@ fun () ->
                  translate_statement statement_cpn
        in
        let statements = List.concat statements in
        let terminator_cpn = terminator_get bblock_cpn in
        let* terminator_stmts, terminator, successors =
          Rocq_writer.rocq_print_big_record_field TranslatorArgs.rocq_writer "terminator" @@ fun () ->
            translate_terminator ret_place_id terminator_cpn
        in
        slice_len_temp_pending := false;
        let bblock : Mir.basic_block =
          {
            id;
            statements;
            terminator_stmts;
            terminator;
            successors;
            external_predecessor_count = 0;
            internal_predecessor_count = 0;
            walk_state = NotSeen;
            is_block_head = false;
            parent = None;
            children = [];
          }
        in
        Ok (Some bblock)

    let find_blocks (bblocks : Mir.basic_block list) =
      let open Mir in
      let explicit_block_heads_table = Hashtbl.create 10 in
      let bblocks_table = Hashtbl.create 100 in
      let explicit_block_ends = ref [] in
      let loop_spec_blocks = ref [] in
      (* The loop spec statement of each loop spec block, by the id of the basic block it was found in *)
      let loop_spec_stmts = Hashtbl.create 10 in
      (* The successors of each basic block in the CFG, without the fictional successors added below *)
      let real_successors = Hashtbl.create 100 in
      bblocks
      |> List.iter (fun (bb : Mir.basic_block) ->
             match bb.terminator_stmts with
             | Ast.BlockStmt
                 ( Ast.Lexed (startPos, _),
                   [],
                   [PureStmt (_, SpecStmt (_, _, _, _)) as stmt],
                   Ast.Lexed (_, endPos),
                   _ )
               ::stmts
               ->
                 loop_spec_blocks := (startPos, endPos, bb.id)::!loop_spec_blocks;
                 Hashtbl.replace loop_spec_stmts bb.id stmt;
                 let fixed_bb =
                   {
                     bb with
                     terminator_stmts = stmt::stmts
                   }
                 in
                 Hashtbl.add bblocks_table bb.id fixed_bb
             | [
              Ast.BlockStmt
                ( l,
                  decls,
                  [
                    ExprStmt
                      (CallExpr
                        (_, "#ghost_decl_block_start", [], [], [], Static));
                  ],
                  closeBraceLoc,
                  _ );
             ] ->
                 let id =
                   Printf.sprintf "bh%d"
                     (Hashtbl.length explicit_block_heads_table)
                 in
                 let fixed_bb =
                   {
                     bb with
                     terminator_stmts = [];
                     terminator = GotoTerminator (l, id);
                     successors = [ id ];
                   }
                 in
                 let bh =
                   { bb with id; is_block_head = true; statements = [] }
                 in
                 Hashtbl.add bblocks_table bb.id fixed_bb;
                 Hashtbl.add bblocks_table id bh;
                 Hashtbl.add explicit_block_heads_table closeBraceLoc bh
             | [
              Ast.ExprStmt
                (CallExpr
                  (closeBraceLoc, "#ghost_decl_block_end", [], [], [], Static));
             ] ->
                 explicit_block_ends :=
                   (closeBraceLoc, bb.terminator, [], bb) :: !explicit_block_ends
             | stmts when
                 (match List.rev stmts with
                  | Ast.ExprStmt (CallExpr (_, "#ghost_decl_block_end", [], [], [], Static)) :: _ :: _ -> true
                  | _ -> false) ->
                 (* The end of a block with ghost decls after a tail expression (or the statement of a statement-scoped let_lft
                    that is an expression followed by a ghost command): the preprocessor tagged it with the ghost-tail method, so
                    the basic block ends with the assignment of the expression's value (see translate_fn_call), then the end.
                    The assignment is inside the block. *)
                 let (Ast.ExprStmt (CallExpr (closeBraceLoc, _, _, _, _, _)) :: rev_prefix) = List.rev stmts in
                 explicit_block_ends :=
                   (closeBraceLoc, bb.terminator, List.rev rev_prefix, bb) :: !explicit_block_ends
             | _ -> Hashtbl.add bblocks_table bb.id bb);
      let loop_spec_blocks = !loop_spec_blocks in
      !explicit_block_ends
      |> List.iter (fun (closeBraceLoc, gotoStmt, prefix_stmts, (bb : Mir.basic_block)) ->
             let head_bb =
               match Hashtbl.find_opt explicit_block_heads_table closeBraceLoc with
               | Some head_bb -> head_bb
               | None ->
                   (* Before, an uncaught Not_found. The preprocessor refuses the forms known to lead here (a let_lft after an
                      expression that ends with `}`), but if one is missed, this is an ordinary error. *)
                   Ast.static_error closeBraceLoc
                     "VeriFast cannot find the start of the block with ghost declarations (let_lft) that ends here. Put the let_lft at the start of a statement, or in a block of its own"
                     None
             in
             Hashtbl.add bblocks_table bb.id
               {
                 bb with
                 terminator_stmts = prefix_stmts;
                 terminator = gotoStmt;
                 successors = head_bb.id :: bb.successors;
               });
      let find_innermost_loop_spec_block l =
        match l with
        | Ast.Lexed (pos, _) ->
          let enclosing_loop_spec_blocks =
            loop_spec_blocks
            |> List.filter (fun (startPos, endPos, _) -> LocAux.loc0_contains_srcpos (startPos, endPos) pos)
          in
          begin match enclosing_loop_spec_blocks with
          | [] -> None
          | block::blocks ->
            let rec iter block blocks =
              match blocks with
              | [] -> block
              | block'::blocks' ->
                let ((_, line1, col1), e1, _) = block in
                let ((_, line2, col2), e2, _) = block' in
                if line1 < line2 || (line1 = line2 && col1 < col2) then
                  iter block' blocks'
                else
                  iter block blocks'
            in
            Some (iter block blocks)
          end
        | _ -> None
      in
      let process_bb_wrt_loop_spec_blocks (bb : basic_block) =
        (* 1. Split the basic block such that all statements and the terminator belong to the same innermost loop spec block
         * 2. Add the head of the innermost loop spec block as a (fictional) successor of the basic block
         *)
        if not (Hashtbl.mem real_successors bb.id) then
          Hashtbl.replace real_successors bb.id bb.successors;
        let terminator_loop_spec_block =
          match bb.terminator_stmts with
          | s::ss -> find_innermost_loop_spec_block (Ast.stmt_loc s)
          | _ -> None
        in
        (* The position of a StorageLive or StorageDead says nothing about the loop it is in: a local of the loop's body can
         * end on the way out of the loop. So these go with the statement that comes after them. *)
        let stmts =
          List.fold_right
            (fun s stmts ->
              let block =
                match s, stmts with
                | Ast.ExprStmt (CallExpr (_, ("#storage_live" | "#storage_dead"), _, _, _, _)), (block, _) :: _ -> block
                | Ast.ExprStmt (CallExpr (_, ("#storage_live" | "#storage_dead"), _, _, _, _)), [] -> terminator_loop_spec_block
                | _ -> find_innermost_loop_spec_block (Ast.stmt_loc s)
              in
              (block, s) :: stmts)
            bb.statements []
        in
        let rec iter bb stmts =
          match stmts with
            [] ->
            begin match terminator_loop_spec_block with
            | None -> ()
            | Some (_, _, loop_head_bb_id) ->
              bb.successors <- loop_head_bb_id :: bb.successors;
            end
          | (block, stmt)::stmts ->
            let stmts_in_block, stmts =
              let rec iter1 stmts_in_block stmts =
                match stmts with
                | (block', stmt')::stmts' when block = block' ->
                    iter1 (stmt'::stmts_in_block) stmts'
                | _ -> List.rev stmts_in_block, stmts
              in
              iter1 [stmt] stmts
            in
            if stmts = [] && block = terminator_loop_spec_block then
              iter bb stmts
            else
              let new_bb = 
                {
                  bb with
                  id = Printf.sprintf "%s_split%d"
                    bb.id (Hashtbl.length bblocks_table);
                  statements = List.map snd stmts;
                  external_predecessor_count = 0;
                  internal_predecessor_count = 0;
                  walk_state = NotSeen;
                  is_block_head = false;
                  parent = None;
                  children = [];
                }
              in
              Hashtbl.add bblocks_table new_bb.id new_bb;
              Hashtbl.replace real_successors new_bb.id
                (Hashtbl.find real_successors bb.id);
              Hashtbl.replace real_successors bb.id [ new_bb.id ];
              bb.statements <- stmts_in_block;
              bb.terminator_stmts <- [];
              bb.terminator <- GotoTerminator (Ast.stmt_loc stmt, new_bb.id);
              bb.successors <- [ new_bb.id ] @ begin match block with
                | None -> []
                | Some (_, _, loop_head_bb_id) -> [ loop_head_bb_id ]
              end;
              iter new_bb stmts
        in
        iter bb stmts
      in
      let entry_id = (List.hd bblocks).id in
      let toplevel_blocks = ref [] in
      let rec set_parent (bb : basic_block) k k' path =
        if k' = k then ()
        else
          let (bb' :: path) = path in
          match bb'.parent with
          | None ->
              (*Printf.printf "Setting %s.parent <- Some %s\n" bb'.id bb.id;*)
              bb'.parent <- Some bb;
              set_parent bb k (k' - 1) path
          | Some bb'' ->
              let (Walking (k'', path')) = bb''.walk_state in
              if k'' < k then (
                (*Printf.printf "Setting %s.parent <- Some %s\n" bb'.id bb.id;*)
                bb'.parent <- Some bb;
                set_parent bb k (k' - 1) path)
              else if k'' = k then ()
              else set_parent bb k k'' path'
      in
      let refuse_secondary_entry (head : basic_block) (bb : basic_block) path =
        let loc (bb : basic_block) =
          match (bb.statements @ bb.terminator_stmts, bb.terminator) with
          | s :: _, _ -> Ast.stmt_loc s
          | [], GotoTerminator (l, _) -> l
          | [], EncodedTerminator -> State.body_imp_loc
        in
        let ids bbs = List.map (fun (bb : basic_block) -> bb.id) bbs in
        Ast.static_error (loc bb)
          (Printf.sprintf
             "This control flow is not yet supported: this code is in the loop that starts at %s, but it can also be reached \
              without passing the start of that loop. (Loop head: basic block %s; children: %s; path of the other entry: %s)"
             (Ast.string_of_loc (loc head))
             head.id
             (String.concat ", " (ids head.children))
             (String.concat " -> " (List.rev (ids (bb :: path)))))
          None
      in
      (* The entries into the code of a loop spec block f, other than through f, that come from the loop h around f: (f, entered block, path).
       *
       * If f is the body of the `while`, `while let` or `for` loop h, the code that runs before f (the condition, or the iterator's `next`)
       * can unwind into a cleanup block that the body can unwind into too, such as the one that drops the iterator. rustc gives
       * that drop the location of the closing brace of the body, so the cleanup block gets f as its fictional successor.
       * This is fine if the loop spec is moved from f to h (see below): then f is not a loop, and the cleanup block is just part
       * of loop h, like all other code of f. Otherwise f would be a loop with two entries, only one of which checks the loop spec.
       * So each of these entries is refused below if f is still a loop after that. *)
      let late_entries = ref [] in
      let rec iter path k bb_id =
        let bb = Hashtbl.find bblocks_table bb_id in
        match bb.walk_state with
        | NotSeen -> (
            process_bb_wrt_loop_spec_blocks bb;
            bb.external_predecessor_count <- bb.external_predecessor_count + 1;
            let path = bb :: path in
            bb.walk_state <- Walking (k, path);
            bb.successors
            |> List.iter (fun succ_id -> iter path (k + 1) succ_id);
            bb.walk_state <- Exhausted;
            match bb.parent with
            | None -> toplevel_blocks := bb :: !toplevel_blocks
            | Some bb' -> bb'.children <- bb :: bb'.children)
        | Walking (k', _) ->
            bb.internal_predecessor_count <- bb.internal_predecessor_count + 1;
            (*Printf.printf "Found a loop with head at rank %d: %s\n" k' (String.concat " -> " (List.map (fun (bb: basic_block) -> bb.id) (List.rev (bb::path))));*)
            bb.is_block_head <- true;
            set_parent bb k' (k - 1) path
        | Exhausted -> (
            bb.external_predecessor_count <- bb.external_predecessor_count + 1;
            match bb.parent with
            | None -> ()
            | Some bb' -> (
                match bb'.walk_state with
                | Walking (k', _) -> set_parent bb' k' (k - 1) path
                | Exhausted -> (
                    match bb'.parent with
                    | Some { walk_state = Walking (k'', _) } when Hashtbl.mem loop_spec_stmts bb'.id ->
                        let h = Option.get bb'.parent in
                        late_entries := (bb', bb, path) :: !late_entries;
                        set_parent h k'' (k - 1) path
                    | _ -> refuse_secondary_entry bb' bb path)))
      in
      iter [] 0 entry_id;
      (* A loop spec at the start of the body of a `while`, `while let` or `for` loop is not at the head of the loop:
       * the code that evaluates the condition, or that calls the iterator's `next` and matches the pattern, comes first.
       * The loop spec block then only has fictional back edges (added above); the real back edges go to the loop's head.
       * In that case, the loop spec is moved to the start of the loop's head, so that it applies to the whole loop.
       * (Any point that is on every cycle is a valid place for a loop spec; the loop head is such a point.)
       * This is done only if the loop's head has no invariant or loop spec of its own, and if the loop spec block is the
       * loop's body, i.e. a real back edge to the loop's head (the end of the loop expression) ends where the block ends. *)
      let rec subtree (bb : basic_block) =
        bb :: List.concat_map subtree bb.children
      in
      let starts_with_loop_annotation (bb : basic_block) =
        match bb.statements @ bb.terminator_stmts with
        | Ast.PureStmt (_, (InvariantStmt _ | SpecStmt _)) :: _ -> true
        | _ -> false
      in
      let has_real_successor (bb : basic_block) id =
        match Hashtbl.find_opt real_successors bb.id with
        | Some succs -> List.mem id succs
        | None -> false
      in
      loop_spec_blocks
      |> List.iter (fun (_, endPos, spec_bb_id) ->
             let spec_stmt = Hashtbl.find loop_spec_stmts spec_bb_id in
             match Hashtbl.find_opt bblocks_table spec_bb_id with
             | Some f when f.is_block_head -> (
                 let f_body = subtree f in
                 let f_has_real_back_edge =
                   List.exists (fun bb -> has_real_successor bb f.id) f_body
                 in
                 match f.parent with
                 | Some h
                   when (not f_has_real_back_edge) && h.is_block_head
                        && (not (Hashtbl.mem loop_spec_stmts h.id))
                        && not (starts_with_loop_annotation h) -> (
                     let is_body_of_h =
                       subtree h
                       |> List.exists (fun (bb : basic_block) ->
                              match bb.terminator with
                              | GotoTerminator (Ast.Lexed (_, e), target) ->
                                  target = h.id && e = endPos
                                  && has_real_successor bb h.id
                              | _ -> false)
                     in
                     let spec_bb =
                       f_body
                       |> List.find_opt (fun (bb : basic_block) ->
                              match bb.terminator_stmts with
                              | s :: _ -> s == spec_stmt
                              | [] -> false)
                     in
                     match spec_bb with
                     | Some spec_bb when is_body_of_h ->
                         spec_bb.terminator_stmts <-
                           Ast.NoopStmt (Ast.stmt_loc spec_stmt)
                           :: List.tl spec_bb.terminator_stmts;
                         h.statements <- spec_stmt :: h.statements;
                         f.is_block_head <- false;
                         List.iter
                           (fun (bb : basic_block) -> bb.parent <- Some h)
                           f.children;
                         h.children <- f.children @ h.children;
                         f.children <- []
                     | _ -> ())
                 | _ -> ())
             | _ -> ());
      List.rev !late_entries
      |> List.iter (fun ((f : basic_block), bb, path) ->
             if f.is_block_head then refuse_secondary_entry f bb path);
      !toplevel_blocks

    let rec translate_to_vf_basic_block
        ({
           id;
           statements = stmts0;
           terminator_stmts = trmStmts;
           terminator = trm;
           successors;
           external_predecessor_count;
           internal_predecessor_count;
           is_block_head;
           children;
         } :
          Mir.basic_block) =
      let stmts1 = stmts0 @ trmStmts in
      let stmts =
        stmts1
        @
        match trm with
        | GotoTerminator (l, lbl) -> [ Ast.GotoStmt (l, lbl) ]
        | EncodedTerminator -> []
      in
      let loc = stmts |> List.hd |> Ast.stmt_loc in
      let predecessor_count, stmts, trm =
        if is_block_head then
          match (trmStmts, trm) with
          | ( [
                Ast.BlockStmt
                  ( l,
                    decls,
                    [
                      ExprStmt
                        (CallExpr
                          (_, "#ghost_decl_block_start", [], [], [], Static));
                    ],
                    closeBraceLoc,
                    _ );
              ],
              GotoTerminator (lg, target) ) ->
              let children_stmts =
                translate_basic_blocks_to_stmts children []
              in
              ( external_predecessor_count + internal_predecessor_count,
                [
                  Ast.BlockStmt
                    ( loc,
                      decls,
                      Ast.LabelStmt (loc, id)
                      :: (stmts0
                         @ [ Ast.GotoStmt (lg, target) ]
                         @ children_stmts),
                      closeBraceLoc,
                      ref [] );
                ],
                Mir.EncodedTerminator )
          | _ ->
              let predecessor_count, stmt =
                match stmts with
                | Ast.PureStmt (lp, InvariantStmt (linv, inv)) :: stmts ->
                    let children_stmts =
                      translate_basic_blocks_to_stmts children
                        [
                          ( id,
                            internal_predecessor_count,
                            loc,
                            [],
                            Mir.EncodedTerminator );
                        ]
                    in
                    ( external_predecessor_count,
                      Ast.WhileStmt
                        ( loc,
                          True loc,
                          Some (LoopInv inv),
                          None,
                          stmts @ children_stmts,
                          [] ) )
                | Ast.PureStmt (lp, Ast.SpecStmt (lspec, req, ens, unwind_post)) :: stmts ->
                    let children_stmts =
                      translate_basic_blocks_to_stmts children
                        [
                          ( id,
                            internal_predecessor_count,
                            loc,
                            [],
                            Mir.EncodedTerminator );
                        ]
                    in
                    let stmts = stmts @ children_stmts in
                    let rec move_recursive_call_to_end stmts =
                      match stmts with
                      | [] -> []
                      | Ast.PureStmt
                          (
                            lstmt,
                            Ast.ExprStmt
                              (Ast.CallExpr
                                (lcall, "recursive_call", [], [], [], Static))) as stmt
                        :: stmts ->
                          let rec collect_epilog epilog_stmts stmts =
                            match stmts with
                            | [] -> List.rev epilog_stmts
                            | Ast.GotoStmt (lgoto, lbl) as stmt :: stmts ->
                                let rec find_label stmts =
                                  match stmts with
                                  | [] -> Ast.static_error lcall "This recursive_call() is not supported in this position" None
                                  | Ast.LabelStmt (llabel, id) as stmt :: stmts when id = lbl ->
                                      stmt :: collect_epilog epilog_stmts stmts
                                  | stmt :: stmts ->
                                      stmt :: find_label stmts
                                in
                                stmt :: find_label stmts
                            (* The storage ends in this round of the loop, so before the recursive call. *)
                            | (Ast.ExprStmt (CallExpr (_, "#storage_dead", _, _, _, _)) as stmt) :: stmts ->
                                stmt :: collect_epilog epilog_stmts stmts
                            | stmt :: stmts ->
                                collect_epilog (stmt :: epilog_stmts) stmts
                          in
                          collect_epilog [stmt] stmts
                      | stmt :: stmts ->
                          stmt :: move_recursive_call_to_end stmts
                    in
                    ( external_predecessor_count,
                      Ast.WhileStmt
                        ( loc,
                          True loc,
                          Some (LoopSpec (req, ens, unwind_post)),
                          None,
                          move_recursive_call_to_end stmts,
                          [] ) )
                | _ ->
                    let children_stmts =
                      translate_basic_blocks_to_stmts children []
                    in
                    ( external_predecessor_count + internal_predecessor_count,
                      Ast.BlockStmt
                        ( loc,
                          [],
                          Ast.LabelStmt (loc, id) :: (stmts @ children_stmts),
                          loc,
                          ref [] ) )
              in
              (predecessor_count, [ stmt ], EncodedTerminator)
        else
          (external_predecessor_count + internal_predecessor_count, stmts1, trm)
      in
      (id, predecessor_count, loc, stmts, trm)

    and translate_basic_blocks_to_stmts (bblocks : Mir.basic_block list) epilog
        =
      let bbs = List.map translate_to_vf_basic_block bblocks @ epilog in
      let rec iter trm bbs =
        match (trm, bbs) with
        | Mir.EncodedTerminator, (id, predecessor_count, loc, stmts, trm) :: bbs
          ->
            (Ast.LabelStmt (loc, id) :: stmts) @ iter trm bbs
        | Mir.EncodedTerminator, [] -> []
        | ( Mir.GotoTerminator (l, lbl),
            (id, predecessor_count, loc, stmts, trm) :: bbs ) ->
            if predecessor_count = 1 && lbl = id then stmts @ iter trm bbs
            else
              (Ast.GotoStmt (l, lbl) :: Ast.LabelStmt (loc, id) :: stmts)
              @ iter trm bbs
        | Mir.GotoTerminator (l, lbl), [] -> [ Ast.GotoStmt (l, lbl) ]
      in
      iter EncodedTerminator bbs

    let translate_var_debug_info_contents (vdic_cpn : VarDebugInfoContentsRd.t)
        (loc : Ast.loc) =
      let open VarDebugInfoContentsRd in
      match get vdic_cpn with
      | Place place_cpn -> (
          let* place, place_is_mutable = translate_place place_cpn loc in
          match place with
          | Ast.Var ((*loc*) _, id) -> Ok (Mir.VdiiPlace { id })
          | _ -> failwith "Todo VarDebugInfoContents Place")
      | Const constant_cpn -> Ok Mir.VdiiConstant
      | Undefined _ ->
          Error (`TrVarDebugInfoContents "Unknown variable debug info kind")

    let translate_var_debug_info (vdi_cpn : VarDebugInfoRd.t) =
      let open VarDebugInfoRd in
      let name_cpn = name_get vdi_cpn in
      let name = translate_symbol name_cpn in
      let src_info_cpn = source_info_get vdi_cpn in
      let* src_info = translate_source_info src_info_cpn in
      let value_cpn = value_get vdi_cpn in
      let* value = translate_var_debug_info_contents value_cpn src_info.span in
      Ok ({ internal = value; surf_name = name } : Mir.var_debug_info)
  end
  (* TrBody *)

  let rec mk_list_pat l = function
    | [] -> Ast.LitPat (Var (l, "nil"))
    | h :: t -> Ast.CtorPat (l, "cons", [ h; mk_list_pat l t ])

  let mk_send_expr loc te =
    let open Ast in
    CallExpr
      ( loc,
        "is_Send",
        [],
        [],
        [
          LitPat
            (Typeid (loc, TypeExpr te));
        ],
        Static )

  let mk_send_tparam_expr loc tparam =
    let open Ast in
    mk_send_expr loc (IdentTypeExpr (loc, None, tparam))

  let mk_send_asn loc te =
    let open Ast in
    ExprAsn
      ( loc,
        mk_send_expr loc te )

  let mk_send_tparam_asn loc tparam =
    let open Ast in
    mk_send_asn loc (IdentTypeExpr (loc, None, tparam))

  let mk_sync_expr loc te =
    let open Ast in
    CallExpr
      ( loc,
        "is_Sync",
        [],
        [],
        [
          LitPat
            (Typeid (loc, TypeExpr te));
        ],
        Static )
  
  let mk_sync_tparam_expr loc tparam =
    let open Ast in
    mk_sync_expr loc (IdentTypeExpr (loc, None, tparam))
  
  let mk_sync_asn loc te =
    let open Ast in
    ExprAsn
      ( loc,
        CallExpr
          ( loc,
            "is_Sync",
            [],
            [],
            [
              LitPat
                (Typeid (loc, TypeExpr te));
            ],
            Static ) )
  
  let mk_sync_tparam_asn loc tparam =
    mk_sync_asn loc (IdentTypeExpr (loc, None, tparam))

  (* `is_Freeze(typeid(T)) == true`; see Body.freezeTparams in vf_mir.capnp *)
  let mk_freeze_tparam_asn loc tparam =
    let open Ast in
    ExprAsn
      ( loc,
        CallExpr
          ( loc,
            "is_Freeze",
            [],
            [],
            [ LitPat (Typeid (loc, TypeExpr (IdentTypeExpr (loc, None, tparam)))) ],
            Static ) )

  let gen_own_asn (adt_defs : Mir.adt_def_tr list) (thread_id : Ast.expr)
      (loc : Ast.loc) (v : Ast.expr) (ty_info : Mir.ty_info) =
    let raw_ty = ty_info.vf_ty in
    let RustBelt.{ size; own; shr } = ty_info.interp in
    match own thread_id v with
    | Ok asn -> Ok asn
    | Error estr ->
        Ast.static_error loc ("Owner assertion function error: " ^ estr) None

  let gen_own_asns (adt_defs : Mir.adt_def_tr list) (loc : Ast.loc)
      (thread_id : Ast.expr) (vs : (Ast.loc * Ast.expr * Mir.ty_info) list) =
    let* ty_asns =
      ListAux.try_map
        (fun (v_loc, v, v_ty) -> gen_own_asn adt_defs thread_id v_loc v v_ty)
        vs
    in
    let ty_asns =
      List.filter
        (fun asn -> match asn with Ast.True _ -> false | _ -> true)
        ty_asns
    in
    Ok (AstAux.list_to_sep_conj (List.map (fun asn -> (loc, asn)) ty_asns) None)

  let rec type_is_trivially_droppable = function
    | Ast.ManifestTypeExpr
        ( _,
          ( Int (_, _)
          | RustChar
          | RustRefType _ | PtrType _ | Bool | Float | Double | LongDouble ) )
    | Ast.PtrTypeExpr (_, _)
    | Ast.RustRefTypeExpr (_, _, _, _) ->
        true
    (* An array has drop glue only if its element type has drop glue. *)
    | Ast.StaticArrayTypeExpr (_, elem_ty, _) -> type_is_trivially_droppable elem_ty
    (* `str::Chars` and `str::CharIndices` have no drop glue: their fields are a `slice::Iter<u8>` (two pointers) and,
       for `CharIndices`, a `usize`. The prelude declares them opaque, so their fields are not visible here. *)
    | Ast.StructTypeExpr
        ( _,
          Some
            ( "std::ptr::NonNull" | "std::marker::PhantomData" | "std::str::Chars"
            | "std::str::CharIndices" ),
          _,
          _,
          _ ) ->
        true
    | Ast.ConstructedTypeExpr (_, "std::option::Option", [ arg ]) ->
        type_is_trivially_droppable arg
    | _ -> false

  let gen_adt_drop_proof_oblig (adt_defs : Mir.adt_def_tr list)
      (adt_def_loc : Ast.loc) (adt_name : string) (tparams : (string * Ast.tparam_bounds_expr) list)
      (adt_fields : (Ast.loc * string * Mir.ty_info) list) =
    let open Ast in
    let targs =
      List.map (fun (x, _) -> IdentTypeExpr (adt_def_loc, None, x)) tparams
    in
    let pre =
      CallExpr
        ( adt_def_loc,
          adt_name ^ "_own",
          targs,
          [],
          [ VarPat (adt_def_loc, "_t"); VarPat (adt_def_loc, "_v") ],
          if targs = [] then PredFamCall else PredCtorCall )
    in
    let post =
      Result.get_ok
      @@ gen_own_asns adt_defs adt_def_loc
           (Var (adt_def_loc, "_t"))
           (Util.flatmap
              (fun (loc, id, ty) ->
                if type_is_trivially_droppable ty.Mir.vf_ty then []
                else [ (loc, Select (loc, Var (loc, "_v"), id), ty) ])
              adt_fields)
    in
    let post = match post with None -> True adt_def_loc | Some post -> post in
    Func
      ( adt_def_loc,
        Lemma
          ( false
            (*indicates whether an axiom should be generated for this lemma*),
            None (*trigger*) ),
        tparams (*type parameters*),
        None (*return type*),
        adt_name ^ "_drop",
        [],
        false (*nonghost_callers_only*),
        (None, None)
        (*implemented function type, with function type type arguments and function type arguments*),
        Some (pre, ("result", post)) (*contract*),
        false (*terminates*),
        None (*body*),
        false (*virtual*),
        [] (*overrides*) )

  (* freeze_tparams: the type parameters for which rustc guarantees `T: Freeze`. As for Send and Sync, the fact is a
     precondition: the fn's verified callers have to prove it. *)
  let gen_contract ?(freeze_tparams : string list = []) (adt_defs : Mir.adt_def_tr list) (contract_loc : Ast.loc)
      (lft_vars : string list) (outlives_clauses : (string * string) list)
      (send_tparams : string list) (sync_tparams : string list)
      (params : (Ast.loc * string * Mir.ty_info) list)
      (ret : Ast.loc * Mir.ty_info) =
    let ret_loc, ret_ty = ret in
    let open Ast in
    let bind_pat_b n = VarPat (contract_loc, n) in
    let lit_pat_b n = LitPat (Var (contract_loc, n)) in
    (* Todo @Nima: Move RustBelt token, etc. constructors like the following to the RustBelt module so
       The hard-coded names will be in the same place and the code will be reusable *)
    let nonatomic_token_b pat =
      CallExpr
        ( contract_loc,
          "thread_token",
          [] (*type arguments*),
          [] (*indices*),
          [ pat ] (*arguments*),
          Static )
    in
    let thread_id_name = "_t" in
    let ret_ty_has_elided_lifetimes =
      let rec check_type_expr state te =
        match te with
        | IdentTypeExpr (_, _, x) when String.starts_with ~prefix:"'_" x -> true
        | ManifestTypeExpr (_, tp) -> state
        | _ -> type_expr_fold_open check_type_expr state te
      in
      check_type_expr false ret_ty.vf_ty
    in
    let is_in_out_param (_, _, ty) =
      match ty.Mir.vf_ty with
      | RustRefTypeExpr (_, IdentTypeExpr (_, _, x), Mutable, _)
        when (not ret_ty_has_elided_lifetimes)
             && String.starts_with ~prefix:"'_" x ->
          true
      | _ -> false
    in
    let in_out_params, in_params = params |> List.partition is_in_out_param in
    let add_in_out_param_asns suffix asn =
      List.fold_right
        (fun (loc, id, ty) asn ->
          (* A refusal, not a crash, if the pointee's ownership cannot be expressed. *)
          match ty.Mir.interp.pointee_fbc with
          | None ->
              Ast.static_error loc
                "Generating the contract: the content of this mutable reference parameter cannot be expressed"
                None
          | Some pointee_fbc -> (
              match pointee_fbc (Var (loc, thread_id_name)) id suffix with
              | Ok pointee_fbc -> Sep (loc, pointee_fbc, asn)
              | Error msg ->
                  Ast.static_error loc
                    ("Generating the contract of this mutable reference parameter: " ^ msg)
                    None))
        in_out_params asn
    in
    let pre_na_token =
      Sep
        ( contract_loc,
          nonatomic_token_b (bind_pat_b thread_id_name),
          Operation
            ( contract_loc,
              Eq,
              [ Var (contract_loc, "_t"); Var (contract_loc, "currentThread") ]
            ) )
    in
    let post_na_token = nonatomic_token_b (lit_pat_b thread_id_name) in
    let lft_token_b q_pat_b n =
      let coef_n = "_q_" ^ n in
      CoefAsn
        ( contract_loc,
          q_pat_b coef_n,
          CallExpr
            ( contract_loc,
              "lifetime_token",
              [] (*type arguments*),
              [] (*indices*),
              [ LitPat (Rust_parser.expr_of_lft_param contract_loc ("'" ^ n)) ]
              (*arguments*),
              Static ) )
    in
    let pre_lft_tks =
      if List.length lft_vars <= 1 then
        List.map (fun lft_var -> lft_token_b bind_pat_b lft_var) lft_vars
      else List.map (fun lft_var -> lft_token_b bind_pat_b lft_var) lft_vars
    in
    let outlives_asns =
      outlives_clauses
      |> List.map @@ fun (r1, r2) ->
         Operation
           ( contract_loc,
             Eq,
             [
               CallExpr
                 ( contract_loc,
                   "lifetime_inclusion",
                   [],
                   [],
                   [
                     LitPat (Rust_parser.expr_of_lft_param contract_loc r2);
                     LitPat (Rust_parser.expr_of_lft_param contract_loc r1);
                   ],
                   Static );
               True contract_loc;
             ] )
    in
    let send_asns = send_tparams |> List.map (mk_send_tparam_asn contract_loc) in
    let sync_asns = sync_tparams |> List.map (mk_sync_tparam_asn contract_loc) in
    let freeze_asns = freeze_tparams |> List.map (mk_freeze_tparam_asn contract_loc) in
    let pre_lft_tks = pre_lft_tks @ outlives_asns @ send_asns @ sync_asns @ freeze_asns in
    let post_lft_tks =
      List.map (fun lft_var -> lft_token_b lit_pat_b lft_var) lft_vars
    in
    let* params_ty_asns =
      gen_own_asns adt_defs contract_loc
        (Var (contract_loc, thread_id_name))
        (List.map (fun (loc, id, ty) -> (loc, Var (loc, id), ty)) in_params)
    in
    let pre_asn =
      AstAux.list_to_sep_conj
        (List.map (fun asn -> (contract_loc, asn)) pre_lft_tks)
        params_ty_asns
    in
    let pre_asn =
      match pre_asn with None -> EmpAsn contract_loc | Some asn -> asn
    in
    let pre_asn =
      Sep (contract_loc, pre_na_token, add_in_out_param_asns "0" pre_asn)
    in
    let* ret_ty_asn =
      gen_own_asn adt_defs
        (Var (contract_loc, thread_id_name))
        ret_loc
        (Var (ret_loc, "result"))
        ret_ty
    in
    let (Some post_asn) =
      AstAux.list_to_sep_conj
        (List.map (fun asn -> (contract_loc, asn)) post_lft_tks)
        (Some (add_in_out_param_asns "1" ret_ty_asn))
      (*might be just True*)
    in
    let post_asn = Sep (contract_loc, post_na_token, post_asn) in
    let (Some unwind_post_asn) =
      AstAux.list_to_sep_conj
        (List.map (fun asn -> (contract_loc, asn)) post_lft_tks)
        (Some (add_in_out_param_asns "1" (EmpAsn contract_loc)))
      (*might be just True*)
    in
    let unwind_post_asn = Sep (contract_loc, post_na_token, unwind_post_asn) in
    Ok
      ( pre_asn,
        Rust_parser.mk_outcome_post contract_loc post_asn unwind_post_asn )

  (* opened: the precondition is `*self |-> ?_v &*& Ty_own(_t, _v)` instead of `Ty_full_borrow_content(_t, self)`.
     Used as the template for a drop impl with an explicit spec (G43), so that the spec can name self's value;
     it is what every drop site (incl. std::ptr::drop_in_place's callers) holds. *)
  let gen_drop_contract ?(opened = false) adt_defs self_ty self_ty_targs self_lft_args limpl =
    let outlives_clauses = [] in
    let open Ast in
    let ({ loc = ls; tparams; lft_params; fds_no_zst } : Mir.adt_def_tr) =
      List.find
        (function ({ name } : Mir.adt_def_tr) -> name = self_ty)
        adt_defs
    in
    (* TODO: Eliminate code duplication between gen_contract and gen_drop_contract *)
    let bind_pat_b n = VarPat (limpl, n) in
    let lit_pat_b n = LitPat (Var (limpl, n)) in
    (* Todo @Nima: Move RustBelt token, etc. constructors like the following to the RustBelt module so
       The hard-coded names will be in the same place and the code will be reusable *)
    let nonatomic_token_b pat =
      CallExpr
        ( limpl,
          "thread_token",
          [] (*type arguments*),
          [] (*indices*),
          [ pat ] (*arguments*),
          Static )
    in
    let thread_id_name = "_t" in
    let pre_na_token =
      Sep
        ( limpl,
          nonatomic_token_b (bind_pat_b thread_id_name),
          Operation
            (limpl, Eq, [ Var (limpl, "_t"); Var (limpl, "currentThread") ]) )
    in
    let post_na_token = nonatomic_token_b (lit_pat_b thread_id_name) in
    let lft_token_b q_pat_b n =
      let coef_n = "_q_" ^ n in
      CoefAsn
        ( limpl,
          q_pat_b coef_n,
          CallExpr
            ( limpl,
              "lifetime_token",
              [] (*type arguments*),
              [] (*indices*),
              [ LitPat (Rust_parser.expr_of_lft_param limpl ("'" ^ n)) ]
              (*arguments*),
              Static ) )
    in
    let pre_lft_tks =
      List.map (fun lft_var -> lft_token_b bind_pat_b lft_var) self_lft_args
    in
    let outlives_asns =
      outlives_clauses
      |> List.map @@ fun (r1, r2) ->
         Operation
           ( limpl,
             Eq,
             [
               CallExpr
                 ( limpl,
                   "lifetime_inclusion",
                   [],
                   [],
                   [
                     LitPat (Rust_parser.expr_of_lft_param limpl r2);
                     LitPat (Rust_parser.expr_of_lft_param limpl r1);
                   ],
                   Static );
               True limpl;
             ] )
    in
    let pre_lft_tks = pre_lft_tks @ outlives_asns in
    let post_lft_tks =
      List.map (fun lft_var -> lft_token_b lit_pat_b lft_var) self_lft_args
    in
    let (Some pre) =
      AstAux.list_to_sep_conj
        (( ls,
           Operation
             ( ls,
               Eq,
               [
                 CallExpr
                   ( ls,
                     "ref_origin",
                     [],
                     [],
                     [ LitPat (Var (ls, "self")) ],
                     Static );
                 Var (ls, "self");
               ] ) )
        :: List.map (fun e -> (limpl, e)) pre_lft_tks)
        (Some
           (Ast.Sep
              ( ls,
                pre_na_token,
                if opened then
                  Ast.Sep
                    ( ls,
                      Ast.PointsTo
                        ( ls,
                          Ast.Deref (ls, Var (ls, "self")),
                          RegularPointsTo,
                          VarPat (ls, "_v") ),
                      Ast.CallExpr
                        ( ls,
                          self_ty ^ "_own",
                          self_ty_targs,
                          [],
                          [ LitPat (Var (ls, "_t")); LitPat (Var (ls, "_v")) ],
                          if self_ty_targs = [] then PredFamCall else PredCtorCall ) )
                else
                Ast.CallExpr
                  ( ls,
                    self_ty ^ "_full_borrow_content",
                    self_ty_targs,
                    List.map
                      (fun x -> Ast.LitPat (Var (ls, x)))
                      [ "_t"; "self" ],
                    [],
                    Static ) )))
    in
    List.iter2
      (fun targ tparam ->
        match targ with
        | Ast.IdentTypeExpr (_, None, x) when x = tparam -> ()
        | _ ->
            raise
              (Ast.StaticError
                 ( limpl,
                   "A drop function for a struct type whose type arguments are \
                    not identical to its type parameters is not yet supported",
                   None )))
      self_ty_targs (lft_params @ tparams);
    if
      self_lft_args
      <> List.map (fun x -> TrName.lft_name_without_apostrophe x) lft_params
    then
      raise
        (Ast.StaticError
           ( limpl,
             "A drop function for a struct type whose lifetime arguments are \
              not identical to its lifetime parameters is not yet supported",
             None ));
    let tid = Ast.Var (limpl, "_t") in
    let (Some post) =
      AstAux.list_to_sep_conj
        (List.map (fun e -> (limpl, e)) post_lft_tks)
        (Some
           (Ast.Sep
              ( ls,
                post_na_token,
                List.fold_right
                  (fun ({ name; ty; loc } : Mir.field_def_tr) asn ->
                    match
                      let ty_interp = ty.interp in
                      let* points_to_asn =
                        ty_interp.points_to tid
                          (Read (loc, Var (loc, "self"), name))
                          (Some name)
                      in
                      let* own_asn = ty_interp.own tid (Var (loc, name)) in
                      Ok
                        (Ast.Sep
                           (loc, Ast.Sep (loc, points_to_asn, own_asn), asn))
                    with
                    | Ok asn -> asn
                    | Error msg ->
                        raise
                          (Ast.StaticError
                             ( loc,
                               "Could not generate drop postcondition \
                                conjuncts for this field",
                               None )))
                  fds_no_zst
                  (Ast.CallExpr
                     ( limpl,
                       padding_pred_name self_ty,
                       self_ty_targs,
                       [],
                       [ LitPat (Var (limpl, "self")) ],
                       Static )) )))
    in
    Ok (pre, Rust_parser.mk_outcome_post limpl post post)

  (** makes the mappings used for substituting the MIR level local declaration ids with names closer to variables surface name *)
  let make_var_id_name_maps (loc : Ast.loc) (vdis : Mir.var_debug_info list) =
    let make_var_id_name_entries surf_names_set id surf_name =
      match List.find_opt (fun (n, _) -> n = surf_name) surf_names_set with
      | None ->
          let surf_names_set = (surf_name, ref 0) :: surf_names_set in
          let env_entry_opt : VF0.var_debug_info option = None in
          let trs_entry : var_id_trs_entry =
            (*We will directly substitute the id with the surface name*)
            { id; internal_name = surf_name }
          in
          (env_entry_opt, trs_entry, surf_names_set)
      | Some (_, counter) ->
          (* This name is shadowed or is in a nested scope *)
          (* Todo @Nima: Ghost statements will refer to surface variable names.
             Since VeriFast does not support shadowing, shadowed variables either need to have different internal names or
             be in nested scopes. The current code is based on the former approach but it lacks substituting ghost statements variable names
             with their corresponding internal names. The alternative solution to the whole problem of shadowed variable names and scoped variable names
             is to use nested scopes which means adding nested scopes to the surface code scopes to handle shadowed names. *)
          (* Note @Nima: To support shadowing for ghost variables will be confusing for the user. example:
             ``
             let x = 42;
             //@ ghost x = 43;
             let y = x + 2;
             ``
             The third `x` refers to the first x but the code might be confusing for the user *)
          (*
          Ast.static_error loc
            (Printf.sprintf
               "This function shadows local variable name '%s'; this is not \
                yet supported in VeriFast"
               surf_name)
            None
          *)
          counter := succ !counter;
          let internal_name =
            (*TrName.tag_internal*) surf_name ^ "_" ^ string_of_int !counter
          in
          let env_entry_opt : VF0.var_debug_info option =
            (*Some { internal_name; surf_name }*) None
          in
          let trs_entry : var_id_trs_entry = { id; internal_name } in
          (env_entry_opt, trs_entry, surf_names_set)
    in
    let f_aux (env_map, trs_map, surf_names_set)
        ({ internal; surf_name } : Mir.var_debug_info) =
      match internal with
      | Mir.VdiiConstant ->
          (* Todo @Nima: We do not want to un-substitute the constant. We might just want to show the constant name and value in the Store in the future *)
          (env_map, trs_map, surf_names_set)
      | Mir.VdiiPlace { id } ->
          let env_entry_opt, trs_entry, surf_names_set =
            make_var_id_name_entries surf_names_set id surf_name
          in
          let env_map =
            match env_entry_opt with
            | None -> env_map
            | Some env_entry -> env_entry :: env_map
          in
          (env_map, trs_entry :: trs_map, surf_names_set)
    in
    let env_map, trs_map, surf_names_set =
      List.fold_left f_aux ([], [], []) vdis
    in
    ( env_map (* This will be used during the pprinting of execution states *),
      trs_map (* This will be used during the translation of variable names *)
    )

  let translate_unsafety (unsafety_cpn : UnsafetyRd.t) =
    let open UnsafetyRd in
    match get unsafety_cpn with
    | Safe -> Ok false
    | Unsafe -> Ok true
    | Undefined _ -> Error (`TrUnsafety "Unknown unsafety kind")

  let translate_hir_generic_param_name loc (is_type_param_name : bool)
      (n_cpn : HirGenericParamNameRd.t) =
    let open HirGenericParamNameRd in
    match get n_cpn with
    | Plain ident_cpn ->
        let* name, loc = translate_ident ident_cpn in
        if is_type_param_name && not (Verifast0.tparam_is_uppercase name) then
          raise
            (Ast.StaticError
               (loc, "Type parameters must start with an uppercase letter", None));
        Ok (name, loc)
    | Fresh id_cpn ->
        Ok ("'__" ^ Stdint.Uint128.to_string (CapnpAux.uint128_get id_cpn), loc)
    | Undefined _ -> Error (`TrHirGenericParamName "Unknown ParamName kind")

  let translate_hir_generic_param_kind (kind_cpn : HirGenericParamKindRd.t) =
    let open HirGenericParamKindRd in
    match get kind_cpn with
    | Lifetime -> Ok Hir.GenParamLifetime
    | Type -> Ok Hir.GenParamType
    | Const -> Ok Hir.GenParamConst
    | Undefined _ -> Error (`TrHirGenericParamKind "Unknown GenericParamKind")

  let translate_generic_param_def_kind (kind_cpn : VfMirRd.GenericParamDefKind.t) =
    let open VfMirRd.GenericParamDefKind in
    match get kind_cpn with
    | Lifetime -> Hir.GenParamLifetime
    | Type -> Hir.GenParamType
    | Const -> Hir.GenParamConst

  let translate_hir_generic_param (p_cpn : HirGenericParamRd.t) =
    let open HirGenericParamRd in
    let span_cpn = span_get p_cpn in
    let* loc = translate_span_data span_cpn in
    let kind_cpn = kind_get p_cpn in
    let* kind = translate_hir_generic_param_kind kind_cpn in
    let name_cpn = name_get p_cpn in
    let* name, name_loc =
      translate_hir_generic_param_name loc (kind = Hir.GenParamType) name_cpn
    in
    let pure_wrt_drop = pure_wrt_drop_get p_cpn in
    Ok (name, kind)

  let translate_generic_param_def (p_cpn : VfMirRd.GenericParamDef.t) =
    let open VfMirRd.GenericParamDef in
    let kind_cpn = kind_get p_cpn in
    let kind = translate_generic_param_def_kind kind_cpn in
    let name = name_get p_cpn in
    name, kind

  let translate_hir_generics (gens_cpn : HirGenericsRd.t) =
    let open HirGenericsRd in
    let params_cpn = params_get_list gens_cpn in
    let* params = ListAux.try_map translate_hir_generic_param params_cpn in
    let span_cpn = span_get gens_cpn in
    let* loc = translate_span_data span_cpn in
    Ok (params, loc)

  (* self_is_freeze: see Trait.selfIsFreeze in vf_mir.capnp. Verified callers through the trait have to prove the fact. *)
  let translate_trait_required_fn (adt_defs : Mir.adt_def_tr list)
      (trait_name : string) ~(trait_is_unsafe : bool) ~(self_is_freeze : bool) (required_fn_cpn : TraitRd.RequiredFn.t) =
    let open TraitRd.RequiredFn in
    let name = name_get required_fn_cpn in
    let* loc = translate_span_data (name_span_get required_fn_cpn) in
    let* input_infos =
      inputs_get_list required_fn_cpn
      |> ListAux.try_map (fun ty_cpn -> translate_ty ty_cpn loc)
    in
    let inputs = input_infos |> List.map (fun { Mir.vf_ty } -> vf_ty) in
    let* output = translate_ty (output_get required_fn_cpn) loc in
    let ret_ty = output.vf_ty in
    let arg_names = arg_names_get_list required_fn_cpn in
    let (Some vf_param_decls) = Util.zip inputs arg_names in
    let* unsafe = translate_unsafety (unsafety_get required_fn_cpn) in
    let contract = contract_get_list required_fn_cpn in
    let* annots = ListAux.try_map translate_annotation contract in
    let annots = List.map translate_annot_to_vf_parser_inp annots in
    let lft_params = lifetime_params_get_list required_fn_cpn in
    let gen_contract () =
      let params =
        List.combine arg_names input_infos
        |> List.map (fun (arg_name, ty_info) -> (loc, arg_name, ty_info))
      in
      let result = (loc, output) in
      let freeze_tparams = if self_is_freeze then [ "Self" ] else [] in
      gen_contract ~freeze_tparams adt_defs loc
        (List.map TrName.lft_name_without_apostrophe lft_params)
        [] [] [] params result
    in
    let has_explicit_safe_spec = (not unsafe) && contract <> [] in
    let* ( ( (nonghost_callers_only : bool),
             ((fn_type_clause : _ option), safetyProof),
             (pre_post : _ option),
             (terminates : bool) ),
           (assume_correct : bool) ) =
      if unsafe || has_explicit_safe_spec then
        Ok (VfMirAnnotParser.parse_func_contract loc annots)
      else
        let* contract = gen_contract () in
        Ok ((false, (None, None), Some contract, false), false)
    in
    if assume_correct then
      Ast.static_error loc
        "assume_correct does not make sense on trait required functions" None;
    let adapt_ret_ty_and_spec pre_post =
      if Args.ignore_unwind_paths then
        (ret_ty, Option.map Rust_parser.result_spec_of_outcome_spec pre_post)
      else
        ( Ast.ConstructedTypeExpr
            (Ast.type_expr_loc ret_ty, "fn_outcome", [ ret_ty ]),
          pre_post )
    in
    let fn_ret_ty, pre_post = adapt_ret_ty_and_spec pre_post in
    (* The fn's elided lifetimes (e.g. of `&mut self`) cannot be named by an explicit spec. As the generated contract
       does for every lifetime parameter (and as inherited impl contracts do), an explicit spec on a safe required fn
       requires a fraction of their lifetime tokens and gives it back, unless it mentions them. *)
    let pre_post =
      if not has_explicit_safe_spec then pre_post else
      match pre_post with
      | Some (pre, (result_var, post)) ->
        let mentions x =
          let found = ref false in
          (try
             Ast.expr_iter
               (function
                 | Ast.CallExpr (_, "lifetime_token", _, _, [ LitPat (CallExpr (_, "lft_of", _, _, [ LitPat (Typeid (_, TypeExpr (IdentTypeExpr (_, None, y)))) ], _)) ], _) when y = x -> found := true
                 | _ -> ())
               pre
           with _ -> ());
          !found
        in
        let elided = lft_params |> List.filter (fun x -> String.starts_with ~prefix:"'_" x && not (mentions x)) in
        let token q_pat x = Ast.CoefAsn (loc, q_pat, Ast.CallExpr (loc, "lifetime_token", [], [], [ LitPat (Rust_parser.expr_of_lft_param loc x) ], Static)) in
        let q_name x = "_q_elided_" ^ String.map (function '\'' -> '_' | c -> c) x in
        let with_tokens q_pat a = List.fold_right (fun x a -> Ast.Sep (loc, token (q_pat (q_name x)) x, a)) elided a in
        Some (with_tokens (fun q -> Ast.VarPat (loc, q)) pre, (result_var, with_tokens (fun q -> Ast.LitPat (Ast.Var (loc, q))) post))
      | None -> None
    in
    let tparam_names = "Self" :: generic_params_get_list required_fn_cpn in
    let sized_params = sized_params_get_list required_fn_cpn in
    let tparams_with_bounds =
      tparam_names |> List.map (fun x -> (x, { Ast.sized = List.mem x sized_params }))
    in
    let fn_name = Printf.sprintf "%s::%s" trait_name name in
    let mk_func name nonghost_callers_only fn_type_clause pre_post terminates
        body =
      Ast.Func
        ( loc,
          Ast.Regular,
          (*type params*) tparams_with_bounds,
          Some fn_ret_ty,
          name,
          vf_param_decls,
          nonghost_callers_only,
          (fn_type_clause, None),
          pre_post,
          terminates,
          body,
          (*virtual*) false,
          (*overrides*) [] )
    in
    let decl =
      mk_func fn_name nonghost_callers_only fn_type_clause pre_post terminates
        None
    in
    if not has_explicit_safe_spec then Ok [ decl ]
    else (
      (* An explicit spec on a safe required function. Callers rely on it, but
         a safe implementation, which may be outside this crate, is only known
         to satisfy the generated contract (semantic well-typedness). So the
         explicit spec must follow from the generated contract. We check this by
         verifying a function that has the explicit spec and whose body only
         calls a function that has the generated contract. Implementations in
         this crate are, in addition, checked against the explicit spec, as for
         unsafe required functions.

         An implementation of an UNSAFE trait is an `unsafe impl`: its author
         promises to keep the trait's documented rules, and unsafe code may rely
         on them. So there, the postcondition may say more than the generated
         contract's (G152). An implementation in this crate is checked against it;
         one in another crate is trusted to keep it, as it is in Rust. The
         precondition must still give what the generated contract requires: the
         check then ends after the call. *)
      if nonghost_callers_only || fn_type_clause <> None || safetyProof <> None
      then
        Ast.static_error loc
          "Only a precondition, a postcondition and a terminates clause are \
           supported on a safe trait required function"
          None;
      let* gen_pre_post = gen_contract () in
      let _, gen_pre_post = adapt_ret_ty_and_spec (Some gen_pre_post) in
      let gen_fn_name = fn_name ^ "#generated_contract" in
      let gen_decl = mk_func gen_fn_name false None gen_pre_post false None in
      let call callee =
        Ast.CallExpr
          ( loc,
            callee,
            List.map (fun x -> Ast.IdentTypeExpr (loc, None, x)) tparam_names,
            [],
            List.map
              (fun (_, x) -> Ast.LitPat (Ast.Var (loc, x)))
              vf_param_decls,
            Ast.Static )
      in
      let check_decl =
        mk_func
          (fn_name ^ "#spec_follows_from_generated_contract")
          false None pre_post terminates
          (Some
             ( (if trait_is_unsafe then
                  [
                    Ast.ExprStmt (call gen_fn_name);
                    Ast.PureStmt (loc, ExprStmt (CallExpr (loc, "#assume", [], [], [ LitPat (False loc) ], Static)));
                  ]
                else [ Ast.ReturnStmt (loc, Some (call gen_fn_name)) ]),
               loc ))
      in
      (* Conversely, the function is safe, so safe code, which may be outside this crate, can call it, and is only known to
         satisfy the generated contract's precondition. An implementation in this crate is checked only against the explicit
         spec that it inherits, not against its generated contract, so the latter must follow from the former. *)
      let caller_check_decl =
        mk_func
          (fn_name ^ "#generated_contract_follows_from_spec")
          false None gen_pre_post false
          (Some ([ Ast.ReturnStmt (loc, Some (call fn_name)) ], loc))
      in
      Ok [ decl; gen_decl; check_decl; caller_check_decl ])

  (* G284's refusals of `Self` of an impl whose self type has an UnsafeCell, and of a type alias that names one, are retired (G266 stage 4):
     UnsafeCell<T> has a typeid of its own, so `Self` and the alias denote the real type. *)
  let translate_ty_alias_decl (ty_alias_cpn : VfMirStub.Reader.TyAlias.t) =
    let open VfMirStub.Reader.TyAlias in
    let def_id = def_id_get ty_alias_cpn in
    let* loc = translate_span_data (span_get ty_alias_cpn) in
    let generics = List.map translate_generic_param_def (generics_get_list ty_alias_cpn) in
    let* ty_info = translate_ty (ty_get ty_alias_cpn) loc in
    Ok [ Ast.TypedefDecl (loc, ty_info.vf_ty, def_id, List.map fst generics) ]

  let translate_trait (adt_defs : Mir.adt_def_tr list)
      (skip_specless_fns : bool) (trait_cpn : TraitRd.t) =
    let name = TraitRd.name_get trait_cpn in
    let* required_fns =
      CapnpAux.ind_list_get_list (TraitRd.required_fns_get trait_cpn)
    in
    let required_fns =
      if skip_specless_fns then
        required_fns
        |> List.filter (fun required_fn_cpn ->
               not
                 (Capnp.Array.is_empty
                    (TraitRd.RequiredFn.contract_get required_fn_cpn)))
      else required_fns
    in
    (* For each associated type, the typeid function of its projection types
       <Self as Trait<..>>::AssocType<..>, as for a `type AssocType;` in a trait
       in a .rsspec file. Its arguments are the typeids of the projection's
       lifetime and type arguments, followed by that of Self (see
       typeid_of_type_projection). It is uninterpreted. *)
    let assoc_type_typeid_decls =
      TraitRd.assoc_types_get_list trait_cpn
      |> List.map @@ fun assoc_type_cpn ->
         let open TraitRd.AssocType in
         let assoc_type_name = name_get assoc_type_cpn in
         let nb_args = Stdint.Uint32.to_int (nb_args_get assoc_type_cpn) in
         let tparams =
           List.init nb_args (fun i -> Printf.sprintf "T%d" i) @ [ "Self" ]
         in
         let loc = Ast.dummy_loc in
         Ast.Func
           ( loc,
             Ast.Fixpoint,
             Ast.unbounded_tparams tparams,
             Some (Ast.PtrTypeExpr (loc, Ast.ManifestTypeExpr (loc, Ast.Void))),
             Printf.sprintf "%s::%s_typeid" name assoc_type_name,
             [],
             false,
             (None, None),
             None,
             false,
             None,
             false,
             [] )
    in
    (* For each associated type that is Sized (not declared `?Sized`), the marker fixpoint
       `Trait::AssocType_sized`, by which VeriFast knows that its projection types are Sized
       (sizedness_of_type in verifast1.ml). *)
    let assoc_type_sized_decls =
      TraitRd.assoc_types_get_list trait_cpn
      |> List.filter TraitRd.AssocType.is_sized_get
      |> List.map @@ fun assoc_type_cpn ->
         let loc = Ast.dummy_loc in
         Ast.Func
           ( loc,
             Ast.Fixpoint,
             [],
             Some (Ast.ManifestTypeExpr (loc, Ast.Bool)),
             Printf.sprintf "%s::%s_sized" name (TraitRd.AssocType.name_get assoc_type_cpn),
             [],
             false,
             (None, None),
             None,
             false,
             None,
             false,
             [] )
    in
    let* required_fn_decls =
      ListAux.try_map
        (translate_trait_required_fn adt_defs name ~trait_is_unsafe:(TraitRd.is_unsafe_get trait_cpn)
           ~self_is_freeze:(TraitRd.self_is_freeze_get trait_cpn))
        required_fns
    in
    Ok (assoc_type_typeid_decls @ assoc_type_sized_decls @ List.flatten required_fn_decls)

  let decode_clause (clause_cpn : D.clause) =
    match clause_cpn with
    | Outlives outlives_clause_cpn ->
        `Outlives
          (outlives_clause_cpn.region1.id, outlives_clause_cpn.region2.id)
    | Trait trait_clause_cpn ->
        let args = trait_clause_cpn.args |> List.map decode_generic_arg in
        `Trait (trait_clause_cpn.def_id, args)
    | Projection proj_clause_cpn -> `Projection proj_clause_cpn
    | _ -> `Ignored

  let string_of_clause clause =
    match clause with
    | `Outlives (r1, r2) -> Printf.sprintf "%s : %s" r1 r2
    | `Trait (name, `Type arg :: args) ->
        Printf.sprintf "%s : %s<%s>"
          (string_of_decoded_type arg)
          name
          (String.concat ", " (List.map string_of_generic_arg args))
    | `Ignored -> "(ignored)"
    | _ -> "(unknown)"

  let compute_sized_tparams preds =
    preds
    |> Util.flatmap (function
         | `Trait
             ( ("std::marker::Sized" | "core::marker::Sized"),
               [ `Type (`Param tparam) ] ) ->
             [ tparam ]
         | _ -> [])

  let compute_send_tparams preds =
    preds
    |> Util.flatmap (function
         | `Trait
             ( ("std::marker::Send" | "core::marker::Send"),
               [ `Type (`Param tparam) ] ) ->
             [ tparam ]
         | _ -> [])

  let compute_sync_tparams preds =
    preds
    |> Util.flatmap (function
         | `Trait
             ( ("std::marker::Sync" | "core::marker::Sync"),
               [ `Type (`Param tparam) ] ) ->
             [ tparam ]
         | _ -> [])

  (* A clause with late-bound lifetimes (`for<'a> ...`, e.g. from `F: FnMut(&T) -> bool`) holds for every
     instantiation of them, so each becomes a lifetime wildcard (InferredTypeExpr) in the registered
     projection; VeriFast's instantiate_type matches a wildcard against any lifetime. *)
  let translate_projection_clause (loc : Ast.loc)
      (proj_clause_cpn : D.clause_projection) =
    let* assoc_type_def_id, tparam :: trait_args =
      let projection_term_cpn = proj_clause_cpn.projection_term in
      let* trait_args =
        projection_term_cpn.args
        |> ListAux.try_map (fun genarg_cpn ->
               let* arg = translate_generic_arg genarg_cpn loc in
               match arg with
               | Mir.GenArgLifetime _ -> assert false
               | Mir.GenArgType ty -> Ok ty.vf_ty
               | Mir.GenArgConst _ ->
                   (* A ProjectionTypeExpr has no const arguments, so `Tr<1>` and `Tr<2>` would have the same associated types. *)
                   Ast.static_error loc "A where-clause about an associated type of a trait with const arguments is not yet supported" None)
      in
      Ok (projection_term_cpn.def_id, trait_args)
    in
    let trait_name, assoc_type_name =
      String.rindex assoc_type_def_id ':' |> fun i ->
      ( canonicalize_item_name (String.sub assoc_type_def_id 0 (i - 1)),
        String.sub assoc_type_def_id (i + 1)
          (String.length assoc_type_def_id - i - 1) )
    in
    let* rhs =
      let term = proj_clause_cpn.term in
      match term with
      | Ty ty_cpn ->
          let* ty = translate_decoded_ty ty_cpn loc in
          Ok ty.vf_ty
      | Const const_cpn -> assert false
    in
    Ok
      (Ast.ExprStmt
         (CallExpr
            ( loc,
              "#register_type_projection_equality",
              [
                ProjectionTypeExpr
                  (loc, tparam, trait_name, trait_args, assoc_type_name);
                rhs;
              ],
              [],
              [],
              Static )))

  (* The inputs and output of a closure body (environment, untupled arguments, return type) come from its MIR
     body, so their regions are erased. Name each erased region: the environment reference's region
     `'_closure_env`, every other occurrence its own `'_closure<i>`. Returns the renamed inputs and output and
     the names, which become the lifetime parameters of the closure's generated contract. Giving every occurrence
     its own lifetime parameter quantifies over at least the lifetimes the closure's real signature allows, so
     the closure body is verified for every call the signature permits (at worst incompletely, never for fewer
     cases). *)
  let name_closure_regions (inputs : D.ty list) (output : D.ty) =
    let names = ref [] in
    let fresh env =
      let name =
        if env then "'_closure_env" else Printf.sprintf "'_closure%d" (List.length !names)
      in
      if not (List.mem name !names) then names := !names @ [ name ];
      ({ id = name } : D.region)
    in
    let rec rename env (ty : D.ty) : D.ty =
      let region (r : D.region) = if r.id = "'<erased>" then fresh env else r in
      let arg (a : D.generic_arg) : D.generic_arg =
        match a.kind with
        | Lifetime r -> { kind = Lifetime (region r) }
        | Type t -> { kind = Type (rename false t) }
        | Const _ -> a
      in
      match ty.kind with
      | Ref r -> { kind = Ref { r with region = region r.region; ty = rename false r.ty } }
      | Adt a -> { kind = Adt { a with substs = List.map arg a.substs } }
      | Tuple tys -> { kind = Tuple (List.map (rename false) tys) }
      | Slice t -> { kind = Slice (rename false t) }
      | RawPtr p -> { kind = RawPtr { p with ty = rename false p.ty } }
      | Array a -> { kind = Array { a with elem_ty = rename false a.elem_ty } }
      | _ -> ty
    in
    let inputs =
      match inputs with
      | env_ty :: args -> rename true env_ty :: List.map (rename false) args
      | [] -> []
    in
    let output = rename false output in
    (inputs, output, !names)

  (* If `sig_only`, the function's declaration has no body: it is declared, with its generated contract, but not
     verified (see -trust_fn). *)
  let translate_body ?(sig_only = false) (body_tr_defs_ctx : body_tr_defs_ctx) (body_cpn : BodyRd.t)
      =
    let open BodyRd in
    let var_id_trs_map_ref = ref [] in
    let* fn_sig_loc = translate_span_data (fn_sig_span_get body_cpn) in
    let ghost_stmts_cpn = ghost_stmts_get_list body_cpn in
    let* ghost_stmts = ListAux.try_map translate_ghost_stmt ghost_stmts_cpn in
    (* Where the tag of each ghost command is, in the text that rustc saw (see take_tagged_ghost_stmt): the start of the span of
       its annotation (the preprocessor puts the tag just before the ghost range, and the range's span starts at the tag), or,
       for the end of a block with ghost decls, the start of its close brace span (the tag is put there). *)
    let tag_pos_of_span_cpn span_cpn =
      let* span = translate_span_data span_cpn in
      let (_, l, c), _ = Ast.lexed_loc span in
      Ok (l, c)
    in
    let* regular_tag_positions =
      ListAux.try_map (fun cpn -> tag_pos_of_span_cpn (AnnotationRd.span_get cpn)) ghost_stmts_cpn
    in
    let* block_start_tag_positions =
      ListAux.try_map (fun gdb_cpn -> tag_pos_of_span_cpn (AnnotationRd.span_get (BodyRd.GhostDeclBlock.start_get gdb_cpn)))
        (ghost_decl_blocks_get_list body_cpn)
    in
    let* loop_spec_tag_positions =
      ListAux.try_map (fun lsb_cpn -> tag_pos_of_span_cpn (AnnotationRd.span_get (BodyRd.LoopSpecBlock.start_get lsb_cpn)))
        (loop_spec_blocks_get_list body_cpn)
    in
    let regular_tag_positions = List.combine ghost_stmts regular_tag_positions in
    let* ghost_stmts =
      ListAux.try_sort LocAux.compare_err_desc
        (fun s1 s2 ->
          let f s = s |> Ast.stmt_loc |> Ast.lexed_loc in
          let l1, l2 = (f s1, f s2) in
          LocAux.try_compare_loc l1 l2)
        ghost_stmts
    in
    let* ghost_decl_blocks =
      ListAux.try_map translate_ghost_decl_block
        (ghost_decl_blocks_get_list body_cpn)
    in
    let ghost_decl_block_start_stmts =
      ghost_decl_blocks
      |> List.map @@ fun (Ast.BlockStmt (l, decls, [], closeBraceLoc, _)) ->
         Ast.BlockStmt
           ( l,
             decls,
             [
               ExprStmt
                 (CallExpr (l, "#ghost_decl_block_start", [], [], [], Static));
             ],
             closeBraceLoc,
             ref [] )
    in
    let ghost_decl_block_end_stmts =
      ghost_decl_blocks
      |> List.map @@ fun (Ast.BlockStmt (l, decls, [], closeBraceLoc, _)) ->
         Ast.ExprStmt
           (CallExpr (closeBraceLoc, "#ghost_decl_block_end", [], [], [], Static))
    in
    let* loop_spec_blocks =
      ListAux.try_map translate_loop_spec_block
        (loop_spec_blocks_get_list body_cpn)
    in
    let ghost_stmt_tag_positions =
      List.combine ghost_decl_block_start_stmts block_start_tag_positions
      @ List.map (fun (Ast.ExprStmt (CallExpr (closeBraceLoc, _, _, _, _, _)) as s) ->
          let (_, l, c), _ = Ast.lexed_loc closeBraceLoc in (s, (l, c))) ghost_decl_block_end_stmts
      @ List.combine loop_spec_blocks loop_spec_tag_positions
      @ regular_tag_positions
    in
    let ghost_stmts =
      ghost_decl_block_start_stmts @ ghost_decl_block_end_stmts @ loop_spec_blocks @ ghost_stmts
    in
    let imp_span_cpn = imp_span_get body_cpn in
    let* imp_loc = translate_span_data imp_span_cpn in
    let open TrBody (struct
      let var_id_trs_map_ref = var_id_trs_map_ref
      let ghost_stmts = ghost_stmts
      let ghost_stmt_tag_positions = ghost_stmt_tag_positions
      let body_imp_loc = imp_loc
      let body_tr_defs_ctx = body_tr_defs_ctx
    end) in
    let vdis_cpn = var_debug_info_get_list body_cpn in
    (* Since var id translation map is empty var debug info contains the plain Mir ids *)
    let* vdis =
      Rocq_writer.rocq_suppress_output Args.rocq_writer @@ fun () ->
      ListAux.try_map translate_var_debug_info vdis_cpn
    in
    let env_map, trs_map = make_var_id_name_maps imp_loc vdis in
    let _ = var_id_trs_map_ref := trs_map in
    let def_kind_cpn = def_kind_get body_cpn in
    let def_kind = DefKind.get def_kind_cpn in
    match def_kind with
    | DefKind.Fn | DefKind.Closure ->
        let is_closure = def_kind = DefKind.Closure in
        let def_path = def_path_get body_cpn in
        let name = TrName.translate_def_path def_path in
        Rocq_writer.rocq_print_tuple Args.rocq_writer @@ fun () ->
        Rocq_writer.rocq_print_tuple_element Args.rocq_writer begin fun () ->
          Rocq_writer.rocq_print_string_literal Args.rocq_writer name
        end;
        Rocq_writer.rocq_print_tuple_element Args.rocq_writer @@ fun () ->
        Rocq_writer.rocq_print_big_record Args.rocq_writer @@ fun () ->
        let moduleName = module_def_path_get body_cpn in
        (* print_endline ("Translating Mod: " ^ moduleName ^ " --- Body: " ^ name); *)
        let split_name = TrName.split_def_path moduleName name in
        let impl_block_gens = impl_block_generics_get_list body_cpn |> List.map translate_generic_param_def in
        let hir_gens_cpn = hir_generics_get body_cpn in
        let inputs = inputs_get_list body_cpn |> List.map D.decode_ty in
        let output = D.decode_ty (output_get body_cpn) in
        let inputs, output, closure_lft_params =
          if is_closure then name_closure_regions inputs output else (inputs, output, [])
        in
        let* gens, gens_loc =
          if is_closure then
            (* A verified closure has no generic parameters of its own (see `closure_bodies_to_verify`); its
               lifetime parameters are the named regions of its inputs and output. *)
            Ok (List.map (fun r -> (r, Hir.GenParamLifetime)) closure_lft_params, fn_sig_loc)
          else translate_hir_generics hir_gens_cpn
        in
        let early_bound_generic_param_names =
          generics_get_list body_cpn
          |> List.map @@ fun generic_param ->
             VfMirRd.GenericParamDef.name_get generic_param
        in
        let early_gens, late_gens =
          List.partition
            (fun (name, kind) ->
              List.mem name early_bound_generic_param_names)
            gens
        in
        let gens = impl_block_gens @ early_gens @ late_gens in
        let vf_tparams = List.map (fun (name, _) -> name) gens in
        let* primed_lft_param_names =
          ListAux.try_filter_map
            (fun (name, kind) ->
              if kind = Hir.GenParamLifetime then Ok (Some name) else Ok None)
            gens
        in
        let lft_param_names =
          List.map TrName.lft_name_without_apostrophe primed_lft_param_names
        in
        let vf_tparams =
          if is_trait_fn_get body_cpn then "Self" :: vf_tparams else vf_tparams
        in
        let clauses =
          impl_block_clauses_get_list body_cpn @ clauses_get_list body_cpn
          |> List.map D.decode_clause
          |> List.map decode_clause
        in
        let sized_tparams = compute_sized_tparams clauses in
        (* A const parameter stands for a constant, and a constant as a type argument counts as Sized (LiteralConstType in
           sizedness_of_type). So lemmas such as array_to_Array<T, N> can be used for it. *)
        let const_params = gens |> List.filter_map (fun (x, kind) -> if kind = Hir.GenParamConst then Some x else None) in
        let vf_tparams_with_bounds = vf_tparams |> List.map (fun x -> (x, {Ast.sized = List.mem x sized_tparams || List.mem x const_params})) in
        let projection_clauses =
          clauses
          |> Util.flatmap (function
               | `Projection proj_clause_cpn -> [ proj_clause_cpn ]
               | _ -> [])
        in
        let* projection_clause_stmts =
          ListAux.try_map
            (translate_projection_clause fn_sig_loc)
            projection_clauses
        in
        let outlives_clauses =
          clauses
          |> Util.flatmap (function
               | `Outlives (r1, r2) -> [ (r1, r2) ]
               | _ -> [])
        in
        Rocq_writer.rocq_print_big_record_field Args.rocq_writer "inputs" begin fun () ->
          Rocq_writer.rocq_print_small_list Args.rocq_writer @@ fun () ->
          inputs |> List.iter @@ fun ty ->
            Rocq_writer.rocq_print_small_list_element Args.rocq_writer @@ fun () ->
              Rocq_writer.rocq_print_data Args.rocq_writer Vf_mir_rocq.rocq_print_ty ty
        end;
        Rocq_writer.rocq_print_big_record_field Args.rocq_writer "output" begin fun () ->
          Rocq_writer.rocq_print_data Args.rocq_writer Vf_mir_rocq.rocq_print_ty output
        end;
        let implicit_outlives_clauses =
          output :: inputs
          |> Util.flatmap @@ fun ty_cpn ->
             ty_cpn |> decode_ty
             |> extract_implicit_outlives_clauses []
        in
        let outlives_clauses = implicit_outlives_clauses @ outlives_clauses in
        let send_tparams = compute_send_tparams clauses in
        let sync_tparams = compute_sync_tparams clauses in
        let arg_count = List.length inputs in
        let local_decls_cpn = local_decls_get_list body_cpn in
        let* local_decls =
          Rocq_writer.rocq_print_big_record_field Args.rocq_writer "local_decls" @@ fun () ->
            Rocq_writer.rocq_print_big_list Args.rocq_writer @@ fun () ->
              local_decls_cpn |> ListAux.try_map @@ fun local_decl_cpn ->
                Rocq_writer.rocq_print_big_list_element Args.rocq_writer @@ fun () ->
                  translate_local_decl local_decl_cpn
        in
        (* There should always be a return place for each function *)
        let (ret_place_decl :: local_decls) = local_decls in
        let* ret_ty_info =
          translate_decoded_ty output ret_place_decl.loc
        in
        let ret_place_decl = { ret_place_decl with ty = lazy ret_ty_info } in
        let ({
               mutability = ret_mut;
               id = ret_place_id;
               ty = (lazy ret_ty_info);
               loc = ret_place_loc;
             }
              : Mir.local_decl) =
          ret_place_decl
        in
        let ret_ty = ret_ty_info.vf_ty in
        let param_decls, local_decls =
          ListAux.partitioni (fun idx _ -> idx < arg_count) local_decls
        in
        let* param_tys =
          ListAux.try_map
            (fun (ty_cpn, ({ loc } : Mir.local_decl)) ->
              translate_decoded_ty ty_cpn loc)
            (List.combine inputs param_decls)
        in
        let param_decls =
          List.map2
            (fun (decl : Mir.local_decl) ty -> (decl.loc, decl.mutability, decl.id, ty))
            param_decls param_tys
        in
        let vf_param_decls =
          List.map
            (fun (loc, mutability, id, ty_info) ->
              let ty = ty_info.Mir.vf_ty in
              let ty = match mutability with Mir.Not -> Ast.ConstTypeExpr (loc, ty) | Mir.Mut -> ty in
              (ty, id))
            param_decls
        in
        (* See State.immutable_params. *)
        State.immutable_params :=
          param_decls |> List.filter_map (fun (_, mutability, id, _) -> match mutability with Mir.Not -> Some id | Mir.Mut -> None);
        let param_decls = param_decls |> List.map (fun (loc, _, id, ty_info) -> (loc, id, ty_info)) in
        let contract_cpn = contract_get body_cpn in
        let* contract_loc, contract_opt = translate_contract contract_cpn in
        let* is_unsafe = translate_unsafety @@ unsafety_get @@ body_cpn in
        let* contract_template_opt, contract =
          if is_unsafe then
            let* contract =
              Option.to_result
                ~none:
                  (`TrBodyFailed
                    ( contract_loc,
                      "User should provide contract for unsafe functions" ))
                contract_opt
            in
            Ok (None, contract)
          else
            (*safe function*)
            let* pre_post_template =
              if is_drop_fn_get body_cpn then
                let ((_, _, self_ty) :: _) = param_decls in
                let ( PtrTypeExpr
                        ( _,
                          StructTypeExpr (_, Some self_ty, _, _, self_ty_targs)
                        )
                    | RustRefTypeExpr
                        ( _,
                          _,
                          _,
                          StructTypeExpr (_, Some self_ty, _, _, self_ty_targs)
                        ) ) =
                  self_ty.vf_ty
                in
                let (input0 :: _) = inputs_get_list body_cpn in
                let self_gen_args =
                  match decode_ty @@ D.decode_ty input0 with
                  | `Ref (_, _, `Adt (_, _, self_gen_args)) -> self_gen_args
                  | _ -> assert false
                in
                let self_lft_args =
                  Util.flatmap
                    (function
                      | `Lifetime name ->
                          [ TrName.lft_name_without_apostrophe name ]
                      | _ -> [])
                    self_gen_args
                in
                gen_drop_contract
                  ~opened:(drop_contract_is_opened
                             (List.map AnnotationRd.raw_get (ContractRd.annotations_get_list contract_cpn)))
                  body_tr_defs_ctx.adt_defs self_ty
                  self_ty_targs self_lft_args fn_sig_loc
              else
                (* A trait impl's fn that verified code can call through the trait (the trait fn has a contract) does not
                   get the facts of the impl's bounds: such a caller does not prove them. But if the trait itself demands
                   `Self: Freeze`, the trait fn's contract can ask for the fact. Then the impl fn's contract can ask for it
                   too, and it is refused if the trait fn's doesn't, because it has to follow from that one. An impl fn
                   without a contract of its own does not get the fact: its body would be verified with it. *)
                let freeze_tparams =
                  let trait_fn = implemented_trait_fn_get body_cpn in
                  if not (List.mem trait_fn body_tr_defs_ctx.trait_fns_with_contract) then freeze_tparams_get_list body_cpn
                  else if contract_opt <> None && List.mem trait_fn body_tr_defs_ctx.freeze_trait_fns then
                    match OptionRd.get (impl_self_ty_get body_cpn) with
                    | Something ty_cpn -> (
                        match (D.decode_ty (VfMirRd.of_pointer ty_cpn) : D.ty) with
                        | { kind = Param self_tparam } -> [ self_tparam ]
                        | _ -> [])
                    | Nothing -> []
                  else []
                in
                gen_contract ~freeze_tparams body_tr_defs_ctx.adt_defs fn_sig_loc
                  lft_param_names outlives_clauses send_tparams sync_tparams
                  param_decls
                  (ret_place_loc, ret_ty_info)
            in
            let contract_template =
              (false, (None, None), Some pre_post_template, false)
            in
            match contract_opt with
            | None -> Ok (None, (contract_template, false))
            | Some contract -> Ok (Some contract_template, contract)
        in
        let span_cpn = span_get body_cpn in
        let* loc = translate_span_data span_cpn in
        let* closing_cbrace_loc = LocAux.get_last_col_loc loc in
        let mk_fn_decl contract body =
          let ( (nonghost_callers_only : bool),
                ((fn_type_clause : _ option), safetyProof),
                (pre_post : _ option),
                (terminates : bool) ) =
            contract
          in
          Ast.Func
            ( loc,
              Ast.Regular,
              (*type params*) vf_tparams_with_bounds,
              Some
                (if TranslatorArgs.ignore_unwind_paths then ret_ty
                 else
                   Ast.ConstructedTypeExpr
                     (Ast.type_expr_loc ret_ty, "fn_outcome", [ ret_ty ])),
              name,
              vf_param_decls,
              nonghost_callers_only,
              (fn_type_clause, safetyProof),
              (if TranslatorArgs.ignore_unwind_paths then
                 Option.map Rust_parser.result_spec_of_outcome_spec pre_post
               else pre_post),
              terminates,
              body,
              (*virtual*) false,
              (*overrides*) [] )
        in
        let contract, assume_false = contract in
        let* body =
          if sig_only then Ok (mk_fn_decl contract None)
          else if assume_false then
            Ok
              (mk_fn_decl contract
                 (Some
                    ( [
                        Ast.PureStmt
                          ( loc,
                            ExprStmt
                              (CallExpr
                                 ( loc,
                                   "assume",
                                   [],
                                   [],
                                   [ LitPat (False loc) ],
                                   Static )) );
                      ],
                      closing_cbrace_loc )))
          else
            let vf_local_decls =
              List.map (translate_to_vf_local_decl loc) (ret_place_decl :: local_decls)
            in
            State.unit_locals :=
              local_decls
              |> List.filter_map (fun ({ id; ty = (lazy ty_info) } : Mir.local_decl) ->
                     match ty_info.vf_ty with
                     | Ast.StructTypeExpr (_, Some "std_tuple_0_", _, _, _) | ManifestTypeExpr (_, StructType ("std_tuple_0_", _)) -> Some id
                     | _ -> None);
            let bblocks_cpn = basic_blocks_get_list body_cpn in
            State.cleanup_bblock_indices :=
              bblocks_cpn |> List.filter_map (fun bb ->
                if BasicBlockRd.is_cleanup_get bb then
                  Some (Stdint.Uint32.to_string (BasicBlockIdRd.index_get (BasicBlockRd.id_get bb)))
                else None);
            if TranslatorArgs.track_raw_ref_mut then State.raw_ref_mut_ends := find_ref_mut_ends local_decls_cpn bblocks_cpn;
            (* See `State.closure_shared_scalar_params`. The first input of a closure body is its environment. *)
            if is_closure then begin
              match List.combine inputs param_decls with
              | _ :: args ->
                  State.closure_shared_scalar_params :=
                    args
                    |> List.filter_map (fun ((ty : D.ty), (ploc, id, _)) ->
                           match ty.kind with
                           | Ref { region; mutability = Not; ty = { kind = Bool | Char | Int _ | UInt _ } as pointee } -> (
                               match translate_decoded_ty pointee ploc with
                               | Ok { Mir.interp = { shr } } -> (
                                   let lft = TrName.lft_name_without_apostrophe region.id in
                                   match shr (Ast.True ploc) (Ast.True ploc) (Ast.True ploc) with
                                   | Ok
                                       (Ast.CoefAsn
                                         ( _,
                                           DummyPat,
                                           CallExpr
                                             ( _,
                                               "frac_borrow",
                                               [],
                                               [],
                                               [ _; LitPat (CallExpr (_, fbc, [], [], [ _; _ ], Static)) ],
                                               Static ) )) ->
                                       Some (id, lft, fbc)
                                   | _ -> None)
                               | _ -> None)
                           | _ -> None)
              | [] -> ()
            end;
            let* bblocks =
              Rocq_writer.rocq_print_big_record_field Args.rocq_writer "basic_blocks" @@ fun () ->
                Rocq_writer.rocq_print_big_list Args.rocq_writer @@ fun () ->
                  ListAux.try_filter_map
                    (fun bblock_cpn ->
                      translate_basic_block ret_place_id bblock_cpn)
                    bblocks_cpn
            in
            let storage_local_stmts =
              local_decls
              |> List.filter_map (fun ({ id; mutability } : Mir.local_decl) ->
                     if List.mem id !State.storage_live_locals && not (List.mem id !State.unit_locals) then
                       let is_const = match mutability with Mut -> Ast.False loc | Not -> Ast.True loc in
                       Some (Ast.ExprStmt (CallExpr (loc, "#storage_local", [], [], [ LitPat (Var (loc, id)); LitPat is_const ], Static)))
                     else None)
            in
            (* T5, Approved 2026-12-15: each `on_unwind` block has exactly one site; the basic blocks that run their S (both forms) come
               after the MIR's (the first basic block is the entry), and are outside every ghost declaration block. *)
            State.check_on_unwind_blocks ();
            let toplevel_blocks = find_blocks (bblocks @ !State.on_unwind_bblocks) in
            State.check_on_unwind_blocks_placed ();
            let vf_bblocks =
              translate_basic_blocks_to_stmts toplevel_blocks []
            in
            (* Soundness: the body relies on a trait bound for which a projection type can have more than one meaning (G133). This is
               reported when the body is verified, whether or not the code that relies on the bound is reachable. *)
            let* merged_types_stmts =
              match OptionRd.get (merged_types_problem_get body_cpn) with
              | Nothing -> Ok []
              | Something ptr_cpn ->
                  let open MergedTypesProblem in
                  let problem_cpn = VfMirRd.of_pointer ptr_cpn in
                  let* problem_loc = translate_span_data (span_get problem_cpn) in
                  let message = Ast.StringLit (problem_loc, message_get problem_cpn) in
                  Ok [ Ast.ExprStmt (CallExpr (problem_loc, "#static_error", [], [], [ LitPat message ], Static)) ]
            in
            (* The value of a const parameter of an integer type is within the limits of that type. Only the body of a real fn can rely on this:
               its type arguments are always those of a real instantiation. Those of a lemma are not (G305). *)
            let* const_param_stmts =
              int_const_params_get_list body_cpn
              |> ListAux.try_map (fun param_cpn ->
                     let open IntConstParam in
                     let* ty = translate_decoded_ty (D.decode_ty (ty_get param_cpn)) fn_sig_loc in
                     let param = Ast.IdentTypeExpr (fn_sig_loc, None, name_get param_cpn) in
                     Ok (Ast.ExprStmt (CallExpr (fn_sig_loc, "#produce_const_param_limits", [ param; ty.vf_ty ], [], [], Static))))
            in
            (* TRUSTED (Ch28 C1). `is_Copy(typeid(X)) == true` for each type X of Body.copyTys (vf_mir.capnp): a type parameter or
               projection that rustc proves `Copy` from the fn's bounds. Only the body of a real fn can rely on this, as for
               #produce_const_param_limits: its type arguments are those of a real instantiation, which rustc checked against the
               bounds. What the fact gives: own_Copy_dup (rust_belt/general.rsspec). *)
            let* copy_stmts =
              copy_tys_get_list body_cpn
              |> ListAux.try_map (fun ty_cpn ->
                     let* ty = translate_decoded_ty (D.decode_ty ty_cpn) fn_sig_loc in
                     let fact =
                       Ast.Operation
                         ( fn_sig_loc,
                           Eq,
                           [
                             CallExpr (fn_sig_loc, "is_Copy", [], [], [ LitPat (Typeid (fn_sig_loc, TypeExpr ty.vf_ty)) ], Static);
                             True fn_sig_loc;
                           ] )
                     in
                     Ok (Ast.PureStmt (fn_sig_loc, ExprStmt (CallExpr (fn_sig_loc, "#assume", [], [], [ LitPat fact ], Static)))))
            in
            Ok
              (mk_fn_decl contract
                 (Some
                    ( body_tr_defs_ctx.concrete_projection_eq_stmts
                      @ projection_clause_stmts @ vf_local_decls @ storage_local_stmts @ merged_types_stmts @ const_param_stmts @ copy_stmts @ vf_bblocks,
                      closing_cbrace_loc )))
        in
        let body_sig_opt =
          match contract_template_opt with
          | None -> None
          | Some contract_template ->
              let body_sig = mk_fn_decl contract_template None in
              Some (split_name, body_sig)
        in
        Ok
          ( body_sig_opt,
            (split_name, body),
            ({ id = loc; info = env_map } : VF0.debug_info_rust_fe) )
    | DefKind.AssocFn -> failwith "Todo: MIR Body kind AssocFn"
    | _ -> Error (`TrBodyFatal "Unknown MIR Body kind")

  (* The closure bodies that are verified, given the function bodies that are verified.

     A closure body is verified, like a safe function, against the contract generated for its signature
     (environment reference plus untupled arguments; see the exporter). This makes the closure a semantically
     well-typed value of its type, so passing it to a function is sound, except if its arguments or output
     mention a lifetime (see `closures_with_lifetimes_paths`: such a closure may not be passed). Only closures for which the
     translation of the closure type (an empty struct, see `translate_ty`) is exact are verified:
     - the closure captures nothing (its tupled upvar type is `()`), so it is zero-sized and its ownership
       is trivial;
     - the closure is not inside an item with type or const parameters: its type arguments are the lifetime
       arguments of the items that it is in (G200), if any, and then rustc's three synthetic closure arguments:
       kind, signature, upvars.
     SOUNDNESS (G200): the translation of the closure type leaves these lifetimes out, so nothing that is known
     about that type may depend on them.
     - Its size and ownership do not, because it captures nothing.
     - Its body is verified for all of them: each lifetime in its signature becomes a lifetime parameter of its
       contract (see `name_closure_regions`), and rustc has erased those in its body. It does not get the
       where-clauses of the items that it is in.
     - Its output type can. Then the exporter refuses the bounds that would make it known (see
       `closure_determines_output` in merged_types.rs).
     None of this is new for late-bound lifetimes of a fn: these are not among the closure's type arguments.
     And only closures whose parent item (function or closure) is verified in this run: a closure whose
     parent is skipped, or whose parent function's body is not verified because its contract says
     `assume_correct`, is not verified either, so it cannot be passed. (The parent's body, the only code
     that names the closure, is then not translated, so nothing passes it.) *)
  let closure_bodies_to_verify (fn_bodies_cpn : BodyRd.t list) (closure_bodies_cpn : BodyRd.t list) =
    let body_is_verified body_cpn =
      (* A contract that does not parse is reported when the body itself is translated. *)
      match translate_contract (BodyRd.contract_get body_cpn) with
      | Ok (_, Some (_, assume_correct)) -> not assume_correct
      | _ -> true
      | exception _ -> true
    in
    let fn_bodies_cpn = List.filter body_is_verified fn_bodies_cpn in
    let closure_suffix = "::{closure#" in
    let parent_def_path def_path =
      let n = String.length closure_suffix in
      let rec find i =
        if i < 0 then None
        else if String.sub def_path i n = closure_suffix then Some (String.sub def_path 0 i)
        else find (i - 1)
      in
      find (String.length def_path - n)
    in
    let is_supported body_cpn =
      match BodyRd.inputs_get_list body_cpn with
      | env_ty_cpn :: _ -> (
          let closure_substs =
            match (D.decode_ty env_ty_cpn : D.ty) with
            | { kind = Ref { ty = { kind = Closure { substs } } } } | { kind = Closure { substs } } -> Some substs
            | _ -> None
          in
          let rec are_supported (substs : D.generic_arg list) =
            match substs with
            | [ { kind = Type _ }; { kind = Type _ }; { kind = Type { kind = Tuple [] } } ] -> true
            | { kind = Lifetime _ } :: substs -> are_supported substs
            | _ -> false
          in
          match closure_substs with
          | Some substs -> are_supported substs
          | None -> false)
      | [] -> false
    in
    let rec iter verified_paths closures =
      let newly_verified, rest =
        List.partition
          (fun body_cpn ->
            match parent_def_path (BodyRd.def_path_get body_cpn) with
            | Some parent -> List.mem parent verified_paths
            | None -> false)
          closures
      in
      if newly_verified = [] then []
      else newly_verified @ iter (List.map BodyRd.def_path_get newly_verified @ verified_paths) rest
    in
    iter (List.map BodyRd.def_path_get fn_bodies_cpn) (List.filter is_supported closure_bodies_cpn)

  (* The structs of this crate that got a placeholder: without public fields and without a user-defined .own (.own = false) or .share
     (.share = shareable_place, or false if it implements Copy). These are not the interpretation of the struct. See -trust_fn. *)
  let placeholder_structs : string list ref = ref []

  let translate_visibility (vis : D.visibility) =
    match vis with
    | Public -> Ok Mir.Public
    | Restricted -> Ok Mir.Restricted

  let translate_field_def ({name={name}; span; ty; vis; needs_drop} : D.variant_def_field_def) =
    let* loc = translate_decoded_span_data span in
    (* Todo @Nima: We are using the whole field definition span as the type span which should be corrected *)
    let* ty_info = translate_decoded_ty ty loc in
    let* vis = translate_visibility vis in
    Ok Mir.{ name; ty = ty_info; vis; loc; needs_drop }

  let translate_to_vf_field_def
      (Mir.{ name; ty = ty_info; vis; loc; _ } : Mir.field_def_tr) =
    Ast.Field
      ( loc,
        Ast.Real (*ghostness*),
        ty_info.vf_ty,
        name,
        Ast.Instance (*method_binding*),
        Ast.Public (*visibility*),
        true (*final*),
        None (*expr option*) )

  let translate_variant_def ({span; name; fields} : D.variant_def) =
    let open VariantDefRd in
    let* loc = translate_decoded_span_data span in
    let* fields = ListAux.try_map translate_field_def fields in
    let open Mir in
    Ok Mir.{ loc; name; fields }

  let gen_adt_full_borrow_content adt_kind name tparams lft_params
      (variants : Mir.variant_def_tr list) adt_def_loc preciseness =
    let open Ast in
    match adt_kind with
    | Mir.Enum | Mir.Union ->
        failwith "Todo: Gen ADT full borrow content for Enum or Union"
    | Mir.Struct ->
        let fbor_content_name = name ^ "_full_borrow_content" in
        let tid_param_name = "tid" in
        let ptr_param_name = "l" in
        let vf_tparams = lft_params @ tparams in
        let fbor_content_params =
          [
            ( IdentTypeExpr (adt_def_loc, None (*package name*), "thread_id_t"),
              tid_param_name );
            ( PtrTypeExpr
                ( adt_def_loc,
                  StructTypeExpr
                    ( adt_def_loc,
                      Some name,
                      None,
                      [],
                      List.map
                        (fun x -> IdentTypeExpr (adt_def_loc, None, x))
                        vf_tparams ) ),
              ptr_param_name );
          ]
        in
        let* fields =
          match variants with
          | [ variant_def ] -> Ok variant_def.fields
          | _ ->
              Error
                (`GenAdtFullBorContent "Struct ADT def should have one variant")
        in
        let field_chunk (f : Mir.field_def_tr) =
          let* fc =
            f.ty.interp.points_to
              (Var (f.loc, tid_param_name))
              (Read (f.loc, Var (f.loc, ptr_param_name), f.name))
              (Some f.name)
          in
          Ok (f.loc, fc)
        in
        let* field_chunks =
          match ListAux.try_map field_chunk fields with
          | Ok field_chunks -> Ok field_chunks
          | Error msg -> Error (`GenAdtFullBorContent msg)
        in
        let own_args =
          [
            LitPat (Var (adt_def_loc, tid_param_name));
            LitPat
              (CastExpr
                 ( adt_def_loc,
                   Ast.StructTypeExpr
                     ( adt_def_loc,
                       Some name,
                       None,
                       [],
                       List.map
                         (fun x -> IdentTypeExpr (adt_def_loc, None, x))
                         vf_tparams ),
                   InitializerList
                     ( adt_def_loc,
                       List.map
                         (fun (f : Mir.field_def_tr) ->
                           (None, Var (f.loc, f.name)))
                         fields ) ));
          ]
        in
        let own_pred =
          CallExpr
            ( adt_def_loc,
              name ^ "_own",
              (*type arguments*)
              List.map
                (fun x -> IdentTypeExpr (adt_def_loc, None, x))
                vf_tparams,
              (*indices*) [],
              (*arguments*)
              own_args,
              if vf_tparams = [] then PredFamCall else PredCtorCall )
        in
        let padding_pred =
          CallExpr
            ( adt_def_loc,
              padding_pred_name name,
              List.map
                (fun x -> IdentTypeExpr (adt_def_loc, None, x))
                vf_tparams,
              [],
              [ LitPat (Var (adt_def_loc, ptr_param_name)) ],
              PredFamCall )
        in
        let (Some body_asn) =
          AstAux.list_to_sep_conj field_chunks
            (Some (Ast.Sep (adt_def_loc, padding_pred, own_pred)))
        in
        let fbor_content_pred_ctor =
          PredCtorDecl
            ( adt_def_loc,
              fbor_content_name,
              vf_tparams (* type parameters*),
              fbor_content_params,
              [],
              (if preciseness then Some 0 else None)
              (* (Some n) means the predicate is precise and the first n parameters are input parameters *),
              body_asn )
        in
        Ok fbor_content_pred_ctor

  let add_type_interp_asns loc tparams asn =
    List.fold_right
      (fun x asn ->
        Ast.Sep
          ( loc,
            CallExpr
              ( loc,
                "type_interp",
                [ IdentTypeExpr (loc, None, x) ],
                [],
                [],
                Static ),
            asn ))
      tparams asn

  let add_send_asns loc send_tparams asn =
    List.fold_right
      (fun x asn -> Ast.Sep (loc, mk_send_tparam_asn loc x, asn))
      send_tparams asn

  let add_sync_asns loc sync_tparams asn =
    List.fold_right
      (fun x asn -> Ast.Sep (loc, mk_sync_asn loc x, asn))
      sync_tparams asn

  let gen_send_proof_oblig adt_def_loc name tparams vf_tparams =
    let open Ast in
    let params = [ (IdentTypeExpr (adt_def_loc, None, "thread_id_t"), "t1") ] in
    let tparams_targs =
      List.map (fun (x, _) -> IdentTypeExpr (adt_def_loc, None, x)) vf_tparams
    in
    let pre =
      Sep
        ( adt_def_loc,
          mk_send_asn adt_def_loc (StructTypeExpr (adt_def_loc, Some name, None, [], tparams_targs)),
          CallExpr
            ( adt_def_loc,
              name ^ "_own",
              tparams_targs,
              [],
              [ VarPat (adt_def_loc, "t0"); VarPat (adt_def_loc, "v") ],
              if vf_tparams = [] then PredFamCall else PredCtorCall ))
    in
    let pre = add_type_interp_asns adt_def_loc tparams pre in
    let post =
      CallExpr
        ( adt_def_loc,
          name ^ "_own",
          tparams_targs,
          [],
          [ LitPat (Var (adt_def_loc, "t1")); LitPat (Var (adt_def_loc, "v")) ],
          if vf_tparams = [] then PredFamCall else PredCtorCall )
    in
    let post = add_type_interp_asns adt_def_loc tparams post in
    Func
      ( adt_def_loc,
        Lemma
          ( false
            (*indicates whether an axiom should be generated for this lemma*),
            None (*trigger*) ),
        vf_tparams (*type parameters*),
        None (*return type*),
        name ^ "_send",
        params,
        false (*nonghost_callers_only*),
        (None, None)
        (*implemented function type, with function type type arguments and function type arguments*),
        Some (pre, ("result", post)) (*contract*),
        false (*terminates*),
        None (*body*),
        false (*virtual*),
        [] (*overrides*) )

  (* SOUNDNESS (G388). Safe code can use S<T> for any T that the bounds of S allow. So if S has `T: ?Sized`, then the obligations must hold for unsized T too. *)
  let tparams_in_obligs unsized_tparams tparams =
    List.map (fun (x, bounds) -> (x, if List.mem x unsized_tparams then Ast.no_bounds else bounds)) tparams

  (* The obligations are for all types that the struct allows (see tparams_in_obligs). The trusted lemmas are still only for Sized types. *)
  let gen_own_variance_proof_oblig adt_def_loc name lft_params tparams unsized_tparams variances
      fds_no_zst =
    let open Ast in
    assert (List.length variances = List.length lft_params + List.length tparams);
    let lft_param_variances, tparam_variances =
      Util.take_drop (List.length lft_params) variances
    in
    let lft_params01, all_lft_params_and_pres =
      List.split
        (List.map2
           (fun x variance ->
             if variance = VarianceRd.Invariant then ((x, x), ([ x ], []))
             else
               let x0 = x ^ "0" in
               let x1 = x ^ "1" in
               ( (x0, x1),
                 ( [ x0; x1 ],
                   match variance with
                   | Covariant ->
                       [
                         ExprAsn
                           ( adt_def_loc,
                             CallExpr
                               ( adt_def_loc,
                                 "lifetime_inclusion",
                                 [],
                                 [],
                                 [
                                   LitPat
                                     (Rust_parser.expr_of_lft_param adt_def_loc
                                        x1);
                                   LitPat
                                     (Rust_parser.expr_of_lft_param adt_def_loc
                                        x0);
                                 ],
                                 Static ) );
                       ]
                   | Contravariant ->
                       [
                         ExprAsn
                           ( adt_def_loc,
                             CallExpr
                               ( adt_def_loc,
                                 "lifetime_inclusion",
                                 [],
                                 [],
                                 [
                                   LitPat
                                     (Rust_parser.expr_of_lft_param adt_def_loc
                                        x0);
                                   LitPat
                                     (Rust_parser.expr_of_lft_param adt_def_loc
                                        x1);
                                 ],
                                 Static ) );
                       ]
                   | _ -> [] ) ))
           lft_params lft_param_variances)
    in
    let all_lft_params, lft_param_pres = List.split all_lft_params_and_pres in
    let all_lft_params = List.flatten all_lft_params in
    let lft_param_pres = List.flatten lft_param_pres in
    let lft_params0, lft_params1 = List.split lft_params01 in
    let tparams01, all_tparams_and_pres =
      List.split
        (List.map2
           (fun ((x, bounds) as x_with_bounds) variance ->
             if variance = VarianceRd.Invariant then ((x, x), ([ x_with_bounds ], []))
             else
               let x0 = x ^ "0" in
               let x1 = x ^ "1" in
               ( (x0, x1),
                 ( [ (x0, bounds); (x1, bounds) ],
                   match variance with
                   | Covariant ->
                       [
                         ExprAsn
                           ( adt_def_loc,
                             CallExpr
                               ( adt_def_loc,
                                 "is_subtype_of",
                                 [
                                   IdentTypeExpr (adt_def_loc, None, x0);
                                   IdentTypeExpr (adt_def_loc, None, x1);
                                 ],
                                 [],
                                 [],
                                 Static ) );
                       ]
                   | Contravariant ->
                       [
                         ExprAsn
                           ( adt_def_loc,
                             CallExpr
                               ( adt_def_loc,
                                 "is_subtype_of",
                                 [
                                   IdentTypeExpr (adt_def_loc, None, x1);
                                   IdentTypeExpr (adt_def_loc, None, x0);
                                 ],
                                 [],
                                 [],
                                 Static ) );
                       ]
                   | _ -> [] ) ))
           tparams tparam_variances)
    in
    let all_tparams, tparam_pres = List.split all_tparams_and_pres in
    let unsized_tparams01 =
      List.map2 (fun (x, _) xs -> if List.mem x unsized_tparams then List.map fst xs else []) tparams all_tparams |> List.flatten
    in
    let all_tparams = List.flatten all_tparams in
    let tparam_pres = List.flatten tparam_pres in
    let tparams0, tparams1 = List.split tparams01 in
    let vf_tparams = unbounded_tparams all_lft_params @ all_tparams in
    let oblig_vf_tparams = unbounded_tparams all_lft_params @ tparams_in_obligs unsized_tparams01 all_tparams in
    let vf_tparams0 = lft_params0 @ tparams0 in
    let tparams_targs0 =
      List.map (fun x -> IdentTypeExpr (adt_def_loc, None, x)) vf_tparams0
    in
    let vf_tparams1 = lft_params1 @ tparams1 in
    let tparams_targs1 =
      List.map (fun x -> IdentTypeExpr (adt_def_loc, None, x)) vf_tparams1
    in
    let pre =
      CallExpr
        ( adt_def_loc,
          name ^ "_own",
          tparams_targs0,
          [],
          [ VarPat (adt_def_loc, "t"); VarPat (adt_def_loc, "v") ],
          if vf_tparams = [] then PredFamCall else PredCtorCall )
    in
    let pre =
      List.fold_left (fun a1 a2 -> Sep (adt_def_loc, a1, a2)) pre lft_param_pres
    in
    let pre =
      List.fold_left (fun a1 a2 -> Sep (adt_def_loc, a1, a2)) pre tparam_pres
    in
    let pre = add_type_interp_asns adt_def_loc (List.map fst all_tparams) pre in
    let tp0 =
      StructTypeExpr (adt_def_loc, Some name, None, [], tparams_targs0)
    in
    let tp1 =
      StructTypeExpr (adt_def_loc, Some name, None, [], tparams_targs1)
    in
    (* The name in the second instantiation of each type parameter of the ADT. *)
    let tparam_renaming =
      List.map2 (fun (x, _) (_, x1) -> (x, x1)) tparams tparams01
    in
    let renaming = List.combine lft_params (List.map snd lft_params01) @ tparam_renaming in
    let rec rename te =
      match te with
      | IdentTypeExpr (l, None, x) when List.mem_assoc x renaming -> IdentTypeExpr (l, None, List.assoc x renaming)
      | IdentTypeExpr _ | ManifestTypeExpr _ | LiteralConstTypeExpr _ -> te
      | PtrTypeExpr (l, te) -> PtrTypeExpr (l, rename te)
      | ConstTypeExpr (l, te) -> ConstTypeExpr (l, rename te)
      | RustRefTypeExpr (l, lft, kind, te) -> RustRefTypeExpr (l, rename lft, kind, rename te)
      | SliceTypeExpr (l, te) -> SliceTypeExpr (l, rename te)
      | StaticArrayTypeExpr (l, te, n) -> StaticArrayTypeExpr (l, rename te, rename n)
      | StructTypeExpr (l, sn, body, attrs, targs) -> StructTypeExpr (l, sn, body, attrs, List.map rename targs)
      | ConstructedTypeExpr (l, x, targs) -> ConstructedTypeExpr (l, x, List.map rename targs)
      | FuncTypeExpr (l, rt, ps) -> FuncTypeExpr (l, rename rt, List.map (fun (te, x) -> (rename te, x)) ps)
      | ProjectionTypeExpr (l, te, trait, targs, x) -> ProjectionTypeExpr (l, rename te, trait, List.map rename targs, x)
      | _ -> static_error (type_expr_loc te) "The variance of a struct with a pointer to a type of this form is not yet supported" None
    in
    let rec mentions_tparam state te =
      match te with
      | IdentTypeExpr (_, None, x) -> state || List.mem_assoc x tparam_renaming
      | _ -> type_expr_fold_open mentions_tparam state te
    in
    (* Not for structs: their last field can be unsized. *)
    let is_certainly_sized tparams te =
      match te with
      | ManifestTypeExpr (_, tp) -> tp <> Str
      | PtrTypeExpr _ | RustRefTypeExpr _ | StaticArrayTypeExpr _ | FuncTypeExpr _ -> true
      | IdentTypeExpr (_, None, x) -> (match List.assoc_opt x tparams with Some { sized } -> sized | None -> false)
      | _ -> false
    in
    let init_for_fd tparams ({ name = f; ty; loc = l; _ } : Mir.field_def_tr) =
      let e =
        match ty.vf_ty with
        | PtrTypeExpr (_, te) | RustRefTypeExpr (_, _, _, te) ->
            let te = match te with ConstTypeExpr (_, te) -> te | te -> te (* Only the value matters here. *) in
            let value = Select (l, Var (l, "v"), f) in
            (* SOUNDNESS (G386). Subtyping does not change the pointer's metadata, e.g. the length of a slice. A cast to `*void` drops it, so then values that
               differ in it would have the same upcast. But by points_to_downcast, different values have different upcasts. *)
            if is_certainly_sized tparams te then CastExpr (l, ManifestTypeExpr (adt_def_loc, PtrType Void), value)
            else begin
              match te with
              (* The same type in both instantiations, up to lifetimes, which VeriFast ignores when checking it against the field type. (The type parameters in
                 a projection are invariant.) *)
              | ProjectionTypeExpr _ -> value
              | _ when not (mentions_tparam false te) -> value
              (* If VeriFast knows whether the pointees are Sized, this cast leaves the value as it is, because both are or both are not. Otherwise, e.g. for
                 `&W<U::A>` with `A: ?Sized`, it is a `ptr_cast`: the address stays the same, but nothing is known about the metadata. *)
              | _ -> CastExpr (l, PtrTypeExpr (l, rename te), value)
            end
        | _ ->
            CallExpr
              ( l,
                "upcast",
                [],
                [],
                [ LitPat (Select (l, Var (l, "v"), f)) ],
                Static )
      in
      (Some (l, f), e)
    in
    let upcast_call =
      CallExpr
        ( adt_def_loc,
          "upcast",
          [ tp0; tp1 ],
          [],
          [ LitPat (Var (adt_def_loc, "v")) ],
          Static )
    in
    let upcast_expr tparams =
      CastExpr
        ( adt_def_loc,
          tp1,
          InitializerList (adt_def_loc, List.map (init_for_fd tparams) fds_no_zst) )
    in
    let post =
      CallExpr
        ( adt_def_loc,
          name ^ "_own",
          tparams_targs1,
          [],
          [ LitPat (Var (adt_def_loc, "t")); LitPat (upcast_expr (tparams_in_obligs unsized_tparams tparams)) ],
          if vf_tparams = [] then PredFamCall else PredCtorCall )
    in
    let post = add_type_interp_asns adt_def_loc (List.map fst all_tparams) post in
    ( [
        Func
          ( adt_def_loc,
            Lemma
              ( false
                (*indicates whether an axiom should be generated for this lemma*),
                None (*trigger*) ),
            oblig_vf_tparams (*type parameters*),
            None (*return type*),
            name ^ "_own_mono",
            [],
            false (*nonghost_callers_only*),
            (None, None)
            (*implemented function type, with function type type arguments and function type arguments*),
            Some (pre, ("result", post)) (*contract*),
            false (*terminates*),
            None (*body*),
            false (*virtual*),
            [] (*overrides*) );
      ],
      let post =
        ExprAsn
          ( adt_def_loc,
            Operation (adt_def_loc, Eq, [ upcast_call; upcast_expr tparams ]) )
      in
      [
        Func
          ( adt_def_loc,
            Lemma
              ( false
                (*indicates whether an axiom should be generated for this lemma*),
                None (*trigger*) ),
            vf_tparams (*type parameters*),
            None (*return type*),
            name ^ "_upcast",
            [ (tp0, "v") ],
            false (*nonghost_callers_only*),
            (None, None)
            (*implemented function type, with function type type arguments and function type arguments*),
            Some (EmpAsn adt_def_loc, ("result", post)) (*contract*),
            false (*terminates*),
            Some
              ( [
                  ExprStmt
                    (CallExpr
                       ( adt_def_loc,
                         "#assume",
                         [],
                         [],
                         [ LitPat (False adt_def_loc) ],
                         Static ));
                ],
                adt_def_loc )
            (*body*),
            false (*virtual*),
            [] (*overrides*) );
      ],
      (* The same obligation for a user-written `.share` (G132): `&S<..0>` is a subtype of `&S<..1>`, so safe code can turn
         the one into the other. A `.share` whose shared state is written is easily not covariant although `.own` is. *)
      let share_asn targs l =
        CoefAsn
          ( adt_def_loc,
            DummyPat,
            CallExpr
              ( adt_def_loc,
                name ^ "_share",
                targs,
                [],
                [ LitPat (Var (adt_def_loc, "k")); LitPat (Var (adt_def_loc, "t")); LitPat l ],
                if vf_tparams = [] then PredFamCall else PredCtorCall ) )
      in
      let l = Var (adt_def_loc, "l") in
      let l1 = CastExpr (adt_def_loc, PtrTypeExpr (adt_def_loc, tp1), l) in
      let is_subtype = ExprAsn (adt_def_loc, CallExpr (adt_def_loc, "is_subtype_of", [ tp0; tp1 ], [], [], Static)) in
      (* TRUSTED, like S_upcast above. Subtyping does not exist at run time, so each field of an S<..0> is the same place as that
         field of the S<..1> at the same address, and so is the padding. For a `.share` that treats the fields separately. *)
      let place_lemma suffix pre post =
        Func
          ( adt_def_loc,
            Lemma (false, None),
            vf_tparams,
            None,
            name ^ suffix,
            [ (PtrTypeExpr (adt_def_loc, tp0), "l") ],
            false,
            (None, None),
            Some (pre, ("result", post)),
            false,
            Some
              ( [ ExprStmt (CallExpr (adt_def_loc, "#assume", [], [], [ LitPat (False adt_def_loc) ], Static)) ],
                adt_def_loc ),
            false,
            [] )
      in
      let pointer_to_field l f =
        CastExpr
          ( adt_def_loc,
            ManifestTypeExpr (adt_def_loc, InductiveType ("pointer", [])),
            AddressOf (adt_def_loc, Select (adt_def_loc, Deref (adt_def_loc, l), f)) )
      in
      let padding coef_pat targs l =
        CoefAsn
          ( adt_def_loc,
            coef_pat,
            CallExpr (adt_def_loc, padding_pred_name name, targs, [], [ LitPat l ], Static) )
      in
      let padding0 coef_pat = padding coef_pat tparams_targs0 l in
      let padding1 coef_pat = padding coef_pat tparams_targs1 l1 in
      let any_f = VarPat (adt_def_loc, "f") in
      let same_f = LitPat (Var (adt_def_loc, "f")) in
      let place_lemmas =
        [
          place_lemma "_fields_upcast" is_subtype
            (List.fold_left
               (fun a ({ name = f } : Mir.field_def_tr) ->
                 Sep
                   ( adt_def_loc,
                     a,
                     ExprAsn (adt_def_loc, Operation (adt_def_loc, Eq, [ pointer_to_field l f; pointer_to_field l1 f ])) ))
               (EmpAsn adt_def_loc) fds_no_zst);
          place_lemma "_padding_upcast" (Sep (adt_def_loc, is_subtype, padding0 any_f)) (padding1 same_f);
          place_lemma "_padding_downcast" (Sep (adt_def_loc, is_subtype, padding1 any_f)) (padding0 same_f);
        ]
      in
      place_lemmas,
      let pre =
        List.fold_left
          (fun a1 a2 -> Sep (adt_def_loc, a1, a2))
          (share_asn tparams_targs0 l)
          (lft_param_pres @ tparam_pres
          @ [
              ExprAsn
                ( adt_def_loc,
                  CallExpr (adt_def_loc, "is_subtype_of", [ tp0; tp1 ], [], [], Static) );
            ])
      in
      let post = share_asn tparams_targs1 (CastExpr (adt_def_loc, PtrTypeExpr (adt_def_loc, tp1), l)) in
      let add_type_interps = add_type_interp_asns adt_def_loc (List.map fst all_tparams) in
      [
        Func
          ( adt_def_loc,
            Lemma
              ( false
                (*indicates whether an axiom should be generated for this lemma*),
                None (*trigger*) ),
            oblig_vf_tparams (*type parameters*),
            None (*return type*),
            name ^ "_share_upcast",
            [
              (IdentTypeExpr (adt_def_loc, None, "lifetime_t"), "k");
              (IdentTypeExpr (adt_def_loc, None, "thread_id_t"), "t");
              (PtrTypeExpr (adt_def_loc, tp0), "l");
            ],
            false (*nonghost_callers_only*),
            (None, None)
            (*implemented function type, with function type type arguments and function type arguments*),
            Some (add_type_interps pre, ("result", add_type_interps post)) (*contract*),
            false (*terminates*),
            None (*body*),
            false (*virtual*),
            [] (*overrides*) );
      ] )

  let gen_sync_proof_oblig adt_def_loc name lft_params tparams =
    let open Ast in
    let vf_tparams = unbounded_tparams lft_params @ tparams in
    let tparams_targs =
      List.map (fun (x, _) -> IdentTypeExpr (adt_def_loc, None, x)) vf_tparams
    in
    let params = [ (IdentTypeExpr (adt_def_loc, None, "thread_id_t"), "t1") ] in
    let pre =
      Sep
        ( adt_def_loc,
          mk_sync_asn adt_def_loc (Ast.StructTypeExpr (adt_def_loc, Some name, None, [], tparams_targs)),
          CoefAsn
            ( adt_def_loc,
              DummyPat,
              CallExpr
                ( adt_def_loc,
                  name ^ "_share",
                  tparams_targs,
                  [],
                  [
                    VarPat (adt_def_loc, "k");
                    VarPat (adt_def_loc, "t0");
                    VarPat (adt_def_loc, "l");
                  ],
                  if vf_tparams = [] then PredFamCall else PredCtorCall ) ) )
    in
    let pre =
      add_type_interp_asns adt_def_loc (List.map fst tparams) pre
    in
    let post =
      CoefAsn
        ( adt_def_loc,
          DummyPat,
          CallExpr
            ( adt_def_loc,
              name ^ "_share",
              tparams_targs,
              [],
              [
                LitPat (Var (adt_def_loc, "k"));
                LitPat (Var (adt_def_loc, "t1"));
                LitPat (Var (adt_def_loc, "l"));
              ],
              if vf_tparams = [] then PredFamCall else PredCtorCall ) )
    in
    let post = add_type_interp_asns adt_def_loc (List.map fst tparams) post in
    Func
      ( adt_def_loc,
        Lemma
          ( false
            (*indicates whether an axiom should be generated for this lemma*),
            None (*trigger*) ),
        vf_tparams (*type parameters*),
        None (*return type*),
        name ^ "_sync",
        params,
        false (*nonghost_callers_only*),
        (None, None)
        (*implemented function type, with function type type arguments and function type arguments*),
        Some (pre, ("result", post)) (*contract*),
        false (*terminates*),
        None (*body*),
        false (*virtual*),
        [] (*overrides*) )

  (* For a struct S that implements Copy (G274, G280):

         lem S_copy(k: lifetime_t, t: thread_id_t, l: *S)
             nonghost_callers_only
             req [?q]lifetime_token(k) &*& [_]S_share(k, t, l);
             ens [q]lifetime_token(k) &*& exists::<S>(?v) &*& [_]frac_borrow(k, mk_points_to::<S>(l, v)) &*& S_own(t, v);

     A copy is made by real code, hence nonghost_callers_only. *)
  let gen_copy_proof_oblig loc name lft_params tparams =
    let open Ast in
    let vf_tparams = unbounded_tparams lft_params @ tparams in
    let targs = List.map (fun (x, _) -> IdentTypeExpr (loc, None, x)) vf_tparams in
    let struct_ty = StructTypeExpr (loc, Some name, None, [], targs) in
    let param ty x = (IdentTypeExpr (loc, None, ty), x) in
    let var x = LitPat (Var (loc, x)) in
    let pred_kind = if vf_tparams = [] then PredFamCall else PredCtorCall in
    let call g targs args = CallExpr (loc, g, targs, [], args, Static) in
    let lifetime_token coef = CoefAsn (loc, coef, call "lifetime_token" [] [ var "k" ]) in
    let share = CoefAsn (loc, DummyPat, CallExpr (loc, name ^ "_share", targs, [], [ var "k"; var "t"; var "l" ], pred_kind)) in
    let value = call "exists" [ struct_ty ] [ VarPat (loc, "v") ] in
    let readable =
      CoefAsn (loc, DummyPat, call "frac_borrow" [] [ var "k"; LitPat (call "mk_points_to" [ struct_ty ] [ var "l"; var "v" ]) ])
    in
    let own = CallExpr (loc, name ^ "_own", targs, [], [ var "t"; var "v" ], pred_kind) in
    let (&*&) a1 a2 = Sep (loc, a1, a2) in
    let contract asn = add_type_interp_asns loc (List.map fst tparams) asn in
    let pre = contract (lifetime_token (VarPat (loc, "q")) &*& share) in
    let post = contract (lifetime_token (var "q") &*& (value &*& (readable &*& own))) in
    Func
      ( loc,
        Lemma (false, None),
        vf_tparams,
        None (*return type*),
        name ^ "_copy",
        [ param "lifetime_t" "k"; param "thread_id_t" "t"; (PtrTypeExpr (loc, struct_ty), "l") ],
        true (*nonghost_callers_only*),
        (None, None),
        Some (pre, ("result", post)),
        false (*terminates*),
        None (*body*),
        false (*virtual*),
        [] (*overrides*) )

  (* memory_fields: if S_share_memory has to be proved, the fields that it can be about, and shareMemoryFromFields *)
  let gen_share_proof_obligs adt_def lft_params tparams_with_bounds send_tparams sync_preds
      (memory_fields : (Mir.field_def_tr list * bool) option) =
    let open Ast in
    let* adt_kind = Mir.decl_mir_adt_kind adt_def in
    match adt_kind with
    | Mir.Enum | Mir.Union ->
        failwith "Todo: Gen proof obligs for Enum or Union"
    | Mir.Struct ->
        let adt_def_loc = AstAux.decl_loc adt_def in
        let tparams = List.map fst tparams_with_bounds in
        let vf_tparams = unbounded_tparams lft_params @ tparams_with_bounds in
        let tparams_targs =
          List.map
            (fun (x, _) -> IdentTypeExpr (adt_def_loc, None, x))
            vf_tparams
        in
        let* name =
          Option.to_result ~none:(`GenAdtProofObligs "Failed to get ADT name")
            (AstAux.decl_name adt_def)
        in
        let lft_param n =
          (IdentTypeExpr (adt_def_loc, None (*package name*), "lifetime_t"), n)
        in
        let thread_id_param n =
          (IdentTypeExpr (adt_def_loc, None (*package name*), "thread_id_t"), n)
        in
        (* Not a `*void`: that counts as a pointer without metadata, but the struct itself can be unsized. *)
        let struct_ptr_param n =
          (PtrTypeExpr (adt_def_loc, StructTypeExpr (adt_def_loc, Some name, None, [], tparams_targs)), n)
        in
        let lpat_var n = LitPat (Var (adt_def_loc, n)) in
        (*TY-SHR-MONO*)
        let params =
          [
            lft_param "k";
            lft_param "k1";
            thread_id_param "t";
            struct_ptr_param "l";
          ]
        in
        let lft_inc_asn =
          Operation
            ( adt_def_loc,
              Eq,
              [
                CallExpr
                  ( adt_def_loc,
                    "lifetime_inclusion",
                    (*type arguments*) [],
                    (*indices*) [],
                    (*arguments*)
                    List.map lpat_var [ "k1"; "k" ],
                    Static );
                True adt_def_loc;
              ] )
        in
        let shr_asn lft_n =
          CoefAsn
            ( adt_def_loc,
              DummyPat,
              CallExpr
                ( adt_def_loc,
                  name ^ "_share",
                  (*type arguments*) tparams_targs,
                  (*indices*) [],
                  (*arguments*)
                  List.map lpat_var [ lft_n; "t"; "l" ],
                  if tparams_targs = [] then PredFamCall else PredCtorCall ) )
        in
        let pre =
          add_type_interp_asns adt_def_loc tparams
            (add_send_asns adt_def_loc send_tparams
               (Sep (adt_def_loc, lft_inc_asn, shr_asn "k")))
        in
        let post = add_type_interp_asns adt_def_loc tparams (shr_asn "k1") in
        let share_mono_po =
          Func
            ( adt_def_loc,
              Lemma
                ( false
                  (*indicates whether an axiom should be generated for this lemma*),
                  None (*trigger*) ),
              vf_tparams (*type parameters*),
              None (*return type*),
              name ^ "_share_mono",
              params,
              false (*nonghost_callers_only*),
              (None, None)
              (*implemented function type, with function type type arguments and function type arguments*),
              Some (pre, ("result", post)) (*contract*),
              false (*terminates*),
              None (*body*),
              false (*virtual*),
              [] (*overrides*) )
        in
        (*TY-SHR*)
        let params =
          [ lft_param "k"; thread_id_param "t"; struct_ptr_param "l" ]
        in
        let atomic_mask_token mask =
          CallExpr
            ( adt_def_loc,
              "atomic_mask",
              (*type arguments*) [],
              (*indices*) [],
              (*arguments*)
              [ lpat_var mask ],
              Static )
        in
        let fbor_pred =
          CallExpr
            ( adt_def_loc,
              "full_borrow",
              (*type arguments*) [],
              (*indices*) [],
              (*arguments*)
              [
                lpat_var "k";
                LitPat
                  (CallExpr
                     ( adt_def_loc,
                       name ^ "_full_borrow_content",
                       (*type arguments*) tparams_targs,
                       (*indices*) [],
                       (*arguments*)
                       List.map lpat_var [ "t"; "l" ],
                       Static ));
              ],
              Static )
        in
        let lft_token coef_pat =
          CoefAsn
            ( adt_def_loc,
              coef_pat,
              CallExpr
                ( adt_def_loc,
                  "lifetime_token",
                  (*type arguments*) [],
                  (*indices*) [],
                  (*arguments*)
                  [ lpat_var "k" ],
                  Static ) )
        in
        let (Some pre) =
          AstAux.list_to_sep_conj
            (List.map
               (fun asn -> (adt_def_loc, asn))
               [
                 atomic_mask_token "MaskTop";
                 fbor_pred;
                 lft_token (VarPat (adt_def_loc, "q"));
                 Operation
                   ( adt_def_loc,
                     Eq,
                     [
                       CallExpr
                         ( adt_def_loc,
                           "ref_origin",
                           [],
                           [],
                           [ LitPat (Var (adt_def_loc, "l")) ],
                           Static );
                       Var (adt_def_loc, "l");
                     ] );
               ])
            None
        in
        let pre =
          add_type_interp_asns adt_def_loc tparams
            (add_send_asns adt_def_loc send_tparams pre)
        in
        let share_pred l =
          CoefAsn
            ( adt_def_loc,
              DummyPat,
              CallExpr
                ( adt_def_loc,
                  name ^ "_share",
                  (*type arguments*) tparams_targs,
                  (*indices*) [],
                  (*arguments*)
                  List.map lpat_var [ "k"; "t"; l ],
                  if tparams_targs = [] then PredFamCall else PredCtorCall ) )
        in
        let (Some post) =
          AstAux.list_to_sep_conj
            (List.map
               (fun asn -> (adt_def_loc, asn))
               [
                 atomic_mask_token "MaskTop";
                 share_pred "l";
                 lft_token (lpat_var "q");
               ])
            None
        in
        let post = add_type_interp_asns adt_def_loc tparams post in
        let share_po =
          Func
            ( adt_def_loc,
              Lemma
                ( false
                  (*indicates whether an axiom should be generated for this lemma*),
                  None (*trigger*) ),
              vf_tparams (*type parameters*),
              None (*return type*),
              name ^ "_share_full",
              params,
              false (*nonghost_callers_only*),
              (None, None)
              (*implemented function type, with function type type arguments and function type arguments*),
              Some (pre, ("result", post)) (*contract*),
              false (*terminates*),
              None (*body*),
              false (*virtual*),
              [] (*overrides*) )
        in
        (* init_ref_S *)
        let ref_init_perm =
          CallExpr
            ( adt_def_loc,
              "ref_init_perm",
              [],
              [],
              [ lpat_var "p"; VarPat (adt_def_loc, "x") ],
              Static )
        in
        let pre_shr_asn =
          CoefAsn
            ( adt_def_loc,
              DummyPat,
              CallExpr
                ( adt_def_loc,
                  name ^ "_share",
                  (*type arguments*) tparams_targs,
                  (*indices*) [],
                  (*arguments*)
                  [
                    VarPat (adt_def_loc, "k");
                    VarPat (adt_def_loc, "t");
                    lpat_var "x";
                  ],
                  if tparams_targs = [] then PredFamCall else PredCtorCall ) )
        in
        let (Some pre) =
          AstAux.list_to_sep_conj
            (List.map
               (fun asn -> (adt_def_loc, asn))
               [
                 atomic_mask_token "Nlft";
                 ref_init_perm;
                 pre_shr_asn;
                 lft_token (VarPat (adt_def_loc, "q"));
               ])
            None
        in
        let pre =
          add_type_interp_asns adt_def_loc tparams
            (add_send_asns adt_def_loc send_tparams pre)
        in
        let post_shr_asn =
          CoefAsn
            ( adt_def_loc,
              DummyPat,
              CallExpr
                ( adt_def_loc,
                  name ^ "_share",
                  (*type arguments*) tparams_targs,
                  (*indices*) [],
                  (*arguments*)
                  [ lpat_var "k"; lpat_var "t"; lpat_var "p" ],
                  if tparams_targs = [] then PredFamCall else PredCtorCall ) )
        in
        let ref_initialized_asn =
          CoefAsn
            ( adt_def_loc,
              DummyPat,
              CallExpr
                ( adt_def_loc,
                  "frac_borrow",
                  [],
                  [],
                  [
                    lpat_var "k";
                    LitPat
                      (CallExpr
                         ( adt_def_loc,
                           "ref_initialized_",
                           [],
                           [],
                           [ lpat_var "p" ],
                           Static ));
                  ],
                  Static ) )
        in
        let (Some post) =
          AstAux.list_to_sep_conj
            (List.map
               (fun asn -> (adt_def_loc, asn))
               [
                 atomic_mask_token "Nlft";
                 lft_token (lpat_var "q");
                 post_shr_asn;
                 ref_initialized_asn;
               ])
            None
        in
        let post = add_type_interp_asns adt_def_loc tparams post in
        let init_ref_po =
          Func
            ( adt_def_loc,
              Lemma
                ( false
                  (*indicates whether an axiom should be generated for this lemma*),
                  None (*trigger*) ),
              vf_tparams (*type parameters*),
              None (*return type*),
              qualified_derived_name "init_ref_%s" name,
              [
                ( PtrTypeExpr
                    ( adt_def_loc,
                      StructTypeExpr
                        (adt_def_loc, Some name, None, [], tparams_targs) ),
                  "p" );
              ],
              false (*nonghost_callers_only*),
              (None, None)
              (*implemented function type, with function type type arguments and function type arguments*),
              Some (pre, ("result", post)) (*contract*),
              false (*terminates*),
              None (*body*),
              false (*virtual*),
              [] (*overrides*) )
        in
        let sync_pos =
          match sync_preds with
          | None -> []
          | Some sync_preds ->
              [
                gen_sync_proof_oblig adt_def_loc name lft_params tparams_with_bounds
              ]
        in
        (* SOUNDNESS (G258): S_share_memory. If all bytes of S are, or can be, in UnsafeCells, init_ref_S does not need any memory. So a share could say no more than
           that the address is valid, and safe code could get a reference to memory that is gone. This lemma shows that some of the memory is there
           whenever safe code can use the share: the lifetime is alive, the thread token is whole, and no invariant is open. Nobody calls the lemma, so
           it need not give the rest back. Some memory is enough, because the memory of a variable or heap block goes as a whole. *)
        let share_memory_pos =
          match memory_fields with
          | None -> []
          | Some (memory_fields, from_fields) ->
              let call name args = CallExpr (adt_def_loc, name, [], [], args, Static) in
              let place = call "ref_origin" [ lpat_var "l" ] in
              let pre =
                add_type_interp_asns adt_def_loc tparams
                  (add_send_asns adt_def_loc send_tparams
                     (Sep
                        ( adt_def_loc,
                          atomic_mask_token "MaskTop",
                          Sep
                            ( adt_def_loc,
                              call "thread_token" [ lpat_var "t" ],
                              Sep (adt_def_loc, lft_token (VarPat (adt_def_loc, "q")), share_pred "l") ) )))
              in
              let field_addr (fd : Mir.field_def_tr) = LitPat (AddressOf (adt_def_loc, Read (adt_def_loc, place, fd.name))) in
              let for_fields f = List.map (fun fd -> f (field_addr fd)) memory_fields in
              (* Not for a struct that can be unsized: size_of says nothing about the field that is. Nor for a struct that contains itself: the lemma could then
                 be about the share that it is for. *)
              let choices_from_fields =
                if not from_fields then []
                else
                  for_fields (fun addr -> call "field_is_shared" [ lpat_var "k"; lpat_var "t"; addr ])
                  @
                  match List.rev (for_fields (fun addr -> call "field_has_no_bytes" [ addr ])) with
                  | [] -> []
                  | last :: others -> [ List.fold_left (fun rest asn -> Sep (adt_def_loc, asn, rest)) last others ]
              in
              let choices =
                (call "place_has_memory" [ LitPat place ] :: for_fields (fun addr -> call "field_has_memory" [ addr ]))
                @ choices_from_fields
              in
              let choice_is i =
                Operation
                  ( adt_def_loc,
                    Eq,
                    [
                      Var (adt_def_loc, "i");
                      IntLit (adt_def_loc, Big_int.big_int_of_int i, (*decimal*) true, (*U suffix*) false, NoLSuffix);
                    ] )
              in
              let post =
                Sep
                  ( adt_def_loc,
                    CallExpr
                      ( adt_def_loc,
                        "exists",
                        [ ManifestTypeExpr (adt_def_loc, Int (Signed, FixedWidthRank 2)) ],
                        [],
                        [ VarPat (adt_def_loc, "i") ],
                        Static ),
                    List.fold_right
                      (fun (i, choice) rest -> IfExpr (adt_def_loc, choice_is i, choice, rest))
                      (List.mapi (fun i choice -> (i, choice)) choices)
                      (False adt_def_loc) )
              in
              let post = add_type_interp_asns adt_def_loc tparams post in
              [
                Func
                  ( adt_def_loc,
                    Lemma (false, None),
                    vf_tparams (*type parameters*),
                    None (*return type*),
                    name ^ "_share_memory",
                    [
                      lft_param "k";
                      thread_id_param "t";
                      (PtrTypeExpr (adt_def_loc, StructTypeExpr (adt_def_loc, Some name, None, [], tparams_targs)), "l");
                    ],
                    false (*nonghost_callers_only*),
                    (None, None),
                    Some (pre, ("result", post)) (*contract*),
                    false (*terminates*),
                    None (*body*),
                    false (*virtual*),
                    [] (*overrides*) );
              ]
        in
        Ok ([ share_mono_po; share_po; init_ref_po ] @ share_memory_pos @ sync_pos)

  type trait_impl = {
    trait_impl_cpn : TraitImplRd.t;
    loc : Ast.loc;
    is_unsafe : bool;
    is_negative : bool;
    of_trait : string;
    gen_args : Vf_mir_decoder.generic_arg list;
    self_ty : string; (* The struct's name if self_ty_is_struct; otherwise only for messages *)
    self_ty_is_struct : bool;
    generics : Vf_mir_decoder.generic_param_def list;
    clauses : Vf_mir_decoder.clause list;
    items : D.trait_impl_item list;
  }

  let sep loc = function
    | [] -> Ast.True loc
    | x :: xs -> List.fold_left (fun a1 a2 -> Ast.Sep (loc, a1, a2)) x xs

  let default_struct_own (loc : Ast.loc) (fds : Mir.field_def_tr list)
      (t : string) (v : string) =
    let field_own_asns =
      fds
      |> List.map @@ fun (fd : Mir.field_def_tr) ->
         let interp = fd.ty.interp in
         match
           interp.own
             (Ast.Var (loc, "t"))
             (Ast.Select (loc, Ast.Var (loc, "v"), fd.name))
         with
         | Ok asn -> asn
         | Error msg ->
             Ast.static_error loc
               (Printf.sprintf
                  "Error while building default .own predicate conjunct for \
                   field %s: %s"
                  fd.name msg)
               None
    in
    sep loc field_own_asns

  let pointer_within_limits_asn loc l =
    Ast.Operation
      ( loc,
        Eq,
        [
          Ast.CallExpr
            (loc, "pointer_within_limits", [], [], [ Ast.LitPat l ], Ast.Static);
          Ast.True loc;
        ] )

  let default_struct_share (loc : Ast.loc) (fds : Mir.field_def_tr list)
      (k : string) (t : string) (l : string) =
    let field_share_asns =
      fds
      |> List.map @@ fun (fd : Mir.field_def_tr) ->
         let interp = fd.ty.interp in
         let lf =
           Ast.AddressOf (loc, Read (loc, Ast.Var (loc, "l"), fd.name))
         in
         match interp.shr (Ast.Var (loc, "k")) (Ast.Var (loc, "t")) lf with
         | Ok asn -> Ast.Sep (loc, pointer_within_limits_asn loc lf, asn)
         | Error msg ->
             Ast.static_error loc
               (Printf.sprintf
                  "Error while building default .share predicate conjunct for \
                   field %s: %s"
                  fd.name msg)
               None
    in
    sep loc field_share_asns

  (* SOUNDNESS (G303, G307): `init_ref_share` makes a reference from a share. The shares of the fields say nothing about the alignment or the
     padding of the struct, and there may be no fields to speak of. So each default share also says that there is a whole struct at `l`. *)
  let shareable_place_asn loc =
    Ast.CoefAsn
      ( loc,
        DummyPat,
        CallExpr
          (loc, "shareable_place", [], [], [ LitPat (Var (loc, "k")); LitPat (Var (loc, "l")) ], Static) )

  (* The program's definitions of type predicate p for the ADT called name (the same search as user_provided_type_pred_defs_for below). *)
  let user_provided_type_pred_defs_for_name name (ghost_decls : Ast.decl list) p =
    let rec iter modulePath decls =
      if not (String.starts_with ~prefix:modulePath name) then []
      else
        decls
        |> Util.flatmap @@ function
           | Ast.TypePredDef
               ( _,
                 _,
                 ( IdentTypeExpr (_, None, sn)
                 | ConstructedTypeExpr (_, sn, _) ),
                 p',
                 body )
             when String.ends_with ~suffix:sn name
                  && (if modulePath = "" then sn else modulePath ^ "::" ^ sn)
                     = name
                  && p' = p ->
               [ body ]
           | ModuleDecl (loc, moduleName, _, decls') ->
               let modulePath =
                 if modulePath = "" then moduleName
                 else modulePath ^ "::" ^ moduleName
               in
               iter modulePath decls'
           | _ -> []
    in
    iter "" ghost_decls

  let translate_adt_def (ghost_decl_map : (string * Ast.decl) list)
      (ghost_decls : Ast.decl list) (trait_impls : trait_impl list) (plain_structs : string list)
      (adt_def_cpn : AdtDefRd.t) =
    let open AdtDefRd in
    let id_cpn = id_get adt_def_cpn in
    let def_path = translate_adt_def_id @@ D.decode_adt_def_id id_cpn in
    if TrName.is_from_std_lib def_path then Ok None
    else
      let name = TrName.translate_def_path def_path in
      let* generics =
        hir_generics_get adt_def_cpn
        |> HirGenericsRd.params_get_list
        |> ListAux.try_map @@ fun param_cpn ->
           let* l =
             translate_span_data (HirGenericParamRd.span_get param_cpn)
           in
           let name =
             match
               HirGenericParamRd.name_get param_cpn |> HirGenericParamNameRd.get
             with
             | Plain ident -> IdentRd.name_get ident |> SymbolRd.name_get
             | Fresh _ ->
                 raise
                   (Ast.StaticError
                      ( l,
                        "Structs with inferred type parameters are not yet \
                         supported",
                        None ))
           in
           match
             HirGenericParamRd.kind_get param_cpn |> HirGenericParamKindRd.get
           with
           | Lifetime -> Ok (`Lifetime name)
           | Type -> Ok (`Type name)
           | Const -> Ok (`Const name)
      in
      (* Type and const parameters are kept in declaration order, which is the order
         in which rustc supplies the corresponding generic arguments at use sites. *)
      let tparams =
        Util.flatmap (function (`Type x | `Const x) -> [ x ] | _ -> []) generics
      in
      let type_tparams =
        Util.flatmap (function `Type x -> [ x ] | _ -> []) generics
      in
      let tparams_with_bounds =
        generics |> Util.flatmap @@ function
          | `Type x -> [ (x, { Ast.sized = Verifast0.tparam_is_uppercase x }) ]
          | `Const x -> [ (x, { Ast.sized = false }) ]
          | _ -> []
      in
      let lft_params =
        Util.flatmap (function `Lifetime x -> [ x ] | _ -> []) generics
      in
      let vf_tparams = lft_params @ tparams in
      let vf_tparams_with_bounds = Ast.unbounded_tparams lft_params @ tparams_with_bounds in
      let variances = variances_get_list adt_def_cpn in
      let variants_cpn = variants_get_list adt_def_cpn in
      let decoded_variants = List.map D.decode_variant_def variants_cpn in
      (* The variants, with some fields F such that sizeof(F) = 0 && F.ty.OWN = True filtered out
       * The latter condition is exploited in gen_drop_contract.
       *)
      let decoded_variants_no_zst = decoded_variants |> List.map @@ function ({span; name; fields}: D.variant_def) ->
        let fields = fields |> List.filter (function ({ty={kind=Adt {id={name=("std::marker::PhantomData"|"core::marker::PhantomData")}}}}: D.variant_def_field_def) -> false | _ -> true) in
        ({span; name; fields}: D.variant_def)
      in
      let* variants = ListAux.try_map translate_variant_def decoded_variants in
      let* variants_no_zst = ListAux.try_map translate_variant_def decoded_variants_no_zst in
      let span_cpn = def_span_get adt_def_cpn in
      let* def_loc = translate_span_data span_cpn in
      let clauses =
        clauses_get_list adt_def_cpn
        |> List.map D.decode_clause
        |> List.map decode_clause
      in
      let sized_tparams = compute_sized_tparams clauses in
      let unsized_tparams = List.filter (fun x -> not (List.mem x sized_tparams)) type_tparams in
      let oblig_tparams = tparams_in_obligs unsized_tparams tparams_with_bounds in
      let oblig_vf_tparams = Ast.unbounded_tparams lft_params @ oblig_tparams in
      let send_tparams = compute_send_tparams clauses in
      let tparams_targs =
        List.map (fun x -> Ast.IdentTypeExpr (def_loc, None, x)) vf_tparams
      in
      let vis_cpn = vis_get adt_def_cpn in
      let* vis = translate_visibility @@ D.decode_visibility vis_cpn in
      let is_local = is_local_get adt_def_cpn in
      let kind_cpn = kind_get adt_def_cpn in
      let* kind, fds, fds_no_zst, def, aux_decls =
        match AdtKindRd.get kind_cpn with
        | StructKind ->
            (* Soundness: VeriFast takes each field to be aligned. *)
            if is_packed_get adt_def_cpn then
              Ast.static_error def_loc "Structs with repr(packed) are not supported" None;
            let [ variant_def ] = variants in
            let fds = variant_def.fields in
            let [ variant_def_no_zst ] = variants_no_zst in
            let fds_no_zst = variant_def_no_zst.fields in
            let field_defs_no_zst = List.map translate_to_vf_field_def fds_no_zst in
            let struct_decl =
              Ast.Struct
                ( def_loc,
                  name,
                  vf_tparams,
                  Left
                    ( (*base_spec list*) [],
                      (*field list*) field_defs_no_zst,
                      (*instance_pred_decl list*) [],
                      (*is polymorphic*) false ),
                  (*struct_attr list*)
                  (if is_repr_c_get adt_def_cpn then [ Ast.ReprC ] else [])
                  @ (if has_explicit_align_get adt_def_cpn then [ Ast.RustExplicitAlign ] else [])
                  @
                  (* The translator drops only PhantomData fields (see above), which have size 0 and alignment 1, so they
                     do not affect the repr(C) layout of the other fields. *)
                  match Stdint.Uint64.to_int (c_layout_min_align_get adt_def_cpn) with
                  | 0 -> []
                  | min_align -> [ Ast.RustReprCLayout min_align ] )
            in
            let struct_typedef_aux =
              Ast.TypedefDecl
                ( def_loc,
                  StructTypeExpr (def_loc, Some name, None, [], tparams_targs),
                  name,
                  lft_params @ tparams )
            in
            Ok (Mir.Struct, fds, fds_no_zst, struct_decl, [struct_typedef_aux])
        | EnumKind ->
            let _, simple_name = split_item_name name in
            let ctors =
              (* VeriFast does not support zero-ctor inductives, so add a dummy ctor. *)
              if variants = [] then [ Ast.Ctor (def_loc, simple_name ^ "::Dummy", []) ]
              else
                variants
                |> List.map @@ fun Mir.{ loc; name = variant_name; fields } ->
                   let ps =
                     fields
                     |> List.map @@ fun Mir.{ name; ty } -> (name, ty.vf_ty)
                   in
                   Ast.Ctor (loc, simple_name ^ "::" ^ variant_name, ps)
            in
            let decl = Ast.Inductive (def_loc, name, vf_tparams, ctors, RustEnum) in
            (* PROTOTYPE (enum variant places). Declare, for each field j of variant i, the uninterpreted
               function `E#variant_i_field_ptr_j(l: *E) -> *T` that gives the field's address. Its existence
               is what allows taking the address of `(P as V).f` (see `check_expr_core`) and the ghost commands
               `open_enum_variant_shared` / `close_enum_variant_shared` (see verifast.ml), for any non-generic enum.
               Only an enum whose layout keeps the tag apart from every variant field (see the exporter) also gets
               the marker `E#tag_apart_from_fields`, which is what allows `open_enum_variant` /
               `close_enum_variant`: those hand out full ownership of the fields. *)
            let tag_apart_marker_decls =
              if not (tag_apart_from_fields_get adt_def_cpn) || vf_tparams <> [] then []
              else
                [ Ast.Func
                    ( def_loc, Fixpoint, [],
                      Some (ManifestTypeExpr (def_loc, Bool)),
                      name ^ "#tag_apart_from_fields",
                      [],
                      false, (None, None), None, false, None, false, [] ) ]
            in
            let variant_field_ptr_decls =
              if vf_tparams <> [] then []
              else
                variants
                |> List.mapi (fun i Mir.{ fields } ->
                       fields
                       |> List.mapi (fun j Mir.{ ty } ->
                              Ast.Func
                                ( def_loc, Fixpoint, [],
                                  Some (PtrTypeExpr (def_loc, ty.vf_ty)),
                                  Printf.sprintf "%s#variant_%d_field_ptr_%d" name i j,
                                  [ (PtrTypeExpr (def_loc, ConstructedTypeExpr (def_loc, name, [])), "l") ],
                                  false, (None, None), None, false, None, false, [] )))
                |> List.flatten
            in
            (* TRUSTED (Ch28): `is_plain_enum(typeid(E)) == true` for an enum E of this crate (see rust_belt/general.rsspec).
               This looks at rustc's types of the fields, where UnsafeCell is still there. Only for an enum without type or const parameters,
               whose fields are all integers, bool, char, raw pointers or shared references: not a type whose share a crate can define. *)
            let freeze_lemmas =
              let is_plain (fd : D.variant_def_field_def) =
                match fd.ty.kind with
                | Bool | Int _ | UInt _ | Char | RawPtr _ -> true
                | Ref { mutability = Not } -> true
                | _ -> false
              in
              if not is_local || tparams <> [] || variants = [] ||
                 not (List.for_all (fun (v : D.variant_def) -> List.for_all is_plain v.fields) decoded_variants)
              then []
              else
                let freeze_expr =
                  let targs = List.map (fun x -> Ast.IdentTypeExpr (def_loc, None, x)) vf_tparams in
                  Ast.CallExpr
                    ( def_loc, "is_plain_enum", [], [],
                      [ LitPat (Typeid (def_loc, TypeExpr (ConstructedTypeExpr (def_loc, name, targs)))) ],
                      Static )
                in
                [ Ast.Func
                    ( def_loc,
                      Lemma (true, Some freeze_expr),
                      Ast.unbounded_tparams vf_tparams,
                      None,
                      qualified_derived_name "is_plain_enum_%s_lemma" name,
                      [],
                      false,
                      (None, None),
                      Some (True def_loc, ("result", Ast.Operation (def_loc, Eq, [ freeze_expr; True def_loc ]))),
                      false,
                      Some
                        ( [ Ast.ExprStmt (CallExpr (def_loc, "#assume", [], [], [ LitPat (False def_loc) ], Static)) ],
                          def_loc ),
                      false,
                      [] ) ]
            in
            (* TRUSTED (enum-share, 2026-12-24): the share of a PLAIN-SHARED enum E is defined as
                 pred E_share(k, t, l) = exists::<E>(?v) &*& [_]frac_borrow(k, mk_points_to::<E>(l, v)) &*& [_](<E>.own)(t, v);
               i.e. during k the bytes at l hold a fixed value v that can be read with a part of k's token, and v satisfies E's own.
               PLAIN-SHARED, from rustc's types: E is an enum of this crate with variants, without lifetime, type or const parameters,
               Freeze (no UnsafeCell in its bytes), the program defines no .own for it, and each field of each variant is bool, char, an
               integer, a raw pointer or a plain struct (plain_structs). Then E's own is pure (no chunks), so [_]own loses nothing.
               Why this is the share that the general lemmas (share_full_borrow, share_full_borrow_Freeze, share_Freeze_begin,
               init_ref_share, init_ref_frozen, share_ref_begin, share_mono, Sync::sync, produce_const_ref) produce for such an E:
               a full borrow can be fractured (full_borrow_into_frac), a borrow of a part of the bytes is one of the bytes
               (frac_borrow_implies_scaled), the others hand out a read of the bytes for k themselves, and a pure own is free.
               The marker `E#plain_share` lets this definition through the G262 check (verifast1.ml); a program cannot write it. *)
            let plain_share_decls =
              let rec plain_share_field (ty : D.ty) =
                match ty.kind with
                | Bool | Int _ | UInt _ | Char | RawPtr _ -> true
                | D.Adt { id; kind = D.StructKind; substs = [] } -> List.mem (translate_adt_def_id id) plain_structs
                | _ -> false
              in
              let user_defines_own =
                user_provided_type_pred_defs_for_name name ghost_decls "own" <> []
              in
              if not is_local || vf_tparams <> [] || variants = [] || not (is_freeze_get adt_def_cpn) || user_defines_own ||
                 not (List.for_all (fun (v : D.variant_def) -> List.for_all (fun (fd : D.variant_def_field_def) -> plain_share_field fd.ty) v.fields) decoded_variants)
              then []
              else Rust_parser.share_pred_decls_for_plain_enum def_loc name
            in
            Ok (Mir.Enum, [], [], decl, Rust_parser.own_pred_decls_for_enum def_loc name ctors vf_tparams @ tag_apart_marker_decls @ variant_field_ptr_decls @ freeze_lemmas @ plain_share_decls)
        | UnionKind -> failwith "Todo: AdtDef::Union"
        | Undefined _ -> Error (`TrAdtDef "Unknown ADT kind")
      in
      let user_provided_type_pred_defs_for p =
        let rec iter modulePath decls =
          if not (String.starts_with ~prefix:modulePath name) then []
          else
            decls
            |> Util.flatmap @@ function
               | Ast.TypePredDef
                   ( _,
                     _,
                     ( IdentTypeExpr (_, None, sn)
                     | ConstructedTypeExpr (_, sn, _) ),
                     p',
                     body )
                 when String.ends_with ~suffix:sn name
                      && (if modulePath = "" then sn else modulePath ^ "::" ^ sn)
                         = name
                      && p' = p ->
                   [ body ]
               | ModuleDecl (loc, moduleName, _, decls') ->
                   let modulePath =
                     if modulePath = "" then moduleName
                     else modulePath ^ "::" ^ moduleName
                   in
                   iter modulePath decls'
               | _ -> []
        in
        iter "" ghost_decls
      in
      let* full_bor_content, proof_obligs, delayed_proof_obligs, aux_decls' =
        if is_local && AdtKindRd.get kind_cpn = StructKind then (
          let user_provided_own_defs = user_provided_type_pred_defs_for "own" in
          let user_provided_share_defs =
            user_provided_type_pred_defs_for "share"
          in
          let has_public_fields =
            List.exists (fun x -> x.Mir.vis = Public) fds
          in
          (* SOUNDNESS (G347). Other crates can make a value of a public struct without fields, and they prove nothing for it. So its own must hold for
             every value: it is the default one, and that is true, not false. This goes by the declared visibility: a type in a private module can be
             reached through a type alias or an associated type. *)
          let others_can_make_it = vis = Mir.Public && fds = [] in
          if
            others_can_make_it
            && (user_provided_own_defs <> [] || user_provided_share_defs <> [])
          then
            Ast.static_error def_loc
              "User-provided .own or .share predicates for public structs without \
               fields are not supported: other crates can make a value of such a struct"
              None;
          if
            has_public_fields
            && (user_provided_own_defs <> [] || user_provided_share_defs <> [])
          then
            Ast.static_error def_loc
              "User-provided .own or .share predicates for structs with public \
               fields are not yet supported"
              None;
          let field_types =
            decoded_variants
            |> Util.flatmap @@ fun ({fields}: D.variant_def) ->
               fields |> List.map @@ fun ({ty}: D.variant_def_field_def) ->
                  decode_ty ty
          in
          let field_types_no_zst =
            decoded_variants_no_zst
            |> Util.flatmap @@ fun ({fields}: D.variant_def) ->
               fields |> List.map @@ fun ({ty}: D.variant_def_field_def) ->
                  decode_ty ty
          in
          let send_impls =
            trait_impls
            |> List.filter (fun { of_trait; self_ty } ->
                    (of_trait = "std::marker::Send"
                    || of_trait = "core::marker::Send")
                    && self_ty = name)
          in
          let sync_impls =
            trait_impls
            |> List.filter (fun { of_trait; self_ty } ->
                    (of_trait = "std::marker::Sync"
                    || of_trait = "core::marker::Sync")
                    && self_ty = name)
          in
          (* If send_preds = None, it means this ADT is never Send.
             If send_preds = Some xs, then xs is a list of type parameters such that if any of them are not Send, then this ADT is not Send.
             Note that Some [] is always a valid value for send_preds, and that if Some xs is a valid value, then Some (xs @ ys) is also a valid value.
             Similarly, if sync_preds = None, it means this ADT is never Sync.
             If sync_preds = Some xs, then xs is a list of type parameters such that if any of them are not Sync, then this ADT is not Sync.
             xs may contain duplicates. *)
          let send_preds, sync_preds =
            (* Computes the pairs (impl type param x, ADT type param y) such that the impl's self type has x itself as the
               argument for y. An impl can be for some instantiations of the ADT only, as in
               `unsafe impl<K: Send> Send for NodeRef<marker::Owned, K>`. ADT params whose argument is not an impl type param
               are in no pair, so the impl's clauses say nothing about them. That is sound: leaving conditions out of
               send_preds/sync_preds only makes the proof obligations stronger. *)
            let get_impl_type_param_map loc trait_impl_cpn =
              let [ `Type (`Adt (_, _, self_ty_gen_args)) ] =
                TraitImplRd.gen_args_get_list trait_impl_cpn
                |> List.map D.decode_generic_arg
                |> List.map decode_generic_arg
              in
              match Util.zip generics self_ty_gen_args with
              | None ->
                  Ast.static_error loc
                    "Number of trait self type generic arguments does not \
                     match ADT generic parameter list"
                    None
              | Some bs ->
                  bs
                  |> List.filter_map (function
                       | `Type y, `Type (`Param x) -> Some (x, y)
                       | _ -> None)
            in
            let check_impl_generics_matches_adt loc trait_impl_cpn =
              let impl_generics =
                TraitImplRd.generics_get_list trait_impl_cpn
                |> List.map decode_generic_param
              in
              if impl_generics <> generics then
                Ast.static_error loc
                  "Impl generic parameter names must match ADT generic \
                   parameter names"
                  None;
              let [ `Type (`Adt (_, _, self_ty_gen_args)) ] =
                TraitImplRd.gen_args_get_list trait_impl_cpn
                |> List.map D.decode_generic_arg
                |> List.map decode_generic_arg
              in
              match Util.zip impl_generics self_ty_gen_args with
              | None ->
                  Ast.static_error loc
                    "Number of trait self type generic arguments does not \
                     match impl generic parameter list"
                    None
              | Some bs -> (
                  bs
                  |> List.iter @@ function
                     | `Type x, `Type (`Param y) when x = y -> ()
                     | `Lifetime x, `Lifetime y when x = y -> ()
                     | _ ->
                         Ast.static_error loc
                           "Trait self type generic arguments do not match \
                            impl generic parameter list"
                           None)
            in
            let check_impl_covers_adt { loc; trait_impl_cpn } =
              check_impl_generics_matches_adt loc trait_impl_cpn;
              let impl_clauses =
                TraitImplRd.clauses_get_list trait_impl_cpn
                |> List.map D.decode_clause
                |> List.map decode_clause
              in
              impl_clauses
              |> List.iter @@ fun impl_clause ->
                 if not (List.mem impl_clause clauses) then
                   let string_of_clauses clauses =
                     String.concat ", " (List.map string_of_clause clauses)
                   in
                   Ast.static_error loc
                     (Printf.sprintf
                        "Trait generic parameter constraint %s does not match \
                         any of the ADT generic parameter constraints %s"
                        (string_of_clause impl_clause)
                        (string_of_clauses clauses))
                     None
            in
            let get_impl_clauses { loc; trait_impl_cpn } =
              let impl_type_param_map =
                get_impl_type_param_map loc trait_impl_cpn
              in
              let impl_clauses =
                TraitImplRd.clauses_get_list trait_impl_cpn
                |> List.map D.decode_clause
                |> List.map decode_clause
              in
              impl_clauses
              |> Util.flatmap (function
                   | `Trait (trait_name', `Type (`Param x) :: _) ->
                       impl_type_param_map
                       |> List.filter_map (fun (x', y) ->
                              if x' = x then
                                Some (y, canonicalize_item_name trait_name')
                              else None)
                   | _ -> [])
            in
            let preds_union preds1 preds2 =
              match (preds1, preds2) with
              | Some xs1, Some xs2 ->
                  Some (xs1 @ xs2) (* May introduce duplicates *)
              | _ -> None
            in
            let preds_intersection preds1 preds2 =
              match (preds1, preds2) with
              | Some xs1, Some xs2 ->
                  Some (List.filter (fun x -> List.mem x xs2) xs1)
              | Some xs1, None -> Some xs1
              | None, Some xs2 -> Some xs2
              | None, None -> None
            in
            let rec send_preds_of = function
              | `Param x -> Some [ x ]
              | `RawPtr -> None
              | `Adt ("std::ptr::NonNull", _, _) -> None
              | `Adt
                  ( ( "std::cell::UnsafeCell" | "std::marker::PhantomData"
                    | "std::boxed::Box" | "std::option::Option" ),
                    _,
                    [ `Type tp ] ) ->
                  send_preds_of tp
              | _ -> Some []
              (* Conservatively assume the type is always Send. TODO: Make this more precise. *)
            in
            let rec sync_preds_of = function
              | `Param x -> Some [ x ]
              | `RawPtr -> None
              | `Adt ("std::ptr::NonNull", _, _) -> None
              | `Adt ("std::cell::UnsafeCell", _, _) -> None
              | `Adt
                  ( ( "std::marker::PhantomData" | "std::boxed::Box"
                    | "std::option::Option" ),
                    _,
                    [ `Type tp ] ) ->
                  sync_preds_of tp
              | _ -> Some []
              (* Conservatively assume the type is always Sync. TODO: Make this more precise. *)
            in
            let send_preds =
              field_types
              |> List.fold_left
                   (fun preds ty -> preds_union preds (send_preds_of ty))
                   (Some [])
            in
            let negative_send_impls, positive_send_impls =
              send_impls |> List.partition (fun { is_negative } -> is_negative)
            in
            let send_preds =
              match send_preds with
              | None -> None
              | Some xs -> (
                  match negative_send_impls with
                  | [] -> Some xs
                  | impl :: _ ->
                      check_impl_covers_adt impl;
                      (* OK, this negative impl covers all instantiations of the ADT so it cancels out the implicit send *)
                      None)
            in
            let send_preds =
              send_preds
              |> Option.map @@ List.map @@ fun x -> (x, "std::marker::Send")
            in
            let send_preds =
              positive_send_impls
              |> List.fold_left
                   (fun preds trait_impl ->
                     preds_intersection preds (Some (get_impl_clauses trait_impl)))
                   send_preds
            in
            let sync_preds =
              field_types
              |> List.fold_left
                   (fun preds ty -> preds_union preds (sync_preds_of ty))
                   (Some [])
            in
            let negative_sync_impls, positive_sync_impls =
              sync_impls |> List.partition (fun { is_negative } -> is_negative)
            in
            let sync_preds =
              match sync_preds with
              | None -> None
              | Some xs -> (
                  match negative_sync_impls with
                  | [] -> Some xs
                  | impl :: _ ->
                      check_impl_covers_adt impl;
                      None)
            in
            let sync_preds =
              sync_preds
              |> Option.map @@ List.map @@ fun x -> (x, "std::marker::Sync")
            in
            let sync_preds =
              positive_sync_impls
              |> List.fold_left
                   (fun preds trait_impl ->
                     preds_intersection preds (Some (get_impl_clauses trait_impl)))
                   sync_preds
            in
            (send_preds, sync_preds)
          in
          let* full_bor_content =
            gen_adt_full_borrow_content kind name tparams lft_params variants_no_zst
              def_loc (match user_provided_own_defs with [ Right(_, Some _, _) ] -> true | _ -> false)
          in
          let variable_occurs_in_expr x e =
            let rec iter acc e =
              match e with
              | Ast.Var (_, y) when x = y -> true
              | _ -> Ast.expr_fold_open iter acc e
            in
            iter false e
          in
          (* SOUNDNESS (G283). The default own and share of a struct with public fields are those of the fields. If the compiler decides that the struct is
             Send, then so are its fields, and nothing has to be proved. An explicit impl says nothing about the fields, so S_send is needed. The same goes
             for Sync. (Without public fields, the default share is true, and the default own is false, or true for G347's structs.) *)
          let has_positive_impl impls = List.exists (fun { is_negative } -> not is_negative) impls in
          let default_own_needs_send = has_public_fields && has_positive_impl send_impls in
          let default_share_needs_sync = has_public_fields && has_positive_impl sync_impls in
          let own_proof_obligs =
            match send_preds with
            | Some xs when
                (* SOUNDNESS (G272). S_send can be left out only if <S>.own clearly does not depend on the thread. In `type_pred_def <S>.own = S_own`, the
                   body is elsewhere, so S_send is needed. *)
                match user_provided_own_defs with
                | [] -> default_own_needs_send
                | [ Right ([ t; v ], _, body) ] -> variable_occurs_in_expr t body
                | _ -> true
              ->
                [
                  gen_send_proof_oblig def_loc name tparams oblig_vf_tparams
                ]
            | _ -> []
          in
          let own_variance_proof_obligs, upcast_lemmas, share_variance_proof_obligs =
            if
              (user_provided_own_defs <> [] || user_provided_share_defs <> [])
              && List.exists
                   (fun variance -> variance <> VarianceRd.Invariant)
                   variances
            then
              let own_obligs, (upcast_lemmas, (place_lemmas, share_obligs)) =
                gen_own_variance_proof_oblig def_loc name lft_params tparams_with_bounds unsized_tparams
                  variances fds_no_zst
              in
              ( (if user_provided_own_defs <> [] then own_obligs else []),
                (if user_provided_share_defs <> [] then upcast_lemmas @ place_lemmas else upcast_lemmas),
                if user_provided_share_defs <> [] then share_obligs else [] )
            else ([], [], [])
          in
          let own_proof_obligs = own_variance_proof_obligs @ own_proof_obligs in
          let* share_proof_obligs =
            if user_provided_share_defs <> [] then
              let sync_preds =
                match sync_preds with
                | None -> None
                | Some _ -> (
                    match user_provided_share_defs with
                    | [ Right ([ k; t; l ], _, body) ]
                      when not (variable_occurs_in_expr t body) ->
                        None
                    | _ -> sync_preds)
              in
              gen_share_proof_obligs def lft_params oblig_tparams send_tparams
                sync_preds
                (if is_cells_only_get adt_def_cpn then Some (fds_no_zst, share_memory_from_fields_get adt_def_cpn) else None)
            else if default_share_needs_sync then
              Ok [ gen_sync_proof_oblig def_loc name lft_params oblig_tparams ]
            else Ok []
          in
          (* SOUNDNESS (G274, G280). Safe code can copy a value of a Copy type out of a shared reference, and it proves nothing for the copy. So share must
             give the permission to read the value, and own for it, as often as one likes. That is what S_copy says. It also covers a copy of an owned value:
             S_share_full turns the value into a shared one for as long as the copy takes.
             If own and share are those of the fields, nothing has to be proved: the fields are Copy too. If there are only private fields and the program
             defines neither, then own is false, and so must share be. It can't be true, as it is for other types: a constant `&S { x: 0 }` then gives a
             shared reference to a value for which own does not hold. *)
          let implements_copy = implements_copy_get adt_def_cpn in
          if implements_copy && user_provided_own_defs <> [] && user_provided_share_defs = [] then
            Ast.static_error def_loc
              "A struct that implements Copy and has a user-provided .own predicate needs a user-provided .share predicate too, from which lemma S_copy can \
               be proved (where S is the name of the struct)"
              None;
          let copy_proof_obligs =
            if implements_copy && user_provided_share_defs <> [] then
              [ gen_copy_proof_oblig def_loc name lft_params oblig_tparams ]
            else []
          in
          let share_proof_obligs = share_variance_proof_obligs @ share_proof_obligs @ copy_proof_obligs in
          let structTypeExpr =Ast.StructTypeExpr (def_loc, Some name, None, [], tparams_targs) in
          let type_pred_defs =
            (if user_provided_own_defs <> [] then []
             else
               [
                 (let inputParamCount, body =
                    if has_public_fields || others_can_make_it then
                      (None, default_struct_own def_loc fds_no_zst "t" "v")
                    else begin
                      placeholder_structs := name :: !placeholder_structs;
                      (Some 2, False def_loc)
                    end
                  in
                  Ast.TypePredDef
                    ( def_loc,
                      vf_tparams,
                      structTypeExpr,
                      "own",
                      Right ([ "t"; "v" ], inputParamCount, body) ));
               ])
            @ [
                Ast.TypePredDef
                  ( def_loc,
                    vf_tparams,
                    structTypeExpr,
                    "full_borrow_content",
                    Left (def_loc, name ^ "_full_borrow_content") );
              ]
            @
            if user_provided_share_defs <> [] then []
            else
              [
                (let inputParamCount, body =
                   let place_asn = shareable_place_asn def_loc in
                   if has_public_fields || others_can_make_it then
                     (None, Ast.Sep (def_loc, place_asn, default_struct_share def_loc fds_no_zst "k" "t" "v"))
                   else begin
                     placeholder_structs := name :: !placeholder_structs;
                     (Some 3, if implements_copy then False def_loc else place_asn)
                   end
                 in
                 Ast.TypePredDef
                   ( def_loc,
                     vf_tparams,
                     structTypeExpr,
                     "share",
                     Right ([ "k"; "t"; "l" ], inputParamCount, body) ));
              ]
          in
          let delayed_proof_obligs =
            if user_provided_own_defs <> [] then
              let is_trivially_droppable =
                fds
                |> List.for_all @@ fun (fd : Mir.field_def_tr) ->
                   (not fd.needs_drop) || type_is_trivially_droppable fd.ty.vf_ty
              in
              if is_trivially_droppable || implements_drop_get adt_def_cpn then
                []
              else
                [
                  (fun adt_defs ->
                    gen_adt_drop_proof_oblig adt_defs def_loc name oblig_vf_tparams
                      (List.map
                         (fun (fd : Mir.field_def_tr) ->
                           (fd.loc, fd.name, fd.ty))
                         fds_no_zst));
                ]
            else []
          in
          let send_lemmas =
            let mk_send_lemma rhs =
              let post =
                Ast.Operation (def_loc, Eq, [
                  mk_send_expr def_loc structTypeExpr;
                  rhs
                ])
              in
              Ast.Func
                ( def_loc,
                  Lemma
                    ( true
                      (*indicates whether an axiom should be generated for this lemma*),
                      Some (mk_send_expr def_loc structTypeExpr)),
                  Ast.unbounded_tparams vf_tparams (*type parameters*),
                  None (*return type*),
                  qualified_derived_name "is_Send_%s_lemma" name,
                  [],
                  false (*nonghost_callers_only*),
                  (None, None)
                  (*implemented function type, with function type type arguments and function type arguments*),
                  Some (True def_loc, ("result", post)) (*contract*),
                  false (*terminates*),
                  Some
                    ( [
                        ExprStmt
                          (CallExpr
                            ( def_loc,
                              "#assume",
                              [],
                              [],
                              [ LitPat (False def_loc) ],
                              Static ));
                      ],
                      def_loc )
                  (*body*),
                  false (*virtual*),
                  [] (*overrides*) )
            in
            match send_preds with
              None -> [mk_send_lemma (Ast.False def_loc)]
            | Some xs ->
              let send_tparams =
                List.filter
                  (fun x ->
                    List.mem (x, "std::marker::Send") xs
                    || List.mem x send_tparams)
                  tparams
              in
              let sync_tparams =
                List.filter
                  (fun x -> List.mem (x, "std::marker::Sync") xs)
                  tparams
              in
              let rhs_conjuncts =
                List.map (mk_send_tparam_expr def_loc) send_tparams @
                List.map (mk_sync_tparam_expr def_loc) sync_tparams
              in
              if rhs_conjuncts = [] then [] else
              [mk_send_lemma (List.fold_left (fun e e1 -> Ast.Operation (def_loc, And, [e; e1])) (mk_send_expr def_loc structTypeExpr) rhs_conjuncts)]
          in
          let sync_lemmas =
            let mk_sync_lemma rhs =
              let post =
                Ast.Operation (def_loc, Eq, [
                  mk_sync_expr def_loc structTypeExpr;
                  rhs
                ])
              in
              Ast.Func
                ( def_loc,
                  Lemma
                    ( true
                      (*indicates whether an axiom should be generated for this lemma*),
                      Some (mk_sync_expr def_loc structTypeExpr)),
                  Ast.unbounded_tparams vf_tparams (*type parameters*),
                  None (*return type*),
                  qualified_derived_name "is_Sync_%s_lemma" name,
                  [],
                  false (*nonghost_callers_only*),
                  (None, None)
                  (*implemented function type, with function type type arguments and function type arguments*),
                  Some (True def_loc, ("result", post)) (*contract*),
                  false (*terminates*),
                  Some
                    ( [
                        ExprStmt
                          (CallExpr
                            ( def_loc,
                              "#assume",
                              [],
                              [],
                              [ LitPat (False def_loc) ],
                              Static ));
                      ],
                      def_loc )
                  (*body*),
                  false (*virtual*),
                  [] (*overrides*) )
            in
            match sync_preds with
              None -> [mk_sync_lemma (Ast.False def_loc)]
            | Some sync_preds ->
              let sync_tparams =
                List.filter
                  (fun x -> List.mem (x, "std::marker::Sync") sync_preds)
                  tparams
              in
              let rhs_conjuncts =
                List.map (mk_sync_tparam_expr def_loc) sync_tparams
              in
              if rhs_conjuncts = [] then [] else
              [mk_sync_lemma (List.fold_left (fun e e1 -> Ast.Operation (def_loc, And, [e; e1])) (mk_sync_expr def_loc structTypeExpr) rhs_conjuncts)]
          in
          (* The lemmas below say that the struct is Send (Sync) iff its fields are, as the auto traits do. G284 left them out if an UnsafeCell might
             occur in a field's type, because VeriFast read UnsafeCell<T> as T; that is retired (G266 stage 4): UnsafeCell<T> has a typeid of its
             own, with its own is_Send and is_Sync (general.rsspec). They are still left out if a field's type has, or an associated type in it may
             stand for, a kind of type that is not listed in ty_has_unlisted_kind (or one that rustc cannot resolve). *)
          let fields = decoded_variants |> Util.flatmap @@ fun ({fields}: D.variant_def) -> fields in
          let field_tys = fields |> List.map @@ fun ({ty}: D.variant_def_field_def) -> ty in
          (* A field type with an associated type that stands for a type of an unlisted kind, or that is not known (the exporter's
             `alias_may_have_unsafe_cell`, a name from G284) *)
          let alias_may_be_unlisted = fields |> List.exists @@ fun (fd : D.variant_def_field_def) -> fd.alias_may_have_unsafe_cell in
          let cell_content (ty : D.ty) =
            match ty.kind with
            | Adt { id; substs = [ { kind = Type ty } ] } when translate_adt_def_id id = "std::cell::UnsafeCell" -> Some ty
            | _ -> None
          in
          let can_define_send = not (alias_may_be_unlisted || List.exists ty_has_unlisted_kind field_tys) in
          let has_cell_field = List.exists (fun ty -> cell_content ty <> None) field_tys in
          let can_define_sync = has_cell_field || can_define_send in
          let send_def_lemmas =
            if send_impls <> [] || not can_define_send then [] else
            [
              let rhs =
                let rhs_conjuncts =
                  fds |> List.map (fun fd -> mk_send_expr def_loc fd.Mir.ty.Mir.vf_ty)
                in
                List.fold_left (fun e e1 -> Ast.Operation (def_loc, And, [e; e1])) (Ast.True def_loc) rhs_conjuncts
              in
              let post =
                Ast.Operation (def_loc, Eq, [
                  mk_send_expr def_loc structTypeExpr;
                  rhs
                ])
              in
              Ast.Func
                ( def_loc,
                  Lemma
                    ( true
                      (*indicates whether an axiom should be generated for this lemma*),
                      Some (mk_send_expr def_loc structTypeExpr)),
                  Ast.unbounded_tparams vf_tparams (*type parameters*),
                  None (*return type*),
                  qualified_derived_name "is_Send_%s_def" name,
                  [],
                  false (*nonghost_callers_only*),
                  (None, None)
                  (*implemented function type, with function type type arguments and function type arguments*),
                  Some (True def_loc, ("result", post)) (*contract*),
                  false (*terminates*),
                  Some
                    ( [
                        ExprStmt
                          (CallExpr
                            ( def_loc,
                              "#assume",
                              [],
                              [],
                              [ LitPat (False def_loc) ],
                              Static ));
                      ],
                      def_loc )
                  (*body*),
                  false (*virtual*),
                  [] (*overrides*) )
            ]
          in
          let sync_def_lemmas =
            if sync_impls <> [] || not can_define_sync then [] else
            [
              let rhs =
                if has_cell_field then Ast.False def_loc else
                let rhs_conjuncts =
                  fds |> List.map (fun fd -> mk_sync_expr def_loc fd.Mir.ty.Mir.vf_ty)
                in
                List.fold_left (fun e e1 -> Ast.Operation (def_loc, And, [e; e1])) (Ast.True def_loc) rhs_conjuncts
              in
              let post =
                Ast.Operation (def_loc, Eq, [
                  mk_sync_expr def_loc structTypeExpr;
                  rhs
                ])
              in
              Ast.Func
                ( def_loc,
                  Lemma
                    ( true
                      (*indicates whether an axiom should be generated for this lemma*),
                      Some (mk_sync_expr def_loc structTypeExpr)),
                  Ast.unbounded_tparams vf_tparams (*type parameters*),
                  None (*return type*),
                  qualified_derived_name "is_Sync_%s_def" name,
                  [],
                  false (*nonghost_callers_only*),
                  (None, None)
                  (*implemented function type, with function type type arguments and function type arguments*),
                  Some (True def_loc, ("result", post)) (*contract*),
                  false (*terminates*),
                  Some
                    ( [
                        ExprStmt
                          (CallExpr
                            ( def_loc,
                              "#assume",
                              [],
                              [],
                              [ LitPat (False def_loc) ],
                              Static ));
                      ],
                      def_loc )
                  (*body*),
                  false (*virtual*),
                  [] (*overrides*) )
            ]
          in
          let has_unsafe_cell_field =
            List.exists (function `Adt ("std::cell::UnsafeCell", _, _) -> true | _ -> false) field_types_no_zst
          in
          (* Whether the lemmas below for references to this struct speak of its padding. A struct with one field has none, unless it has
             repr(align(N)).
             SOUNDNESS (G281): with repr(align(N)), the field says nothing about the alignment of the struct, or about the memory after the
             field. The padding chunk does.
             SOUNDNESS (G382): also if the field is an UnsafeCell. close_ref_initialized_S then asks for the alignment itself (see there), but
             the padding is outside the UnsafeCell. So nobody may write it as long as the reference is in use. *)
          let has_ref_padding =
            match fds_no_zst with
              [_] -> has_explicit_align_get adt_def_cpn
            | _ -> true
          in
          let open_ref_init_perm_lemma =
            let pre =
              Ast.CallExpr
                ( def_loc,
                  "ref_init_perm",
                  [],
                  [],
                  [ LitPat (Var (def_loc, "p")); VarPat (def_loc, "x") ],
                  Static )
            in
            let post =
              let fd_ref_init_perm_asns =
                List.combine fds_no_zst field_types_no_zst
                |> Util.flatmap (fun (fd, fd_ty) ->
                       match fd_ty with
                       | `Adt ("std::cell::UnsafeCell", _, _) -> []
                       | _ ->
                           [
                             Ast.CallExpr
                               ( def_loc,
                                 "ref_init_perm",
                                 [],
                                 [],
                                 [
                                   LitPat
                                     (AddressOf
                                        ( def_loc,
                                          Select
                                            ( def_loc,
                                              Deref (def_loc, Var (def_loc, "p")),
                                              (fd : Mir.field_def_tr).name ) ));
                                   LitPat
                                     (AddressOf
                                        ( def_loc,
                                          Select
                                            ( def_loc,
                                              Deref (def_loc, Var (def_loc, "x")),
                                              (fd : Mir.field_def_tr).name ) ));
                                 ],
                                 Static );
                           ])
              in
              let ref_padding_init_perm_asn =
                if not has_ref_padding then Ast.EmpAsn def_loc else
                Ast.CallExpr
                  ( def_loc,
                    "ref_padding_init_perm",
                    [],
                    [],
                    [ LitPat (Var (def_loc, "p")); LitPat (Var (def_loc, "x")) ],
                    Static )
              in
              List.fold_right
                (fun a asn -> Ast.Sep (def_loc, a, asn))
                fd_ref_init_perm_asns ref_padding_init_perm_asn
            in
            Ast.Func
              ( def_loc,
                Lemma
                  ( false
                    (*indicates whether an axiom should be generated for this lemma*),
                    None (*trigger*) ),
                vf_tparams_with_bounds (*type parameters*),
                None (*return type*),
                qualified_derived_name "open_ref_init_perm_%s" name,
                [
                  ( PtrTypeExpr
                      ( def_loc,
                        StructTypeExpr
                          (def_loc, Some name, None, [], tparams_targs) ),
                    "p" );
                ],
                false (*nonghost_callers_only*),
                (None, None)
                (*implemented function type, with function type type arguments and function type arguments*),
                Some (pre, ("result", post)) (*contract*),
                false (*terminates*),
                Some
                  ( [
                      ExprStmt
                        (CallExpr
                           ( def_loc,
                             "#assume",
                             [],
                             [],
                             [ LitPat (False def_loc) ],
                             Static ));
                    ],
                    def_loc )
                (*body*),
                false (*virtual*),
                [] (*overrides*) )
          in
          let init_ref_padding_lemma =
            let ref_padding_init_perm_asn =
              Ast.CallExpr
                ( def_loc,
                  "ref_padding_init_perm",
                  [],
                  [],
                  [ LitPat (Var (def_loc, "p")); VarPat (def_loc, "x") ],
                  Static )
            in
            let padding_asn coefpat l =
              Ast.CoefAsn
                ( def_loc,
                  coefpat,
                  Ast.CallExpr
                    ( def_loc,
                      padding_pred_name name,
                      [],
                      [],
                      [ LitPat (Var (def_loc, l)) ],
                      Static ) )
            in
            let coef_limits =
              Ast.ExprAsn
                ( def_loc,
                  Operation
                    ( def_loc,
                      And,
                      [
                        Ast.Operation
                          ( def_loc,
                            Ast.Lt,
                            [
                              IntLit
                                ( def_loc,
                                  Big_int.zero_big_int,
                                  true,
                                  false,
                                  NoLSuffix );
                              Var (def_loc, "coef");
                            ] );
                        Ast.Operation
                          ( def_loc,
                            Ast.Lt,
                            [
                              Var (def_loc, "coef");
                              IntLit
                                ( def_loc,
                                  Big_int.unit_big_int,
                                  true,
                                  false,
                                  NoLSuffix );
                            ] );
                      ] ) )
            in
            let pre =
              Ast.Sep
                ( def_loc,
                  ref_padding_init_perm_asn,
                  Sep
                    ( def_loc,
                      padding_asn (VarPat (def_loc, "f")) "x",
                      coef_limits ) )
            in
            let one_minus_coef =
              Ast.Operation
                ( def_loc,
                  Sub,
                  [
                    IntLit
                      (def_loc, Big_int.unit_big_int, true, false, NoLSuffix);
                    Var (def_loc, "coef");
                  ] )
            in
            let f_times_one_minus_coef =
              Ast.Operation
                (def_loc, Mul, [ Var (def_loc, "f"); one_minus_coef ])
            in
            let f_times_coef =
              Ast.Operation
                (def_loc, Mul, [ Var (def_loc, "f"); Var (def_loc, "coef") ])
            in
            let ref_padding_initialized_asn =
              Ast.CallExpr
                ( def_loc,
                  "ref_padding_initialized",
                  [],
                  [],
                  [ LitPat (Var (def_loc, "p")) ],
                  Static )
            in
            let ref_padding_end_token_asn =
              Ast.CallExpr
                ( def_loc,
                  "ref_padding_end_token",
                  [],
                  [],
                  [
                    LitPat (Var (def_loc, "p"));
                    LitPat (Var (def_loc, "x"));
                    LitPat f_times_coef;
                  ],
                  Static )
            in
            let post =
              Ast.Sep
                ( def_loc,
                  padding_asn (LitPat f_times_one_minus_coef) "x",
                  Sep
                    ( def_loc,
                      padding_asn (LitPat f_times_coef) "p",
                      Sep
                        ( def_loc,
                          ref_padding_initialized_asn,
                          ref_padding_end_token_asn ) ) )
            in
            Ast.Func
              ( def_loc,
                Lemma
                  ( false
                    (*indicates whether an axiom should be generated for this lemma*),
                    None (*trigger*) ),
                vf_tparams_with_bounds (*type parameters*),
                None (*return type*),
                qualified_derived_name "init_ref_padding_%s" name,
                [
                  ( PtrTypeExpr
                      ( def_loc,
                        StructTypeExpr
                          (def_loc, Some name, None, [], tparams_targs) ),
                    "p" );
                  (ManifestTypeExpr (def_loc, RealType), "coef");
                ],
                false (*nonghost_callers_only*),
                (None, None)
                (*implemented function type, with function type type arguments and function type arguments*),
                Some (pre, ("result", post)) (*contract*),
                false (*terminates*),
                Some
                  ( [
                      ExprStmt
                        (CallExpr
                           ( def_loc,
                             "#assume",
                             [],
                             [],
                             [ LitPat (False def_loc) ],
                             Static ));
                    ],
                    def_loc )
                (*body*),
                false (*virtual*),
                [] (*overrides*) )
          in
          let end_ref_padding_lemma =
            let ref_padding_initialized_asn =
              Ast.CallExpr
                ( def_loc,
                  "ref_padding_initialized",
                  [],
                  [],
                  [ LitPat (Var (def_loc, "p")) ],
                  Static )
            in
            let ref_padding_end_token_asn =
              Ast.CallExpr
                ( def_loc,
                  "ref_padding_end_token",
                  [],
                  [],
                  [
                    LitPat (Var (def_loc, "p"));
                    VarPat (def_loc, "x");
                    VarPat (def_loc, "f");
                  ],
                  Static )
            in
            let padding_asn coefpat l =
              Ast.CoefAsn
                ( def_loc,
                  coefpat,
                  Ast.CallExpr
                    ( def_loc,
                      padding_pred_name name,
                      [],
                      [],
                      [ LitPat (Var (def_loc, l)) ],
                      Static ) )
            in
            let pre =
              Ast.Sep
                ( def_loc,
                  ref_padding_initialized_asn,
                  Sep
                    ( def_loc,
                      ref_padding_end_token_asn,
                      padding_asn (LitPat (Var (def_loc, "f"))) "p" ) )
            in
            let post = padding_asn (LitPat (Var (def_loc, "f"))) "x" in
            Ast.Func
              ( def_loc,
                Lemma
                  ( false
                    (*indicates whether an axiom should be generated for this lemma*),
                    None (*trigger*) ),
                vf_tparams_with_bounds (*type parameters*),
                None (*return type*),
                qualified_derived_name "end_ref_padding_%s" name,
                [
                  ( PtrTypeExpr
                      ( def_loc,
                        StructTypeExpr
                          (def_loc, Some name, None, [], tparams_targs) ),
                    "p" );
                ],
                false (*nonghost_callers_only*),
                (None, None)
                (*implemented function type, with function type type arguments and function type arguments*),
                Some (pre, ("result", post)) (*contract*),
                false (*terminates*),
                Some
                  ( [
                      ExprStmt
                        (CallExpr
                           ( def_loc,
                             "#assume",
                             [],
                             [],
                             [ LitPat (False def_loc) ],
                             Static ));
                    ],
                    def_loc )
                (*body*),
                false (*virtual*),
                [] (*overrides*) )
          in
          let close_ref_initialized_lemma =
            let pre =
              let ref_padding_initialized_asn =
                if not has_ref_padding then
                  (* Here `f` is a parameter. If the field is an UnsafeCell, no chunk shows that `f` is positive. *)
                  Ast.ExprAsn
                    ( def_loc,
                      Operation
                        ( def_loc,
                          Lt,
                          [
                            IntLit (def_loc, Big_int.zero_big_int, true, false, NoLSuffix);
                            Var (def_loc, "f");
                          ] ) )
                else
                Ast.CoefAsn
                  ( def_loc,
                    VarPat (def_loc, "f"),
                    CallExpr
                      ( def_loc,
                        "ref_padding_initialized",
                        [],
                        [],
                        [ LitPat (Var (def_loc, "p")) ],
                        Static ) )
              in
              let fd_ref_initialized_asns =
                List.combine fds_no_zst field_types_no_zst
                |> Util.flatmap (fun (fd, fd_ty) ->
                       match fd_ty with
                       | `Adt ("std::cell::UnsafeCell", _, _) -> []
                       | _ ->
                           [
                             Ast.CoefAsn
                               ( def_loc,
                                 LitPat (Var (def_loc, "f")),
                                 CallExpr
                                   ( def_loc,
                                     "ref_initialized",
                                     [],
                                     [],
                                     [
                                       LitPat
                                         (AddressOf
                                            ( def_loc,
                                              Select
                                                ( def_loc,
                                                  Deref
                                                    (def_loc, Var (def_loc, "p")),
                                                  (fd : Mir.field_def_tr).name
                                                ) ));
                                     ],
                                     Static ) );
                           ])
              in
              (* SOUNDNESS (G258): nothing is asked for the UnsafeCell fields, so the rest may be nothing at all. But a reference is never
                 null or misaligned. *)
              let valid_address_asn =
                if has_unsafe_cell_field then
                  Ast.ExprAsn
                    ( def_loc,
                      CallExpr (def_loc, "is_valid_ref_address", [], [], [ LitPat (Var (def_loc, "p")) ], Static) )
                else EmpAsn def_loc
              in
              Ast.Sep
                ( def_loc,
                  ref_padding_initialized_asn,
                  List.fold_right
                    (fun a asn -> Ast.Sep (def_loc, a, asn))
                    fd_ref_initialized_asns valid_address_asn )
            in
            let post =
              Ast.CoefAsn
                ( def_loc,
                  LitPat (Var (def_loc, "f")),
                  CallExpr
                    ( def_loc,
                      "ref_initialized",
                      [],
                      [],
                      [ LitPat (Var (def_loc, "p")) ],
                      Static ) )
            in
            let p_param =
              ( Ast.PtrTypeExpr
                  ( def_loc,
                    StructTypeExpr
                      (def_loc, Some name, None, [], tparams_targs) ),
                "p" )
            in
            let params = if has_ref_padding then [p_param] else [p_param; Ast.ManifestTypeExpr (def_loc, RealType), "f"] in
            Ast.Func
              ( def_loc,
                Lemma
                  ( false
                    (*indicates whether an axiom should be generated for this lemma*),
                    None (*trigger*) ),
                vf_tparams_with_bounds (*type parameters*),
                None (*return type*),
                qualified_derived_name "close_ref_initialized_%s" name,
                params,
                false (*nonghost_callers_only*),
                (None, None)
                (*implemented function type, with function type type arguments and function type arguments*),
                Some (pre, ("result", post)) (*contract*),
                false (*terminates*),
                Some
                  ( [
                      ExprStmt
                        (CallExpr
                           ( def_loc,
                             "#assume",
                             [],
                             [],
                             [ LitPat (False def_loc) ],
                             Static ));
                    ],
                    def_loc )
                (*body*),
                false (*virtual*),
                [] (*overrides*) )
          in
          (* SOUNDNESS (G258): only if there is no UnsafeCell in the struct. close_ref_initialized_S does not ask for the memory of an UnsafeCell. So
             then a reference's evidence, lent for k, does not show that the memory is there until the end of k. *)
          let close_shareable_place_lemmas =
            if not (is_freeze_get adt_def_cpn) then []
            else
              let ref_initialized_expr =
                Ast.CallExpr (def_loc, "ref_initialized_", [], [], [ LitPat (Var (def_loc, "l")) ], Static)
              in
              let pre =
                Ast.CoefAsn
                  ( def_loc,
                    DummyPat,
                    CallExpr
                      ( def_loc,
                        "frac_borrow",
                        [],
                        [],
                        [ LitPat (Var (def_loc, "k")); LitPat ref_initialized_expr ],
                        Static ) )
              in
              [
                Ast.Func
                  ( def_loc,
                    Lemma (false, None),
                    vf_tparams_with_bounds (*type parameters*),
                    None (*return type*),
                    qualified_derived_name "close_shareable_place_%s" name,
                    [
                      (IdentTypeExpr (def_loc, None, "lifetime_t"), "k");
                      (PtrTypeExpr (def_loc, StructTypeExpr (def_loc, Some name, None, [], tparams_targs)), "l");
                    ],
                    false (*nonghost_callers_only*),
                    (None, None),
                    Some (pre, ("result", shareable_place_asn def_loc)) (*contract*),
                    false (*terminates*),
                    Some
                      ( [ ExprStmt (CallExpr (def_loc, "#assume", [], [], [ LitPat (False def_loc) ], Static)) ],
                        def_loc )
                    (*body*),
                    false (*virtual*),
                    [] (*overrides*) );
              ]
          in
          let open_ref_initialized_lemma =
            let pre =
              Ast.CoefAsn
                ( def_loc,
                  VarPat (def_loc, "f"),
                  CallExpr
                    ( def_loc,
                      "ref_initialized",
                      [],
                      [],
                      [ LitPat (Var (def_loc, "p")) ],
                      Static ) )
            in
            let post =
              let fd_ref_initialized_asns =
                List.combine fds_no_zst field_types_no_zst
                |> Util.flatmap (fun (fd, fd_ty) ->
                       match fd_ty with
                       | `Adt ("std::cell::UnsafeCell", _, _) -> []
                       | _ ->
                           [
                             Ast.CoefAsn
                               ( def_loc,
                                 LitPat (Var (def_loc, "f")),
                                 CallExpr
                                   ( def_loc,
                                     "ref_initialized",
                                     [],
                                     [],
                                     [
                                       LitPat
                                         (AddressOf
                                            ( def_loc,
                                              Select
                                                ( def_loc,
                                                  Deref
                                                    (def_loc, Var (def_loc, "p")),
                                                  (fd : Mir.field_def_tr).name
                                                ) ));
                                     ],
                                     Static ) );
                           ])
              in
              let ref_padding_initialized_asn =
                if not has_ref_padding then Ast.EmpAsn def_loc else
                Ast.CoefAsn
                  ( def_loc,
                    LitPat (Var (def_loc, "f")),
                    CallExpr
                      ( def_loc,
                        "ref_padding_initialized",
                        [],
                        [],
                        [ LitPat (Var (def_loc, "p")) ],
                        Static ) )
              in
              List.fold_right
                (fun a asn -> Ast.Sep (def_loc, a, asn))
                fd_ref_initialized_asns ref_padding_initialized_asn
            in
            Ast.Func
              ( def_loc,
                Lemma
                  ( false
                    (*indicates whether an axiom should be generated for this lemma*),
                    None (*trigger*) ),
                vf_tparams_with_bounds (*type parameters*),
                None (*return type*),
                qualified_derived_name "open_ref_initialized_%s" name,
                [
                  ( PtrTypeExpr
                      ( def_loc,
                        StructTypeExpr
                          (def_loc, Some name, None, [], tparams_targs) ),
                    "p" );
                ],
                false (*nonghost_callers_only*),
                (None, None)
                (*implemented function type, with function type type arguments and function type arguments*),
                Some (pre, ("result", post)) (*contract*),
                false (*terminates*),
                Some
                  ( [
                      ExprStmt
                        (CallExpr
                           ( def_loc,
                             "#assume",
                             [],
                             [],
                             [ LitPat (False def_loc) ],
                             Static ));
                    ],
                    def_loc )
                (*body*),
                false (*virtual*),
                [] (*overrides*) )
          in
          Ok
            ( Some full_bor_content,
              own_proof_obligs @ share_proof_obligs,
              delayed_proof_obligs,
              upcast_lemmas
              @ send_lemmas @ send_def_lemmas @ sync_lemmas @ sync_def_lemmas @ open_ref_init_perm_lemma :: init_ref_padding_lemma
                :: close_ref_initialized_lemma :: open_ref_initialized_lemma
                :: end_ref_padding_lemma :: close_shareable_place_lemmas @ type_pred_defs ))
        else Ok (None, [], [], [])
      in
      Ok
        (Some
           Mir.
             {
               loc = def_loc;
               name;
               tparams;
               lft_params;
               fds_no_zst;
               def;
               aux_decls = aux_decls @ aux_decls';
               full_bor_content;
               proof_obligs;
               delayed_proof_obligs;
             })

  (** Checks for the existence of a lemma for proof obligation in ghost code.
      The consistency of the lemma with proof obligation will be checked by VeriFast later *)
  let check_proof_obligations gh_decl_map proof_obligs =
    let unmet_proof_obligs =
      proof_obligs
      |> List.filter @@ fun po ->
         let (Some po_name) = AstAux.decl_name po in
         match Util.try_assoc po_name gh_decl_map with
         | Some (Ast.Func (_, _, _, _, _, _, _, _, _, _, Some body, _, _)) ->
             false
         | _ -> true
    in
    if unmet_proof_obligs <> [] then
      let loc = AstAux.decl_loc (List.hd unmet_proof_obligs) in
      let unmet_proof_obligs_at_loc =
        List.filter (fun po -> AstAux.decl_loc po = loc) unmet_proof_obligs
      in
      let msg, descr =
        match unmet_proof_obligs_at_loc with
        | [ po ] ->
            ( Printf.sprintf "Lemma %s should be proven"
                (Option.get (AstAux.decl_name po)),
              "Insert lemma template" )
        | pos ->
            ( Printf.sprintf "Lemmas %s should be proven"
                (String.concat ", "
                   (List.map (fun po -> Option.get (AstAux.decl_name po)) pos)),
              "Insert lemma templates" )
      in
      let (Lexed (_, end_pos)) = loc in
      let text_to_insert =
        Printf.sprintf "\n\n/*@\n\n%s\n\n@*/"
        @@ String.concat "\n\n"
        @@ List.map Ast_to_src.string_of_decl unmet_proof_obligs_at_loc
      in
      raise
        (Ast.StaticError
           ( loc,
             msg,
             Some
               [
                 HelpTopic "rust-struct-proof-obligations";
                 QuickFix (descr, InsertTextAt (end_pos, text_to_insert));
               ] ))
    else Ok ()

  let translate_trait_impls (trait_impls_cpn : TraitImplRd.t list) =
    trait_impls_cpn
    |> ListAux.try_map (fun trait_impl_cpn ->
           let open TraitImplRd in
           let* loc = translate_span_data (span_get trait_impl_cpn) in
           let is_unsafe = is_unsafe_get trait_impl_cpn in
           let is_negative = is_negative_get trait_impl_cpn in
           let of_trait = of_trait_get trait_impl_cpn in
           let gen_args =
             List.map Vf_mir_decoder.decode_generic_arg
             @@ gen_args_get_list trait_impl_cpn
           in
           let self_ty = self_ty_get trait_impl_cpn in
           let self_ty_is_struct = self_ty_is_struct_get trait_impl_cpn in
           let generics =
             List.map Vf_mir_decoder.decode_generic_param_def
             @@ generics_get_list trait_impl_cpn
           in
           let clauses =
             List.map Vf_mir_decoder.decode_clause
             @@ clauses_get_list trait_impl_cpn
           in
           let items =
             items_get_list trait_impl_cpn |> List.map D.decode_trait_impl_item
           in
           Ok
             ({
                trait_impl_cpn;
                loc;
                is_unsafe;
                is_negative;
                of_trait;
                gen_args;
                self_ty;
                self_ty_is_struct;
                generics;
                clauses;
                items;
              }
               : trait_impl))

  let ( >>= ) = Option.bind

  type match_env = {
    type_env : (string * Vf_mir_decoder.ty) list;
    lifetime_env : (string * string) list;
    const_env : (string * Vf_mir_decoder.ty_const) list;
  }

  let empty_match_env = { type_env = []; lifetime_env = []; const_env = [] }

  (* Returns an extension of env such that arg1[env] = arg2, or None if none exists. *)
  let rec match_gen_args env (arg1 : Vf_mir_decoder.generic_arg)
      (arg2 : Vf_mir_decoder.generic_arg) =
    match (arg1.kind, arg2.kind) with
    | Lifetime { id = "'static'" }, Lifetime { id = "'static'" } -> Some env
    | Lifetime { id = id1 }, Lifetime { id = id2 } ->
        begin match List.assoc_opt id1 env.lifetime_env with
        | None -> Some { env with lifetime_env = (id1, id2) :: env.lifetime_env }
        | Some id1' -> if id1' = id2 then Some env else None
        end
    | Type ty1, Type ty2 -> match_types env ty1 ty2
    (* Two usize constants *)
    | ( Const { kind = Value { ty = { kind = UInt USize }; val_tree = Leaf { data = n1 } } },
        Const { kind = Value { ty = { kind = UInt USize }; val_tree = Leaf { data = n2 } } } ) ->
        if n1 = n2 then Some env else None
    | Const c1, Const c2 -> None (* TODO *)
    (* Different kinds of arguments, e.g. a parameter N of an impl in an .rsspec file (always taken to be a type
       parameter) and a const argument: not supported, so they do not match. *)
    | _ -> None

  and match_gen_arg_lists env args1 args2 =
    match (args1, args2) with
    | [], [] -> Some env
    | arg1 :: rest1, arg2 :: rest2 ->
        match_gen_args env arg1 arg2 >>= fun env' ->
        match_gen_arg_lists env' rest1 rest2
    | _ -> None

  and match_types env ty1 ty2 =
    match (ty1.kind, ty2.kind) with
    | Param x, _ -> (
        match List.assoc_opt x env.type_env with
        | None -> Some { env with type_env = (x, ty2) :: env.type_env }
        | Some ty1' ->
          (* ty1' is a type, not a pattern: its type parameters are those of the caller, so they must not be matched.
             (If x = T is bound to the caller's T, that loops; if it is bound to the caller's U, U matches any type.) *)
          if ty1' = ty2 then Some env else None)
    | Bool, Bool -> Some env
    | Never, Never -> Some env
    | Int intTy1, Int intTy2 -> if intTy1 = intTy2 then Some env else None
    | UInt uintTy1, UInt uintTy2 -> if uintTy1 = uintTy2 then Some env else None
    | Adt { id = id1; substs = substs1 }, Adt { id = id2; substs = substs2 } ->
        if canonicalize_item_name id1.name = canonicalize_item_name id2.name then match_gen_arg_lists env substs1 substs2 else None
    | ( RawPtr { ty = ty1; mutability = mut1 },
        RawPtr { ty = ty2; mutability = mut2 } ) ->
        if mut1 = mut2 then match_types env ty1 ty2 else None
    | Slice ty1, Slice ty2 -> match_types env ty1 ty2
    (* An array type: the lengths must be the same constant. *)
    | ( Array { elem_ty = ty1; size = { kind = Value { val_tree = Leaf { data = n1 } } } },
        Array { elem_ty = ty2; size = { kind = Value { val_tree = Leaf { data = n2 } } } } ) ->
        if n1 = n2 then match_types env ty1 ty2 else None
    | ( Ref { region = r1; ty = ty1; mutability = mut1 },
        Ref { region = r2; ty = ty2; mutability = mut2 } ) ->
        if mut1 = mut2 then
          match_gen_args env { kind = Lifetime r1 } { kind = Lifetime r2 } >>= fun env' ->
          match_types env' ty1 ty2
        else None
    | Str, Str -> Some env
    | _ -> None

  and match_type_lists env tys1 tys2 =
    match (tys1, tys2) with
    | [], [] -> Some env
    | ty1 :: rest1, ty2 :: rest2 ->
        match_types env ty1 ty2 >>= fun env' ->
        match_type_lists env' rest1 rest2
    | _ -> None

  (* Whether two translated types, with the type parameters of two impls, can have an instance in common (G190). This is about the
     types as VeriFast sees them. `*const T` and `*mut T` still count as one type here, though they have different typeids (G266).
     `UnsafeCell<T>` and `T` are different types (G266 stages 3 and 4). `SameIfParams`: only if a type parameter is instantiated accordingly. Lifetimes are ignored, and
     type expressions that are not handled count as `Same`. *)
  type vf_types_comparison = Different | SameIfParams | Same

  let combine_vf_types_comparisons cs =
    if List.mem Different cs then Different
    else if List.mem SameIfParams cs then SameIfParams
    else Same

  let rec compare_vf_types (te1 : Ast.type_expr) (te2 : Ast.type_expr) =
    let open Ast in
    let is_lifetime = function
      | IdentTypeExpr (_, _, x) -> String.starts_with ~prefix:"'" x
      | ManifestTypeExpr (_, StaticLifetime) | InferredTypeExpr _ -> true
      | _ -> false
    in
    (* `()`, and closures. `UnsafeCell<T>` and `ManuallyDrop<T>` are types of their own, with their own typeids (G266 stages 3 to 5): they
       do not count as T here. *)
    let norm = function
      | ManifestTypeExpr (l, StructType (sn, [])) -> StructTypeExpr (l, Some sn, None, [], [])
      | te -> te
    in
    let is_simple = function
      (* Float and Double: f32 and f64 (Ch28 F1); f16 is a struct type. *)
      | Int (_, _) | Bool | RustChar | Str | UnionType _ (* `!` *) | Float | Double -> true
      | _ -> false
    in
    let has_known_head = function
      | StructTypeExpr (_, Some _, _, _, _) | PtrTypeExpr _ | RustRefTypeExpr _ | SliceTypeExpr _ | StaticArrayTypeExpr _
      | LiteralConstTypeExpr _ | FuncTypeExpr _ | ConstructedTypeExpr _ (* an enum *) ->
          true
      | ManifestTypeExpr (_, t) -> is_simple t
      | _ -> false
    in
    match (norm te1, norm te2) with
    | te1, te2 when is_lifetime te1 || is_lifetime te2 -> Same
    | IdentTypeExpr (_, None, _), _ | _, IdentTypeExpr (_, None, _) -> SameIfParams
    | StructTypeExpr (_, Some sn1, _, _, targs1), StructTypeExpr (_, Some sn2, _, _, targs2) ->
        if sn1 <> sn2 then Different else compare_vf_type_lists targs1 targs2
    | ConstructedTypeExpr (_, n1, targs1), ConstructedTypeExpr (_, n2, targs2) ->
        if n1 <> n2 then Different else compare_vf_type_lists targs1 targs2
    | PtrTypeExpr (_, te1), PtrTypeExpr (_, te2) ->
        let strip_const = function ConstTypeExpr (_, te) -> te | te -> te in
        compare_vf_types (strip_const te1) (strip_const te2)
    | RustRefTypeExpr (_, _, kind1, te1), RustRefTypeExpr (_, _, kind2, te2) ->
        if kind1 <> kind2 then Different else compare_vf_types te1 te2
    | SliceTypeExpr (_, te1), SliceTypeExpr (_, te2) -> compare_vf_types te1 te2
    | StaticArrayTypeExpr (_, te1, n1), StaticArrayTypeExpr (_, te2, n2) -> compare_vf_type_lists [ te1; n1 ] [ te2; n2 ]
    | LiteralConstTypeExpr (_, n1), LiteralConstTypeExpr (_, n2) -> if Z.to_string n1 = Z.to_string n2 then Same else Different
    | FuncTypeExpr _, FuncTypeExpr _ -> Same
    | ManifestTypeExpr (_, t1), ManifestTypeExpr (_, t2) when is_simple t1 && is_simple t2 ->
        if t1 = t2 then Same else Different
    | te1, te2 -> if has_known_head te1 && has_known_head te2 then Different else Same

  and compare_vf_type_lists tes1 tes2 =
    if List.length tes1 <> List.length tes2 then Same
    else combine_vf_types_comparisons (List.map2 compare_vf_types tes1 tes2)

  let compute_trait_impl_fn_specialisations trait_impls =
    trait_impls
    |> Util.flatmap
         (fun { trait_impl_cpn; of_trait; gen_args; self_ty; generics; clauses; items } ->
           (* Matching the impl's header is not enough: another impl may apply to the same type, and this one may not,
              because of its where-clauses (G141). Then the call is not routed, and the trait fn's own spec is used. *)
           if not (TraitImplRd.is_only_candidate_get trait_impl_cpn) then []
           else
           items
           |> List.map
                (fun
                  ({ name = item_name; def_id = item_def_id } :
                    D.trait_impl_item)
                ->
                  let trait_fn_name =
                    Printf.sprintf "%s::%s" of_trait item_name
                  in
                  let specializer substs =
                    let trait_substs, fn_substs =
                      Util.take_drop (List.length gen_args) substs
                    in
                    match
                      match_gen_arg_lists empty_match_env gen_args trait_substs
                    with
                    | None -> None
                    | Some env ->
                        let substs' : Vf_mir_decoder.generic_arg list =
                          generics
                          |> List.map
                               (fun
                                 ({ name; kind } :
                                   Vf_mir_decoder.generic_param_def)
                                 :
                                 Vf_mir_decoder.generic_arg
                               ->
                                 match kind with
                                 | Lifetime ->
                                     {
                                       kind =
                                         Lifetime
                                           {
                                             id =
                                               List.assoc name env.lifetime_env;
                                           };
                                     }
                                 | Type ->
                                     {
                                       kind =
                                         Type (List.assoc name env.type_env);
                                     }
                                 | Const ->
                                     {
                                       kind =
                                         Const (List.assoc name env.const_env);
                                     })
                        in
                        (* The impl's where-clauses hold: this is the only impl that can make the call well-typed. *)
                        Some (item_def_id, substs' @ fn_substs)
                  in
                  (canonicalize_item_name trait_fn_name, specializer)))

  (* Substitution of type parameters (`Self`, and the trait's and the fn's lifetime parameters) by types, in type expressions and in the expressions,
     patterns and assertions of a contract. Used to instantiate a trait fn's contract at an impl's self type
     (compute_trait_impl_prototypes). Expression forms that are not handled raise Self_subst_unsupported, so
     that an incomplete substitution is reported instead of leaving `Self` unbound or wrongly bound. *)
  exception Self_subst_unsupported of Ast.loc

  let rec subst_self_type_expr (self_te : (string * Ast.type_expr) list) (te : Ast.type_expr) : Ast.type_expr =
    let open Ast in
    let s = subst_self_type_expr self_te in
    match te with
    | IdentTypeExpr (_, None, x) when List.mem_assoc x self_te -> List.assoc x self_te
    | PtrTypeExpr (l, t) -> PtrTypeExpr (l, s t)
    | RustRefTypeExpr (l, lft, k, t) -> RustRefTypeExpr (l, s lft, k, s t)
    | ArrayTypeExpr (l, t) -> ArrayTypeExpr (l, s t)
    | StaticArrayTypeExpr (l, t, n) -> StaticArrayTypeExpr (l, s t, n)
    | SliceTypeExpr (l, t) -> SliceTypeExpr (l, s t)
    | ConstTypeExpr (l, t) -> ConstTypeExpr (l, s t)
    | LValueRefTypeExpr (l, t) -> LValueRefTypeExpr (l, s t)
    | ConstructedTypeExpr (l, x, ts) -> ConstructedTypeExpr (l, x, List.map s ts)
    | StructTypeExpr (l, x, body, attrs, ts) -> StructTypeExpr (l, x, body, attrs, List.map s ts)
    | ProjectionTypeExpr (l, t, tr, ts, a) -> ProjectionTypeExpr (l, s t, tr, List.map s ts, a)
    | PredTypeExpr (l, ts, n) -> PredTypeExpr (l, List.map s ts, n)
    | PureFuncTypeExpr (l, ps, req) -> PureFuncTypeExpr (l, List.map (fun (t, x) -> (s t, x)) ps, Option.map (subst_self_expr self_te) req)
    | FuncTypeExpr (l, rt, ps) -> FuncTypeExpr (l, s rt, List.map (fun (t, x) -> (s t, x)) ps)
    | ManifestTypeExpr _ | IdentTypeExpr _ | LiteralConstTypeExpr _ | InferredTypeExpr _ -> te
    | _ -> raise (Self_subst_unsupported (type_expr_loc te))

  and subst_self_pat self_te (p : Ast.pat) : Ast.pat =
    let open Ast in
    match p with
    | LitPat e -> LitPat (subst_self_expr self_te e)
    | VarPat _ | DummyPat | DummyVarPat -> p
    | CtorPat (l, c, ps) -> CtorPat (l, c, List.map (subst_self_pat self_te) ps)
    | _ -> raise (Self_subst_unsupported dummy_loc)

  and subst_self_expr self_te (e : Ast.expr) : Ast.expr =
    let open Ast in
    let t = subst_self_type_expr self_te in
    let x = subst_self_expr self_te in
    let p = subst_self_pat self_te in
    match e with
    | True _ | False _ | Null _ | Var _ | IntLit _ | RealLit _ | StringLit _ | EmpAsn _ -> e
    | TruncatingExpr (l, e) -> TruncatingExpr (l, x e)
    | Operation (l, op, es) -> Operation (l, op, List.map x es)
    | Typeid (l, e) -> Typeid (l, x e)
    | Read (l, e, f) -> Read (l, x e, f)
    | Select (l, e, f) -> Select (l, x e, f)
    | ReadArray (l, a, i) -> ReadArray (l, x a, x i)
    | Deref (l, e) -> Deref (l, x e)
    | CallExpr (l, g, targs, indices, args, binding) -> CallExpr (l, g, List.map t targs, List.map p indices, List.map p args, binding)
    | ExprCallExpr (l, f, args) -> ExprCallExpr (l, x f, List.map p args)
    | IfExpr (l, c, a, b) -> IfExpr (l, x c, x a, x b)
    | SwitchExpr (l, e, cs, d) ->
      SwitchExpr (l, x e, List.map (fun (SwitchExprClause (lc, c, xs, body)) -> SwitchExprClause (lc, c, xs, x body)) cs, Option.map (fun (ld, e) -> (ld, x e)) d)
    | CastExpr (l, te, e) -> CastExpr (l, t te, x e)
    | SizeofExpr (l, e) -> SizeofExpr (l, x e)
    | AlignofExpr (l, te) -> AlignofExpr (l, t te)
    | TypeExpr te -> TypeExpr (t te)
    | AddressOf (l, e) -> AddressOf (l, x e)
    | PointsTo (l, e, k, rhs) -> PointsTo (l, x e, k, p rhs)
    | PredAsn (l, g, targs, indices, args, binding) -> PredAsn (l, g, List.map t targs, List.map p indices, List.map p args, binding)
    | ExprAsn (l, e) -> ExprAsn (l, x e)
    | Sep (l, a, b) -> Sep (l, x a, x b)
    | IfAsn (l, c, a, b) -> IfAsn (l, x c, x a, x b)
    | CoefAsn (l, c, a) -> CoefAsn (l, p c, x a)
    | EnsuresAsn (l, r, a) -> EnsuresAsn (l, r, x a)
    | MatchAsn (l, e, pt) -> MatchAsn (l, x e, p pt)
    | TypePredExpr (l, te, g) -> TypePredExpr (l, t te, g)
    | ForallAsn (l, te, v, e) -> ForallAsn (l, t te, v, x e)
    | _ -> raise (Self_subst_unsupported (expr_loc e))

  (* For each impl fn (whatever the impl's self type is) of a trait fn that has a contract, the prototype with the contract that it
     inherits. Generic code relies on the trait fn's contract, so an impl fn must never be left out silently: if its prototype
     cannot be built, that is an error. The exception is an impl fn that is itself skipped (skipped_names; see the report of
     these in translate_vf_mir). Also returns the skipped ones for which no prototype is built. *)
  let compute_trait_impl_prototypes (adt_defs : Mir.adt_def_tr list)
      traits_and_body_decls skipped_names trait_impls =
    let skipped_without_prototype = ref [] in
    let prototypes =
    trait_impls
    |> Util.flatmap (fun { loc = limpl; of_trait; self_ty; self_ty_is_struct; items = impl_items; gen_args; generics } ->
           let items =
             List.map (fun ({ name } : D.trait_impl_item) -> name) impl_items
           in
           if of_trait = "std::ops::Drop" then (
             assert (items = [ "drop" ]);
             [] (* drop is safe *))
           else if of_trait = "std::ops::Deref" then (
             assert (items = [ "Target"; "deref" ]);
             [] (* Deref is safe *))
           else if of_trait = "std::ops::DerefMut" then (
             assert (items = [ "deref_mut" ]);
             [] (* DerefMut is safe *))
           else if of_trait = "std::clone::Clone" then []
             (* clone is safe *)
             (* TODO: Support for traits from other crates. I think it is generally sound to ignore safe traits here *)
           else
             items
             |> Util.flatmap (fun item ->
                    let trait_fn_name = Printf.sprintf "%s::%s" of_trait item in
                    (* The name of the impl's fn as its body is named (`<S as Trait<'a>>::f` when the trait has
                       generic arguments), so that the body is checked against this prototype. *)
                    let impl_fn_name =
                      match List.find_opt (fun ({ name } : D.trait_impl_item) -> name = item) impl_items with
                      | Some { def_id } -> TrName.translate_def_path def_id
                      | None -> Printf.sprintf "<%s as %s>::%s" self_ty of_trait item
                    in
                    let trait_fn_has_contract =
                      traits_and_body_decls |> List.exists (function
                        | Ast.Func (_, _, _, _, name, _, _, _, Some _, _, _, _, _) -> name = trait_fn_name
                        | _ -> false)
                    in
                    let is_skipped = List.mem impl_fn_name skipped_names in
                    (* Calls are rerouted to an impl fn only if the self type is a struct (compute_trait_impl_fn_specialisations),
                       so no prototype is needed for another impl fn that is skipped. *)
                    if trait_fn_has_contract && is_skipped && not self_ty_is_struct then begin
                      skipped_without_prototype := impl_fn_name :: !skipped_without_prototype;
                      []
                    end else
                    match
                      traits_and_body_decls
                      |> Util.head_flatmap_option (function
                           | Ast.Func
                               ( lf,
                                 Regular,
                                 ("Self", _) :: tparams,
                                 rt,
                                 name,
                                 ps,
                                 false,
                                 (None, None),
                                 Some (pre, (result_var, post)),
                                 terminates,
                                 body,
                                 false,
                                 [] )
                             when name = trait_fn_name ->
                               (* G284's refusal of an impl with an UnsafeCell in its self type or trait arguments is retired (G266 stage 4):
                                  UnsafeCell<T> has a typeid of its own, so the impl fn is checked against the trait fn's contract for the real
                                  type. *)
                               (* The impl's self type, with its generic arguments (which can mention the impl's generics). *)
                               let self_te =
                                 match gen_args with
                                 | ({ kind = Type ty } : Vf_mir_decoder.generic_arg) :: _ ->
                                   begin match translate_decoded_ty ty lf with
                                     Ok ty_info -> ty_info.Mir.vf_ty
                                   | Error _ -> Ast.static_error lf (Printf.sprintf "Instantiating the spec of %s for %s: the self type is not yet supported" trait_fn_name self_ty) None
                                   end
                                 | _ -> Ast.static_error lf (Printf.sprintf "Instantiating the spec of %s for %s: self type expected" trait_fn_name self_ty) None
                               in
                               let self_ty_typeid = Ast.Typeid (lf, Ast.TypeExpr self_te) in
                               (* The impl's prototype is the trait fn's contract instantiated at Self = the impl's
                                  self type: `Self` is substituted in the parameter types, the result type and every
                                  type expression in the contract. `Self_typeid` stays bound for code that names it. *)
                               (* The trait fn's type parameters after `Self` are the trait's generic parameters, then the
                                  fn's own. The former are instantiated with the impl's trait arguments; the latter are
                                  renamed, by position, to the impl fn's own parameters (the impl body's type parameters
                                  after the impl's generics), so that the prototype's contract and the body agree. *)
                               let trait_args = match gen_args with _ :: args -> args | [] -> [] in
                               let nb_trait_params = List.length trait_args in
                               let rec split n xs = if n = 0 then ([], xs) else match xs with [] -> ([], []) | x :: xs -> let (a, b) = split (n - 1) xs in (x :: a, b) in
                               let trait_params, fn_params = split nb_trait_params tparams in
                               let trait_arg_te (arg : Vf_mir_decoder.generic_arg) =
                                 match arg.kind with
                                 | Lifetime { id } -> Ast.IdentTypeExpr (lf, None, id)
                                 | Type ty ->
                                   begin match translate_decoded_ty ty lf with
                                     Ok ty_info -> ty_info.Mir.vf_ty
                                   | Error _ -> Ast.static_error lf (Printf.sprintf "Instantiating the spec of %s for %s: a trait argument is not yet supported" trait_fn_name self_ty) None
                                   end
                                 | _ -> Ast.static_error lf (Printf.sprintf "Instantiating the spec of %s for %s: a const trait argument is not yet supported" trait_fn_name self_ty) None
                               in
                               if List.length trait_params <> nb_trait_params then
                                 Ast.static_error lf (Printf.sprintf "Instantiating the spec of %s for %s: the trait's parameters do not match" trait_fn_name self_ty) None;
                               let body_tparams =
                                 traits_and_body_decls |> Util.head_flatmap_option (function
                                   | Ast.Func (_, _, tps, _, g, _, _, _, _, _, _, _, _) when g = impl_fn_name -> Some tps
                                   | _ -> None)
                               in
                               let nb_impl_generics = List.length generics in
                               let prototype_tparams, fn_param_env =
                                 match body_tparams with
                                 | Some body_tparams ->
                                   let _, body_own = split nb_impl_generics body_tparams in
                                   if List.length body_own <> List.length fn_params then
                                     Ast.static_error lf (Printf.sprintf "The type parameters of %s do not match those of %s" impl_fn_name trait_fn_name) None;
                                   (body_tparams, List.map2 (fun (x, _) (y, _) -> (x, Ast.IdentTypeExpr (lf, None, y))) fn_params body_own)
                                 | None ->
                                   (List.map (fun (g : Vf_mir_decoder.generic_param_def) -> (g.name, { Ast.sized = false })) generics @ fn_params, [])
                               in
                               let self_te =
                                 ("Self", self_te)
                                 :: List.map2 (fun (x, _) arg -> (x, trait_arg_te arg)) trait_params trait_args
                                 @ fn_param_env
                               in
                               let subst_e e =
                                 try subst_self_expr self_te e with
                                   Self_subst_unsupported l ->
                                   Ast.static_error l (Printf.sprintf "Instantiating the spec of %s at Self = %s: this form is not yet supported" trait_fn_name self_ty) None
                               in
                               let subst_t te =
                                 try subst_self_type_expr self_te te with
                                   Self_subst_unsupported l ->
                                   Ast.static_error l (Printf.sprintf "Instantiating the spec of %s at Self = %s: this type form is not yet supported" trait_fn_name self_ty) None
                               in
                               let rt = Option.map subst_t rt in
                               let ps = List.map (fun (te, x) -> (subst_t te, x)) ps in
                               (* The fn's own elided lifetimes (e.g. of `&self` / `&mut self`) cannot be named by the
                                  trait fn's spec. As a generated contract does for every lifetime parameter, the inherited
                                  contract requires a fraction of their lifetime tokens and gives it back (renamed to the
                                  impl fn's lifetimes), so that the impl fn's body, checked against this prototype, has them. *)
                               let mentions_lft_token x =
                                 let found = ref false in
                                 (try
                                    Ast.expr_iter
                                      (function
                                        | Ast.CallExpr (_, "lifetime_token", _, _, [ LitPat (CallExpr (_, "lft_of", _, _, [ LitPat (Typeid (_, TypeExpr (IdentTypeExpr (_, None, y)))) ], _)) ], _) when y = x -> found := true
                                        | _ -> ())
                                      pre
                                  with _ -> ());
                                 !found
                               in
                               let elided_lfts =
                                 fn_params |> List.filter_map (fun (x, _) ->
                                   if String.starts_with ~prefix:"'_" x && not (mentions_lft_token x) then
                                     Some (match subst_t (Ast.IdentTypeExpr (lf, None, x)) with Ast.IdentTypeExpr (_, None, y) -> y | _ -> x)
                                   else None)
                               in
                               let lft_token q_pat x =
                                 Ast.CoefAsn (lf, q_pat, Ast.CallExpr (lf, "lifetime_token", [], [], [ LitPat (Rust_parser.expr_of_lft_param lf x) ], Static))
                               in
                               let q_name x = "_q_inherited_" ^ String.map (function '\'' -> '_' | c -> c) x in
                               let with_tokens q_pat a =
                                 List.fold_right (fun x a -> Ast.Sep (lf, lft_token (q_pat (q_name x)) x, a)) elided_lfts a
                               in
                               let pre =
                                 Ast.Sep
                                   ( lf,
                                     MatchAsn
                                       ( lf,
                                         self_ty_typeid,
                                         VarPat (lf, "Self_typeid") ),
                                     with_tokens (fun q -> Ast.VarPat (lf, q))
                                       (Ast.Sep
                                          ( lf,
                                            subst_e pre,
                                            Ast.EnsuresAsn
                                              (lf, result_var, with_tokens (fun q -> Ast.LitPat (Ast.Var (lf, q))) (subst_e post)) )) )
                               in
                               let post = Ast.EmpAsn lf in
                               Some
                                 (Ast.Func
                                    ( lf,
                                      Regular,
                                      prototype_tparams,
                                      rt,
                                      impl_fn_name,
                                      ps,
                                      false,
                                      (None, None),
                                      Some (pre, ("result", post)),
                                      terminates,
                                      None,
                                      false,
                                      [] ))
                           | _ -> None)
                    with
                    | Some prototype -> [ (of_trait, prototype) ]
                    | None ->
                      if trait_fn_has_contract then begin
                        if not is_skipped then
                          Ast.static_error limpl (Printf.sprintf "Cannot check %s against the contract of %s: this form of contract is not yet supported on a trait function that an impl defines" impl_fn_name trait_fn_name) None;
                        skipped_without_prototype := impl_fn_name :: !skipped_without_prototype
                      end;
                      []))
    in
    (prototypes, !skipped_without_prototype)

  let rec translate_module (module_cpn : VfMirRd.Module.t) :
      (Ast.decl, _) result =
    let open VfMirRd.Module in
    let name = name_get module_cpn in
    let* loc = translate_span_data (header_span_get module_cpn) in
    let* submodules =
      submodules_get_list module_cpn |> ListAux.try_map translate_module
    in
    let* ghost_decl_batches =
      ListAux.try_map translate_ghost_decl_batch
        (ghost_decl_batches_get_list module_cpn)
    in
    let imports, decls = List.partition_map (fun x -> x) ghost_decl_batches in
    let decls = List.flatten decls in
    let decls =
      if Args.ignore_unwind_paths then
        List.map Rust_parser.result_decl_of_outcome_decl decls
      else decls
    in
    Ok (Ast.ModuleDecl (loc, name, List.flatten imports, submodules @ decls))

  let modularize_decl module_imports_map (d : Ast.decl) : Ast.decl =
    match AstAux.decl_loc_name_and_name_setter d with
    | None -> d
    | Some (l, name, name_setter) ->
        if String.contains name ':' then
          let segments = String.split_on_char ':' name in
          let rec iter segs = function
            | segment :: "" :: segments ->
                let segs = segment :: segs in
                let imports =
                  match segments with
                  | [ _ ] -> (
                      let moduleName = String.concat "::" (List.rev segs) in
                      match List.assoc_opt moduleName module_imports_map with
                      | None -> []
                      | Some imports -> imports)
                  | _ -> []
                in
                Ast.ModuleDecl (l, segment, imports, [ iter segs segments ])
            | [ segment ] -> name_setter segment
            | _ ->
                failwith
                  (Printf.sprintf "Unexpected shape of Rust item name: '%s'"
                     name)
          in
          iter [] segments
        else d

  let modularize_fn_decl module_imports_map
      (((moduleName : string), (fnName : string)), (d : Ast.decl)) : Ast.decl =
    let (Some (l, name, name_setter)) =
      AstAux.decl_loc_name_and_name_setter d
    in
    if moduleName <> "" then
      let imports =
        match List.assoc_opt moduleName module_imports_map with
        | None -> []
        | Some imports -> imports
      in
      let d = name_setter fnName in
      let segments = String.split_on_char ':' moduleName in
      let rec iter = function
        | segment :: "" :: segments ->
            Ast.ModuleDecl (l, segment, [], [ iter segments ])
        | [ segment ] -> Ast.ModuleDecl (l, segment, imports, [ d ])
        | _ ->
            failwith
              (Printf.sprintf "Unexpected shape of Rust module name: '%s'"
                 moduleName)
      in
      iter segments
    else d

  (* A trait's declarations (its required fns, and the fixpoints of its associated types) are named
     `<module>::<Trait>::<item>`. They are declared in the trait's module, like its default bodies (which are named
     `<Trait>::<fn>` there), not in a module named after the trait: names in a required fn's spec (e.g. `<SearchStep>`)
     are resolved relative to the trait's module and its imports, as in the trait's other code. *)
  let modularize_trait_decl module_imports_map (d : Ast.decl) : Ast.decl =
    match AstAux.decl_loc_name_and_name_setter d with
    | None -> d
    | Some (_, name, _) -> (
        let segments = String.split_on_char ':' name |> List.filter (fun s -> s <> "") in
        match List.rev segments with
        | item :: trait_name :: (_ :: _ as rev_module) ->
            modularize_fn_decl module_imports_map
              ((String.concat "::" (List.rev rev_module), trait_name ^ "::" ^ item), d)
        | _ -> modularize_decl module_imports_map d)

  let package_extract_fn_specialization_decls (Ast.PackageDecl (l, pn, ilist, ds)) =
    let ds, fn_specialization_decls =
      ds |> List.partition_map @@ fun d ->
          match d with
          | Ast.FuncSpecializationDecl (l, g_generic, g_generic_is_relative, g_specialized, tparams, targs) -> Right (l, (if not g_generic_is_relative || pn = "" then "" else pn ^ "::") ^ g_generic, (if pn = "" then "" else pn ^ "::") ^ g_specialized, tparams, targs)
          | _ -> Left d
    in
    Ast.PackageDecl (l, pn, ilist, ds), fn_specialization_decls

  (* Extracts fn_specialization_decls from a header and returns them separately *)
  let header_extract_fn_specialization_decls (l, incl, hs, ps) =
    let ps, fn_specialization_decls = List.split @@ List.map package_extract_fn_specialization_decls ps in
    (l, incl, hs, ps), List.flatten fn_specialization_decls

  let rec generic_arg_of_type_expr tparams: Ast.type_expr -> D.generic_arg = function
    (* `std::convert::Infallible` is a type alias for `!` *)
    | Ast.IdentTypeExpr (_, None, "std::convert::Infallible")
    | Ast.ManifestTypeExpr (_, UnionType "std_empty_") -> { kind = Type {kind=Never} }
    | Ast.IdentTypeExpr (_, None, x) ->
      if List.mem_assoc x tparams then
        if String.starts_with ~prefix:"'" x then
          { kind = Lifetime { id = x } }
        else
          { kind = Type {kind=Param x} }
      else
        { kind = Type {kind=Adt { id = {name=x}; kind=StructKind; substs = [] }} }
    | Ast.ConstructedTypeExpr (_, x, targs) ->
      { kind = Type {kind=Adt { id = {name=x}; kind=StructKind; substs = List.map (generic_arg_of_type_expr tparams) targs }} }
    | Ast.ManifestTypeExpr (_, Int (Unsigned, FixedWidthRank 0)) -> {kind = Type {kind=UInt U8}}
    | Ast.ManifestTypeExpr (_, Int (Unsigned, FixedWidthRank 1)) -> {kind = Type {kind=UInt U16}}
    | Ast.ManifestTypeExpr (_, Int (Unsigned, FixedWidthRank 2)) -> {kind = Type {kind=UInt U32}}
    | Ast.ManifestTypeExpr (_, Int (Unsigned, FixedWidthRank 3)) -> {kind = Type {kind=UInt U64}}
    | Ast.ManifestTypeExpr (_, Int (Unsigned, FixedWidthRank 4)) -> {kind = Type {kind=UInt U128}}
    | Ast.ManifestTypeExpr (_, Int (Unsigned, PtrRank)) -> {kind = Type {kind=UInt USize}}
    | Ast.ManifestTypeExpr (_, Int (Signed, FixedWidthRank 0)) -> {kind = Type {kind=Int I8}}
    | Ast.ManifestTypeExpr (_, Int (Signed, FixedWidthRank 1)) -> {kind = Type {kind=Int I16}}
    | Ast.ManifestTypeExpr (_, Int (Signed, FixedWidthRank 2)) -> {kind = Type {kind=Int I32}}
    | Ast.ManifestTypeExpr (_, Int (Signed, FixedWidthRank 3)) -> {kind = Type {kind=Int I64}}
    | Ast.ManifestTypeExpr (_, Int (Signed, FixedWidthRank 4)) -> {kind = Type {kind=Int I128}}
    | Ast.ManifestTypeExpr (_, Int (Signed, PtrRank)) -> {kind = Type {kind=Int ISize}}
    | Ast.ManifestTypeExpr (_, Bool) -> {kind = Type {kind=Bool}}
    | Ast.ManifestTypeExpr (_, Str) -> {kind = Type {kind=Str}}
    | Ast.SliceTypeExpr (_, te) as te0 ->
      begin match generic_arg_of_type_expr tparams te with
        { kind = Type ty } -> {kind = Type {kind=Slice ty}}
      | _ -> Ast.static_error (Ast.type_expr_loc te0) "This type expression is not supported in function specializations" None
      end
    (* A literal const generic argument. It stands for a usize: it matches no const argument of another type. *)
    | Ast.LiteralConstTypeExpr (_, n) ->
      (* Uint64.of_string rejects anything that does not fit in 64 bits. *)
      let data : D.uint128 = { h = Stdint.Uint64.zero; l = Stdint.Uint64.of_string (Z.to_string n) } in
      let usize : D.ty = { kind = UInt USize } in
      {kind = Const { kind = Value { ty = usize; val_tree = Leaf { data; size = 8 }; fieldless_enum_index = false } }}
    (* An array type with a literal length. *)
    | Ast.StaticArrayTypeExpr (_, te, Ast.LiteralConstTypeExpr (_, n)) as te0 ->
      begin match generic_arg_of_type_expr tparams te with
        { kind = Type elem_ty } ->
          (* A length fits in 64 bits (usize); Uint64.of_string rejects anything larger. *)
          let data : D.uint128 = { h = Stdint.Uint64.zero; l = Stdint.Uint64.of_string (Z.to_string n) } in
          let usize : D.ty = { kind = UInt USize } in
          {kind = Type {kind=Array {elem_ty; size = { kind = Value { ty = usize; val_tree = Leaf { data; size = 8 }; fieldless_enum_index = false } }}}}
      | _ -> Ast.static_error (Ast.type_expr_loc te0) "This type expression is not supported in function specializations" None
      end
    (* A reference type; its lifetime must be a lifetime parameter of the specialization. *)
    | Ast.RustRefTypeExpr (_, Ast.IdentTypeExpr (_, None, lft), kind, te) as te0 when List.mem_assoc lft tparams ->
      begin match generic_arg_of_type_expr tparams te with
        { kind = Type ty } ->
          let mutability : D.mutability = match kind with Ast.Mutable -> Mut | Ast.Shared -> Not in
          {kind = Type {kind=Ref {region = {id = lft}; ty; mutability}}}
      | _ -> Ast.static_error (Ast.type_expr_loc te0) "This type expression is not supported in function specializations" None
      end
    | te -> Ast.static_error (Ast.type_expr_loc te) "This type expression is not supported in function specializations" None

  let translate_vf_mir (extern_specs : string list)
      (vf_mir_cpn : VfMirRd.VfMir.t) =
    let job _ =
      Rocq_writer.rocq_print Args.rocq_writer "From VeriFast Require Export VfMir.\n\n";
      (* Todo @Nima: we should add necessary inclusions during translation *)
      let extern_header_names =
        extern_specs
        |> List.map @@ fun extern_spec ->
           match String.split_on_char '=' extern_spec with
           | [ crateName; header_path ] -> (crateName, header_path)
           | _ ->
               failwith
                 (Printf.sprintf
                    "-extern_spec argument '%s' should be of the form \
                     `crateName=path/to/spec_file.rsspec`"
                    extern_spec)
      in
      let std_header_path =
        Filename.concat
          (Filename.dirname Sys.executable_name)
          "rust/std/lib.rsspec"
      in
      let header_names = ("std", std_header_path) :: extern_header_names in
      spec_crate_names := List.map fst header_names;
      (* The specs of another crate can mention the types and ghost declarations in the std specs, e.g. Option. *)
      let headers =
        parse_prelude ()
        @ parse_header [] "std" std_header_path
        @ Util.flatmap
            (fun (crateName, header_path) -> parse_header [ std_header_path ] crateName header_path)
            extern_header_names
      in
      let headers =
        if TranslatorArgs.ignore_unwind_paths then
          List.map Rust_parser.result_header_of_outcome_header headers
        else headers
      in
      let headers, fn_specialization_decls =
        List.split (List.map header_extract_fn_specialization_decls headers)
      in
      let fn_specialization_decls = List.flatten fn_specialization_decls in
      let fn_specializations = fn_specialization_decls |> List.map @@ fun (l, g_generic, g_specialized, tparams, targs) ->
        let targs = List.map (generic_arg_of_type_expr tparams) targs in
        let specialize substs =
          let string_of_generic_arg t = string_of_generic_arg (decode_generic_arg t) in
          match match_gen_arg_lists empty_match_env targs substs with
          | None ->
            if List.mem "specializer" Args.verbose_flags then
              Printf.printf "INFO: Function specialization resolver: did not specialize call of %s::<%s> to %s::<%s>: generic arguments do not match <%s>\n" g_generic (String.concat ", " (List.map string_of_generic_arg substs)) g_specialized (String.concat ", " (List.map fst tparams)) (String.concat ", " (List.map string_of_generic_arg targs));
            None
          | Some env ->
              let substs' : Vf_mir_decoder.generic_arg list =
                tparams
                |> List.map @@ fun (x, _): D.generic_arg ->
                    if String.starts_with ~prefix:"'" x then
                      { kind = Lifetime { id = List.assoc x env.lifetime_env } }
                    else
                      { kind = Type (List.assoc x env.type_env) }
              in
              Some (g_specialized, substs')
        in
        g_generic, specialize
      in
      let directives_cpn = VfMirRd.VfMir.directives_get_list vf_mir_cpn in
      let* directives = ListAux.try_map translate_annotation directives_cpn in
      let vf_mir_translator_directives, vf_directives =
        directives
        |> List.partition (fun { Mir.raw } -> raw = "ignore_ref_creation")
      in
      vf_directives
      |> List.iter (fun ({ span; raw } : Mir.annot) ->
             Args.report_should_fail raw (Ast.lexed_loc span));
      let* module_decls =
        ListAux.try_map translate_module
          (VfMirRd.VfMir.modules_get_list vf_mir_cpn)
      in
      (* SOUNDNESS: the names of the crate's own items have no crate prefix. So an item with a path that starts with the name of another crate, as in a
         no_std crate with a module called `std`, would be confused with that crate's items. *)
      let check_not_in_other_crate loc path =
        header_names |> List.iter @@ fun (crateName, _) ->
          if path = crateName || String.starts_with ~prefix:(crateName ^ "::") path then
            Ast.static_error loc (Printf.sprintf "%s: an item of this crate whose path starts with the name of the crate `%s`, which has a spec file, is not supported." path crateName) None
      in
      module_decls |> List.iter (function
          Ast.ModuleDecl (loc, name, _, _) -> check_not_in_other_crate loc name
        | _ -> ());
      let module_imports_map =
        let rec iter moduleName module_decls =
          List.concat_map
            (function
              | Ast.ModuleDecl (_, name, imports, submodules) ->
                  let name =
                    if moduleName = "" then name else moduleName ^ "::" ^ name
                  in
                  (name, imports) :: iter name submodules
              | _ -> [])
            module_decls
        in
        iter "" module_decls
      in
      let ghost_decl_batches_cpn =
        VfMirRd.VfMir.ghost_decl_batches_get_list vf_mir_cpn
      in
      let* ghost_decl_batches =
        ListAux.try_map translate_ghost_decl_batch ghost_decl_batches_cpn
      in
      let ghost_imports, ghost_decl_batches =
        List.partition_map (fun x -> x) ghost_decl_batches
      in
      let ghost_decl_batches = List.flatten ghost_decl_batches in
      let ghost_decl_batches =
        if Args.ignore_unwind_paths then
          List.map Rust_parser.result_decl_of_outcome_decl ghost_decl_batches
        else ghost_decl_batches
      in
      let ghost_decls = module_decls @ ghost_decl_batches in
      let ghost_decl_map = AstAux.decl_map_of ghost_decls in
      (* Soundness: the items of the standard library are known by their paths, e.g. in the specs in std/lib.rsspec. *)
      let* () =
        match VfMirRd.VfMir.std_lookalikes_get_list vf_mir_cpn with
        | [] -> Ok ()
        | span_cpn :: _ ->
            let* loc = translate_span_data span_cpn in
            Ast.static_error loc "VeriFast knows the items of the standard library by their paths, which start with std:: or core::. This gives such a path to another item, or another path to the standard library's items." None
      in
      (* SOUNDNESS (G375): so are all other items. *)
      let* () =
        match VfMirRd.VfMir.same_paths_get_list vf_mir_cpn with
        | [] -> Ok ()
        | error_cpn :: _ ->
            let* loc = translate_span_data (VfMirRd.RewriteError.span_get error_cpn) in
            Ast.static_error loc (VfMirRd.RewriteError.message_get error_cpn) None
      in
      (* Soundness: the preprocessor's helpers are not verified, and calls of them are known by their names. *)
      let* () =
        match VfMirRd.VfMir.reserved_names_get_list vf_mir_cpn with
        | [] -> Ok ()
        | span_cpn :: _ ->
            let* loc = translate_span_data span_cpn in
            Ast.static_error loc "Names that start with VeriFast_ or VF_ are reserved for VeriFast's own helper functions" None
      in
      (* Soundness: the preprocessor's changes to the program must not change its meaning, and the program's macros must not give other crates access to private items. *)
      let* () =
        match VfMirRd.VfMir.rewrite_errors_get_list vf_mir_cpn with
        | [] -> Ok ()
        | error_cpn :: _ ->
            let* loc = translate_span_data (VfMirRd.RewriteError.span_get error_cpn) in
            Ast.static_error loc (VfMirRd.RewriteError.message_get error_cpn) None
      in
      (* Soundness: VeriFast does not verify the initializers of constants and statics, nor entry points as such. Under
         -skip_specless_fns, they are skipped like fns without a spec, and reported. *)
      let skipped_code = ref [] in
      let refuse_unverified_code loc msg =
        if Args.skip_specless_fns then skipped_code := Ast.string_of_loc loc :: !skipped_code
        else Ast.static_error loc msg None
      in
      let* _ =
        VfMirRd.VfMir.unverified_code_get_list vf_mir_cpn |> ListAux.try_map @@ fun error_cpn ->
          let* loc = translate_span_data (VfMirRd.RewriteError.span_get error_cpn) in
          Ok (refuse_unverified_code loc (VfMirRd.RewriteError.message_get error_cpn))
      in
      let* _ =
        (* The types with explicit type predicates, e.g. `<S>.own`: a value of such a type must be made by verified code. *)
        let rec types_with_preds modulePath decls =
          decls |> Util.flatmap @@ function
            | Ast.TypePredDef (_, _, (IdentTypeExpr (_, None, sn) | ConstructedTypeExpr (_, sn, _) | StructTypeExpr (_, Some sn, _, _, _)), _, _) ->
              [ sn; modulePath ^ sn ]
            | ModuleDecl (_, moduleName, _, decls') -> types_with_preds (modulePath ^ moduleName ^ "::") decls'
            | _ -> []
        in
        let types_with_preds = types_with_preds "" ghost_decls in
        (* SOUNDNESS (G274, G280). Also under -skip_specless_fns: verified code relies on these constants. *)
        let* _ =
          VfMirRd.VfMir.constant_structs_get_list vf_mir_cpn |> ListAux.try_map @@ fun struct_cpn ->
            let name = VfMirRd.ConstantStruct.name_get struct_cpn in
            if VfMirRd.ConstantStruct.is_never_owned_get struct_cpn || List.mem name types_with_preds then
              let* loc = translate_span_data (VfMirRd.ConstantStruct.span_get struct_cpn) in
              Ast.static_error loc
                (Printf.sprintf
                   "This makes a constant of type '%s' (for example because a reference to it is made here), and VeriFast does not verify constants. That is \
                    not supported for a struct with explicit type predicates, or that implements Copy and has only private fields. Use a variable or a fn."
                   name)
                None
            else Ok ()
        in
        (* For each explicit type predicate: the type's path, and whether the predicate is `<S>.own(t, s) = true` *)
        let rec type_preds modulePath decls =
          decls |> Util.flatmap @@ function
            | Ast.TypePredDef (_, _, (IdentTypeExpr (_, None, sn) | ConstructedTypeExpr (_, sn, _) | StructTypeExpr (_, Some sn, _, _, _)), pred_name, body) ->
              [ (modulePath ^ sn, pred_name = "own" && (match body with Right (_, _, True _) -> true | _ -> false)) ]
            | ModuleDecl (_, moduleName, _, decls') -> type_preds (modulePath ^ moduleName ^ "::") decls'
            | _ -> []
        in
        let type_preds = type_preds "" ghost_decls in
        VfMirRd.VfMir.initializer_adts_get_list vf_mir_cpn |> ListAux.try_map @@ fun adt_cpn ->
          let open VfMirRd.InitializerAdt in
          let name = name_get adt_cpn in
          (* Every value satisfies such an own. A .share that is written asks for more, so there must be none. *)
          let own_is_true = List.filter (fun (name', _) -> name' = name) type_preds = [ (name, true) ] in
          if is_fine_if_own_is_true_get adt_cpn && own_is_true then Ok ()
          else if own_is_false_by_default_get adt_cpn then
            let* loc = translate_span_data (span_get adt_cpn) in
            Ok (refuse_unverified_code loc (Printf.sprintf "The initializer of a constant or static cannot make a value of '%s', a struct without public fields, by its fields, or use a field of one except to read a number, bool or char: VeriFast does not verify it, so nothing shows that the values satisfy their type's own. Use a const fn. To only make a value, `pred <%s>.own(t, s) = true;` is enough too." name name))
          else if List.mem name types_with_preds then
            let* loc = translate_span_data (span_get adt_cpn) in
            Ok (refuse_unverified_code loc (Printf.sprintf "The initializer of a constant or static cannot access the fields of '%s', which has explicit type predicates: VeriFast does not verify it. Use a const fn." name))
          else Ok ()
      in
      if !skipped_code <> [] then
        Printf.printf "%d initializers, entry points or foreign items not verified (-skip_specless_fns): %s\n%!"
          (List.length !skipped_code) (String.concat ", " (List.rev !skipped_code));
      (* Soundness: the specs in an -extern_spec file are for the items of that crate, which are known by their paths. *)
      let* _ =
        VfMirRd.VfMir.root_names_get_list vf_mir_cpn |> ListAux.try_map @@ fun root_name_cpn ->
          let name = VfMirRd.RootName.name_get root_name_cpn in
          let is_root_of (crateName, _) = List.hd (String.split_on_char ':' crateName) = name in
          if List.exists is_root_of extern_header_names then
            let* loc = translate_span_data (VfMirRd.RootName.span_get root_name_cpn) in
            Ast.static_error loc (Printf.sprintf "There is an -extern_spec file for the crate '%s'. VeriFast could take other items for that crate's, because of this use of its name." name) None
          else Ok ()
      in
      let* trait_impls =
        translate_trait_impls (VfMirRd.VfMir.trait_impls_get_list vf_mir_cpn)
      in
      (* Soundness: a safe fn can rely on its `T: Freeze` bound (freezeTparams in vf_mir.capnp), also in a crate that this one
         depends on, or that is verified without knowing this one. So a crate with a false Freeze impl must not verify,
         and there is no way yet to prove that one is right. *)
      let* () =
        match VfMirRd.VfMir.explicit_freeze_impls_get_list vf_mir_cpn with
        | [] -> Ok ()
        | span_cpn :: _ ->
            let* loc = translate_span_data span_cpn in
            Ast.static_error loc "An explicit impl of Freeze is not supported: VeriFast cannot check that the type has no interior mutability" None
      in
      (* SOUNDNESS (G283). Only for a struct, VeriFast can ask for a proof that the type is Send or Sync. *)
      let () =
        trait_impls |> List.iter @@ fun { loc; is_negative; of_trait; self_ty; self_ty_is_struct } ->
          if not self_ty_is_struct && not is_negative then
            match of_trait with
            | "std::marker::Send" | "core::marker::Send" | "std::marker::Sync" | "core::marker::Sync" ->
                Ast.static_error loc
                  (Printf.sprintf "An explicit impl of Send or Sync for %s is not supported: VeriFast can check such an impl only for a struct" self_ty)
                  None
            | _ -> ()
      in
      (* Impls whose self type is not a struct are only used to check their fns against the trait's contracts. *)
      let struct_trait_impls = List.filter (fun { self_ty_is_struct } -> self_ty_is_struct) trait_impls in
      let fn_specialisations =
        compute_trait_impl_fn_specialisations struct_trait_impls @
        fn_specializations
      in
      let fn_specialisations_table = Hashtbl.create 10 in
      Hashtbl.add_seq fn_specialisations_table (List.to_seq fn_specialisations);
      let fn_specializer trait_fn substs =
        let trait_fn = canonicalize_item_name trait_fn in
        let rec iter = function
          [] -> (trait_fn, substs)
        | f::fs ->
          match f substs with
            None -> iter fs
          | Some result -> result
        in
        iter (Hashtbl.find_all fn_specialisations_table trait_fn)
      in
      let adt_defs_cpn = VfMirRd.VfMir.adt_defs_get vf_mir_cpn in
      let* adt_defs_cpn = CapnpAux.ind_list_get_list adt_defs_cpn in
      (* The plain structs (see plain_share_field in translate_adt_def): structs of this crate without generic parameters, Freeze, not
         repr(packed), with only public fields, each of which is bool, char, an integer, a raw pointer or again a plain struct. Their own is
         the default one (the fields' own), and a program cannot define their own or share (structs with public fields). *)
      let plain_structs =
        let decoded = List.map D.decode_adt_def adt_defs_cpn in
        let candidates =
          decoded |> List.filter (fun (d : D.adt_def) ->
            (match d.kind with D.StructKind -> true | _ -> false) && d.is_local && d.hir_generics.params = [] && d.is_freeze && not d.is_packed
            (* SOUNDNESS (enum-share attack a1/a3/a5): a struct without fields has only public fields vacuously, yet a program may define its
               own (and then it need not be pure). So it has to have fields, and the program must define neither its own nor its share. *)
            && List.exists (fun (v : D.variant_def) -> v.fields <> []) d.variants
            && (let sn = TrName.translate_def_path (translate_adt_def_id d.id) in
                user_provided_type_pred_defs_for_name sn ghost_decls "own" = []
                && user_provided_type_pred_defs_for_name sn ghost_decls "share" = []))
        in
        let rec fix known =
          let field_ok (fd : D.variant_def_field_def) =
            (match fd.vis with D.Public -> true | _ -> false) &&
            match fd.ty.kind with
            | Bool | Int _ | UInt _ | Char | RawPtr _ -> true
            | D.Adt { id; kind = D.StructKind; substs = [] } -> List.mem (translate_adt_def_id id) known
            | _ -> false
          in
          let known' =
            candidates |> List.filter_map (fun (d : D.adt_def) ->
              let n = translate_adt_def_id d.id in
              if List.mem n known then Some n
              else if List.for_all (fun (v : D.variant_def) -> List.for_all field_ok v.fields) d.variants then Some n
              else None)
          in
          if List.length known' = List.length known then known else fix known'
        in
        fix []
      in
      let* adt_defs =
        ListAux.try_map
          (translate_adt_def ghost_decl_map ghost_decls struct_trait_impls plain_structs)
          adt_defs_cpn
      in
      let adt_defs = List.filter_map Fun.id adt_defs in
      (* Todo @Nima: External definitions and their corresponding ghost headers inclusion should be handled in a better way *)
      (* Todo @Nima: The MIR exporter encodes `ADT`s and adds the `ADT` declarations used in them later in the same array.
         For a Tree hierarchy of types just reversing the array works but obviously
         for more complicated scenarios we need to add all of the declarations without definitions first
         and then add all of the complete declarations
         Note that the following `fold_left` also reverses the list
      *)
      let adt_decls, aux_decls, adts_full_bor_content_preds, adts_proof_obligs =
        List.fold_left
          (fun (defs, ads, fbors, pos)
               Mir.{ def; aux_decls; full_bor_content; proof_obligs } ->
            ( def :: defs,
              aux_decls @ ads,
              full_bor_content :: fbors,
              proof_obligs @ pos ))
          ([], [], [], []) adt_defs
      in
      let adts_proof_obligs =
        Util.flatmap
          (fun (adt_def : Mir.adt_def_tr) ->
            List.map (fun ob -> ob adt_defs) adt_def.delayed_proof_obligs)
          adt_defs
        @ adts_proof_obligs
      in
      let adts_full_bor_content_preds =
        List.filter_map Fun.id adts_full_bor_content_preds
      in
      let* _ = check_proof_obligations ghost_decl_map adts_proof_obligs in
      let* ty_alias_decls = ListAux.try_map translate_ty_alias_decl (VfMirRd.VfMir.ty_aliases_get_list vf_mir_cpn) in
      let ty_alias_decls = List.concat ty_alias_decls in
      let* traits_cpn =
        CapnpAux.ind_list_get_list (VfMirRd.VfMir.traits_get vf_mir_cpn)
      in
      let* traits_decls =
        ListAux.try_map
          (translate_trait adt_defs Args.skip_specless_fns)
          traits_cpn
      in
      let traits_decls = List.flatten traits_decls in
      let* freeze_trait_fns =
        traits_cpn
        |> List.filter TraitRd.self_is_freeze_get
        |> ListAux.try_map (fun trait_cpn ->
               let* required_fns = CapnpAux.ind_list_get_list (TraitRd.required_fns_get trait_cpn) in
               Ok
                 (List.map
                    (fun required_fn_cpn -> TraitRd.name_get trait_cpn ^ "::" ^ TraitRd.RequiredFn.name_get required_fn_cpn)
                    required_fns))
      in
      let freeze_trait_fns = List.flatten freeze_trait_fns in
      let all_bodies_cpn = VfMirRd.VfMir.bodies_get_list vf_mir_cpn in
      (* Soundness: which bodies are verified is known by their paths. The exporter makes these unique (unique_path). *)
      let* () =
        let seen = Hashtbl.create (List.length all_bodies_cpn) in
        all_bodies_cpn
        |> ListAux.try_map (fun body_cpn ->
               let def_path = BodyRd.def_path_get body_cpn in
               if Hashtbl.mem seen def_path then
                 let* loc = translate_span_data (BodyRd.span_get body_cpn) in
                 Ast.static_error loc (Printf.sprintf "Another function or closure has the same path: %s" def_path) None
               else Ok (Hashtbl.add seen def_path ()))
        |> Result.map ignore
      in
      let closure_bodies_cpn, bodies_cpn =
        all_bodies_cpn
        |> List.partition (fun body_cpn ->
               BodyRd.DefKind.get (BodyRd.def_kind_get body_cpn)
               = BodyRd.DefKind.Closure)
      in
      (* Closure bodies that are not verified are ignored; calls that pass such closures are rejected (see `translate_fn_call_rexpr`). *)
      explicit_drop_fn_paths :=
        bodies_cpn
        |> List.filter (fun body_cpn ->
               BodyRd.is_drop_fn_get body_cpn
               && drop_contract_is_opened
                    (List.map AnnotationRd.raw_get
                       (ContractRd.annotations_get_list (BodyRd.contract_get body_cpn))))
        |> List.map BodyRd.def_path_get;
      (* The path of a trait impl's fn, `<m::A as m::S>::f`, does not start with the path of the module m that it is in, but
         its body is declared in that module (see TrName.split_def_path). Its inherited prototype must be declared there too,
         or the body's explicit spec is not checked against it, and calls must use the name it has there. *)
      let impl_fn_modules =
        bodies_cpn |> List.filter_map (fun body_cpn ->
          let def_path = BodyRd.def_path_get body_cpn in
          let module_path = BodyRd.module_def_path_get body_cpn in
          if module_path <> "" && String.starts_with ~prefix:"<" def_path then Some (def_path, module_path) else None)
      in
      let fn_specializer trait_fn substs =
        let g, substs = fn_specializer trait_fn substs in
        match List.assoc_opt g impl_fn_modules with
        | Some module_path -> (module_path ^ "::" ^ g, substs)
        | None -> (g, substs)
      in
      let skipped_specless_bodies =
        if not Args.skip_specless_fns then [] else
        bodies_cpn |> List.filter (fun body_cpn -> Capnp.Array.is_empty (ContractRd.annotations_get (BodyRd.contract_get body_cpn)))
      in
      let skipped_specless_body_names =
        skipped_specless_bodies |> List.map (fun body_cpn -> TrName.translate_def_path (BodyRd.def_path_get body_cpn))
      in
      (* Those in trait impls: their names, the trait fn's path, whether that is Drop::drop, and whether the impl is derived *)
      let skipped_specless_impl_fns =
        skipped_specless_bodies |> List.filter_map (fun body_cpn ->
          match BodyRd.implemented_trait_fn_get body_cpn with
          | "" -> None
          | trait_fn ->
            Some (TrName.translate_def_path (BodyRd.def_path_get body_cpn), trait_fn, BodyRd.is_drop_fn_get body_cpn, BodyRd.is_derived_get body_cpn))
      in
      let skipped_unsafe_fn_names =
        bodies_cpn |> List.filter_map (fun body_cpn ->
          let name = TrName.translate_def_path (BodyRd.def_path_get body_cpn) in
          match translate_unsafety (BodyRd.unsafety_get body_cpn) with
          | Ok true when List.mem name skipped_specless_body_names -> Some name
          | _ -> None)
      in
      (* -trust_fn: the fns that the user names, one by one, are not verified, but they can be called by the contract that is
         generated for their signature. TRUSTED: that they satisfy it is the user's claim. *)
      let trusted_bodies_cpn =
        Args.trusted_fns |> List.sort_uniq compare |> List.map @@ fun name ->
          let fail msg = raise (Parser.CompilationError (Printf.sprintf "-trust_fn %s: %s" name msg)) in
          if not Args.skip_specless_fns then fail "requires -skip_specless_fns; otherwise the function is verified";
          match List.filter (fun body_cpn -> TrName.translate_def_path (BodyRd.def_path_get body_cpn) = name) bodies_cpn with
          | [ body_cpn ] ->
              if not (Capnp.Array.is_empty (ContractRd.annotations_get (BodyRd.contract_get body_cpn))) then
                fail "the function has an explicit spec, so it is verified";
              if BodyRd.is_trait_fn_get body_cpn || BodyRd.is_drop_fn_get body_cpn then
                fail "not supported for default methods of traits and for drop";
              begin match translate_unsafety (BodyRd.unsafety_get body_cpn) with
              | Ok false -> ()
              | _ -> fail "only a safe function has a generated contract"
              end;
              body_cpn
          | [] -> fail "there is no such function in this crate"
          | _ -> fail "there are several such functions in this crate"
      in
      let bodies_cpn =
        if Args.skip_specless_fns then
          List.filter
            (fun body_cpn ->
              not
                (Capnp.Array.is_empty
                   (ContractRd.annotations_get (BodyRd.contract_get body_cpn))))
            bodies_cpn
        else bodies_cpn
      in
      (* For each associated type definition `type A = U;` in an impl of this crate
         for a concrete type T (an impl without generic parameters), or in a generic
         impl that determines it (G75; decided by the exporter): `<T as Trait>::A` is
         U. Registered at the start of each body, so that a call of a generic function
         returning `<S as Trait>::A`, with S = T, has result type U. The trait can be
         one of another crate (e.g. `<Iter<'a, T> as Iterator>::Item`), if the associated
         type is declared in a header (`type Item;` in std/lib.rsspec): by coherence no
         impl of another crate can apply to the same trait reference. That another impl,
         of this crate or of another, applies to one that VeriFast does not tell apart
         from it is excluded below, for all traits (G190). *)
      let local_trait_names = traits_cpn |> List.map TraitRd.name_get in
      let header_assoc_type_typeids =
        headers
        |> List.concat_map (fun (_, _, _, ps) ->
             ps
             |> List.concat_map (fun (Ast.PackageDecl (_, pn, _, ds)) ->
                  ds
                  |> List.filter_map (function
                       | Ast.Func (_, Fixpoint, _, _, g, [], _, _, _, _, _, _, _)
                         when String.ends_with ~suffix:"_typeid" g ->
                           Some (if pn = "" then g else pn ^ "::" ^ g)
                       | _ -> None)))
      in
      let concrete_projection_eq_stmts =
        VfMirRd.VfMir.concrete_assoc_types_get_list vf_mir_cpn
        |> List.concat_map (fun def_cpn ->
             (* If a type cannot be translated, the equality is not registered. *)
             match
               try
               let open VfMirRd.ConcreteAssocType in
               let of_trait = of_trait_get def_cpn in
               if
                 not
                   (List.mem of_trait local_trait_names
                   || List.mem
                        (Printf.sprintf "%s::%s_typeid" (canonicalize_item_name of_trait) (name_get def_cpn))
                        header_assoc_type_typeids)
               then Ok []
               else
                 let* loc = translate_span_data (span_get def_cpn) in
                 match
                   List.map Vf_mir_decoder.decode_generic_arg
                     (gen_args_get_list def_cpn)
                 with
                 | { kind = Type self_ty } :: trait_args ->
                     let* self_ty = translate_decoded_ty self_ty loc in
                     let* gen_args =
                       ListAux.try_map
                         (fun arg -> translate_generic_arg arg loc)
                         trait_args
                     in
                     let targs =
                       gen_args
                       |> Util.flatmap (function
                            | Mir.GenArgType arg_ty -> [ arg_ty.vf_ty ]
                            | _ -> [])
                     in
                     let lft_args =
                       gen_args
                       |> Util.flatmap (function
                            | Mir.GenArgLifetime name ->
                                [ vf_ty_arg_of_region loc name ]
                            | _ -> [])
                     in
                     let trait_name = canonicalize_item_name of_trait in
                     let* rhs = translate_ty (ty_get def_cpn) loc in
                     (* If VeriFast does not tell the trait reference of another impl apart from this one, e.g. because the
                        self types are `W<*const u8>` and `W<*mut u8>`, the projection stands for both impls' associated
                        types, so neither equality is registered (G190). *)
                     let clashes_with other_impl_cpn =
                       let open OtherImpl in
                       let header =
                         try
                           match List.map Vf_mir_decoder.decode_generic_arg (gen_args_get_list other_impl_cpn) with
                           | { kind = Type other_self_ty } :: other_trait_args -> (
                               match
                                 let* other_self_ty = translate_decoded_ty other_self_ty loc in
                                 let* other_gen_args =
                                   ListAux.try_map (fun arg -> translate_generic_arg arg loc) other_trait_args
                                 in
                                 Ok
                                   (other_self_ty.vf_ty
                                   :: Util.flatmap
                                        (function Mir.GenArgType arg_ty -> [ arg_ty.vf_ty ] | _ -> [])
                                        other_gen_args)
                               with
                               | Ok tes -> Some tes
                               | Error _ -> None)
                           | _ -> None
                         with Ast.StaticError _ | Failure _ -> None
                       in
                       match header with
                       (* VeriFast has no such type, so it only matters whether the impl's params hide a clash. *)
                       | None -> might_apply_get other_impl_cpn
                       | Some other_tes -> (
                           match compare_vf_type_lists (self_ty.vf_ty :: targs) other_tes with
                           | Different -> false
                           | SameIfParams -> might_apply_get other_impl_cpn
                           | Same -> true)
                     in
                     (* G284's refusal to register `<X as Tr>::Out == UnsafeCell<u32>` is retired (G266 stage 4): it is registered with
                        UnsafeCell's own typeid, so is_Sync(typeid(<X as Tr>::Out)) is UnsafeCell's. *)
                     if foreign_impl_might_apply_get def_cpn || List.exists clashes_with (other_impls_get_list def_cpn) then Ok []
                     else
                     Ok
                       [
                         Ast.ExprStmt
                           (Ast.CallExpr
                              ( loc,
                                "#register_concrete_type_projection_equality",
                                [
                                  Ast.ProjectionTypeExpr
                                    ( loc,
                                      self_ty.vf_ty,
                                      trait_name,
                                      lft_args @ targs,
                                      name_get def_cpn );
                                  rhs.vf_ty;
                                ]
                                (* The params of a generic impl (G75) and a generic associated type's own lifetime
                                   params (G61): the equality holds for every instantiation of them. *)
                                @ List.map (fun x -> Ast.IdentTypeExpr (loc, None, x)) (params_get_list def_cpn),
                                [],
                                [],
                                Ast.Static ));
                       ]
                 | _ -> Ok []
               with Ast.StaticError _ | Failure _ -> Ok []
             with
             | Ok stmts -> stmts
             | Error _ -> [])
      in
      let closure_bodies_cpn = closure_bodies_to_verify bodies_cpn closure_bodies_cpn in
      let bodies_cpn = bodies_cpn @ closure_bodies_cpn in
      verified_closure_paths := List.map BodyRd.def_path_get closure_bodies_cpn;
      closure_sig_parent_lifetimes :=
        List.map (fun body_cpn -> (BodyRd.def_path_get body_cpn, BodyRd.closure_sig_parent_lifetimes_get_list body_cpn)) closure_bodies_cpn;
      inferred_closures_accepted := [];
      local_root_names :=
        (let first path = match String.index_opt path ':' with Some i -> String.sub path 0 i | None -> path in
         List.map first
           (List.filter_map (function Ast.ModuleDecl (_, name, _, _) -> Some name | _ -> None) module_decls
            @ List.map TraitRd.name_get traits_cpn
            @ List.map BodyRd.def_path_get bodies_cpn));
      passthrough_wrapper_paths :=
        bodies_cpn
        |> List.filter (fun body_cpn -> String.ends_with ~suffix:"__VeriFast_wrapper" (BodyRd.def_path_get body_cpn))
        |> List.filter (fun body_cpn -> body_is_passthrough_wrapper (D.decode_body body_cpn))
        |> List.map BodyRd.def_path_get;
      owned_assoc_consts := VfMirRd.VfMir.owned_assoc_consts_get_list vf_mir_cpn;
      closures_with_lifetimes_paths :=
        closure_bodies_cpn
        |> List.filter (fun body_cpn ->
               let inputs = BodyRd.inputs_get_list body_cpn |> List.map D.decode_ty in
               let output = D.decode_ty (BodyRd.output_get body_cpn) in
               let _, _, lft_params = name_closure_regions inputs output in
               List.exists (fun r -> r <> "'_closure_env") lft_params)
        |> List.map BodyRd.def_path_get;
      let body_tr_defs_ctx =
        {
          adt_defs;
          directives = vf_mir_translator_directives;
          fn_specializer;
          concrete_projection_eq_stmts;
          trait_fns_with_contract =
            traits_decls |> List.filter_map (function
              | Ast.Func (_, Ast.Regular, _, _, g, _, _, _, _, _, _, _, _) -> Some g
              | _ -> None);
          freeze_trait_fns;
        }
      in
      let* bodies_tr_res =
        Rocq_writer.rocq_print Args.rocq_writer "Definition bodies := ";
        Rocq_writer.rocq_print_big_list Args.rocq_writer @@ fun () ->
        bodies_cpn |> ListAux.try_map @@ fun body_cpn ->
          Rocq_writer.rocq_print_big_list_element Args.rocq_writer @@ fun () ->
          let* body_loc = translate_span_data (BodyRd.fn_sig_span_get body_cpn) in
          check_not_in_other_crate body_loc (BodyRd.def_path_get body_cpn);
          (* `#[may_dangle]` on a Drop impl (G222): lifetimes in the marked parameters can be over when drop, or a fn that it can reach (G255), runs. *)
          let* () =
            match BodyRd.may_dangle_problem_get body_cpn with
            | "" -> Ok ()
            | problem ->
              let* loc = translate_span_data (BodyRd.fn_sig_span_get body_cpn) in
              Ast.static_error loc problem None
          in
          begin match BodyRd.may_dangle_type_params_get_list body_cpn with
          | [] -> ()
          | params ->
            Ast.rust_may_dangle_type_params :=
              (TrName.translate_def_path (BodyRd.def_path_get body_cpn), params) :: !Ast.rust_may_dangle_type_params
          end;
          (* In a fn of an impl block (not a trait fn), `Self` in the specs and ghost code is the impl's self type. *)
          let* impl_self_te =
            if BodyRd.is_trait_fn_get body_cpn then Ok None
            else
              match OptionRd.get (BodyRd.impl_self_ty_get body_cpn) with
              | Nothing -> Ok None
              | Something ty_cpn ->
                  let* loc = translate_span_data (BodyRd.fn_sig_span_get body_cpn) in
                  let* ty_info =
                    Rocq_writer.rocq_suppress_output Args.rocq_writer @@ fun () ->
                    translate_ty (VfMirRd.of_pointer ty_cpn) loc
                  in
                  Ok (Some ty_info.Mir.vf_ty)
          in
          (* `'_` in the specs and ghost code is the fn's elided lifetime, if it has exactly one. *)
          let* elided_lifetimes =
            if BodyRd.DefKind.get (BodyRd.def_kind_get body_cpn) = BodyRd.DefKind.Closure then Ok []
            else
              let* gens, _ = translate_hir_generics (BodyRd.hir_generics_get body_cpn) in
              Ok (List.filter (String.starts_with ~prefix:"'__") (List.map fst gens))
          in
          Rust_parser.impl_self_type_expr := impl_self_te;
          Rust_parser.elided_lifetime := (match elided_lifetimes with [ x ] -> Some x | _ -> None);
          Rust_parser.enclosing_fn_path := Some (BodyRd.def_path_get body_cpn);
          Fun.protect
            ~finally:(fun () ->
              Rust_parser.enclosing_fn_path := None;
              Rust_parser.impl_self_type_expr := None;
              Rust_parser.elided_lifetime := None)
            (fun () -> translate_body body_tr_defs_ctx body_cpn)
      in
      Rocq_writer.rocq_print Args.rocq_writer ".\n";
      let body_sig_opts, body_decls, debug_infos =
        ListAux.split3 bodies_tr_res
      in
      let body_sigs = List.filter_map Fun.id body_sig_opts in
      (* A trusted fn satisfies its contract if the predicates in it are the interpretations of the types. With a placeholder it can give
         the caller `false`, or the caller can claim to share anything. The struct need not be in the signature: it can be a type argument,
         or be in a field or in another struct's .own. So no fn is trusted if there is any placeholder in the crate. *)
      if trusted_bodies_cpn <> [] && !placeholder_structs <> [] then
        raise (Parser.CompilationError (Printf.sprintf "-trust_fn requires definitions of .own and .share for every struct of the crate without public fields. Missing for: %s"
          (String.concat ", " (List.sort_uniq compare !placeholder_structs))));
      let* trusted_sigs =
        trusted_bodies_cpn |> ListAux.try_map @@ fun body_cpn ->
          Rocq_writer.rocq_suppress_output Args.rocq_writer @@ fun () ->
          let* impl_self_te =
            match OptionRd.get (BodyRd.impl_self_ty_get body_cpn) with
            | Nothing -> Ok None
            | Something ty_cpn ->
                let* loc = translate_span_data (BodyRd.fn_sig_span_get body_cpn) in
                let* ty_info = translate_ty (VfMirRd.of_pointer ty_cpn) loc in
                Ok (Some ty_info.Mir.vf_ty)
          in
          Rust_parser.impl_self_type_expr := impl_self_te;
          let* _, decl, _ =
            Fun.protect
              ~finally:(fun () -> Rust_parser.impl_self_type_expr := None)
              (fun () -> translate_body ~sig_only:true body_tr_defs_ctx body_cpn)
          in
          Ok decl
      in
      if trusted_bodies_cpn <> [] then
        Printf.printf "NOT VERIFIED: %d functions, trusted to satisfy their generated contracts (-trust_fn):\n%s\n%!" (List.length trusted_bodies_cpn)
          (String.concat "\n" (List.map (fun body_cpn -> "  " ^ TrName.translate_def_path (BodyRd.def_path_get body_cpn)) trusted_bodies_cpn));
      (* `vfide` relies on the similarity of the order of function declarations
         over several calls to `verifast` hence we are sorting them since `rustc` does not keep that order the same.
      *)
      let body_sigs = AstAux.sort_decls_lexically body_sigs in
      let body_decls = AstAux.sort_decls_lexically body_decls in
      let traits_and_body_decls = traits_decls @ List.map snd body_decls in
      let debug_infos = VF0.DbgInfoRustFe debug_infos in
      let trait_impl_prototypes, skipped_without_prototype =
        compute_trait_impl_prototypes adt_defs traits_and_body_decls skipped_specless_body_names trait_impls
      in
      (* Impl fns of unsafe trait fns, or of fns of unsafe traits, of other crates. If the trait fn has a contract in a .rsspec file,
         generic code relies on it, and it can say more than the fn's type. Checking an impl fn against such a contract is not yet
         supported, so it is refused, unless the impl fn is skipped; then it is reported, like those of local traits. *)
      let has_contract_in_header fn_name =
        headers |> List.exists (fun (_, _, _, ps) ->
          ps |> List.exists (fun (Ast.PackageDecl (_, pn, _, ds)) ->
            ds |> List.exists (function
              | Ast.Func (_, _, _, _, g, _, _, _, Some _, _, _, _, _) -> (if pn = "" then g else pn ^ "::" ^ g) = fn_name
              | _ -> false)))
      in
      let skipped_external =
        trait_impls |> Util.flatmap (fun { loc; of_trait; items } ->
          items |> List.filter_map (fun ({ name; def_id; is_external_unsafe } : D.trait_impl_item) ->
            let trait_fn_name = canonicalize_item_name of_trait ^ "::" ^ name in
            if not (is_external_unsafe && has_contract_in_header trait_fn_name) then None
            else
              let impl_fn_name = TrName.translate_def_path def_id in
              if List.mem impl_fn_name skipped_specless_body_names then Some impl_fn_name
              else
                Ast.static_error loc (Printf.sprintf "Cannot check %s against the contract of %s: checking an impl of an unsafe trait, or of an unsafe trait function, of another crate is not yet supported" impl_fn_name trait_fn_name) None))
      in
      let skipped_without_prototype = skipped_external @ skipped_without_prototype in
      let prototype_traits =
        trait_impl_prototypes |> List.filter_map (function
          | (of_trait, Ast.Func (_, _, _, _, g, _, _, _, _, _, _, _, _)) -> Some (g, of_trait)
          | _ -> None)
      in
      let trait_impl_prototypes = List.map snd trait_impl_prototypes in
      (* An impl can be listed more than once (seen for impls whose items come from a macro); its prototypes are then
         identical, and are declared once. *)
      let trait_impl_prototypes =
        let rec dedup seen = function
          | [] -> []
          | (Ast.Func (_, _, _, _, g, _, _, _, _, _, _, _, _) as d) :: ds ->
            if List.mem g seen then dedup seen ds else d :: dedup (g :: seen) ds
          | d :: ds -> d :: dedup seen ds
        in
        dedup [] trait_impl_prototypes
      in
      (* Hack: for structs, functions, and other item-likes inside modules we
         currently generate toplevel VF declarations with paths as names. However, to properly resolve names inside those declarations,
         they need to be inside appropriate `ModuleDecl`s. `modularize_decl` does this. TODO: Generate the declarations inside the right
         module declarations from the start. This will become necessary once we want to take real `use` items into account inside annotations.*)
      (* An impl fn with an explicit spec is checked against the contract it inherits from the trait fn (its prototype
         above), the one that generic callers rely on. A function has only one prototype, so a safe impl fn, which safe
         code can call directly, is checked against its generated contract by verifying a function that has that contract
         and calls it. *)
      let inherited_names =
        trait_impl_prototypes |> List.filter_map (function Ast.Func (_, _, _, _, g, _, _, _, _, _, _, _, _) -> Some g | _ -> None)
      in
      (* The user's claim for a trusted fn is that it satisfies its generated contract. If its trait fn has a contract, callers rely on
         that one, which can say more. So such a fn is refused. *)
      trusted_bodies_cpn |> List.iter (fun body_cpn ->
        let name = TrName.translate_def_path (BodyRd.def_path_get body_cpn) in
        if List.mem name inherited_names || List.mem name skipped_without_prototype then
          raise (Parser.CompilationError (Printf.sprintf "-trust_fn %s: the function implements a trait function that has a contract, and callers rely on that contract, not on the generated one" name)));
      (* A safe default method with an explicit spec. Its body is checked against the spec, but safe code, possibly in another crate,
         can override it, and is only known to satisfy the generated contract. So, as for a required fn (see
         translate_trait_required_fn), the explicit spec must follow from the generated contract (G155); if the trait is unsafe, only
         its precondition must (G152). We check this by verifying a function that has the explicit spec and calls one that has the
         generated contract. A spec that does not mention the token of an elided lifetime (that of `&self`) gets it: the lifetime
         is alive. *)
      let default_fn_checks =
        let trait_of_fn g =
          traits_cpn |> List.find_opt (fun trait_cpn ->
            let prefix = TraitRd.name_get trait_cpn ^ "::" in
            let n = String.length prefix in
            String.starts_with ~prefix g && not (String.contains (String.sub g n (String.length g - n)) ':'))
        in
        body_decls |> Util.flatmap (function
          | ((module_name, fn_name), Ast.Func (l, k, tparams, rt, g, ps, nonghost_callers_only, _, Some (pre, (result_var, post)), terminates, Some _, virt, overrides))
            when trait_of_fn g <> None ->
            let trait_is_unsafe = match trait_of_fn g with Some trait_cpn -> TraitRd.is_unsafe_get trait_cpn | None -> false in
            body_sigs |> Util.flatmap (function
              | (_, Ast.Func (l0, k0, tparams0, rt0, g0, ps0, ngco0, _, gen_contract, _, None, virt0, overrides0)) when g0 = g ->
                let gen_suffix = "#generated_contract" in
                let callee = (if module_name = "" then g else module_name ^ "::" ^ fn_name) ^ gen_suffix in
                let call =
                  Ast.CallExpr
                    ( l,
                      callee,
                      List.map (fun (x, _) -> Ast.IdentTypeExpr (l, None, x)) tparams,
                      [],
                      List.map (fun (_, x) -> Ast.LitPat (Ast.Var (l, x))) ps,
                      Ast.Static )
                in
                let mentions x =
                  let found = ref false in
                  (try
                     Ast.expr_iter
                       (function
                         | Ast.CallExpr (_, "lifetime_token", _, _, [ LitPat (CallExpr (_, "lft_of", _, _, [ LitPat (Typeid (_, TypeExpr (IdentTypeExpr (_, None, y)))) ], _)) ], _) when y = x -> found := true
                         | _ -> ())
                       pre
                   with _ -> ());
                  !found
                in
                let elided = List.map fst tparams |> List.filter (fun x -> String.starts_with ~prefix:"'_" x && not (mentions x)) in
                let token q_pat x = Ast.CoefAsn (l, q_pat, Ast.CallExpr (l, "lifetime_token", [], [], [ LitPat (Rust_parser.expr_of_lft_param l x) ], Static)) in
                let q_name x = "_q_elided_" ^ String.map (function '\'' -> '_' | c -> c) x in
                let with_tokens q_pat a = List.fold_right (fun x a -> Ast.Sep (l, token (q_pat (q_name x)) x, a)) elided a in
                let contract =
                  Some
                    ( with_tokens (fun q -> Ast.VarPat (l, q)) pre,
                      (result_var, with_tokens (fun q -> Ast.LitPat (Ast.Var (l, q))) post) )
                in
                let suffix = "#spec_follows_from_generated_contract" in
                [
                  ( (module_name, fn_name ^ gen_suffix),
                    Ast.Func (l0, k0, tparams0, rt0, g ^ gen_suffix, ps0, ngco0, (None, None), gen_contract, false, None, virt0, overrides0) );
                  ( (module_name, fn_name ^ suffix),
                    Ast.Func (l, k, tparams, rt, g ^ suffix, ps, nonghost_callers_only, (None, None), contract, terminates,
                              Some
                                ( (if trait_is_unsafe then
                                     [
                                       Ast.ExprStmt call;
                                       Ast.PureStmt (l, ExprStmt (CallExpr (l, "#assume", [], [], [ LitPat (False l) ], Static)));
                                     ]
                                   else [ Ast.ReturnStmt (l, Some call) ]),
                                  l ),
                              virt, overrides) );
                ]
              | _ -> [])
          | _ -> [])
      in
      let body_sigs =
        body_sigs |> List.map (function
          | ((module_name, fn_name), Ast.Func (l, k, tparams, rt, g, ps, nonghost_callers_only, _, contract, _, None, virt, overrides))
            when List.mem g inherited_names ->
            let full_name = if module_name = "" then g else module_name ^ "::" ^ fn_name in
            let call =
              Ast.CallExpr
                ( l,
                  full_name,
                  List.map (fun (x, _) -> Ast.IdentTypeExpr (l, None, x)) tparams,
                  [],
                  List.map (fun (_, x) -> Ast.LitPat (Ast.Var (l, x))) ps,
                  Ast.Static )
            in
            let suffix = "#generated_contract_follows_from_spec" in
            ( (module_name, fn_name ^ suffix),
              Ast.Func (l, k, tparams, rt, g ^ suffix, ps, nonghost_callers_only, (None, None), contract, false,
                        Some ([ Ast.ReturnStmt (l, Some call) ], l), virt, overrides) )
          | body_sig -> body_sig)
      in
      let trusted_sigs = AstAux.sort_decls_lexically trusted_sigs in
      (* Under -skip_specless_fns, an impl fn without an explicit spec is skipped like any specless fn, also when the
         trait fn has an explicit spec (whose declaration stays, for default bodies and generic code). Such impls are
         not checked against the inherited contract, so they are reported, for a check that none of them matters. *)
      let skipped_inherited =
        List.filter (fun g -> List.mem g inherited_names || List.mem g skipped_without_prototype) skipped_specless_body_names
      in
      if skipped_inherited <> [] then
        Printf.printf "%d impls of specified trait fns skipped (no explicit spec; -skip_specless_fns): %s\n%!"
          (List.length skipped_inherited) (String.concat ", " skipped_inherited);
      (* Of these, list those for which generic code can rely on a promise that nobody checked: the contract of a fn of an unsafe trait
         (G152), or of an unsafe fn, can promise more than the fn's type. For a skipped safe fn of a safe trait, the trait fn's contract
         follows from the generated contract, and so from semantic typing. *)
      let unsafe_traits =
        traits_cpn |> List.filter_map (fun trait_cpn -> if TraitRd.is_unsafe_get trait_cpn then Some (TraitRd.name_get trait_cpn) else None)
      in
      let skipped_promises =
        let of_unsafe_trait g =
          trait_impls |> List.exists (fun { of_trait; items } ->
            List.mem of_trait unsafe_traits &&
            items |> List.exists (fun ({ def_id } : D.trait_impl_item) -> TrName.translate_def_path def_id = g))
        in
        skipped_inherited |> List.filter (fun g -> of_unsafe_trait g || List.mem g skipped_external || List.mem g skipped_unsafe_fn_names)
      in
      if skipped_promises <> [] then
        Printf.printf "WARNING: %d UNCHECKED implementations: generic code relies on a promise in the trait fn's contract that nobody checked for %s\n%!"
          (List.length skipped_promises) (String.concat ", " skipped_promises);
      (* Verified code also relies on skipped impls of safe traits of other crates (G381): generic code on the contract in a .rsspec file, and
         code that drops a value on the impl of Drop. And library fns that have a contract call trait fns that have none. *)
      let is_called_by_library = function
        | "std::convert::From::from" (* Into::into, and `?` *)
        (* Result::unwrap and Result::expect format the error with Debug, and panic_fmt formats its arguments, each with one of these. *)
        | "std::fmt::Debug::fmt" | "std::fmt::Display::fmt" | "std::fmt::Pointer::fmt" | "std::fmt::Binary::fmt" | "std::fmt::Octal::fmt"
        | "std::fmt::LowerHex::fmt" | "std::fmt::UpperHex::fmt" | "std::fmt::LowerExp::fmt" | "std::fmt::UpperExp::fmt"
        (* The default bodies of Searcher::next_match and ReverseSearcher::next_match_back *)
        | "std::str::pattern::Searcher::next" | "std::str::pattern::ReverseSearcher::next_back"
        (* std::alloc::alloc, Box::new, ..., if it is the type of the #[global_allocator] *)
        | "std::alloc::GlobalAlloc::alloc" | "std::alloc::GlobalAlloc::alloc_zeroed" | "std::alloc::GlobalAlloc::dealloc"
        | "std::alloc::GlobalAlloc::realloc" -> true
        | _ -> false
      in
      let skipped_library_derived, skipped_library =
        skipped_specless_impl_fns |> List.filter (fun (g, trait_fn_name, is_drop_fn, _) ->
          let trait_fn_name = canonicalize_item_name trait_fn_name in
          (is_drop_fn || has_contract_in_header trait_fn_name || is_called_by_library trait_fn_name) && not (List.mem g skipped_inherited))
        |> List.partition (fun (_, _, _, is_derived) -> is_derived)
      in
      if skipped_library <> [] then
        Printf.printf "%d impls of library trait fns skipped (no explicit spec; -skip_specless_fns): %s\n%!"
          (List.length skipped_library) (String.concat ", " (List.map (fun (g, _, _, _) -> g) skipped_library));
      (* All that a derived impl runs is the same trait's impls for the types of the fields. Those that are not derived are listed above. *)
      if skipped_library_derived <> [] then
        Printf.printf "%d derived impls of library trait fns skipped (no explicit spec; -skip_specless_fns)\n%!" (List.length skipped_library_derived);
      let decls =
        List.map (modularize_decl module_imports_map) ty_alias_decls
        @ List.map (modularize_trait_decl module_imports_map) traits_decls
        @ List.map
          (fun d ->
            match d with
            | Ast.Func (_, _, _, _, g, _, _, _, _, _, _, _, _) when List.mem_assoc g prototype_traits ->
              (* The spec is the trait fn's, so its names are resolved in the trait's module, with that module's imports: the
                 impl's module can have other items with the same names. The fn itself is the one in the impl's module: it is
                 declared by its full name (see full_name in verifast1.ml). *)
              let full_name =
                match List.assoc_opt g impl_fn_modules with
                | Some module_path -> module_path ^ "::" ^ g
                | None -> g
              in
              let trait_module =
                match List.rev (String.split_on_char ':' (List.assoc g prototype_traits) |> List.filter (fun s -> s <> "")) with
                | _ :: rev_module -> String.concat "::" (List.rev rev_module)
                | [] -> ""
              in
              let (Some (_, _, name_setter)) = AstAux.decl_loc_name_and_name_setter d in
              if trait_module = "" then name_setter ("::" ^ full_name)
              else modularize_fn_decl module_imports_map ((trait_module, "::" ^ full_name), d)
            | _ -> modularize_decl module_imports_map d)
          trait_impl_prototypes
        @ [ Rust_parser.closure_id_struct_decl ]
        @ List.map
          (modularize_decl module_imports_map)
          (adt_decls @ aux_decls
         @ adts_full_bor_content_preds @ adts_proof_obligs)
        @ ghost_decls
        @ List.map
            (modularize_fn_decl module_imports_map)
            (body_sigs @ trusted_sigs @ default_fn_checks @ body_decls)
      in
      Ok
        ( headers,
          Rust_parser.flatten_module_decls Ast.dummy_loc
            (List.flatten ghost_imports)
            decls,
          Some debug_infos )
    in
    match job () with
    | Ok res -> res
    | Error err -> (
        match err with
        | `AdtTyName str
        | `CapnpIndListGetList str
        | `ChekProofObligationFatal str
        | `DeclMirAdtKind str
        | `GenAdtFullBorContent str
        | `GenAdtProofObligs str
        | `GenLocalTyAsn str
        | `GetAdtDef str
        | `GetLastColLoc str
        | `IntAuxAdd str
        | `IsWellFormedLoc0 str
        | `IsWellFormedSrcPos str
        | `LftNameWithoutApostrophe str
        | `SizeAuxSzBitsOfInt str
        | `Sort str
        | `TrAdtDef str
        | `TrAdtTy str
        | `TrAggregate str
        | `TrAggregateKind str
        | `TrBinOp str
        | `TrBodyFatal str
        | `TrConstValue str
        | `TrConstantKind str
        | `TrContract str
        | `TrFileName str
        | `TrFnCall str
        | `TrFnCallRExpr str
        | `TrFnDefTy str
        | `TrGenArg str
        | `TrHirGenericParamKind str
        | `TrHirGenericParamName str
        | `TrMutability str
        | `TrOperand str
        | `TrPlaceElement str
        | `TrRealFileName str
        | `TrRvalue str
        | `TrScalar str
        | `TrScalarUint str
        | `TrStatementKind str
        | `TrSwInt str
        | `TrTerminatorKind str
        | `TrToVfBBlock str
        | `TrTy str
        | `TrTyConstKind str
        | `TrUIntTy str
        | `TrUnsafety str
        | `TrVarDebugInfoContents str
        | `TrVisibility str
        | `TryCompareLoc str
        | `TryCompareSrcPos str
        | `UIntTyBitsLen str ->
            print_endline ("MIR Translator Failed: " ^ str);
            raise (Parser.CompilationError "Rust Translator Error")
        | `IntAuxToInt ->
            raise
              (Parser.CompilationError "Rust Translator Error: to int failed")
        | `CheckProofObligationFailed (loc, str) | `TrBodyFailed (loc, str) ->
            raise (Ast.StaticError (loc, str, None)))

  (* Todo @Nima: We should add error handling parts at the end of `translate_*` functions *)
end
(* Todo @Nima: There would be naming conflicts if the user writes a function in Rust with a name like `std_alloc_alloc`.
   A possible solution might be adding `crate` in front of local declarations. Another problem with names is that two paths
   like `a::mut_ptr::b` and `a::mut_ptr::b` both convert to `a_mut_ptr_b` *)

(* Todo @Nima: Unit type gets translated to an empty struct and Never (empty) type to an empty union.
   The latter is not true because an empty union type has a value. For now, we are preventing the production and consumption
   of padding chunks and chars predicates for empty structs and empty unions respectively when verifying Rust programs in
   the `produce_c_object` and `consume_c_object` functions in `verify_expr.ml`.
   For the Never type, we should add a specific type to VeriFast instead and extend the function `prover_type_of_type` to support it.
   Moreover, check for the correct behaviour of production and consumption of chars predicate for empty Rust unions. *)
