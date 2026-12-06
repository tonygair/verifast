open Vf_mir_decoder
open Refinement_checker

let memoize f =
  let cache = Hashtbl.create 100 in
  fun x ->
    match Hashtbl.find_opt cache x with
    | Some y -> y
    | None ->
        let y = f x in
        Hashtbl.add cache x y;
        y

(** Ignore `/*@~mut@*/` directives *)
let ignore_directives = ref false
let push xs_ref x = xs_ref := x :: !xs_ref
let rustc_args = ref []

let original_path, verified_path =
  let rec process_args = function
    | flag :: args when String.starts_with ~prefix:"--" flag -> (
        match flag :: args with
        | "--" :: [ original_path; verified_path ] ->
            (original_path, verified_path)
        | "--ignore-directives" :: args ->
          ignore_directives := true;
          process_args args
        | "--verbose" :: value :: args ->
            verbosity :=
              begin match int_of_string_opt value with
                None -> failwith "--verbose expects an integer argument"
              | Some n -> n
              end;
            process_args args
        | "--rustc-args" :: value :: args ->
            rustc_args := !rustc_args @ String.split_on_char ' ' value;
            process_args args
        | _ -> failwith ("No such flag: " ^ flag))
    | [ original_path; verified_path ] -> (original_path, verified_path)
    | _ ->
        print_endline
          "Usage: refinement_checker [--ignore-directives] [--verbose N] [--rustc-args ARGS] [--] <original_path> \
           <verified_path>\n\n\
           Checks that each behavior of each function in the original path is \
           also exhibited by the corresponding function in the verified path\n\n
           Options:\n\
               --ignore-directives     Ignore /*@~mut@*/ directives";
        exit 1
  in
  process_args (List.tl (Array.to_list Sys.argv))

let () =
  if !ignore_directives then
    push rustc_args "--vf-rust-mir-exporter:no-preprocess"
  else
    push rustc_args "--vf-rust-mir-exporter:preprocess-readonly"

let () = Perf.init_windows_error_mode ()

let original_vf_mir =
  decode_vf_mir @@ VfMirRd.VfMir.of_message @@ Frontend.get_vf_mir !rustc_args original_path

let verified_vf_mir =
  decode_vf_mir @@ VfMirRd.VfMir.of_message @@ Frontend.get_vf_mir !rustc_args verified_path

(* Soundness: the items of the standard library are known by their paths, here too (e.g. in fns_to_be_inlined). *)
let () =
  [original_path, original_vf_mir; verified_path, verified_vf_mir] |> List.iter @@ fun (path, (vf_mir: vf_mir)) ->
    if vf_mir.std_lookalikes <> [] then
      failwith (Printf.sprintf "%s: an item has a path that starts with std:: or core::, though it is not from the standard library" path)

let ensure_unique_keys kvs =
  let keys_seen = Hashtbl.create (List.length kvs) in
  kvs |> List.map @@ fun (k, v) ->
    let seen = Hashtbl.find_all keys_seen k in
    Hashtbl.add keys_seen k ();
    if seen = [] then (k, v) else (Printf.sprintf "%s__%d" k (List.length seen), v)

(* The bodies with their keys. The bodies of the two crates with the same key are compared. The key of a fn is its def path
   with the lifetimes' names left out, made unique (the def paths are unique, but two of them can differ in their lifetimes
   only). The key of a closure is made from the key of the fn or closure that it is in: soundness: the closures in two fns
   with the same canonical path must not be mixed up, since a body is compared with one other body only. *)
let bodies_with_keys crate (bodies: body list) =
  let fn_bodies = bodies |> List.filter (fun (body: body) -> body.def_kind <> Closure) in
  let keys = Hashtbl.create (List.length bodies) in
  let add_key (body: body) key =
    if Hashtbl.mem keys body.def_path then
      failwith (Printf.sprintf "%s: two bodies have the same path: %s" crate body.def_path);
    Hashtbl.add keys body.def_path key
  in
  fn_bodies
  |> List.map (fun (body: body) -> (canonicalize_def_path body.def_path, body))
  |> ensure_unique_keys
  |> List.iter (fun (key, body) -> add_key body key);
  let closure_re = Str.regexp_string "::{closure#" in
  let rec key_of def_path =
    match Hashtbl.find_opt keys def_path with
      Some key -> key
    | None ->
      match Str.search_backward closure_re def_path (String.length def_path - 1) with
        i when String.index_from def_path i '}' = String.length def_path - 1 ->
        key_of (String.sub def_path 0 i) ^ String.sub def_path i (String.length def_path - i)
      | _ | exception Not_found -> canonicalize_def_path def_path (* E.g. a const item *)
  in
  bodies |> List.iter (fun (body: body) -> if body.def_kind = Closure then add_key body (key_of body.def_path));
  let result = bodies |> List.map (fun (body: body) -> (Hashtbl.find keys body.def_path, body)) in
  let seen = Hashtbl.create (List.length bodies) in
  result |> List.iter (fun (key, _) ->
    if Hashtbl.mem seen key then failwith (Printf.sprintf "%s: two bodies have the same key: %s" crate key);
    Hashtbl.add seen key ());
  result

(* Check, for each function body in original_vf_mir, that there is a matching function body in verified_vf_mir *)
let original_bodies = bodies_with_keys original_path original_vf_mir.bodies

let verified_bodies = bodies_with_keys verified_path verified_vf_mir.bodies

let get_line_offsets text =
  let rec get_line_offsets' text offset acc =
    match String.index_from_opt text offset '\n' with
    | None -> List.rev acc
    | Some i -> get_line_offsets' text (i + 1) ((i + 1) :: acc)
  in
  get_line_offsets' text 0 [ 0 ]

let load_file_core path =
  let chan = open_in path in
  let contents = Frontend.input_fully chan in
  close_in chan;
  let line_offsets = Array.of_list (get_line_offsets contents) in
  (contents, line_offsets)

let load_file = memoize load_file_core
let decode_body_span (body: body) = decode_span body.span

let load_span_snippet span =
  let (path, start_line, start_col), (_, end_line, end_col) = span in
  let contents, line_offsets = load_file path in
  let start_offset = line_offsets.(start_line - 1) + start_col in
  let end_offset = line_offsets.(end_line - 1) + end_col in
  String.sub contents start_offset (end_offset - start_offset)

let closure_parent_def_path def_path =
  (* Find the final : in the def_path *)
  let last_colon = String.rindex def_path ':' in
  assert (String.sub def_path (last_colon - 1) 11 = "::{closure#");
  String.sub def_path 0 (last_colon - 1)

(* If an item with this path is declared inside a fn, in both crates, and the fns that it is in declare nothing that a name in
   it could refer to, except itself and each other, returns the item in both crates. Then, if its text is the same, it means
   the same, even if the fns that it is in differ: it cannot use their local variables.
   Other fns are not allowed either: it depends on the blocks that they are in whether a name refers to them. *)
let find_independent_nested_item path =
  let find (nested_items: nested_item list) =
    match nested_items |> List.filter (fun (item: nested_item) -> item.item_path = path) with
      [item] ->
      let is_independent =
        nested_items |> List.for_all (fun (other: nested_item) ->
          not (List.exists (fun fn -> List.mem fn item.enclosing_fns) other.enclosing_fns) ||
          other.item_path = path || List.mem path other.enclosing_fns ||
          (* A type alias can have the same path as a fn: types and fns have different namespaces. *)
          List.mem other.item_kind ["Fn"; "AssocFn"] && List.mem other.item_path item.enclosing_fns ||
          (* These have no name. *)
          List.mem other.item_kind ["ConstBlock"; "Closure"])
      in
      if is_independent then Some item else None
    | _ -> None
  in
  match find original_vf_mir.nested_items, find verified_vf_mir.nested_items with
    Some item0, Some item1 when item0.item_kind = item1.item_kind && item0.enclosing_fns = item1.enclosing_fns -> Some (item0, item1)
  | _ -> None

let () =
  let is_const (item: nested_item) = List.mem item.item_kind ["Const"; "AssocConst"; "AnonConst"; "ConstBlock"] in
  let is_same_const_block path =
    match find_independent_nested_item path with
      Some (item0, item1) -> item0.const_block_text <> "" && item0.const_block_text = item1.const_block_text
    | None -> false
  in
  original_vf_mir.nested_items @ verified_vf_mir.nested_items |> List.iter (fun (item: nested_item) ->
    if is_const item && not (is_same_const_block item.item_path) then
      Hashtbl.replace nested_consts item.item_path ())

(* The same text means the same only if the names in it do. So the body of a fn that is declared inside another fn is not
   identical if the outer fn's is not: it can use a const, a macro, a `use`, ... that is declared there. Unless there is none.
   `visited` has the keys of the fns whose text is being compared already: fns inside each other can have the same path. *)
let rec bodies_are_identical ?(visited=[]) def_path body0 body1 =
  List.mem def_path visited ||
  let visited = def_path :: visited in
  body0.def_kind = body1.def_kind &&
  let parent_bodies =
    if body0.def_kind <> Closure then None else
    let parent_def_path = closure_parent_def_path def_path in
    match List.assoc_opt parent_def_path original_bodies, List.assoc_opt parent_def_path verified_bodies with
    | None, None -> None (* A closure in a const or static *)
    | parent_body0, parent_body1 -> Some (parent_def_path, parent_body0, parent_body1)
  in
  match parent_bodies with
  | Some (parent_def_path, Some parent_body0, Some parent_body1) -> bodies_are_identical ~visited parent_def_path parent_body0 parent_body1
  | Some _ -> false
  | None ->
    not body0.is_from_expansion && not body1.is_from_expansion &&
    let snippet0 = load_span_snippet (decode_body_span body0) in
    let snippet1 = load_span_snippet (decode_body_span body1) in
    snippet0 = snippet1 &&
    (enclosing_fns_are_identical visited original_vf_mir body0 && enclosing_fns_are_identical visited verified_vf_mir body1 ||
     body0.def_path = body1.def_path && find_independent_nested_item body0.def_path <> None)
and enclosing_fns_are_identical visited vf_mir (body: body) =
  let items = vf_mir.nested_items |> List.filter (fun (item: nested_item) -> item.item_path = body.def_path) in
  if items = [] then failwith (Printf.sprintf "Internal error: it is not known which functions %s is in" body.def_path);
  items |> List.for_all @@ fun (item: nested_item) ->
    item.enclosing_fns |> List.for_all @@ fun enclosing_fn ->
      (* Several fns can have the same path. Then all of them must be identical. *)
      let path = canonicalize_def_path enclosing_fn in
      let with_path bodies = bodies |> List.filter (fun (_, (body: body)) -> canonicalize_def_path body.def_path = path) in
      let fns0 = with_path original_bodies in
      let fns1 = with_path verified_bodies in
      fns0 <> [] && List.length fns0 = List.length fns1 &&
      fns0 |> List.for_all @@ fun (key, fn0) ->
        match List.assoc_opt key fns1 with
          Some fn1 -> bodies_are_identical ~visited key fn0 fn1
        | None -> false

let wrapper_fn_spans =
  verified_bodies |> List.map (fun (fn, body) ->
    if String.ends_with ~suffix:"__VeriFast_wrapper" fn then
      [decode_body_span body]
    else []) |> List.flatten

let rec list_of_ind_list = function
  | Nil -> []
  | Cons {h; t} -> h :: list_of_ind_list t

(* A required fn of a private trait may be declared `unsafe` in the verified crate while it is safe in the
   original crate, for the reason private functions may differ in unsafety (see check_body_refines_body).
   The trait's items take its visibility, so if it is restricted, no other crate can name the trait,
   implement it, or call its fns (rustc refuses calls through a bound or a trait object too: E0624).
   Then every impl of the fn and every call of it is in the crate, where it is checked against the fn's
   explicit spec, and no one relies on its generated (safe) contract. The trait must be restricted in both
   crates. The verified declaration must be the original one with `unsafe` in front; only that keyword is
   skipped by check_files_match below. Impl fns take their visibility from their trait, so
   check_body_refines_body already lets them differ in unsafety, and rustc requires them to match the
   trait's declaration. *)
let private_trait_unsafe_keyword_spans =
  let traits0 = list_of_ind_list original_vf_mir.traits in
  let traits1 = list_of_ind_list verified_vf_mir.traits in
  traits1 |> List.concat_map @@ fun (trait1: trait) ->
    match List.find_opt (fun (trait0: trait) -> trait0.name = trait1.name) traits0 with
    | Some trait0 when trait0.visibility = Restricted && trait1.visibility = Restricted ->
      let fns0 = list_of_ind_list trait0.required_fns in
      list_of_ind_list trait1.required_fns |> List.filter_map (fun (fn1: trait_required_fn) ->
        match List.find_opt (fun (fn0: trait_required_fn) -> fn0.name = fn1.name) fns0 with
        | Some fn0 when fn0.unsafety = Safe && fn1.unsafety = Unsafe ->
          let (path, line, col) as start, _ = decode_span fn1.span in
          let contents, line_offsets = load_file path in
          let offset = line_offsets.(line - 1) + col in
          let keyword = "unsafe" in
          let n = String.length keyword in
          if offset + n < String.length contents && String.sub contents offset n = keyword &&
             List.mem contents.[offset + n] [' '; '\t'; '\n'; '\r'] then
            Some (start, (path, line, col + n))
          else
            None
        | _ -> None)
    | _ -> []

let original_checked_spans = ref []
let verified_checked_spans = ref (private_trait_unsafe_keyword_spans @ wrapper_fn_spans)

(* Outside the functions that are checked, the two crates are textually identical, so a name means the same in both. That is
   not so for what is declared inside a function whose text differs: the checker only compares function bodies, not
   declarations. Of these, the following are fine, and the rest is refused:
   - Fns: their bodies are compared, as MIR (see bodies_are_identical).
   - Consts: their values are compared where they are used (see nested_consts for those without a known value).
   - `use` declarations and type aliases: in MIR, names are resolved.
   - A type that is declared in one of the crates only. If it is in both, their values would have the same type name.
   What is refused can also matter outside the function: an impl, or a macro with #[macro_export]. *)
let check_nested_item_kind message vf_mir (item: nested_item) =
  match item.item_kind with
    "Fn" | "Closure" when not (List.exists (fun (body: body) -> body.def_path = item.item_path) vf_mir.bodies) ->
    (* The exporter leaves out fns with a name that starts with VF_ or VeriFast_, so their bodies are not compared. *)
    failwith (Printf.sprintf "%s declares %s, whose body is not available; that is not supported" message item.item_path)
  | "Fn" | "Closure" | "Const" | "AnonConst" | "ConstBlock" | "Use" | "ExternCrate" | "TyAlias" | "Struct" | "Enum" | "Union" -> ()
  | "AssocFn" | "AssocConst" | "AssocTy" -> () (* The impl or trait that it is in is refused. *)
  | kind -> failwith (Printf.sprintf "%s declares %s (%s); that is not supported" message item.item_path kind)

let check_nested_items def_path body verified_body =
  let nested_items vf_mir (body: body) =
    vf_mir.nested_items |> List.filter (fun (item: nested_item) -> List.mem body.def_path item.enclosing_fns)
  in
  let items = nested_items original_vf_mir body in
  let verified_items = nested_items verified_vf_mir verified_body in
  let is_type (item: nested_item) = List.mem item.item_kind ["Struct"; "Enum"; "Union"] in
  items |> List.iter (fun (item: nested_item) ->
    if is_type item && List.exists (fun (item1: nested_item) -> is_type item1 && canonicalize_def_path item1.item_path = canonicalize_def_path item.item_path) verified_items then
      failwith (Printf.sprintf "The bodies of function %s differ, and both declare type %s; comparing types declared in a function body is not supported" def_path item.item_path));
  let message = Printf.sprintf "The bodies of function %s differ, and one" def_path in
  List.iter (check_nested_item_kind message original_vf_mir) items;
  List.iter (check_nested_item_kind message verified_vf_mir) verified_items

(* The text of these functions is not compared with anything. *)
let () =
  verified_vf_mir.nested_items |> List.iter (fun (item: nested_item) ->
    item.enclosing_fns |> List.iter (fun enclosing_fn ->
      if String.ends_with ~suffix:"__VeriFast_wrapper" (canonicalize_def_path enclosing_fn) then
        check_nested_item_kind (Printf.sprintf "Function %s" enclosing_fn) verified_vf_mir item))

let check_body_refines_body def_path body verified_body =
  if bodies_are_identical def_path body verified_body then begin
    if !verbosity >= verbosity_body then
      Printf.printf "Function bodies for %s are identical\n" def_path
  end else (
    if !verbosity >= verbosity_body then
      Printf.printf
        "Function bodies for %s are different; checking refinement...\n" def_path;
    check_nested_items def_path body verified_body;
    check_body_refines_body original_bodies verified_bodies def_path body verified_body;
    push original_checked_spans (decode_body_span body);
    push verified_checked_spans (decode_body_span verified_body))

let skip_whitespace contents offset =
  let rec skip_whitespace' offset =
    if offset = String.length contents then offset
    else
      match contents.[offset] with
      | ' ' | '\t' | '\n' | '\r' -> skip_whitespace' (offset + 1)
      | '/' ->
          if offset + 1 < String.length contents then
            match contents.[offset + 1] with
            | '/' ->
                let rec skip_comment offset =
                  if offset = String.length contents then offset
                  else
                    match contents.[offset] with
                    | '\n' -> skip_whitespace' (offset + 1)
                    | _ -> skip_comment (offset + 1)
                in
                skip_comment (offset + 2)
            | '*' ->
                let rec skip_comment offset nesting_depth =
                  if offset = String.length contents then
                    failwith "Unexpected EOF in comment"
                  else
                    match contents.[offset] with
                    | '*' ->
                        if offset + 1 < String.length contents then
                          match contents.[offset + 1] with
                          | '/' ->
                              if nesting_depth = 1 then
                                skip_whitespace' (offset + 2)
                              else skip_comment (offset + 2) (nesting_depth - 1)
                          | _ -> skip_comment (offset + 1) nesting_depth
                        else failwith "Unexpected EOF in comment"
                    | '/' ->
                        (* Handle nested comments *)
                        if offset + 1 < String.length contents then
                          match contents.[offset + 1] with
                          | '*' -> skip_comment (offset + 2) (nesting_depth + 1)
                          | _ -> skip_comment (offset + 1) nesting_depth
                        else failwith "Unexpected EOF in comment"
                    | _ -> skip_comment (offset + 1) nesting_depth
                in
                skip_comment (offset + 2) 1
            | _ -> offset
          else offset
      | _ -> offset
  in
  skip_whitespace' offset

let rec skip_whitespace_and_checked_ranges contents offset checked_ranges =
  let offset = skip_whitespace contents offset in
  match checked_ranges with
  | (start, end_) :: checked_ranges when start <= offset ->
    skip_whitespace_and_checked_ranges contents (max offset end_) checked_ranges
  | _ -> offset, checked_ranges

(* Checks that the two files are identical, after collapsing whitespace and spans checked by the refinement checker *)
let check_files_match (path0, path1) =
  if !verbosity >= verbosity_body then
    Printf.printf "Checking that, apart from checked functions and comments, %s and %s are identical\n" path0 path1;
  let contents0, line_offsets0 = load_file path0 in
  let contents1, line_offsets1 = load_file path1 in
  let checked_ranges0 =
    List.filter
      (fun ((path, start_line, start_col), (_, end_line, end_col)) ->
        path = path0)
      !original_checked_spans
  in
  let checked_ranges1 =
    List.filter
      (fun ((path, start_line, start_col), (_, end_line, end_col)) ->
        path = path1)
      !verified_checked_spans
  in
  let checked_ranges0 =
    List.map
      (fun ((_, start_line, start_col), (_, end_line, end_col)) ->
        ( line_offsets0.(start_line - 1) + start_col,
          line_offsets0.(end_line - 1) + end_col ))
      checked_ranges0
  in
  let checked_ranges1 =
    List.map
      (fun ((_, start_line, start_col), (_, end_line, end_col)) ->
        ( line_offsets1.(start_line - 1) + start_col,
          line_offsets1.(end_line - 1) + end_col ))
      checked_ranges1
  in
  let checked_ranges0 = List.sort compare checked_ranges0 in
  let checked_ranges1 = List.sort compare checked_ranges1 in
  let rec iter offset0 offset1 checked_ranges0 checked_ranges1 =
    let offset0', checked_ranges0 = skip_whitespace_and_checked_ranges contents0 offset0 checked_ranges0 in
    let offset1', checked_ranges1 = skip_whitespace_and_checked_ranges contents1 offset1 checked_ranges1 in
    if offset0' = offset0 <> (offset1' = offset1) then
      failwith
        (Printf.sprintf
           "Comparing %s to %s: Whitespace mismatch at offset %d/%d" path0 path1
           offset0 offset1);
    let offset0, offset1 = (offset0', offset1') in
    if offset0 = String.length contents0 then
      if offset1 = String.length contents1 then (
        if checked_ranges0 <> [] || checked_ranges1 <> [] then
          failwith
            (Printf.sprintf "Comparing %s to %s: Unused checked ranges remain: %s vs %s"
               path0 path1 (String.concat ", " (List.map (fun (start, end_) -> Printf.sprintf "(%d, %d)" start end_) checked_ranges0))
               (String.concat ", " (List.map (fun (start, end_) -> Printf.sprintf "(%d, %d)" start end_) checked_ranges1)));
        ())
      else
        failwith
          (Printf.sprintf "Comparing %s to %s: Unexpected EOF in %s"
              path0 path1 path1)
    else if offset1 = String.length contents1 then
      failwith
        (Printf.sprintf "Comparing %s to %s: Unexpected EOF in %s" path0
            path1 path0)
    else (
      if contents0.[offset0] <> contents1.[offset1] then
        failwith
          (Printf.sprintf
              "Comparing %s to %s: Mismatch at offset %d/%d: %c vs %c"
              path0 path1 offset0 offset1 contents0.[offset0]
              contents1.[offset1]);
      iter (offset0 + 1) (offset1 + 1) checked_ranges0 checked_ranges1)
  in
  iter 0 0 checked_ranges0 checked_ranges1

let check_files_match = memoize check_files_match

let rec check_module module0 module1 =
  let (path0, _, _), _ = decode_span module0.body_span in
  let (path1, _, _), _ = decode_span module1.body_span in
  check_files_match (path0, path1);
  let submodules0 = module0.submodules in
  let submodules1 = module1.submodules in
  List.iter2 check_module submodules0 submodules1

let check_bodies () =
  original_bodies
  |> List.iter @@ fun (def_path, (body: body)) ->
     match List.assoc_opt def_path verified_bodies with
     | None ->
        if body.visibility = Restricted then
          () (* If a private function of the original program does not appear in the verified program,
                it must be the case that all calls of that function were inlined. *)
        else
          error
            (Printf.sprintf "Function body %s not found in verified path"
               def_path)
     | Some verified_body -> check_body_refines_body def_path body verified_body

let check_modules () =
  check_files_match (original_path, verified_path);
  let modules0 = original_vf_mir.modules in
  let modules1 = verified_vf_mir.modules in
  List.iter2 check_module modules0 modules1

let () =
  try
    check_bodies ();
    check_modules ();
    Printf.printf "No refinement errors found\n"
  with RefinementCheckFailure msg ->
    print_endline msg;
    exit 1
    
