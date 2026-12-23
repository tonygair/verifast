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
               --ignore-directives     Ignore /*@~mut@*/ directives\n\n\
           Assumes that the behavior does not depend on which object files the linker takes from \
           the libraries that both crates are linked with; for example, because these have no code \
           that runs before main";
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

(* Soundness: the rest of the checker compares items by their paths. So a path must stand for the same item everywhere: in one crate, and in
   the two crates. The names of lifetimes do not count, and `core::` and `std::` are the same (see canonicalize_item_name).
   This goes for the items of other crates too: two versions of a crate have the same paths (G314), and so can a crate foo and a module foo of
   this crate (G328). *)
let () =
  let identities = Hashtbl.create 1000 in
  [original_path, original_vf_mir; verified_path, verified_vf_mir] |> List.iter @@ fun (crate, (vf_mir: vf_mir)) ->
    vf_mir.written_paths |> List.iter @@ fun {path; namespace; identity} ->
      let key = (canonicalize_item_name (canonicalize_def_path path), namespace) in
      match Hashtbl.find_opt identities key with
        None -> Hashtbl.add identities key (crate, path, identity)
      | Some (crate0, path0, identity0) ->
        if identity0 <> identity then
          failwith (Printf.sprintf "Two different items have the same path, up to the names of lifetimes; that is not supported:\n%s: %s (%s)\n%s: %s (%s)" crate0 path0 identity0 crate path identity)

(* Soundness (G334): the same crates and native libraries are linked with both crates, in the same order. One that the code does not use can
   matter too: e.g. it can have the global allocator.

   ASSUMPTION: the behavior does not depend on which object files the linker takes from these crates and libraries; for example, because they
   have no code that runs before main. The linker takes an object file from a library only if something refers to one of its symbols, and the
   two crates need not refer to the same ones. This is not checked, so G334 is still open for a library with such code, e.g. if
   - only the original loads a constant that has the address of a static of the library, and does not use it: `let _p = P;`
   - the original calls a fn of the library on a path that the precondition rules out, and the verified crate has `unreachable_unchecked()` there.
   Comparing the symbols that the two crates mention does not settle it: rustc can leave out code that mentions one, such as a closure that is
   never called.

   This check also refuses some correct pairs: e.g. if only one of the crates has an unused `use` of another crate. *)
let () =
  let rec check originals verifieds =
    match originals, verifieds with
      [], [] -> ()
    | original::originals, verified::verifieds when original = verified -> check originals verifieds
    | _ ->
      let first = function [] -> "nothing more" | x::_ -> x in
      failwith (Printf.sprintf "The two crates are not linked with the same crates and libraries, in the same order; the first difference:\n%s: %s\n%s: %s" original_path (first originals) verified_path (first verifieds))
  in
  check original_vf_mir.linked verified_vf_mir.linked

(* Soundness (G321): type and const parameters are known by their names. *)
let () =
  [original_path, original_vf_mir; verified_path, verified_vf_mir] |> List.iter @@ fun (crate, (vf_mir: vf_mir)) ->
    vf_mir.same_name_params |> List.iter @@ fun {path; identity=name} ->
      failwith (Printf.sprintf "%s: %s has two generic parameters that are both called %s; that is not supported" crate path name)

(* Soundness: both crates have the same items, apart from the wrapper fns and specialized copies, and what is inside them. An item can matter even if nothing mentions
   it: e.g. an impl, or a fn that other code can call by its symbol. *)
let () =
  let items (vf_mir: vf_mir) =
    let items = Hashtbl.create 1000 in
    vf_mir.items |> List.iter (fun ({identity} as item: item_path) -> Hashtbl.replace items identity item);
    items
  in
  let original_items = items original_vf_mir in
  let verified_items = items verified_vf_mir in
  let wrapper_re = Str.regexp_string "__VeriFast_wrapper\")#" in
  let is_in_wrapper identity = try ignore (Str.search_forward wrapper_re identity 0); true with Not_found -> false in
  (* The verified crate can also have specialized copies of fns (see specialized_marker), and what is inside them. Soundness: each one is compared
     with the original fn, but only if it is a fn with a body (see check_specialized_fns). So not e.g. a static, or a fn in an `extern` block. *)
  let specialized_step = Printf.sprintf "ValueNs(\"[^\"]*%s[^\"]*\")#[0-9]+" specialized_marker in
  let specialized_re = Str.regexp (Printf.sprintf "\\(Fn\\|AssocFn\\) .*%s$" specialized_step) in
  let in_specialized_re = Str.regexp (Printf.sprintf ".*%s::" specialized_step) in
  let closure_fn_re = Str.regexp (Printf.sprintf "\\(Fn\\|AssocFn\\) .*ValueNs(\"[^\"]*%s\")#[0-9]+$" closure_fn_marker) in
  let is_in_foreign_mod identity = try ignore (Str.search_forward (Str.regexp_string "::ForeignMod#") identity 0); true with Not_found -> false in
  let is_in_specialized identity =
    not (is_in_foreign_mod identity) && (Str.string_match specialized_re identity 0 || Str.string_match in_specialized_re identity 0 ||
     (* A named fn in place of a closure (see closure_fn_marker and check_named_closure_fns). Nothing may be inside it. *)
     Str.string_match closure_fn_re identity 0)
  in
  original_vf_mir.items |> List.iter (fun ({path; identity}: item_path) ->
    if not (Hashtbl.mem verified_items identity) then
      failwith (Printf.sprintf "Only the original crate has the item %s (%s)" path identity));
  verified_vf_mir.items |> List.iter (fun ({path; identity}: item_path) ->
    if not (Hashtbl.mem original_items identity || is_in_wrapper identity || is_in_specialized identity) then
      failwith (Printf.sprintf "Only the verified crate has the item %s (%s)" path identity))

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

(* The offset, in bytes, of a location. A column is a number of characters; a character is one byte and then its UTF-8 continuation
   bytes. rustc does not count a byte order mark. *)
let offset_of_loc (path, line, col) =
  let contents, line_offsets = load_file path in
  let rec skip_chars offset n =
    if n = 0 then offset else
    let rec skip_continuation_bytes offset =
      if offset < String.length contents && Char.code contents.[offset] land 0xC0 = 0x80 then skip_continuation_bytes (offset + 1) else offset
    in
    skip_chars (skip_continuation_bytes (offset + 1)) (n - 1)
  in
  let line_offset = line_offsets.(line - 1) in
  let line_offset = if line = 1 && String.starts_with ~prefix:"\xEF\xBB\xBF" contents then line_offset + 3 else line_offset in
  skip_chars line_offset col

let load_span_snippet (((path, _, _) as start), end_) =
  let contents, _ = load_file path in
  let start_offset = offset_of_loc start in
  String.sub contents start_offset (offset_of_loc end_ - start_offset)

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
          (* These have no name. An AnonConst is a const argument or an array length, e.g. the `N` of `[x; N]` or of `[T; N]`: no
             name can refer to it. (What is declared inside one is a nested item of these fns itself, and is checked here as such.) *)
          List.mem other.item_kind ["ConstBlock"; "Closure"; "AnonConst"])
      in
      if is_independent then Some item else None
    | _ -> None
  in
  match find original_vf_mir.nested_items, find verified_vf_mir.nested_items with
    Some item0, Some item1 when item0.item_kind = item1.item_kind && item0.enclosing_fns = item1.enclosing_fns -> Some (item0, item1)
  | _ -> None

let is_const (item: nested_item) = List.mem item.item_kind ["Const"; "AssocConst"; "AnonConst"; "ConstBlock"]

let () =
  let is_same_const_block path =
    match find_independent_nested_item path with
      Some (item0, item1) ->
      item0.const_block_text <> "" && item0.const_block_text = item1.const_block_text &&
      item0.body_text <> "" && item0.body_text = item1.body_text
    | None -> false
  in
  original_vf_mir.nested_items @ verified_vf_mir.nested_items |> List.iter (fun (item: nested_item) ->
    if is_const item && not (is_same_const_block item.item_path) then
      Hashtbl.replace nested_consts item.item_path ())

(* The fns and closures with a given path *)
let find_fn_item vf_mir =
  let items = Hashtbl.create 1000 in
  vf_mir.nested_items |> List.iter (fun (item: nested_item) -> if item.fn_header <> "" then Hashtbl.add items item.item_path item);
  fun path ->
    match Hashtbl.find_all items path with
      [item] -> item
    | _ -> failwith (Printf.sprintf "Internal error: there is not exactly one function with path %s" path)

let find_original_fn_item = find_fn_item original_vf_mir
let find_verified_fn_item = find_fn_item verified_vf_mir

(* The consts and statics inside the fn or closure with a given path, with their MIR *)
let consts_inside vf_mir =
  let consts = Hashtbl.create 1000 in
  vf_mir.nested_items |> List.iter (fun (item: nested_item) ->
    if is_const item || item.item_kind = "Static" then
      List.sort_uniq compare item.enclosing_fns |> List.iter (fun fn -> Hashtbl.add consts fn (item.item_path, item.body_text)));
  Hashtbl.find_all consts

let consts_inside_original = consts_inside original_vf_mir
let consts_inside_verified = consts_inside verified_vf_mir

(* Soundness: the same text can have another MIR, even if each name in it means the same. Which trait method `(&x).f()` calls, or which type
   is inferred, can depend on the traits that a type has, and that can depend on what is different elsewhere. *)
let have_same_mir (body0: body) (body1: body) =
  let texts find_fn_item consts_inside (body: body) = ("", (find_fn_item body.def_path).body_text) :: consts_inside body.def_path in
  let texts0 = texts find_original_fn_item consts_inside_original body0 in
  let texts1 = texts find_verified_fn_item consts_inside_verified body1 in
  let result = snd (List.hd texts0) <> "" && texts0 = texts1 in
  if not result && !verbosity >= verbosity_body then begin
    let print texts = texts |> List.iter (fun (path, text) -> Printf.printf "  %s: %s\n" path text) in
    Printf.printf "The MIR of %s differs. In the original crate:\n" body0.def_path;
    print texts0;
    print_endline "In the verified crate:";
    print texts1
  end;
  result

(* The same text means the same only if the names in it do. So the body of a fn that is declared inside another fn is not
   identical if the outer fn's is not: it can use a const, a macro, a `use`, ... that is declared there. Unless there is none.
   `visited` has the keys of the fns whose text is being compared already: fns inside each other can have the same path. *)
let rec bodies_are_identical ?(visited=[]) def_path body0 body1 =
  List.mem def_path visited ||
  let visited = def_path :: visited in
  body0.def_kind = body1.def_kind &&
  have_same_mir body0 body1 &&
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
  verified_bodies |> List.map (fun (fn, (body: body)) ->
    if (String.ends_with ~suffix:"__VeriFast_wrapper" fn || specialized_fn_of fn <> None || fn_around_closure_of fn <> None) && not (find_verified_fn_item body.def_path).text_matters then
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
   trait's declaration. The fn must not be used as a value (see check_unsafety).
   Soundness: the keyword must mean nothing else. So the declaration must not come from a macro (G408; tokens_outside_spans
   does not skip the keyword in the arguments of a macro either: G407). And if several modules use one file, one text
   makes several traits without a macro. Then all of this must hold for each of them. *)
let private_trait_unsafe_keyword_spans =
  let traits0 = list_of_ind_list original_vf_mir.traits in
  let may_become_unsafe (trait1: trait) (fn1: trait_required_fn) =
    let is_only_called vf_mir =
      match vf_mir.nested_items |> List.filter (fun (item: nested_item) -> item.item_path = trait1.name ^ "::" ^ fn1.name) with
        [item] -> not item.used_as_value && not item.text_matters
      | _ -> false
    in
    match List.find_opt (fun (trait0: trait) -> trait0.name = trait1.name) traits0 with
    | Some trait0 when trait0.visibility = Restricted && trait1.visibility = Restricted ->
      begin match List.find_opt (fun (fn0: trait_required_fn) -> fn0.name = fn1.name) (list_of_ind_list trait0.required_fns) with
      | Some fn0 ->
        fn0.unsafety = Safe && fn1.unsafety = Unsafe && not fn0.is_from_expansion && not fn1.is_from_expansion &&
        is_only_called original_vf_mir && is_only_called verified_vf_mir
      | None -> false
      end
    | _ -> false
  in
  let decls =
    list_of_ind_list verified_vf_mir.traits |> List.concat_map (fun (trait1: trait) ->
      list_of_ind_list trait1.required_fns |> List.map (fun (fn1: trait_required_fn) ->
        (fst (decode_span fn1.span), may_become_unsafe trait1 fn1)))
  in
  decls |> List.filter_map (fun (((path, line, col) as start), _) ->
    if List.for_all (fun (start', ok) -> start' <> start || ok) decls then
      let contents, _ = load_file path in
      let offset = offset_of_loc start in
      let keyword = "unsafe" in
      let n = String.length keyword in
      if offset + n < String.length contents && String.sub contents offset n = keyword &&
         List.mem contents.[offset + n] [' '; '\t'; '\n'; '\r'] then
        Some (start, (path, line, col + n))
      else
        None
    else
      None)

(* What is in a span that the comparison of the text leaves out *)
type checked_span_kind =
  CheckedBody of string (* A fn or closure that is checked against the one with the same key in the other crate *)
| WrapperFn (* Only in the verified crate *)
| UnsafeKeyword (* Only in the verified crate *)

let original_checked_spans = ref []
let verified_checked_spans =
  ref (List.map (fun span -> (UnsafeKeyword, span)) private_trait_unsafe_keyword_spans @ List.map (fun span -> (WrapperFn, span)) wrapper_fn_spans)

(* The paths of the fns that are in both crates: check_fn_headers_match compares their attributes. *)
let fns_with_compared_headers =
  let paths = Hashtbl.create 1000 in
  let verified_paths = Hashtbl.create 1000 in
  verified_bodies |> List.iter (fun (key, (body: body)) -> Hashtbl.replace verified_paths key body.def_path);
  original_bodies |> List.iter (fun (key, (body: body)) ->
    match Hashtbl.find_opt verified_paths key with
      Some verified_path when verified_path = body.def_path -> Hashtbl.replace paths body.def_path ()
    | _ -> ());
  paths

(* Outside the functions that are checked, the two crates are textually identical, so a name means the same in both. That is
   not so for what is declared inside a function whose text differs: the checker only compares function bodies, not
   declarations. Of these, the following are fine, and the rest is refused:
   - Fns: their bodies are compared, as MIR (see bodies_are_identical).
   - Consts: their values are compared where they are used (see nested_consts for those without a known value).
   - `use` declarations and type aliases: in MIR, names are resolved.
   - A type that is declared in one of the crates only. If it is in both, their values would have the same type name.
   What is refused can also matter outside the function: an impl, or a macro with #[macro_export]. *)
let check_nested_item_kind message vf_mir (item: nested_item) =
  (* E.g. a fn with #[no_mangle] can take the place of a fn that other code calls, even if this crate does not call it. *)
  if item.unusual_attributes <> "" && not (Hashtbl.mem fns_with_compared_headers item.item_path) then
    failwith (Printf.sprintf "%s declares %s, with attributes that are not compared (%s); that is not supported" message item.item_path item.unusual_attributes);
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
  (* A type in a module `f` can have the same path as one in the fn `f`. *)
  let check_no_other_type_with_path vf_mir (item: nested_item) =
    let path = canonicalize_def_path item.item_path in
    if is_type item && List.exists (fun (adt_def: adt_def) -> canonicalize_def_path adt_def.id.name = path) (list_of_ind_list vf_mir.adt_defs) then
      failwith (Printf.sprintf "The bodies of function %s differ, and only one declares type %s, but the other crate has another type with that path" def_path item.item_path)
  in
  List.iter (check_no_other_type_with_path verified_vf_mir) items;
  List.iter (check_no_other_type_with_path original_vf_mir) verified_items;
  let message = Printf.sprintf "The bodies of function %s differ, and one" def_path in
  (* A closure need not be checked against the one with its path: calls of closures are inlined. Its attributes are not in the MIR. *)
  items @ verified_items |> List.iter (fun (item: nested_item) ->
    if item.item_kind = "Closure" && item.fn_header <> "closure" then
      failwith (Printf.sprintf "%s declares a closure with attributes (%s: %s); that is not supported" message item.item_path item.fn_header));
  List.iter (check_nested_item_kind message original_vf_mir) items;
  List.iter (check_nested_item_kind message verified_vf_mir) verified_items

(* The text of these functions is not compared with anything. *)
let () =
  verified_vf_mir.nested_items |> List.iter (fun (item: nested_item) ->
    (* Soundness: calls of it are inlined, so nothing else about it may matter. E.g. a panic does not leave an `extern "C"` fn, an impl can have
       its own version of a trait's fn, and other code can call a fn with `#![no_mangle]` in its body. *)
    if item.fn_header <> "" && String.ends_with ~suffix:"__VeriFast_wrapper" (canonicalize_def_path item.item_path) && not item.is_plain_fn then
      failwith (Printf.sprintf "Wrapper function %s must be a plain function: not in a trait or impl, not const, async or extern, and without attributes: %s" item.item_path item.fn_header);
    item.enclosing_fns |> List.iter (fun enclosing_fn ->
      if fn_around_closure_of (canonicalize_def_path enclosing_fn) <> None then
        failwith (Printf.sprintf "Function %s, which is in place of a closure, declares %s (%s); that is not supported" enclosing_fn item.item_path item.item_kind);
      if String.ends_with ~suffix:"__VeriFast_wrapper" (canonicalize_def_path enclosing_fn) || specialized_fn_of (canonicalize_def_path enclosing_fn) <> None then begin
        (* Nor are the attributes of a fn that it declares, e.g. #[no_mangle]. *)
        if List.mem item.item_kind ["Fn"; "AssocFn"] then
          failwith (Printf.sprintf "Function %s declares %s (%s); that is not supported" enclosing_fn item.item_path item.item_kind);
        check_nested_item_kind (Printf.sprintf "Function %s" enclosing_fn) verified_vf_mir item
      end))

(* Name resolution and calls from other languages depend on these. The attributes of a fn are not in its span, so for a fn inside
   another fn their text is not compared. *)
let check_fn_headers_match def_path (body: body) (verified_body: body) =
  let item0 = find_original_fn_item body.def_path in
  let item1 = find_verified_fn_item verified_body.def_path in
  if item0.fn_header <> item1.fn_header then
    failwith (Printf.sprintf "The two functions %s differ in their visibility, ABI, receiver or attributes:\n%s\n%s" def_path item0.fn_header item1.fn_header);
  if item0.fn_signature <> item1.fn_signature then
    failwith (Printf.sprintf "The two functions %s differ in their types, lifetimes or where-clauses:\n%s\n%s" def_path item0.fn_signature item1.fn_signature)

(* Soundness: only the type of a safe fn implements Fn, FnMut and FnOnce. With specialization, what a trait method does for a type that
   includes the fn's can depend on that. So if one of the two fns is unsafe, they must only be called. *)
let check_unsafety def_path (body: body) (verified_body: body) =
  if body.unsafety <> verified_body.unsafety &&
     ((find_original_fn_item body.def_path).used_as_value || (find_verified_fn_item verified_body.def_path).used_as_value) then
    failwith (Printf.sprintf "Only one of the two functions %s is unsafe, and the function is used as a value; that is not supported" def_path)

let check_body_refines_body def_path body verified_body =
  check_fn_headers_match def_path body verified_body;
  check_unsafety def_path body verified_body;
  if bodies_are_identical def_path body verified_body then begin
    if !verbosity >= verbosity_body then
      Printf.printf "Function bodies for %s are identical\n" def_path
  end else (
    if !verbosity >= verbosity_body then
      Printf.printf
        "Function bodies for %s are different; checking refinement...\n" def_path;
    match check_nested_items def_path body verified_body with
      () ->
      check_body_refines_body original_bodies verified_bodies def_path body verified_body;
      push original_checked_spans (CheckedBody def_path, decode_body_span body);
      push verified_checked_spans (CheckedBody def_path, decode_body_span verified_body)
    | exception Failure msg ->
      (* Perhaps the function's text differs only in comments, or inside functions nested in it (e.g. the `drop` of a guard type).
         Then what holds for a file holds for the function: the declarations are the same, so is the function's own code, and the nested
         functions are checked one by one, like all others. So compare the function as part of its file, in check_files_match: do not
         add its span to the checked spans. Not if it comes from a macro expansion, because then its span is not its text, and not if
         there are closures in it, because their spans are added to the checked spans, though they can use its local variables. *)
      let has_closure vf_mir (body: body) =
        vf_mir.nested_items |> List.exists (fun (item: nested_item) -> item.item_kind = "Closure" && List.mem body.def_path item.enclosing_fns)
      in
      if body.def_kind = Closure || verified_body.def_kind = Closure || body.is_from_expansion || verified_body.is_from_expansion ||
         has_closure original_vf_mir body || has_closure verified_vf_mir verified_body then
        failwith msg;
      (* Soundness (G380): the same text can have another MIR. The comparison of the text leaves out wrapper fns and specialized copies, and one
         right after a tail expression makes it a statement. Then, before edition 2024, its temporaries are dropped before the local variables. *)
      if not (have_same_mir body verified_body) then
        failwith (msg ^ ". The function cannot be compared as text either, because its MIR, or that of a constant in it, differs");
      if !verbosity >= verbosity_body then
        Printf.printf "Function %s will be compared as text: %s\n" def_path msg)

(* The tokens of a file, as rustc's lexer gives them: their text, start and end *)
let tokens_of_file vf_mir path =
  let contents, _ = load_file path in
  match List.find_opt (fun (file: read_file) -> file.read_path = path && file.token_bounds <> "") vf_mir.read_files with
    Some file ->
    let rec iter acc = function
      | start :: end_ :: bounds -> iter ((String.sub contents start (end_ - start), start, end_) :: acc) bounds
      | _ -> List.rev acc
    in
    file.token_bounds |> String.split_on_char ' ' |> List.filter (fun s -> s <> "") |> List.map int_of_string |> iter []
  | None -> failwith (Printf.sprintf "Internal error: the tokens of %s are not known" path)

(* Whether other crates might use a `macro_rules!` macro of this crate. The attribute can come from another macro, so this does not look
   at where it is. *)
let exports_macros =
  [original_vf_mir; verified_vf_mir] |> List.exists (fun vf_mir ->
    vf_mir.read_files |> List.exists (fun (file: read_file) ->
      file.token_bounds <> "" &&
      tokens_of_file vf_mir file.read_path |> List.exists (fun (text, _, _) -> text = "macro_export" || text = "r#macro_export")))

(* For each token, whether it is in the arguments of a macro call `m!(..)`, or in the definition of a macro that other crates might use:
   a fn in there is checked only as this crate uses it. This goes for `macro m(..) { .. }`, and for `macro_rules! m { .. }` if
   exports_macros. Otherwise, the latter does not count, but the macro calls in it do. *)
let are_in_macro_args tokens =
  let is_name text =
    text <> "" && (match text.[0] with 'a'..'z' | 'A'..'Z' | '_' | '\128'..'\255' -> true | _ -> false) &&
    (* E.g. `if !(a && b) { .. }` *)
    not (List.mem text ["if"; "while"; "match"; "return"; "in"; "else"; "break"; "loop"; "let"; "mut"; "move"; "as"; "yield"])
  in
  (* decl_macro: if we are in `macro m(..) { .. }`, the length of the stack at its start *)
  let rec iter stack decl_macro prevs acc = function
    | [] -> List.rev acc
    | (text, _, _) :: tokens ->
      let in_args = match stack with in_args :: _ -> in_args | [] -> false in
      let stack' =
        match text with
        | "(" | "[" | "{" ->
          let is_macro_call =
            match prevs with
            (* SOUNDNESS (G421): in the rules of a macro, the name of another macro can also be `$x`, where x can be a keyword, `${concat(..)}`, or a
               repetition such as `$($x)*`. *)
            | "!" :: _ :: "$" :: _ | "!" :: ("}" | "*" | "+" | "?") :: _ -> true
            (* SOUNDNESS (G416): also `macro_rules! { .. }`. Without a name, that is a call of a macro that is called macro_rules here. *)
            | "!" :: name :: _ when is_name name -> true
            | _ :: "!" :: _ :: "$" :: _ | _ :: "!" :: "}" :: _ -> true
            | _ :: "!" :: name :: _ when is_name name -> name <> "macro_rules" || exports_macros (* m! name { .. } *)
            (* `$($x)*! name { .. }`, or `macro_rules! n { .. }` with such a name n *)
            | _ :: "!" :: ("*" | "+" | "?") :: _ | ("}" | "*" | "+" | "?") :: _ -> exports_macros
            | _ -> false
          in
          (in_args || is_macro_call || decl_macro <> None) :: stack
        | ")" | "]" | "}" -> (match stack with _ :: stack -> stack | [] -> [])
        | _ -> stack
      in
      let decl_macro' =
        match decl_macro with
        | None -> if text = "macro" then Some (List.length stack) else None
        | Some depth -> if text = "}" && List.length stack' <= depth then None else decl_macro
      in
      let prevs' = match prevs with prev :: prev' :: prev'' :: _ -> [text; prev; prev'; prev''] | _ -> text :: prevs in
      iter stack' decl_macro' prevs' (in_args :: acc) tokens
  in
  iter [] None [] [] tokens

(* The tokens of a file outside the given spans: their text, offset, and whether something (whitespace, a comment, or such a span)
   separates them from the token before. Doc comments are tokens: a macro can see them.
   Soundness: for a checked fn or closure there is a token with its key, so that it is in the same place in the two crates: in the same
   impl, and after the same attributes. *)
let tokens_outside_spans vf_mir path spans =
  let ranges =
    spans
    |> List.filter (fun (_, ((span_path, _, _), _)) -> span_path = path)
    |> List.map (fun (kind, (start, end_)) -> (offset_of_loc start, offset_of_loc end_, kind))
    (* If one is inside another, the outer one comes first. *)
    |> List.sort_uniq (fun (start0, end0, kind0) (start1, end1, kind1) -> compare (start0, - end0, kind0) (start1, - end1, kind1))
  in
  (* The outermost ranges, each with all that have exactly this range: the instances of a fn in a macro definition have the same one *)
  let rec outermost = function
    | [] -> []
    | (start, end_, kind) :: ranges ->
      let same, ranges = List.partition (fun (start', end', _) -> start' = start && end' = end_) ranges in
      let inside, ranges = List.partition (fun (start', _, _) -> start' < end_) ranges in
      inside |> List.iter (fun (_, end', _) -> if end' > end_ then failwith (Printf.sprintf "%s: two checked functions overlap, at offset %d" path end_));
      (start, end_, kind :: List.map (fun (_, _, kind) -> kind) same) :: outermost ranges
  in
  let tokens = tokens_of_file vf_mir path in
  let rec iter prev_end prev_text ranges acc tokens =
    match ranges, tokens with
    (* A macro can see its arguments, and need not use them for a fn only. So compare all the text in there: that of a checked fn, and
       the `unsafe` of a trait's fn. *)
    | (range_start, _, _) :: ranges, (_, start, _, true) :: _ when range_start <= start ->
      iter prev_end prev_text ranges acc tokens
    | (range_start, range_end, kinds) :: ranges, (_, start, _, _) :: _ when range_start <= start ->
      let rec skip_tokens depth = function
        | (text, start, end_, _) :: tokens when start < range_end ->
          if range_end < end_ then failwith (Printf.sprintf "%s: the end of a checked function is inside a token, at offset %d" path range_end);
          let depth = match text with "(" | "[" | "{" -> depth + 1 | ")" | "]" | "}" -> depth - 1 | _ -> depth in
          if depth < 0 then failwith (Printf.sprintf "%s: the parts of the checked function at offset %d are in different places" path range_start);
          skip_tokens depth tokens
        | tokens ->
          if depth <> 0 then failwith (Printf.sprintf "%s: the parts of the checked function at offset %d are in different places" path range_start);
          tokens
      in
      let tokens = skip_tokens 0 tokens in
      let keys = List.filter_map (function CheckedBody key -> Some key | _ -> None) kinds in
      if keys <> [] then
        let text = Printf.sprintf "the checked function %s" (String.concat ", " keys) in
        iter range_end text ranges ((text, range_start, prev_end < range_start) :: acc) tokens
      else begin
        (* An attribute before a wrapper fn is meant for the fn after it. *)
        if List.mem WrapperFn kinds && not (List.mem prev_text [""; "{"; "}"; ";"] || String.starts_with ~prefix:"the checked function " prev_text) then
          failwith (Printf.sprintf "%s: there is something before the wrapper function at offset %d that belongs to it: %s" path range_start prev_text);
        iter prev_end prev_text ranges acc tokens
      end
    | (range_start, _, _) :: _, (_, _, end_, _) :: _ when range_start < end_ ->
      failwith (Printf.sprintf "%s: the start of a checked function is inside a token, at offset %d" path range_start)
    (* An inner attribute, such as `#![no_std]`, belongs to what it is in, not to what comes after it. *)
    | _, (("#", _, _, _) :: ("!", _, _, _) :: ("[", _, _, _) :: _ as tokens) ->
      let rec copy_attribute depth prev_end acc = function
        | (text, start, end_, _) :: tokens ->
          if List.exists (fun (range_start, _, _) -> range_start < end_) ranges then
            failwith (Printf.sprintf "%s: there is a checked function in the attribute at offset %d" path start);
          let acc = (text, start, prev_end < start) :: acc in
          let depth = match text with "[" | "(" | "{" -> depth + 1 | "]" | ")" | "}" -> depth - 1 | _ -> depth in
          if depth = 0 && text = "]" then iter end_ ";" ranges acc tokens else copy_attribute depth end_ acc tokens
        | [] -> List.rev acc
      in
      copy_attribute 0 prev_end acc tokens
    | _, (text, start, end_, _) :: tokens ->
      iter end_ text ranges ((text, start, prev_end < start) :: acc) tokens
    | _, [] -> List.rev acc
  in
  iter 0 "" (outermost ranges) [] (List.map2 (fun (text, start, end_) in_macro_args -> (text, start, end_, in_macro_args)) tokens (are_in_macro_args tokens))

let verifast_markers = ["__VeriFast_wrapper"; specialized_marker; closure_fn_marker]

(* Soundness: what a fn is compared with depends on the marker in its name. So there must be only one. *)
let () =
  verified_bodies |> List.iter (fun (_, (body: body)) ->
    let name = match String.rindex_opt body.def_path ':' with Some i -> String.sub body.def_path i (String.length body.def_path - i) | None -> body.def_path in
    let rec count marker i =
      match Str.search_forward (Str.regexp_string marker) name i with
        i -> 1 + count marker (i + 1)
      | exception Not_found -> 0
    in
    if List.fold_left (fun n marker -> n + count marker 0) 0 verifast_markers > 1 then
      failwith (Printf.sprintf "The name of %s has more than one of %s" body.def_path (String.concat ", " verifast_markers)))

(* Soundness: a wrapper fn or specialized copy in the verified crate can hide another item with its name, e.g. from a `use m::*`. *)
let () =
  if wrapper_fn_spans <> [] then
    (* G369: the name can come from another crate or from a macro, and not be in the text. *)
    original_vf_mir.verifast_names |> List.iter (fun name ->
      verifast_markers |> List.iter (fun marker ->
        if try ignore (Str.search_forward (Str.regexp_string marker) name 0); true with Not_found -> false then
          failwith (Printf.sprintf "The verified crate has wrapper functions or specialized copies, but the original crate has the name %s too, from a macro or a `use` with `*`" name)));
    original_vf_mir.read_files |> List.iter (fun (file: read_file) ->
      let contents, _ = load_file file.read_path in
      verifast_markers |> List.iter (fun marker ->
        if try ignore (Str.search_forward (Str.regexp_string marker) contents 0); true with Not_found -> false then
          failwith (Printf.sprintf "The verified crate has wrapper functions or specialized copies, but the original crate uses a name with %s too, in %s" marker file.read_path)))

(* Checks that the two files have the same tokens, apart from the functions checked by the refinement checker *)
let check_files_match (path0, path1) =
  if !verbosity >= verbosity_body then
    Printf.printf "Checking that, apart from checked functions and comments, %s and %s are identical\n" path0 path1;
  let tokens0 = tokens_outside_spans original_vf_mir path0 !original_checked_spans in
  let tokens1 = tokens_outside_spans verified_vf_mir path1 !verified_checked_spans in
  let rec iter is_first tokens0 tokens1 =
    match tokens0, tokens1 with
    | [], [] -> ()
    | (text, offset, _) :: _, [] -> failwith (Printf.sprintf "Comparing %s to %s: only the former has %s at offset %d" path0 path1 text offset)
    | [], (text, offset, _) :: _ -> failwith (Printf.sprintf "Comparing %s to %s: only the latter has %s at offset %d" path0 path1 text offset)
    | (text0, offset0, is_separate0) :: tokens0, (text1, offset1, is_separate1) :: tokens1 ->
      if text0 <> text1 then
        failwith (Printf.sprintf "Comparing %s to %s: Mismatch at offset %d/%d: %s vs %s" path0 path1 offset0 offset1 text0 text1);
      (* `> >` is not `>>` *)
      if not is_first && is_separate0 <> is_separate1 then
        failwith (Printf.sprintf "Comparing %s to %s: Whitespace mismatch at offset %d/%d" path0 path1 offset0 offset1);
      iter false tokens0 tokens1
  in
  iter true tokens0 tokens1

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

(* Check each specialized copy of a generic function against that function (see specialized_marker) *)
let check_specialized_fns () =
  (* A header (see NestedItem.fnHeader) without the visibility, which is `pub` or `pub(in PATH)` *)
  let without_visibility header =
    let n = String.length header in
    let rec skip depth i =
      if i >= n then failwith (Printf.sprintf "Internal error: unexpected fn header: %s" header) else
      match header.[i] with
        '(' -> skip (depth + 1) (i + 1)
      | ')' -> skip (depth - 1) (i + 1)
      | ' ' when depth = 0 -> String.sub header i (n - i)
      | _ -> skip depth (i + 1)
    in
    skip 0 0
  in
  verified_bodies |> List.iter @@ fun (fn, (verified_body: body)) ->
    match specialized_fn_of fn with
      None -> ()
    | Some fn0 ->
      match List.assoc_opt fn0 original_bodies with
        None -> failwith (Printf.sprintf "%s is a specialized copy of a function that is not in the original crate" fn)
      | Some body ->
        if verified_body.is_from_expansion then failwith (Printf.sprintf "Specialized copy %s comes from a macro expansion; that is not supported" fn);
        (* Soundness: an impl can have its own version of the fn, and not of the copy, or the other way around. *)
        if verified_body.def_kind = AssocFn && verified_body.impl_self_ty = Nothing then
          failwith (Printf.sprintf "Specialized copy %s is declared in a trait; that is not supported" fn);
        let {unusual_attributes}: nested_item = find_verified_fn_item verified_body.def_path in
        (* Soundness: also if the original fn has the same attribute. With #[no_mangle], the copy would be a second symbol, with its own name, and other
           code could call it. The attributes that are left can only matter to callers, and are compared here. *)
        if unusual_attributes <> "" then
          failwith (Printf.sprintf "Specialized copy %s has attributes that can matter even if nothing calls it (%s); that is not supported" fn unusual_attributes);
        (* Soundness: e.g. a panic does not leave an `extern "C"` fn, and #[track_caller] decides what Location::caller() gives. The
           visibility can differ: the copy must be private. *)
        let header0 = without_visibility (find_original_fn_item body.def_path).fn_header in
        let header1 = without_visibility (find_verified_fn_item verified_body.def_path).fn_header in
        if header0 <> header1 then
          failwith (Printf.sprintf "Function %s and its specialized copy %s differ in their ABI, receiver or attributes:\n%s\n%s" fn0 fn header0 header1);
        Refinement_checker.check_body_refines_body ~is_specialized:true original_bodies verified_bodies fn0 body verified_body

(* Check each named fn in place of a closure against that closure (see closure_fn_marker) *)
let check_named_closure_fns () =
  verified_bodies |> List.iter @@ fun (fn, (verified_body: body)) ->
    if fn_around_closure_of fn <> None then begin
      let closure, (body: body) = closure_of_named_fn original_bodies verified_bodies verified_body.def_path in
      (* Which of the two applies depends on where the named fn is called: in a specialized copy (see closure_call_of), or where Option::map is written out
         (see mapped_fns). *)
      if body.named_fn_problem <> "" && body.mapped_fn_problem <> "" then
        failwith (Printf.sprintf "There must not be a named function in place of %s. In a specialized copy: %s. For Option::map: %s" closure body.named_fn_problem body.mapped_fn_problem);
      if body.is_from_expansion || verified_body.is_from_expansion then
        failwith (Printf.sprintf "Closure %s or function %s comes from a macro expansion; that is not supported" closure fn);
      let closure_item = find_original_fn_item body.def_path in
      if closure_item.fn_header <> "closure" then
        failwith (Printf.sprintf "Closure %s has attributes (%s); a named function in its place is not supported" closure closure_item.fn_header);
      if closure_item.text_matters then failwith (Printf.sprintf "More depends on the text of closure %s than its MIR; that is not supported" closure);
      original_vf_mir.nested_items |> List.iter (fun (item: nested_item) ->
        if List.mem body.def_path item.enclosing_fns then
          failwith (Printf.sprintf "Closure %s declares %s (%s); a named function in its place is not supported" closure item.item_path item.item_kind));
      let item = find_verified_fn_item verified_body.def_path in
      if not item.is_plain_inherent_fn || item.unusual_attributes <> "" then
        failwith (Printf.sprintf "Function %s must be a plain function: not in a trait or the impl of one, without self, not const, async or extern, and without attributes: %s" fn item.fn_header);
      (* A tail call ends the named fn's protection of the references that it is given. (rustc does not allow `become` in a closure.) *)
      if List.exists (fun (bb: basic_block) -> bb.terminator.kind = TailCall) verified_body.basic_blocks then
        failwith (Printf.sprintf "Function %s, which is in place of a closure, makes a tail call; that is not supported" fn);
      Refinement_checker.check_named_fn_refines_closure original_bodies verified_bodies closure body fn verified_body
    end

(* Compare the text of a checked fn or closure after all if
   - something else depends on it too (see NestedItem.textMatters), or
   - it is in the definition of a macro, and another use of the macro gives a fn or closure that was not checked. *)
let keep_text_that_matters () =
  let key_of = function (CheckedBody key, _) -> Some key | _ -> None in
  let kept = Hashtbl.create 100 in
  let keys_by_span bodies =
    let keys = Hashtbl.create 1000 in
    bodies |> List.iter (fun (key, body) -> Hashtbl.add keys (decode_body_span body) key);
    Hashtbl.find_all keys
  in
  let keep_matching bodies find_fn_item checked_spans =
    let checked = Hashtbl.create 100 in
    !checked_spans |> List.iter (fun span -> Option.iter (fun key -> Hashtbl.replace checked key ()) (key_of span));
    bodies |> List.iter (fun (key, (body: body)) -> if (find_fn_item body.def_path).text_matters then Hashtbl.replace kept key ());
    let keys_with_span = keys_by_span bodies in
    fun () ->
      !checked_spans |> List.iter (fun ((_, span) as checked_span) ->
        key_of checked_span |> Option.iter (fun key ->
          if keys_with_span span |> List.exists (fun key' -> not (Hashtbl.mem checked key') || Hashtbl.mem kept key') then
            Hashtbl.replace kept key ()))
  in
  let keep_original = keep_matching original_bodies find_original_fn_item original_checked_spans in
  let keep_verified = keep_matching verified_bodies find_verified_fn_item verified_checked_spans in
  (* The two crates must leave out the same fns. *)
  let rec iter () =
    let count = Hashtbl.length kept in
    keep_original ();
    keep_verified ();
    if Hashtbl.length kept > count then iter ()
  in
  iter ();
  [original_checked_spans; verified_checked_spans] |> List.iter (fun checked_spans ->
    checked_spans := !checked_spans |> List.filter (fun span -> match key_of span with Some key -> not (Hashtbl.mem kept key) | None -> true))

(* Soundness: as for fns, the same text can have another MIR (see have_same_mir). And the text of a closure in a const can differ, if the
   closure was checked. *)
let check_const_bodies () =
  let rec iter (consts0: const_body list) (consts1: const_body list) =
    match consts0, consts1 with
    | [], [] -> ()
    | const0 :: consts0, const1 :: consts1 when const0.const_path = const1.const_path ->
      if const0.const_text <> const1.const_text then
        failwith (Printf.sprintf "The MIR of the two constants %s differs:\n%s\n%s" const0.const_path const0.const_text const1.const_text);
      iter consts0 consts1
    | const :: _, _ | [], const :: _ -> failwith (Printf.sprintf "The two crates do not have the same constants, from %s on" const.const_path)
  in
  iter original_vf_mir.const_bodies verified_vf_mir.const_bodies

(* Soundness (G383): the exporter leaves out some bodies, such as those of async blocks (see NestedItem.bodyText), so check_bodies does not see them.
   In a fn that is not identical they are refused (see check_nested_item_kind). Otherwise, only their text is compared. So their MIR must be
   the same, as for fns (see have_same_mir), and nothing inside them may be left out of the comparison of the text. *)
let check_bodies_without_mir () =
  let is_fn (item: nested_item) = item.fn_header <> "" in
  let without_body vf_mir =
    let paths = Hashtbl.create 1000 in
    vf_mir.bodies |> List.iter (fun (body: body) -> Hashtbl.replace paths body.def_path ());
    (* A fn without a body text has no body at all, or is one of the preprocessor's. *)
    vf_mir.nested_items |> List.filter (fun (item: nested_item) ->
      is_fn item && not (Hashtbl.mem paths item.item_path) && (item.item_kind = "Closure" || item.body_text <> ""))
  in
  let left_out bodies checked_spans =
    let spans = List.map snd !checked_spans in
    bodies |> List.filter_map (fun (_, (body: body)) -> if List.mem (decode_body_span body) spans then Some body.def_path else None)
  in
  let check vf_mir bodies checked_spans consts_inside other_vf_mir other_consts_inside =
    let left_out = lazy (left_out bodies checked_spans) in
    let others = lazy (without_body other_vf_mir) in
    without_body vf_mir |> List.iter (fun (item: nested_item) ->
      let path = item.item_path in
      begin match List.filter (fun (other: nested_item) -> other.item_path = path) (Lazy.force others) with
        [other] ->
        if item.body_text = "" || item.body_text <> other.body_text || consts_inside path <> other_consts_inside path then
          failwith (Printf.sprintf "The MIR of the two functions or async blocks %s, or that of a constant in them, differs" path)
      | _ -> failwith (Printf.sprintf "The body of %s is not available in one of the crates, and there is not exactly one like it in the other" path)
      end;
      vf_mir.nested_items |> List.iter (fun (inner: nested_item) ->
        if List.mem path inner.enclosing_fns && List.mem inner.item_path (Lazy.force left_out) then
          failwith (Printf.sprintf "The body of %s is not available, so it is compared as text, but it declares %s, which is not; that is not supported" path inner.item_path)))
  in
  check original_vf_mir original_bodies original_checked_spans consts_inside_original verified_vf_mir consts_inside_verified;
  check verified_vf_mir verified_bodies verified_checked_spans consts_inside_verified original_vf_mir consts_inside_original

let check_modules () =
  check_files_match (original_path, verified_path);
  let modules0 = original_vf_mir.modules in
  let modules1 = verified_vf_mir.modules in
  List.iter2 check_module modules0 modules1

(* The files that are not those of a module, such as that of an include! or include_str!, must be the same, byte for byte. *)
let check_other_files () =
  let other_files vf_mir root_path =
    let rec module_paths module_ =
      let (path, _, _), _ = decode_span module_.body_span in
      path :: List.concat_map module_paths module_.submodules
    in
    let module_paths = root_path :: List.concat_map module_paths vf_mir.modules in
    let root_dir = Filename.concat (Filename.dirname root_path) "" in
    vf_mir.read_files |> List.filter_map (fun (file: read_file) ->
      if List.mem file.read_path module_paths then None else
      let n = String.length root_dir in
      let relative_path =
        if String.starts_with ~prefix:root_dir file.read_path then String.sub file.read_path n (String.length file.read_path - n) else file.read_path
      in
      Some (relative_path, file.read_path))
  in
  let files0 = other_files original_vf_mir original_path in
  let files1 = other_files verified_vf_mir verified_path in
  files0 |> List.iter (fun (name, path0) ->
    match List.assoc_opt name files1 with
      None -> failwith (Printf.sprintf "Only the original crate includes the file %s" name)
    | Some path1 ->
      if fst (load_file path0) <> fst (load_file path1) then failwith (Printf.sprintf "The included files %s and %s differ" path0 path1));
  files1 |> List.iter (fun (name, _) ->
    if not (List.mem_assoc name files0) then failwith (Printf.sprintf "Only the verified crate includes the file %s" name))

let () =
  try
    (* First, because it tells why there must not be a named fn. Otherwise the fn around the closure fails, without saying why. *)
    check_named_closure_fns ();
    check_bodies ();
    check_specialized_fns ();
    keep_text_that_matters ();
    check_bodies_without_mir ();
    check_modules ();
    check_const_bodies ();
    check_other_files ();
    Printf.printf "No refinement errors found\n"
  with RefinementCheckFailure msg ->
    print_endline msg;
    exit 1
    
