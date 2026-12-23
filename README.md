# VeriFast changes for the verify-rust-std challenges

This repository is a fork of [VeriFast](https://github.com/verifast/verifast). It holds the changes to VeriFast that our
proofs for the [Verify the Rust Standard Library](https://github.com/model-checking/verify-rust-std) challenges need.

- **Every proof pins one commit of this fork.** Each challenge PR has a `build-verifast.sh` that fetches that commit (or
  VeriFast release 26.10 plus a patch made from it), builds VeriFast from source in CI, and refuses to continue unless
  the source has exactly the Git tree hash written in the script. No prebuilt binary is used.
- **Trusted text is kept apart.** Everything in `bin/rust/**/*.rsspec` is trusted: VeriFast assumes these specifications
  of standard-library functions instead of checking them. The tables below give, for each version, how many such lines it
  adds over VeriFast 26.10, and which changes add any. Changes to `src/` are changes to the verifier itself and come with
  tests under `tests/rust`.
- All changes start from VeriFast 26.10 (commit [`f76012fb`](https://github.com/verifast/verifast/commit/f76012fb518703b1d98e243ac4f487f16877cfcb))
  or from upstream `master` (26.10 plus one build-file commit). None of them has been merged upstream yet; the ones
  offered upstream are listed below.
- **Each pinned commit also has a release** on this fork, tagged `vrs-<branch>` at that exact commit (source only, no
  binaries): see [Releases](https://github.com/tonygair/verifast/releases).

## Which VeriFast each challenge PR uses

"Lines" = lines added and removed in `src/` and `bin/` over 26.10; "trusted" = lines added in `bin/rust/**/*.rsspec`.
"Fork commit" means the PR fetches this commit directly; "26.10 + patch" means the PR applies a patch to release 26.10
whose `src/` and `bin/` are exactly those of this commit (the script checks the resulting tree hash).

### Challenge 2: intrinsics — [verify-rust-std#879](https://github.com/model-checking/verify-rust-std/pull/879)

| pins | how | what this version adds |
|---|---|---|
| [`5295a0e6`](https://github.com/tonygair/verifast/commit/5295a0e677b552a7afc5beed443bb52017da45ff) ([branch](https://github.com/tonygair/verifast/tree/ptr-eq-by-address-2026-12-23)) | fork commit | the main line (below) plus `NonNull::read`, `wrapping_byte_add/sub` specs, and `==`/`!=` on raw pointers comparing the address (and a slice pointer's length). +21,735 / −1,485 lines; 3,105 trusted |

### Challenge 4: B-tree node — [verify-rust-std#844](https://github.com/model-checking/verify-rust-std/pull/844)

| pins | how | what this version adds |
|---|---|---|
| [`f85e00a4`](https://github.com/tonygair/verifast/commit/f85e00a44b1df8445a00081c4312c3817e0a43e9) ([branch](https://github.com/tonygair/verifast/tree/ch4-oldx-2026-12-18)) | 26.10 + patch | the main line as of 11 Dec, `get_unchecked_mut` of `a..b` and `..b` on `&mut [T]`, and the requires/ensures-loop `old_x` soundness repairs. +19,213 / −1,368; 2,758 trusted |

### Challenge 7: atomics — [verify-rust-std#825](https://github.com/model-checking/verify-rust-std/pull/825)

| pins | how | what this version adds |
|---|---|---|
| [`da504691`](https://github.com/tonygair/verifast/commit/da504691c0805c51e9de9fb7f7769d51035a2ffc) ([branch](https://github.com/tonygair/verifast/tree/ch7-atomics-2026-12-23)) | 26.10 + patch | the main line as of 11 Dec, the `old_x` repairs, and trusted rules for references to memory in atomic use and for volatile atomic load/store on an I/O slot (stated as an assumption for run time only). +18,842 / −1,363; 2,669 trusted |

### Challenge 8: small sorts — [verify-rust-std#846](https://github.com/model-checking/verify-rust-std/pull/846)

| pins | how | what this version adds |
|---|---|---|
| [`4ea566a2`](https://github.com/tonygair/verifast/commit/4ea566a271f6926781cd53d9b4736e006c52b483) ([branch](https://github.com/tonygair/verifast/tree/ch8-oldx-2026-12-18)) | 26.10 + patch | the main line as of 11 Dec, drop contracts on the paths after a panic, and the `old_x` repairs. +18,808 / −1,378; 2,602 trusted |

### Challenge 10: String — [verify-rust-std#877](https://github.com/model-checking/verify-rust-std/pull/877)

| pins | how | what this version adds |
|---|---|---|
| [`102e8858`](https://github.com/tonygair/verifast/commit/102e8858cefc7b8b88c9c1dd8b9ed749bddc5477) ([branch](https://github.com/tonygair/verifast/tree/ch10-on-oldx-2026-12-19)) | 26.10 + patch | the main line as of 18 Dec, `String` library specs (drain, replace_range, into_boxed_str, from_utf16 and its variants, `align_to` on `u8`/`u16`), early exit from a requires/ensures loop, and the `old_x` repairs. +23,049 / −1,544; 3,532 trusted |

### Challenge 13: CStr — [verify-rust-std#878](https://github.com/model-checking/verify-rust-std/pull/878)

| pins | how | what this version adds |
|---|---|---|
| [`acb3ca13`](https://github.com/tonygair/verifast/commit/acb3ca13123ee7bc4ddcf55b642376df43261c3f) ([branch](https://github.com/tonygair/verifast/tree/unsized-tail-2026-12-23)) | fork commit | the main line as of 18 Dec plus structs whose last field is a slice (such as `CStr`). +21,702 / −1,470; 3,112 trusted |

### Challenge 16: iterator adapters — [verify-rust-std#874](https://github.com/model-checking/verify-rust-std/pull/874)

| pins | how | what this version adds |
|---|---|---|
| [`ee912488`](https://github.com/tonygair/verifast/commit/ee912488aa3f69f6b771c73e141c5f7dc1aa008e) ([branch](https://github.com/tonygair/verifast/tree/ch16-spec-a-2026-12-23)) | fork commit | the Challenge 10 line, checked operators of `#[rustc_inherit_overflow_checks]` functions, and a trusted spec of `NonZero::<usize>::new_unchecked`. +22,804 / −1,550; 3,312 trusted |

### Challenge 18: slice iterators — [verify-rust-std#845](https://github.com/model-checking/verify-rust-std/pull/845)

| pins | how | what this version adds |
|---|---|---|
| [`f8144515`](https://github.com/tonygair/verifast/commit/f8144515a3812d3ea138e9c4572c0e2b1754343c) ([branch](https://github.com/tonygair/verifast/tree/ch18-trusted-2026-12-17)) | 26.10 + patch | a cut-down version of the main line with only what this proof uses, `T::IS_ZST`/`T::LAYOUT` with unwind paths, and narrower unwind specs for `split_at_mut`, slice range indexing, `without_provenance_mut` and `NonNull::cast`. +12,224 / −1,001; 724 trusted |

### Challenge 20: char searchers — [verify-rust-std#826](https://github.com/model-checking/verify-rust-std/pull/826)

| pins | how | what this version adds |
|---|---|---|
| [`5573a2e3`](https://github.com/tonygair/verifast/commit/5573a2e303b2b0c21a01d7722a569e0aeb500146) ([branch](https://github.com/tonygair/verifast/tree/fix/array-ref-own-ptr-valid-2026-12-18)) | 26.10 + patch | the main line as of 17 Dec, a trusted contract for `<[T]>::contains`, unsizing `&[T; N]` for a const generic `N`, the `old_x` repairs, and the fix that the generated contract of a `&[T; N]` includes the validity of its address. +20,068 / −1,402; 2,728 trusted |

### Challenge 21: StrSearcher — [verify-rust-std#827](https://github.com/model-checking/verify-rust-std/pull/827)

| pins | how | what this version adds |
|---|---|---|
| [`795c3f04`](https://github.com/tonygair/verifast/commit/795c3f04ab714ec256599fa83863aba012afa375) ([branch](https://github.com/tonygair/verifast/tree/ch21-oldx-2026-12-18)) | 26.10 + patch | the main line as of 17 Dec cut down to what this proof uses (one commit per part taken out), and the `old_x` repairs. +16,612 / −1,321; 914 trusted |

### Challenge 22: str iterators — [verify-rust-std#832](https://github.com/model-checking/verify-rust-std/pull/832)

| pins | how | what this version adds |
|---|---|---|
| [`cfc70522`](https://github.com/tonygair/verifast/commit/cfc70522b68a5155a90811ee84c145078d2c7eb1) ([branch](https://github.com/tonygair/verifast/tree/merged-oldx-2026-12-18)) | 26.10 + patch | the main line as of 18 Dec (see below) with the `old_x` repairs. +21,592 / −1,456; 3,059 trusted |

### Challenge 23: Vec — [verify-rust-std#876](https://github.com/model-checking/verify-rust-std/pull/876)

| pins | how | what this version adds |
|---|---|---|
| [`a6dc1607`](https://github.com/tonygair/verifast/commit/a6dc1607bacd8fa5dd440435afb28e78440280eb) ([branch](https://github.com/tonygair/verifast/tree/ownmono-2026-12-23)) | fork commit | `cfc70522` plus prelude lemmas (`upcast_refl`, `points_to_at_lft_upcast`) that make `own_mono` provable for `RawVec` and `Vec`. +21,608 / −1,456; 3,075 trusted |

### Challenge 24: vec::IntoIter — [verify-rust-std#875](https://github.com/model-checking/verify-rust-std/pull/875)

| pins | how | what this version adds |
|---|---|---|
| [`bfdcfb66`](https://github.com/tonygair/verifast/commit/bfdcfb6676d0fd50fab3d913c8cc4af5f8ee023d) ([branch](https://github.com/tonygair/verifast/tree/ch24-ptrspecs-2026-12-23)) | fork commit | the Challenge 2 version, plus: a call of the provided `ExactSizeIterator::len` is verified as `size_hint`; a contract for `NonNull::dangling`; `cast_slice` with unwind paths. +22,227 / −1,520 lines; 3,117 trusted |

### Challenge 28: flt2dec — [verify-rust-std#847](https://github.com/model-checking/verify-rust-std/pull/847)

| pins | how | what this version adds |
|---|---|---|
| [`cfc70522`](https://github.com/tonygair/verifast/commit/cfc70522b68a5155a90811ee84c145078d2c7eb1) ([branch](https://github.com/tonygair/verifast/tree/merged-oldx-2026-12-18)) | 26.10 + patch | same version as Challenge 22. +21,592 / −1,456; 3,059 trusted |

## Every change

Branches build on each other. The **main line** runs `pr/rust-index-and-as-cast` → `integration/pattern` →
`integration/repairs-2026-12-11` → `integration/range-index-2026-12-14` → `ch21-byteset-2026-12-17` →
`merged-2026-12-17` → `merged-2026-12-18` → `merged-oldx-2026-12-18`; the per-challenge versions branch off it.
"Trusted" = whether the branch itself (over the branch it starts from) adds lines to `bin/rust/**/*.rsspec`.

### Versions used by a PR, and the steps they contain

| branch | description | adds trusted specification | upstream PR |
|---|---|---|---|
| [pr/rust-index-and-as-cast](https://github.com/tonygair/verifast/tree/pr/rust-index-and-as-cast) | slice/array index projections and wrapping integer `as` casts | no | [#1066](https://github.com/verifast/verifast/pull/1066) (open) |
| [integration/pattern](https://github.com/tonygair/verifast/tree/integration/pattern) | the base of the main line: soundness repairs and std specs for `str`, slices, `char`, closures, lifetimes, traits and `UnsafeCell`, and refinement-checker repairs | yes (2,474 lines) | — (tracked in issue [#1071](https://github.com/verifast/verifast/issues/1071)) |
| [integration/pattern-unsafe-trait-promises](https://github.com/tonygair/verifast/tree/integration/pattern-unsafe-trait-promises) | a safe fn of an unsafe trait may promise more than its type | no | — |
| [integration/repairs-2026-12-11](https://github.com/tonygair/verifast/tree/integration/repairs-2026-12-11) | mutable-chunk rules for `*mut [T]`, atomic and/or/xor on a slot with an invariant, comparator facts, refinement-checker repairs | yes | — |
| [integration/repairs-2026-12-11-g152](https://github.com/tonygair/verifast/tree/integration/repairs-2026-12-11-g152) | the two branches above together | no | — |
| [integration/range-index-2026-12-14](https://github.com/tonygair/verifast/tree/integration/range-index-2026-12-14) | range indexing panics only when out of bounds or off a char boundary | yes | — |
| [ch21-byteset-2026-12-17](https://github.com/tonygair/verifast/tree/ch21-byteset-2026-12-17) | statement-scoped `let_lft`, `on_unwind` on a call, ghost commands in method chains, array ownership | yes | — |
| [merged-2026-12-17](https://github.com/tonygair/verifast/tree/merged-2026-12-17) | brings in the Challenge 22, 28 and `UnsafeCell`/`ManuallyDrop` work; `on_unwind_ens` on loops and blocks | yes | — |
| [merged-2026-12-18](https://github.com/tonygair/verifast/tree/merged-2026-12-18) | `whole_slice` and `slice_alive` keyed by element pointer and length | yes | — |
| [merged-2026-12-18b](https://github.com/tonygair/verifast/tree/merged-2026-12-18b) | closures with an inferred lifetime | no | — |
| [merged-oldx-2026-12-18](https://github.com/tonygair/verifast/tree/merged-oldx-2026-12-18) | requires/ensures loops: every assigned variable gets its own `old_x`, bindings end with the loop and at its back edge, the body may not assign them | no | first step: [#1120](https://github.com/verifast/verifast/pull/1120) (open) |
| [ch24-specs-2026-12-23](https://github.com/tonygair/verifast/tree/ch24-specs-2026-12-23) | `NonNull::read`, `wrapping_byte_add/sub`, fractional `NonNull` views | yes | — |
| [ptr-eq-by-address-2026-12-23](https://github.com/tonygair/verifast/tree/ptr-eq-by-address-2026-12-23) | `==`/`!=` on raw pointers compare the address | no | — |
| [ch24-len-2026-12-23](https://github.com/tonygair/verifast/tree/ch24-len-2026-12-23) | the provided `ExactSizeIterator::len` is verified as `size_hint` | no | — |
| [ch24-ptrspecs-2026-12-23](https://github.com/tonygair/verifast/tree/ch24-ptrspecs-2026-12-23) | `NonNull::dangling` contract; `cast_slice` with unwind paths | yes | — |
| [unsized-tail-2026-12-23](https://github.com/tonygair/verifast/tree/unsized-tail-2026-12-23) | structs whose last field is a slice | yes | — |
| [ownmono-2026-12-23](https://github.com/tonygair/verifast/tree/ownmono-2026-12-23) | lemmas for `own_mono` of `RawVec`/`Vec` | yes | — |
| [ch10-2026-12-18](https://github.com/tonygair/verifast/tree/ch10-2026-12-18) | `String` specs (drain, replace_range, into_boxed_str, `Chars`), routing calls to a crate's own trait impls | yes | — |
| [ch10-retain-2026-12-18](https://github.com/tonygair/verifast/tree/ch10-retain-2026-12-18) | `mem::drop` with an `on_unwind` block; `str::as_mut_ptr` | yes | — |
| [fix-old-x-scope-20261218](https://github.com/tonygair/verifast/tree/fix-old-x-scope-20261218), [fix-old-x-scope-2026-12-19](https://github.com/tonygair/verifast/tree/fix-old-x-scope-2026-12-19) | `old_x` repairs on the Challenge 10 line | no | — |
| [ch10-on-oldx-2026-12-19](https://github.com/tonygair/verifast/tree/ch10-on-oldx-2026-12-19) | `from_utf16` family and `align_to` specs; early loop exit | yes | — |
| [ch16-fixes-2026-12-23](https://github.com/tonygair/verifast/tree/ch16-fixes-2026-12-23) | checked operators of `#[rustc_inherit_overflow_checks]` fns | no | — |
| [ch16-spec-a-2026-12-23](https://github.com/tonygair/verifast/tree/ch16-spec-a-2026-12-23) | `NonZero::<usize>::new_unchecked` spec | yes | — |
| [integration/ch28-specs-2026-12-11](https://github.com/tonygair/verifast/tree/integration/ch28-specs-2026-12-11), [integration/combined-2026-12-11b](https://github.com/tonygair/verifast/tree/integration/combined-2026-12-11b) | array `IndexMut<RangeTo>`, `carrying_mul`; `&v[i..]` on shared slices; shares of structs with `UnsafeCell` | yes | — |
| [ch18-minimal](https://github.com/tonygair/verifast/tree/ch18-minimal) | the main line cut down for Challenge 18 | yes | — |
| [ch18-trusted-2026-12-17](https://github.com/tonygair/verifast/tree/ch18-trusted-2026-12-17) | narrower unwind specs; `T::IS_ZST` with unwind paths | yes | IS_ZST part: [#1119](https://github.com/verifast/verifast/pull/1119) (open) |
| [ch4/strict-slice-rules](https://github.com/tonygair/verifast/tree/ch4/strict-slice-rules), [ch4-oldx-2026-12-18](https://github.com/tonygair/verifast/tree/ch4-oldx-2026-12-18) | `get_unchecked_mut` of `a..b`/`..b`; `old_x` repairs | yes / no | — |
| [ch7-oldx-2026-12-18](https://github.com/tonygair/verifast/tree/ch7-oldx-2026-12-18), [ch7-atomics-2026-12-23](https://github.com/tonygair/verifast/tree/ch7-atomics-2026-12-23) | `old_x` repairs; atomic place references and volatile atomic I/O | no / yes | — |
| [fix/drop-contract-unwind](https://github.com/tonygair/verifast/tree/fix/drop-contract-unwind), [ch8-oldx-2026-12-18](https://github.com/tonygair/verifast/tree/ch8-oldx-2026-12-18) | drop contracts after a panic; `old_x` repairs | no | — |
| [ch20-matches-vf-2026-12-18](https://github.com/tonygair/verifast/tree/ch20-matches-vf-2026-12-18), [ch20-matches-vf-2-2026-12-18](https://github.com/tonygair/verifast/tree/ch20-matches-vf-2-2026-12-18), [fix/array-ref-own-ptr-valid-2026-12-18](https://github.com/tonygair/verifast/tree/fix/array-ref-own-ptr-valid-2026-12-18) | `<[T]>::contains`; const-generic unsizing; `char_utf8` as std's encoder; `&[T; N]` address validity | yes | — |
| [ch21-minimal-2026-12-17](https://github.com/tonygair/verifast/tree/ch21-minimal-2026-12-17), [ch21-oldx-2026-12-18](https://github.com/tonygair/verifast/tree/ch21-oldx-2026-12-18) | the main line cut down for Challenge 21, on release 26.10; `old_x` repairs | yes / no | — |

### Newer versions, not yet used by a PR (no release yet)

| branch | description | adds trusted specification | upstream PR |
|---|---|---|---|
| [vec-share-2026-12-23](https://github.com/tonygair/verifast/tree/vec-share-2026-12-23) | on `ownmono-2026-12-23`: a shared allocator follows its type's subtyping (`Allocator_share_upcast`), and each struct gets a subtyping fact from the variance rustc computes for its parameters, so `RawVec`'s `share_upcast` lemmas are proved | yes (7 lines) | — |
| [ch13-specs-2026-12-23](https://github.com/tonygair/verifast/tree/ch13-specs-2026-12-23) | `memchr` gives the first match | yes | — |
| [match-guards-2026-12-23](https://github.com/tonygair/verifast/tree/match-guards-2026-12-23) | match guards that bind an enum's payload | no | — |
| [ch8-copy-nopanic-2026-12-23](https://github.com/tonygair/verifast/tree/ch8-copy-nopanic-2026-12-23) | `ptr::copy` never unwinds | yes | — |
| [cfg-overflow-2026-12-23](https://github.com/tonygair/verifast/tree/cfg-overflow-2026-12-23) | `cfg(overflow_checks)` is that of the build being verified | no | same change: [#1124](https://github.com/verifast/verifast/pull/1124) (open) |
| [fix-fn-ptr-nested-ens-2026-12-23](https://github.com/tonygair/verifast/tree/fix-fn-ptr-nested-ens-2026-12-23) | function/lemma pointer chunks use the nested `ens` clause | no | same change: [#1123](https://github.com/verifast/verifast/pull/1123) (open) |

### Offered to upstream VeriFast (each on upstream `master`)

| branch | description | adds trusted specification | upstream PR |
|---|---|---|---|
| [fix/cfg-overflow-checks](https://github.com/tonygair/verifast/tree/fix/cfg-overflow-checks) | `cfg(overflow_checks)` of the verified build | no | [#1124](https://github.com/verifast/verifast/pull/1124) |
| [fix/fn-ptr-nested-ens](https://github.com/tonygair/verifast/tree/fix/fn-ptr-nested-ens) | nested `ens` for function and lemma pointer chunks | no | [#1123](https://github.com/verifast/verifast/pull/1123) |
| [fix/loop-ens-old-binding](https://github.com/tonygair/verifast/tree/fix/loop-ens-old-binding) | soundness: loop exit binds `old_x` in front of an earlier `old_x` | no | [#1120](https://github.com/verifast/verifast/pull/1120) |
| [upstream/is-zst-unwind](https://github.com/tonygair/verifast/tree/upstream/is-zst-unwind) | `T::IS_ZST` and `T::LAYOUT` with unwind paths | no | [#1119](https://github.com/verifast/verifast/pull/1119) |
| [upstream/refinement-value-types](https://github.com/tonygair/verifast/tree/upstream/refinement-value-types) | soundness: the refinement checker compares the types of values | no | [#1098](https://github.com/verifast/verifast/pull/1098) |
| [upstream/offset-from-units](https://github.com/tonygair/verifast/tree/upstream/offset-from-units) | soundness: `offset_from` counts in units of `T`, not bytes | yes (7 lines) | [#1097](https://github.com/verifast/verifast/pull/1097) |
| [upstream/ghost-match-own-type](https://github.com/tonygair/verifast/tree/upstream/ghost-match-own-type) | soundness: a ghost match uses the constructors of the value's own type | no | [#1096](https://github.com/verifast/verifast/pull/1096) |
| [upstream/leak-fraction-positive](https://github.com/tonygair/verifast/tree/upstream/leak-fraction-positive) | soundness: a leaked fraction is positive, not at least 1 (Rust and C) | no | [#1095](https://github.com/verifast/verifast/pull/1095) |
| [fix/rust-str-ref-field](https://github.com/tonygair/verifast/tree/fix/rust-str-ref-field) | points-to assertions for `&str` and `&mut str` places | no | [#1067](https://github.com/verifast/verifast/pull/1067) |
| [pr/rust-index-and-as-cast](https://github.com/tonygair/verifast/tree/pr/rust-index-and-as-cast) | slice/array index projections; wrapping integer `as` casts | no | [#1066](https://github.com/verifast/verifast/pull/1066) |

Issue [#1073](https://github.com/verifast/verifast/issues/1073) offers four small soundness fixes and the changes three of
the proofs need as one patch.

### Earlier and superseded branches

Not used by any current PR; kept for history.

- Single fixes of 6 Dec on upstream `master`: `fix/rust-bare-str-type` (the type `str`), `fix/rust-shifts` (`<<`, `>>`),
  `fix/rust-const-param-array-len`, `fix/rust-projection-field`, `fix/rust-alias-type-own`,
  `fix/rust-concrete-projection`, `fix/rust-rsspec-slice-impl` (adds trusted specs), `fix/rust-std-specs-str-searcher`
  (adds trusted specs).
- Superseded by later versions, which hold most or all of their commits: `ucell/stage5`, `integration/ch22-remainder-2026-12-13`, `integration/ch22-g338-2026-12-13`,
  `integration/combined-2026-12-11`, `integration/ch28-from-u64-2026-12-11`, `integration/ch28-closure-2026-12-11`,
  `integration/ch28-reborrow-2026-12-11`, `integration/ch28-panics-2026-12-15`, `integration/ch28-trust-2026-12-15`,
  `ch20-trusted-vf-2026-12-18`, `feat/slice-contains-on-43650984-2026-12-17`, `fix/array-shared-reborrow-2026-12-18`,
  `fix/immutable-local-reborrow-2026-12-17`, `fix/shared-ref-own-auto-2026-12-18`,
  `fix/unsize-const-generic-array-2026-12-18`, `fix/find-blocks-unwind-loops`.
- **Do not use:** `ch10-lossy-2026-12-18` and `ch10-utf16-2026-12-18`. Their `align_to` specifications are unsound; their
  last commits say so. `ch10-on-oldx-2026-12-19` replaces them.
- Not yet in any version: `oldx-f1-2026-12-19` (a loop modifies a variable whose field it assigns).

## How to build

The easy way is the script in the proof's folder of the challenge PR, which is what CI runs:

```sh
bash verifast-proofs/<path of the proof>/build-verifast.sh /some/empty/directory
# result: /some/empty/directory/bin/verifast and bin/refinement-checker
```

It needs `rustup`, `git`, `curl`, `tar`, `bzip2`, `make` and a C and C++ compiler, and runs on Linux x86_64 and macOS
arm64. It fetches the pinned source, checks its Git tree hash, downloads VeriFast's own OCaml/Z3 package and the pinned
Rust toolchain (nightly-2026-09-25) with SHA-256 checks, and builds. No root access is needed.

By hand, for any commit listed here:

```sh
git init verifast && cd verifast
git fetch --depth 1 https://github.com/tonygair/verifast <commit>
git checkout --detach FETCH_HEAD
git rev-parse HEAD^{tree}   # compare with VF_TREE in the PR's build-verifast.sh, if it has one
```

then build as described in VeriFast's own README (the same steps as for release 26.10). The tests for our changes are
under `tests/rust`.
