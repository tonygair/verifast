// Attack A1 (2026-12-23), now refused: close_ref_initialized_slice for a zero-length tail asks for nothing, so `&*x` for a NULL (or misaligned) pointer to a
// struct whose only field is a slice verifies. A reference is never null and never misaligned (UB), also for an empty slice.
// create_slice_ref asks for slice_ptr_valid for exactly this reason; the new lemma does not.

#[repr(transparent)]
pub struct S {
    inner: [u8],
}

#[repr(transparent)]
pub struct W {
    inner: [u32],
}

/*@
pred <S>.own(t, v) = true;
pred <W>.own(t, v) = true;
@*/

// UB: makes `&S` from a null pointer.
unsafe fn null_ref<'a>(x: *const [u8]) -> &'a S
//@ req x as *u8 as usize == 0 &*& x.len() == 0;
//@ ens ref_initialized(result) &*& result as *u8 as usize == 0;
{
    //@ let xs = x as *S;
    //@ let p = precreate_ref(xs);
    //@ open_ref_init_perm_S(p);
    //@ open_ref_init_perm_slice(&(*p).inner);
    //@ open slice_ref_init_perm::<u8>(_, _, _);
    //@ close slice_ref_initialized::<u8>(&(*p).inner as *u8, 0);
    //@ close_ref_initialized_slice(&(*p).inner); //~should_fail
    //@ close_ref_initialized_S(p, 1);
    unsafe { &*(x as *const S) }
}

// UB: makes `&W` (alignment 4) from the address 1.
unsafe fn misaligned_ref<'a>(x: *const [u32]) -> &'a W
//@ req x as *u32 as usize == 1 &*& x.len() == 0;
//@ ens ref_initialized(result);
{
    //@ let xs = x as *W;
    //@ let p = precreate_ref(xs);
    //@ open_ref_init_perm_W(p);
    //@ open_ref_init_perm_slice(&(*p).inner);
    //@ open slice_ref_init_perm::<u32>(_, _, _);
    //@ close slice_ref_initialized::<u32>(&(*p).inner as *u32, 0);
    //@ close_ref_initialized_slice(&(*p).inner); //~should_fail
    //@ close_ref_initialized_W(p, 1);
    unsafe { &*(x as *const W) }
}

// Safe caller: really makes a null `&S` (UB at the `&*`).
fn main() {
    let x = std::ptr::slice_from_raw_parts(std::ptr::without_provenance::<u8>(0), 0);
    let _r = unsafe { null_ref(x) };
    //@ leak ref_initialized(_);
}
