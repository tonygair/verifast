// [T]::as_mut_ptr on a slice whose memory was freed is refused: the elements are gone. The same program without the call after the free is accepted.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

unsafe fn before_free()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        handle_alloc_error(layout);
    }
    //@ from_u8s_::<u8>(p);
    *p = 7;
    //@ close array::<u8>(p + 1, 0, nil);
    //@ close array::<u8>(p, 1, _);
    let v: &mut [u8] = std::slice::from_raw_parts_mut(p, 1);
    let _q = v.as_mut_ptr();
    //@ end_slice_mut::<u8>(v as *u8, p, 1);
    //@ open array::<u8>(p, 1, _);
    //@ open array::<u8>(p + 1, 0, _);
    //@ to_u8s_::<u8>(p);
    dealloc(p, layout);
}

unsafe fn after_free()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        handle_alloc_error(layout);
    }
    //@ from_u8s_::<u8>(p);
    *p = 7;
    //@ close array::<u8>(p + 1, 0, nil);
    //@ close array::<u8>(p, 1, _);
    let v: &mut [u8] = std::slice::from_raw_parts_mut(p, 1);
    //@ end_slice_mut::<u8>(v as *u8, p, 1);
    //@ open array::<u8>(p, 1, _);
    //@ open array::<u8>(p + 1, 0, _);
    //@ to_u8s_::<u8>(p);
    dealloc(p, layout);
    let _q = v.as_mut_ptr(); //~should_fail
}

fn main() {}
