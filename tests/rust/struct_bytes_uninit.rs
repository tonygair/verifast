// SOUNDNESS (G389). open_struct gives the bytes of a struct whose fields can be uninitialized. They used to count as the bytes of a value of the struct type, so from_u8s_
// made an initialized struct of them. That relied on a function from the values of any type to bytes, which can't exist for all ghost types.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

pub struct S { a: u8, b: u8 }

unsafe fn uninit_to_init(p: *mut S)
//@ req (*p).a |-?-> _ &*& (*p).b |-?-> _ &*& struct_S_padding(p) &*& p as usize % std::mem::align_of::<S>() == 0 &*& p as usize != 0;
//@ ens true;
{
    //@ open_struct(p);
    //@ from_u8s_::<S>(p);
    //@ assert *p |-> ?v; //~should_fail
}

unsafe fn uninit_to_init_fields(p: *mut S)
//@ req (*p).a |-?-> _ &*& (*p).b |-> _ &*& struct_S_padding(p) &*& p as usize % std::mem::align_of::<S>() == 0 &*& p as usize != 0;
//@ ens true;
{
    //@ open_struct(p);
    //@ close_struct(p);
    //@ assert (*p).a |-> ?a; //~should_fail
}

unsafe fn consistent(p: *mut S)
//@ req *p |-> ?v &*& p as usize != 0;
//@ ens true;
{
    //@ to_u8s_::<S>(p);
    //@ close_struct(p);
    //@ assert false; //~should_fail
}

// Honest: the bytes can be used again, as a struct or to free the memory.
fn ok() {
    unsafe {
        let layout = Layout::new::<S>();
        let p = alloc(layout) as *mut S;
        if p.is_null() {
            handle_alloc_error(layout);
        }
        //@ std::alloc::alloc_aligned(p as *u8);
        //@ close_struct(p);
        (*p).a = 1;
        (*p).b = 2;
        let x = (*p).a;
        //@ assert x == 1;
        //@ open_struct(p);
        dealloc(p as *mut u8, layout);
    }
}

// Honest: an initialized value stays the same.
unsafe fn ok_value(p: *mut S)
//@ req *p |-> ?v &*& p as usize != 0 &*& std::mem::size_of::<S>() != 0;
//@ ens *p |-> v;
{
    //@ to_u8s_::<S>(p);
    //@ from_u8s_::<S>(p);
}

fn main() {}
