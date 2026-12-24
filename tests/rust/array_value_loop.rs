// SOUNDNESS (G246): where an array was written through a pointer or put into another array, the address of the temporary
// that holds it was stored as its value. So a statement that runs twice stored the same "value" for different contents,
// and the contents seemed to be the same each time. At run time they start with 1 and then with 5. (See also
// array_arg_by_value_loop.rs.)

unsafe fn never()
//@ req false;
//@ ens true;
//@ on_unwind_ens true;
{}

unsafe fn first(p: *mut u8) -> u8
//@ req array::<u8>(p, 2, ?es);
//@ ens array::<u8>(p, 2, es) &*& result == nth(0, es);
//@ on_unwind_ens false;
{
    //@ open array::<u8>(p, 2, es);
    let r = *p;
    //@ close array::<u8>(p, 2, es);
    r
}

unsafe fn first_whole(p: *mut [u8; 2]) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> Array_of_elems::<u8, 2>(Array_elems::<u8, 2>(v)) &*& result == nth(0, Array_elems(v));
//@ on_unwind_ens false;
{
    //@ Array_to_array::<u8, 2>(p);
    //@ open array::<u8>(p as *u8, 2, ?es);
    let r = *(p as *mut u8);
    //@ close array::<u8>(p as *u8, 2, es);
    //@ array_to_Array::<u8, 2>(p);
    r
}

unsafe fn through_pointer(p: *mut [u8; 2])
//@ req array_::<u8>(p as *u8, 2, _);
//@ ens array_::<u8>(p as *u8, 2, _);
//@ on_unwind_ens true;
{
    let mut c: u8 = 1;
    let mut prev: u8 = 0;
    let mut i: u8 = 0;
    loop {
        /*@
        inv 0 <= i &*& i <= 2 &*& array_::<u8>(p as *u8, 2, _) &*&
            if i == 1 { exists::<[u8; 2]>(?v) &*& prev == nth(0, Array_elems(v)) } else { true };
        @*/
        if i >= 2 {
            break;
        }
        *p = { [c, 2] };
        //@ assert array::<u8>(p as *u8, 2, ?es);
        let r = first(p as *mut u8);
        if i == 1 {
            //@ open exists::<[u8; 2]>(?v);
            if r != prev {
                never(); //~should_fail
            }
        }
        //@ if i == 0 { close exists::<[u8; 2]>(Array_of_elems::<u8, 2>(es)); }
        prev = r;
        c = 5;
        //@ array_to_array_(p as *u8);
        i += 1;
    }
}

unsafe fn ptr_write(p: *mut [u8; 2])
//@ req array_::<u8>(p as *u8, 2, _);
//@ ens array_::<u8>(p as *u8, 2, _);
//@ on_unwind_ens true;
{
    let mut c: u8 = 1;
    let mut prev: u8 = 0;
    let mut i: u8 = 0;
    loop {
        /*@
        inv 0 <= i &*& i <= 2 &*& array_::<u8>(p as *u8, 2, _) &*&
            if i == 1 { exists::<[u8; 2]>(?v) &*& prev == nth(0, Array_elems(v)) } else { true };
        @*/
        if i >= 2 {
            break;
        }
        std::ptr::write(p, [c, 2]);
        //@ assert array::<u8>(p as *u8, 2, ?es);
        let r = first(p as *mut u8);
        if i == 1 {
            //@ open exists::<[u8; 2]>(?v);
            if r != prev {
                never(); //~should_fail
            }
        }
        //@ if i == 0 { close exists::<[u8; 2]>(Array_of_elems::<u8, 2>(es)); }
        prev = r;
        c = 5;
        //@ array_to_array_(p as *u8);
        i += 1;
    }
}

unsafe fn array_in_array()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let mut c: u8 = 1;
    let mut prev: u8 = 0;
    let mut i: u8 = 0;
    loop {
        /*@
        inv 0 <= i &*& i <= 2 &*&
            if i == 1 { exists::<[u8; 2]>(?v) &*& prev == nth(0, Array_elems(v)) } else { true };
        @*/
        if i >= 2 {
            break;
        }
        let mut m = [[c, 2]];
        //@ assert *(&m as *[u8; 2]) |-> ?w;
        let r = first_whole(&raw mut m as *mut [u8; 2]);
        if i == 1 {
            //@ open exists::<[u8; 2]>(?v);
            if r != prev {
                never(); //~should_fail
            }
        }
        //@ if i == 0 { close exists::<[u8; 2]>(w); }
        prev = r;
        c = 5;
        i += 1;
    }
}

unsafe fn repeated_array()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let mut c: u8 = 1;
    let mut prev: u8 = 0;
    let mut i: u8 = 0;
    loop {
        /*@
        inv 0 <= i &*& i <= 2 &*&
            if i == 1 { exists::<[u8; 2]>(?v) &*& prev == nth(0, Array_elems(v)) } else { true };
        @*/
        if i >= 2 {
            break;
        }
        let mut m = [[c, 2]; 1];
        //@ assert *(&m as *[u8; 2]) |-> ?w;
        let r = first_whole(&raw mut m as *mut [u8; 2]);
        if i == 1 {
            //@ open exists::<[u8; 2]>(?v);
            if r != prev {
                never(); //~should_fail
            }
        }
        //@ if i == 0 { close exists::<[u8; 2]>(w); }
        prev = r;
        c = 5;
        i += 1;
    }
}

fn main() {
    unsafe {
        let mut x = [0u8; 2];
        through_pointer(&raw mut x);
        ptr_write(&raw mut x);
        array_in_array();
        repeated_array();
    }
}
