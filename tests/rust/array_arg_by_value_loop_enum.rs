// SOUNDNESS (G164): as array_arg_by_value_loop.rs, with the array as the argument of an enum constructor.

unsafe fn never()
//@ req false;
//@ ens true;
{}

unsafe fn first(x: Option<[u8; 2]>) -> u8
//@ req true;
/*@
ens match x {
    Option::None => true,
    Option::Some(y) => result == nth(0, Array_elems(y)) &*& exists::<[u8; 2]>(y)
};
@*/
{
    //@ match x { Option::None => {} Option::Some(ya) => { close exists::<[u8; 2]>(ya); } }
    match x {
        None => 0,
        Some(y) => {
            let r = y[0];
            r
        }
    }
}

unsafe fn elems(c: u8) -> u8
//@ req true;
//@ ens result == c;
{
    let r = first(Some([c, 2]));
    //@ open exists::<[u8; 2]>(?v);
    //@ assert Array_elems(v) == cons(c, cons(2, nil));
    r
}

unsafe fn caller()
//@ req true;
//@ ens true;
{
    let mut c: u8 = 1;
    let mut prev: u8 = 0;
    let mut i: u8 = 0;
    //@ assert array_::<u8>(?p, 2, _); // The temporary
    loop {
        /*@
        inv 0 <= i &*& i <= 2 &*& array_::<u8>(p, 2, _) &*&
            if i == 1 { exists::<[u8; 2]>(?v) &*& &v as *u8 == p &*& prev == nth(0, Array_elems(v)) } else { true };
        @*/
        if i >= 2 {
            break;
        }
        let r = first(Some([c, 2]));
        if i == 1 {
            if r != prev {
                never(); //~should_fail
            }
        }
        prev = r;
        c = 5;
        /*@
        {
            points_to_limits::<u8>(p);
            points_to_limits::<u8>(p + 1);
            close array_::<u8>(p + 1 + 1, 0, nil);
            close array_::<u8>(p + 1, 1, _);
            close array_::<u8>(p, 2, _);
        }
        @*/
        i += 1;
    }
}

fn main() {
    unsafe { caller(); }
}
