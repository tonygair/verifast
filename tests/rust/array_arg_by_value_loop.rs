// SOUNDNESS (G164): an array argument was passed as the address of the caller's temporary. So one call site, run twice,
// passed the same "value" for different contents, and `first` seemed to return the same result each time. At run time it
// returns 1 and then 5. (The argument is an array expression: the temporary is then filled element by element, which does
// not count as an assignment of it in the loop, so its address stayed the same in the proof.)

unsafe fn never()
//@ req false;
//@ ens true;
{}

unsafe fn first(x: [u8; 2]) -> u8
//@ req true;
//@ ens result == nth(0, Array_elems(x)) &*& exists::<[u8; 2]>(x);
{
    //@ close exists::<[u8; 2]>(x);
    //@ Array_to_array::<u8, 2>(&x);
    let r = x[0];
    //@ array_to_Array::<u8, 2>(&x);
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
        let r = first([c, 2]);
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
