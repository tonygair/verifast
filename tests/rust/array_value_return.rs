// SOUNDNESS (G246): with -ignore_unwind_paths, a function that returns an array returned the address of its return place as
// the value. Here f2 and f1 both return [1]. But f1 could prove that its result differs from f2's, because the two return
// places are different memory, though arrays with the same elements are equal. So `caller` could prove false.

unsafe fn never()
//@ req false;
//@ ens true;
{}

unsafe fn f2() -> [u8; 1]
//@ req points_to_::<u8>(?p, ?v0);
//@ ens points_to_::<u8>(p, v0) &*& &result as *u8 != p; //~should_fail
{
    //@ assert array_::<u8>(?q, 1, _);
    /*@
    if p == q {
        open array_::<u8>(q, 1, _);
        merge_fractions points_to_::<u8>(p, _);
        points_to__limits::<u8>(p);
        assert false;
    }
    @*/
    [1]
}

unsafe fn f3(x: [u8; 1])
//@ req true;
//@ ens Array_elems(x) == cons(1, nil) &*& exists::<[u8; 1]>(x);
{
    //@ close exists::<[u8; 1]>(x);
    //@ Array_to_array::<u8, 1>(&x);
    //@ assert [_]array::<u8>(_, 1, ?es);
    //@ match es { nil => {} cons(e, es0) => { match es0 { nil => {} cons(e1, es1) => {} } } }
    let x0 = x[0];
    //@ array_to_Array::<u8, 1>(&x);
    if x0 != 1 {
        std::process::abort();
    }
}

unsafe fn f1() -> [u8; 1]
//@ req true;
//@ ens exists::<[u8; 1]>(?r) &*& Array_elems(r) == cons(1, nil) &*& &result as *u8 != &r as *u8; //~should_fail
{
    //@ assert array_::<u8>(?qt, 1, _) &*& array_::<u8>(?q0, 1, _); // a temporary and the return place
    //@ open array_::<u8>(q0, 1, _);
    let a = f2();
    f3(a);
    //@ assert exists::<[u8; 1]>(?r);
    //@ assert &r as *u8 != q0;
    [1]
}

unsafe fn caller()
//@ req true;
//@ ens true;
{
    let v = f1();
    //@ open exists::<[u8; 1]>(?r);
    f3(v);
    //@ assert exists::<[u8; 1]>(?v1);
    //@ assert Array_of_elems::<u8, 1>(Array_elems::<u8, 1>(v1)) == Array_of_elems::<u8, 1>(Array_elems::<u8, 1>(r));
    //@ assert false;
    never();
}

fn main() {
    unsafe { caller(); }
}
