// verifast_options{extern_spec:with_spec=with_spec/spec/lib.rsspec}

// SOUNDNESS: closures of other crates.
// - G277: a spec file could say something about the closure with a given number, which is one of this crate's closures here.
// - G278: closures of other crates were identified by their path, which need not be unique. So two closures of different sizes had the same
//   type.
// Each line that should fail could be verified, and is false when run.

#![allow(dead_code, unreachable_code)]

// G277. The order of these three matters: their closures had the numbers 0, 1 and 2, like those of with_spec.

unsafe fn stride_0(x: u16) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, ()>>();
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn stride_1(x: u16) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, ()>>();
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn out_u16<F: FnOnce() -> u16>(_f: F)
//@ req thread_token(?t) &*& <F>.own(t, _f);
//@ ens thread_token(t) &*& typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u16);
{
}

unsafe fn outputs()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    with_spec::output();
    //@ close_closure_own::<{closure 0}>(t);
    out_u16(|| 2u16);
    //@ assert typeid(u8) == typeid(u16); //~should_fail
}

unsafe fn strides() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    with_spec::stride(0) == stride_0(0)
}

unsafe fn strides_indirect() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    with_spec::stride_indirect(0) == stride_1(0)
}

// G278. Two fns of one crate with the same path
unsafe fn nested_fns() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let mut a = [None, None];
    let mut b = [None, None];
    let m = (&raw const a[1] as usize) - (&raw const a[0] as usize);
    let n = (&raw const b[1] as usize) - (&raw const b[0] as usize);
    return m == n;
    let (p, q) = nested::pair();
    a[0] = Some(p);
    b[0] = Some(q);
}

// Two versions of one crate
unsafe fn versions() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let mut a = [None, None];
    let mut b = [None, None];
    let m = (&raw const a[1] as usize) - (&raw const a[0] as usize);
    let n = (&raw const b[1] as usize) - (&raw const b[0] as usize);
    return m == n;
    a[0] = Some(::foo::mk());
    b[0] = Some(::foo_old::mk());
}

// A module of this crate with the name of the other crate
mod foo {
    pub unsafe fn mk() -> bool
    //@ req true;
    //@ ens result == true; //~should_fail
    {
        let x = 0u64;
        let c = move || { let _y = x; };
        let a = [Some(c), None];
        let mut b = [None, None];
        let m = (&raw const a[1] as usize) - (&raw const a[0] as usize);
        let n = (&raw const b[1] as usize) - (&raw const b[0] as usize);
        return m == n;
        b[0] = Some(::foo::mk());
    }
}

// The same, with a closure whose body is verified. The other crate's closure was taken for this one, which has no captures.
mod lookalike {
    pub unsafe fn mk() -> bool
    //@ req true;
    //@ ens result == true; //~should_fail
    {
        let c = || {};
        let a = [Some(c), None];
        let mut b = [None, None];
        let m = (&raw const a[1] as usize) - (&raw const a[0] as usize);
        let n = (&raw const b[1] as usize) - (&raw const b[0] as usize);
        return m == n;
        b[0] = Some(::lookalike::mk());
    }
}

// Control: the same closure of another crate, twice
unsafe fn same() -> bool
//@ req true;
//@ ens result == true;
{
    let mut a = [None, None];
    let mut b = [None, None];
    let m = (&raw const a[1] as usize) - (&raw const a[0] as usize);
    let n = (&raw const b[1] as usize) - (&raw const b[0] as usize);
    return m == n;
    a[0] = Some(::foo::mk());
    b[0] = Some(::foo::mk());
}

fn main() {}
