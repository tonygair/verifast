// verifast_options{ignore_unwind_paths}

// Ch10 (String::retain's `SetLenOnDrop`): a struct declared inside a fn of a module has the path `m::f::L`. Its type
// predicates are written in the module as `<f::L<'a>>.own`, and the lemma VeriFast asks for as `f::L_own_mono`.
// Before, VeriFast stopped with an internal assertion failure on such a predicate.

#![allow(dead_code)]

mod m {

    pub unsafe fn f() -> usize
    //@ req true;
    //@ ens result == 0;
    {
        struct L<'a> { m: core::marker::PhantomData<&'a u8>, n: usize }
        let l = L { m: core::marker::PhantomData, n: 0 };
        l.n
    }

    /*@

    pred<'a> <f::L<'a>>.own(t, l) = l.n == 0;

    lem f::L_own_mono<'a0, 'a1>()
        req f::L_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
        ens f::L_own::<'a1>(t, f::L::<'a1> { n: upcast(v.n) });
    {
        open f::L_own::<'a0>(t, v);
        upcast_usize(v.n);
        close f::L_own::<'a1>(t, f::L::<'a1> { n: upcast(v.n) });
    }

    @*/

}

fn main() {}
