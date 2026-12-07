// Since the repair of G361, some types have to be written that could be left out before. This shows what to write.

#![allow(dead_code)]

use std::marker::PhantomData;

pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }

/*@

fix nul<t>() -> *t { 0 as *t }

pred box_<t>(v: t) = true;

lem look<'a>(p: *D<'a>)
    req true;
    ens true;
{
}

lem tok<'a>()
    req [?q]lifetime_token('a);
    ens [q]lifetime_token('a);
{
}

@*/

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

// A local lemma uses a variable whose type is not complete: rustc erased the lifetime in the type of p. In `look(p)`, VeriFast chooses a lifetime for which the
// lemma has a token. That is the lemma's own 'z, which p's type cannot mention.

unsafe fn local_lemma_left_out<'b>()
//@ req [?q]lifetime_token('b);
//@ ens [q]lifetime_token('b);
{
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l<'z>() //~should_fail
            req [?f]lifetime_token('z);
            ens [f]lifetime_token('z);
        {
            look(p);
            tok::<'z>();
        }
        @*/
        nop();
        //@ l::<'b>();
    }
}

// So write the lifetime in the lemma,

unsafe fn local_lemma_written<'b>()
//@ req [?q]lifetime_token('b);
//@ ens [q]lifetime_token('b);
{
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l<'z>()
            req [?f]lifetime_token('z);
            ens [f]lifetime_token('z);
        {
            look::<'b>(p);
            tok::<'z>();
        }
        @*/
        nop();
        //@ l::<'b>();
    }
}

// or make the type of the variable known before the lemma.

unsafe fn local_lemma_known_before<'b>()
//@ req [?q]lifetime_token('b);
//@ ens [q]lifetime_token('b);
{
    let p: *mut D<'_> = std::ptr::null_mut();
    //@ look::<'b>(p);
    {
        /*@
        lem l<'z>()
            req [?f]lifetime_token('z);
            ens [f]lifetime_token('z);
        {
            look(p);
            tok::<'z>();
        }
        @*/
        nop();
        //@ l::<'b>();
    }
}

// The type of a variable that is bound in a loop invariant has to follow from the invariant, not only from the loop's body.

unsafe fn invariant_left_out()
//@ req true;
//@ ens true;
{
    //@ close box_::<*u8>(0 as *u8);
    let mut i = 0;
    loop {
        //@ inv box_(?q) &*& q == nul(); //~should_fail
        if i == 2 { break; }
        nop();
        //@ open box_::<*u8>(q);
        //@ close box_::<*u8>(q);
        i = 2;
    }
    //@ leak box_(_);
}

// So write the type arguments of the predicate.

unsafe fn invariant_written()
//@ req true;
//@ ens true;
{
    //@ close box_::<*u8>(0 as *u8);
    let mut i = 0;
    loop {
        //@ inv box_::<*u8>(?q) &*& q == nul();
        if i == 2 { break; }
        nop();
        //@ open box_::<*u8>(q);
        //@ close box_::<*u8>(q);
        i = 2;
    }
    //@ leak box_(_);
}

fn main() {}
