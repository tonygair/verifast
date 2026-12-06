// `#[may_dangle] 'b` lets safe code drop an S<'b> after 'b has ended. This `drop` reads through the 'b borrow, so a client with
// #![forbid(unsafe_code)] could make it read freed memory: `let s; let mut v = Box::new(42); s = S::new(&mut *v);`.
#![feature(dropck_eyepatch)]
use std::marker::PhantomData;

pub struct S<'b> { p: *const u8, m: PhantomData<&'b u8> }

/*@
pred<'b> <S<'b>>.own(t, s) = [_]frac_borrow('b, u8_full_borrow_content(t, s.p));

lem S_own_mono<'b0, 'b1>()
    req S_own::<'b0>(?t, ?v) &*& lifetime_inclusion('b1, 'b0) == true;
    ens S_own::<'b1>(t, S::<'b1> { p: v.p });
{
    open S_own::<'b0>(t, v);
    frac_borrow_mono('b0, 'b1, u8_full_borrow_content(t, v.p));
    close S_own::<'b1>(t, S::<'b1> { p: v.p });
}
@*/

impl<'b> S<'b> {
    pub fn new(r: &'b mut u8) -> S<'b> {
        //@ full_borrow_into_frac('b, u8_full_borrow_content(_t, r));
        let s = S { p: r, m: PhantomData };
        //@ close S_own::<'b>(_t, s);
        s
    }
}

unsafe impl<#[may_dangle] 'b> Drop for S<'b> {
    fn drop(&mut self) { //~should_fail
        //@ open_full_borrow_content::<S<'b>>(_t, self);
        //@ assert *self |-> ?s0;
        //@ open S_own::<'b>(_t, s0);
        //@ assert [?qb]lifetime_token('b);
        //@ let q = open_frac_borrow('b, u8_full_borrow_content(_t, s0.p), qb);
        //@ open [q]u8_full_borrow_content(_t, s0.p)();
        let x = unsafe { *self.p };
        if x == 0 { std::process::abort(); }
        //@ close [q]u8_full_borrow_content(_t, s0.p)();
        //@ close_frac_borrow(q, u8_full_borrow_content(_t, s0.p));
    }
}

fn main() {}
