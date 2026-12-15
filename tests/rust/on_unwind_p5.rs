// T5, Approved 2026-12-15. G2: a local lent (borrowed for a lifetime k) to a call that may panic. On the path after the panic the local can only
// be freed once the lifetime has ended and the borrow has been given back, which is ghost code: an `on_unwind` block for the call. The call is
// inside a `let_lft` block, which holds back half of k's token until it ends; the block's S is run once the path has left that block, so it has
// the whole token. Run both ways (from pdragon's probe p5).

struct B { a: u64 }

//@ pred <B>.own(t, b) = true;

impl B {
    unsafe fn bump(&mut self)
    //@ req thread_token(?t) &*& full_borrow(?k, <B>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& full_borrow(k, <B>.full_borrow_content(t, self)) &*& [q]lifetime_token(k);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
    {
        //@ open_full_borrow(q, k, <B>.full_borrow_content(t, self));
        //@ open B_full_borrow_content(t, self)();
        if self.a == 7 {
            //@ close B_full_borrow_content(t, self)();
            //@ close_full_borrow(<B>.full_borrow_content(t, self));
            //@ leak full_borrow(_, _);
            panic!();
        }
        self.a = 1;
        //@ leak B_own(t, _);
        //@ close B_own(t, B { a: 1 });
        //@ close B_full_borrow_content(t, self)();
        //@ close_full_borrow(<B>.full_borrow_content(t, self));
    }
}

unsafe fn caller(a: u64)
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut b = B { a };
    //@ close B_own(t, B { a: a });
    //@ close B_full_borrow_content(t, &b)();
    //@ let k = begin_lifetime();
    //@ borrow(k, B_full_borrow_content(t, &b));
    {
        //@ let_lft 'c = k;
        //@ on_unwind { end_lifetime(k); borrow_end(k, B_full_borrow_content(t, &b)); open B_full_borrow_content(t, &b)(); leak B_own(t, _); }
        b.bump/*@::<'c>@*/();
        //@ leak full_borrow(_, _);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, B_full_borrow_content(t, &b));
    //@ open B_full_borrow_content(t, &b)();
    //@ leak B_own(t, _);
}

fn main() {}
