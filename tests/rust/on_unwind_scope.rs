// T5, Approved 2026-12-15. The S of an `on_unwind` block runs once the path after the panic has left the let_lft blocks around the call: ghost
// variables declared inside those blocks are not in scope in S (here `g`). Run without -ignore_unwind_paths.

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

unsafe fn names_ghost_var_of_let_lft_block(a: u64)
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
        //@ let g = k;
        //@ on_unwind { end_lifetime(g); borrow_end(k, B_full_borrow_content(t, &b)); open B_full_borrow_content(t, &b)(); leak B_own(t, _); } //~should_fail
        b.bump/*@::<'c>@*/();
        //@ leak full_borrow(_, _);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, B_full_borrow_content(t, &b));
    //@ open B_full_borrow_content(t, &b)();
    //@ leak B_own(t, _);
}

fn main() {}
