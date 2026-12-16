// A ghost command inside the body of a closure that is verified. The command belongs to the closure's body, not to the function
// around it. Before, the function around it took the command (only nested `fn`s kept their own), and translating the closure
// crashed: Failure("No ghost command (left) on line N for a ghost tag").

unsafe fn fold_ok<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, _b| {
        //@ assert true;
        a | 1
    })
}

// The command runs in the closure's body: a false assertion there is refused, at that line.
unsafe fn fold_false<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, _b| {
        //@ assert false; //~should_fail
        a | 1
    })
}

// It runs with the closure's own variables in scope: here the closure's parameter `a`.
unsafe fn fold_param<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, _b| {
        //@ assert a == 0; //~should_fail
        a | 1
    })
}

// What ghost commands in a closure are for: reading through the closure's shared `&u8` argument (compare `or_bits` in
// closure_args.rs, whose `|acc, &b|` reads at the closure's entry, before any ghost command can run).
unsafe fn fold_read<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, b| {
        //@ assert [_]frac_borrow(?k, u8_full_borrow_content(_t, b)) &*& [?q1]lifetime_token(k);
        //@ let f = open_frac_borrow(k, u8_full_borrow_content(_t, b), q1);
        //@ open [f]u8_full_borrow_content(_t, b)();
        let x = *b;
        //@ close [f]u8_full_borrow_content(_t, b)();
        //@ close_frac_borrow(f, u8_full_borrow_content(_t, b));
        (1 << (x & 0x3f)) | a
    })
}

// Without the ghost steps the same read verifies too, since 75ed099f (Piece 2: an integer read through a shared
// reference takes its value from the share and lifetime token). Before that commit it was refused.
unsafe fn fold_read_no_ghost<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, b| {
        let x = *b;
        (1 << (x & 0x3f)) | a
    })
}

fn main() {}
