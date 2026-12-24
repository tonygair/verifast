// A reference to a local, made through a raw pointer (`&*(p as *const T)`), may not be used after the local's storage ends
// (its StorageDead). Rust's borrow checker does not see through the raw pointer, so the reference's lifetime can be longer
// than the local. VeriFast takes the local's memory at its StorageDead (G247), so a proof has to end the reference first.
// Each function marked with `//~should_fail` must be refused at that line; the others must pass.
#![allow(dead_code, unused_mut, unused_assignments, unused_variables)]

pub struct Holder<'a> { r: &'a u8 }

// Copies a value out of memory (here: a reference out of a local, so that the borrow checker does not see it leave the block).
unsafe fn rd<U: Copy, T: Copy>(q: *mut U) -> T
//@ req *(q as *T) |-> ?v;
//@ ens *(q as *T) |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *(q as *mut T)
}

// --- Must pass ---

// The reference is made, used and ended while the local lives (as Ch28's seven do).
unsafe fn ok_inside() -> u8
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    let v;
    {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let r = &*(&raw const s);
        v = *r;
        //@ end_ref_readonly(sp);
    }
    v
}

// The same with a mutable local.
unsafe fn ok_inside_mut() -> u8
//@ req true;
//@ ens result == 8;
//@ on_unwind_ens false;
{
    let v;
    {
        let mut s = 7u8;
        s = 8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let r = &*(&raw const s as *const u8);
        v = *r;
        //@ end_ref_readonly(sp);
    }
    v
}

// The reference is ended by ghost code just after the block: no real step comes in between, so the memory is taken after it.
unsafe fn ok_ghost_after_block() -> u8
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    let v;
    let r: &u8;
    {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        r = &*(&raw const s);
        v = *r;
    }
    //@ end_ref_readonly(r);
    v
}

// Each round of a loop makes and ends its own reference.
unsafe fn ok_loop(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0u8;
    let mut acc = 0u8;
    loop {
        //@ inv true;
        if i >= n { break; }
        let s = i;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let r = &*(&raw const s);
        acc = acc & *r;
        //@ end_ref_readonly(sp);
        i = i + 1;
    }
    acc
}

// The same in a loop with a requires/ensures spec, which also assigns a variable of its own (`i`, so it has an `old_i`).
unsafe fn ok_spec_loop(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0u8;
    loop {
        /*@
        req true;
        ens true;
        @*/
        if i >= n { break; }
        let s = i;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let r = &*(&raw const s);
        let _v = *r;
        //@ end_ref_readonly(sp);
        i = i + 1;
    }
}

// The holder dies with the local.
unsafe fn ok_holder_inside() -> u8
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    let v;
    {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let h = Holder { r: &*(&raw const s) };
        v = *h.r;
        //@ end_ref_readonly(sp);
    }
    v
}

// --- Must be refused ---

// The reference is used after the block, and ended later. Refused at the first real step after the block: half of the
// local's memory is in the reference.
unsafe fn used_after_block() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let r: &u8;
    {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        r = &*(&raw const s);
    }
    let v = *r; //~should_fail
    //@ end_ref_readonly(r);
    v
}

// The same with a mutable local.
unsafe fn used_after_block_mut() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let r: &u8;
    {
        let mut s = 7u8;
        s = 8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        r = &*(&raw const s as *const u8);
    }
    let v = *r; //~should_fail
    //@ end_ref_readonly(r);
    v
}

// The reference is stored in a struct that outlives the local.
unsafe fn in_holder() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let h: Holder;
    {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        h = Holder { r: &*(&raw const s) };
    }
    let v = *h.r; //~should_fail
    //@ end_ref_readonly(h.r);
    v
}

// The raw pointer outlives the local, and the reference is made from it after the block. The ghost code just after the block
// still sees the memory (it is taken at the next real step), so it is refused there: half of the memory is in the reference.
unsafe fn made_after_block() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let p: *const u8;
    {
        let s = 7u8;
        p = &raw const s;
    }
    //@ let sp = precreate_ref(p);
    //@ init_ref_readonly(sp, 1/2);
    let r = &*p; //~should_fail
    let v = *r;
    //@ end_ref_readonly(sp);
    v
}

// The reference is returned: the local's storage ends when the function returns.
unsafe fn returned<'a>() -> &'a u8
//@ req true;
//@ ens [_](*result |-> 7);
//@ on_unwind_ens false;
{
    let s = 7u8;
    //@ let sp = precreate_ref(&s);
    //@ init_ref_readonly(sp, 1/2);
    //@ leak ref_readonly_end_token(sp, _, _) &*& ref_initialized(sp);
    &*(&raw const s)
} //~should_fail

// G247 with the `~mut` label: the reference is ended after the local's block, and used in between.
unsafe fn mut_label_late_end() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let r: &u8;
    {
        let /*@~mut@*/ s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let mut k = &s;
        r = rd(&raw mut k);
    }
    let v = *r; //~should_fail
    //@ end_ref_readonly(r);
    v
}

// The reference is made in one round of a loop and used in the next, after its local has died.
unsafe fn next_round(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut r: Option<&u8> = None;
    let mut acc = 0u8;
    loop {
        //@ inv true; //~should_fail
        if let Some(q) = r { acc = *q; break; }
        let s = n;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        r = Some(&*(&raw const s));
    }
    acc
}

fn main() {}
