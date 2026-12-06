// Run with -ignore_unwind_paths -ignore_ref_creation -skip_specless_fns. A call in a loop whose callee has a lifetime
// parameter inside the pointee type of a parameter (here 'x and 'y of `<&'x [u8] as PartialEq<&'y [u8]>>::eq`, in
// `self: &'a &'x [u8]` and `other: &'b &'y [u8]`) does not instantiate it with the function lifetime: that lifetime
// is part of the type of the chunk the callee requires (`*self |-> _`, `*other |-> _`), and the caller's locals are
// never typed with the function lifetime. Before, the function lifetime token that a loop claims made such a call
// in a loop fail ("No matching heap chunks: [_]points_to<&'__vf_func_lft [u8]>(..)").

pub unsafe fn sub<'c>(a: &'c [u8]) -> &'c [u8]
//@ req true;
//@ ens result == a;
{
    a
}

pub unsafe fn find<'h>(hay: &'h [u8], pat: &'h [u8]) -> usize
//@ req [?f](hay as *u8)[..hay.len()] |-> ?bs &*& [?g](pat as *u8)[..pat.len()] |-> ?cs;
//@ ens [f](hay as *u8)[..hay.len()] |-> bs &*& [g](pat as *u8)[..pat.len()] |-> cs;
{
    let mut i = 0;
    //@ let hp = hay;
    //@ let pp = pat;
    loop {
        //@ inv [f](hp as *u8)[..hp.len()] |-> bs &*& [g](pp as *u8)[..pp.len()] |-> cs;
        let slice = sub(hay);
        if slice == sub(pat) {
            //@ assert bs == cs;
            return i;
        }
        i = i + 1;
        if i > 3 { return i; }
    }
}

// The callee's postcondition still holds as specified: the slices are equal only if their bytes are.
pub unsafe fn find_wrong<'h>(hay: &'h [u8], pat: &'h [u8]) -> usize
//@ req [?f](hay as *u8)[..hay.len()] |-> ?bs &*& [?g](pat as *u8)[..pat.len()] |-> ?cs;
//@ ens [f](hay as *u8)[..hay.len()] |-> bs &*& [g](pat as *u8)[..pat.len()] |-> cs;
{
    let mut i = 0;
    //@ let hp = hay;
    //@ let pp = pat;
    loop {
        //@ inv [f](hp as *u8)[..hp.len()] |-> bs &*& [g](pp as *u8)[..pp.len()] |-> cs;
        let slice = sub(hay);
        if slice == sub(pat) {
            //@ assert bs != cs; //~should_fail
            return i;
        }
        i = i + 1;
        if i > 3 { return i; }
    }
}

fn main() {}
