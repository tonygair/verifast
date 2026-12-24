// More forms of a reference that outlives its local (see local_outlives.rs): a block with a value, a labelled block left by
// `break`, a match arm. Each `//~should_fail` must be refused at that line, for the local's memory missing at its StorageDead.
#![allow(dead_code, unused_mut, unused_assignments, unused_variables, unused_labels)]

// The block's value is the reference.
unsafe fn block_value() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let r: &u8 = {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        &*(&raw const s)
    };
    let v = *r; //~should_fail
    //@ end_ref_readonly(r);
    v
}

// A labelled block, left by `break` with the reference.
unsafe fn labelled_break() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    #[allow(unreachable_code)]
    let r: &u8 = 'b: {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        break 'b &*(&raw const s);
    };
    let v = *r; //~should_fail
    //@ end_ref_readonly(r);
    v
}

// The local is a binding of a match arm.
unsafe fn match_arm(o: Option<u8>) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let r: &u8;
    match o {
        Some(x) => {
            //@ let xp = precreate_ref(&x);
            //@ init_ref_readonly(xp, 1/2);
            r = &*(&raw const x);
        }
        None => { return 0; }
    }
    let v = *r; //~should_fail
    //@ end_ref_readonly(r);
    v
}

// Must pass: the same block value, ended by ghost code just after the block.
unsafe fn block_value_ok() -> u8
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    let v: u8 = {
        let s = 7u8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        let r = &*(&raw const s);
        let w = *r;
        //@ end_ref_readonly(sp);
        w
    };
    v
}

fn main() {}
