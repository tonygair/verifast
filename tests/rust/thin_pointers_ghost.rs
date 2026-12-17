// SOUNDNESS (G392). A Rust pointer to a Sized type has no metadata. But ghost code can use a slice pointer as a `*_`, and that as a `*u8`, without a cast. So for the
// pointers of ghost code it isn't known. Otherwise all slices would have the same length.

pub struct St { f: *const u8 }

/*@

fix to_u8(p: *_) -> *u8 { p }
inductive box_u8 = box_u8(*u8);
pred u8_ptr(p: *u8) = true;

lem thin(p: *_)
    req true;
    ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{}

lem thin_u8(p: *u8)
    req true;
    ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{}

lem thin_ref<'a>(p: &'a u8)
    req true;
    ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{}

lem thin_result(p: *_) -> *u8
    req true;
    ens (result as pointer).metadata == pointer_metadata_none; //~should_fail
{ return p; }

lem thin_pred_arg()
    req u8_ptr(?p);
    ens u8_ptr(p) &*& (p as pointer).metadata == pointer_metadata_none; //~should_fail
{}

lem thin_in_list(p: *[u8])
    req true;
    ens true;
{
    let l = cons::<*_>(p, nil);
    match l {
        nil => {}
        cons(h, t) => {
            let q = to_u8(h);
            assert (q as pointer).metadata == pointer_metadata_none; //~should_fail
        }
    }
}

lem thin_in_datatype(b: box_u8)
    req true;
    ens true;
{
    match b {
        box_u8(p) => {
            assert (p as pointer).metadata == pointer_metadata_none; //~should_fail
        }
    }
}

// Honest uses: a cast from a slice pointer drops the metadata, and what is in memory is the value of real code.

lem ok_cast(p: *[u8])
    req true;
    ens (p as *u8 as pointer).metadata == pointer_metadata_none;
{}

lem ok_in_memory(p: *St)
    req (*p).f |-> ?v;
    ens (*p).f |-> v &*& (v as pointer).metadata == pointer_metadata_none;
{}

@*/

fn lens(p: *const [u8], q: *const [u8])
//@ req true;
//@ ens true;
{
    let m = p.len();
    let n = q.len();
    if m != n {
        //@ let p1 = to_u8(p);
        //@ let q1 = to_u8(q);
        //@ assert (p1 as pointer).metadata == (q1 as pointer).metadata; //~should_fail
        unsafe { std::hint::unreachable_unchecked() }
    }
}

fn ghost_in_loop(p: *const [u8])
//@ req true;
//@ ens true;
{
    //@ let q = to_u8(p);
    let mut i = 0u8;
    while i < 3 {
        //@ inv true;
        //@ assert (q as pointer).metadata == pointer_metadata_none; //~should_fail
        i = 5;
        //@ q = to_u8(p);
    }
}

fn ok_real(p: *const u8, q: *const [u8])
//@ req true;
//@ ens true;
{
    //@ assert (p as pointer).metadata == pointer_metadata_none;
    let r = q as *const u8;
    //@ assert (r as pointer).metadata == pointer_metadata_none;
}

// The address of a local variable is a real pointer too.
fn ok_locals(p: *const u8)
//@ req true;
//@ ens true;
{
    let s = St { f: p };
    let ps = &raw const s;
    //@ assert (ps as pointer).metadata == pointer_metadata_none;
    let a = [1u8, 2];
    let pa = &raw const a;
    //@ assert (pa as pointer).metadata == pointer_metadata_none;
}

fn main() {}
