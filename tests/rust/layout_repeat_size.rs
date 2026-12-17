// Layout::repeat does not include padding after the last element (G309): for size 5, alignment 4 and n = 3, the stride is 8 and the size 21.
use std::alloc::Layout;
//@ use std::alloc::Layout;

unsafe fn padded_size(l: Layout)
//@ req l.size() == 5 &*& l.align() == 4;
//@ ens true;
{
    match l.repeat(3) {
        Ok(r) => {
            let stride = r.1;
            let r0 = r.0;
            let s = r0.size();
            if stride == 8 {
                //@ assert s == 24; //~should_fail
            }
        }
        Err(_e) => {}
    }
}

unsafe fn real_size(l: Layout)
//@ req l.size() == 5 &*& l.align() == 4;
//@ ens true;
{
    match l.repeat(3) {
        Ok(r) => {
            let stride = r.1;
            let r0 = r.0;
            let s = r0.size();
            if stride == 8 {
                //@ assert s == 21;
            }
        }
        Err(_e) => {}
    }
}

unsafe fn zero_times(l: Layout)
//@ req true;
//@ ens true;
{
    match l.repeat(0) {
        Ok(r) => {
            let r0 = r.0;
            let s = r0.size();
            //@ assert s == 0;
        }
        Err(_e) => {}
    }
}

/*@

lem padded_size_lemma(l: Layout)
    req l.size() == 5 &*& l.align() == 4 &*& l.repeat(3) == some(pair(?r, 8));
    ens true;
{
    std::alloc::Layout_repeat_some(l, 3);
    assert r.size() == 24; //~should_fail
}

lem real_size_lemma(l: Layout)
    req l.size() == 5 &*& l.align() == 4 &*& l.repeat(3) == some(pair(?r, 8));
    ens r.size() == 21;
{
    std::alloc::Layout_repeat_some(l, 3);
}

@*/

fn main() {}
