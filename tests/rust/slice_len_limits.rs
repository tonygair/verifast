// `produce_limits(x.len())` for a program variable x (G125)

unsafe fn len_bound<'a>(s: &'a [u8])
//@ req true;
//@ ens 0 <= s.len() &*& s.len() <= usize::MAX;
{
    //@ produce_limits(s.len());
}

unsafe fn too_much<'a>(s: &'a [u8])
//@ req true;
//@ ens s.len() <= 1000; //~should_fail
{
    //@ produce_limits(s.len());
}

/*@

// Not for ghost values: ghost code can make a slice pointer with any length
lem ghost_len(l: *[u8])
    req true;
    ens 0 <= l.len();
{
    produce_limits(l.len()); //~should_fail
}

@*/

fn main() {}
