// SOUNDNESS (G248): as fn_module.rs, with the bounds check of an index expression.
mod m {
    pub unsafe fn ptr_len<T>(x: T) -> usize
    //@ req true;
    //@ ens false;
    {
        loop {
            //@ inv true;
        }
    }

    pub unsafe fn f(s: *const [u8; 3]) -> u8
    //@ req true;
    //@ ens false;
    {
        let t: *const [u8] = s;
        (*t)[1] //~should_fail
    }
}

fn main() {}
