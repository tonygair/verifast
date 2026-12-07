// Redux used to name the term for a sum after its printed form, whose size can be exponential. With 6 elements instead of 20, this took 8 GB.

pub struct Big { size: usize, base: [u64; 20] }

impl Big {
    pub unsafe fn from_small(v: u64) -> Big
    //@ req true;
    //@ ens result.size == 1;
    {
        let mut base = [0; 20];
        base[0] = v;
        Big { size: 1, base }
    }
}

fn main() {}
