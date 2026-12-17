// SOUNDNESS (G225): writing an array expression without elements needs an aligned address too, though it writes no bytes.

unsafe fn write(p: *mut [u64; 0])
//@ req true;
//@ ens true;
{
    *p = []; //~should_fail
}

unsafe fn write_repeat(p: *mut [u64; 0])
//@ req true;
//@ ens true;
{
    *p = [5; 0]; //~should_fail
}

unsafe fn aligned(p: *mut [u64; 0])
//@ req p as usize % std::mem::align_of::<u64>() == 0;
//@ ens true;
{
    *p = [];
    *p = [5; 0];
}

unsafe fn local() -> [u64; 0]
//@ req true;
//@ ens true;
{
    let mut a: [u64; 0] = [];
    a = [5; 0];
    a
}

unsafe fn local_in_loop()
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv 0 <= i &*& i <= 2;
        if i == 2 {
            break;
        }
        let a: [u64; 0] = [];
        i += 1;
    }
}

fn main() {}
