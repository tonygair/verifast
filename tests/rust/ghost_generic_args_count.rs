// As ghost_generic_args.rs; the number of arguments is wrong.

unsafe fn sz<B>() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<B>();
{
    std::mem::size_of::<B>()
}

unsafe fn too_many()
//@ req true;
//@ ens true;
{
    sz::<u8>/*@::<u8, u8>@*/(); //~should_fail
}

fn main() {}
