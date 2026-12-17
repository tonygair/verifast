// SOUNDNESS: VeriFast has the typeid of type parameter T in a variable named T_typeid. A parameter of that name was taken for it. One
// file per declaration, since nothing else is verified after an error in a header.

/*@

pred sz<T>(n: i32) = n == std::mem::size_of::<T>();

lem l<T>(T_typeid: *_) //~should_fail
    req T_typeid == typeid(u8);
    ens sz::<T>(1);
{
    close sz::<T>(1);
}

@*/

unsafe fn boom()
//@ req true;
//@ ens false;
{
    //@ l::<u16>(typeid(u8));
    //@ open sz::<u16>(1);
}

fn main() {}
