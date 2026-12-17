// As initializer_unsafe.rs, for an associated constant.

unsafe fn evil()
//@ req false;
//@ ens true;
{
    *(8 as *mut u8) = 1;
}

pub struct A;

impl A {
    pub const F: fn() = unsafe { std::mem::transmute(evil as unsafe fn()) }; //~should_fail
}

fn main() {}
