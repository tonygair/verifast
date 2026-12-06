// Control for impl_spec_shadowed_module.rs: the honest impl, which returns its own size. It should be accepted.
pub mod a {
    pub mod b {
        pub struct Bad {
            x: [u8; 2],
        }
    }

    pub unsafe trait S {
        unsafe fn size() -> usize;
        //@ req true;
        //@ ens result == std::mem::size_of::<Self>();
    }
}

pub mod b {
    pub struct Bad {
        x: u8,
    }

    unsafe impl crate::a::S for Bad {
        unsafe fn size() -> usize
        //@ req true;
        //@ ens result == std::mem::size_of::<Bad>();
        {
            std::mem::size_of::<Bad>()
        }
    }
}

fn main() {}
