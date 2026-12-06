// The trait is in module a, which has a SUBMODULE b. The impl is in the top-level module b. Both have a struct Bad, of
// different sizes. The trait promises size_of::<Self>(). The impl for b::Bad (1 byte) returns the size of a::b::Bad (2).
// This must be REFUSED: if `b::Bad` in the inherited spec resolves from module a, it means a::b::Bad, and is accepted.
pub mod a {
    pub mod b {
        pub struct Bad {
            x: [u8; 2],
        }
    }

    pub unsafe trait S {
        unsafe fn size() -> usize;
        //@ req true;
        //@ ens result == std::mem::size_of::<Self>(); //~should_fail
    }

    pub unsafe fn generic<T: S>() -> usize
    //@ req true;
    //@ ens result == std::mem::size_of::<T>();
    {
        T::size()
    }
}

pub mod b {
    pub struct Bad {
        x: u8,
    }

    unsafe impl crate::a::S for Bad {
        unsafe fn size() -> usize
        //@ req true;
        //@ ens result == std::mem::size_of::<a::b::Bad>();
        {
            std::mem::size_of::<crate::a::b::Bad>()
        }
    }
}

fn main() {}
