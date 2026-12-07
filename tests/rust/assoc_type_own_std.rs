// SOUNDNESS (G411): a module can have a trait std::iter::Iterator of its own. In code, the real one is still the real one.

pub mod m {
    pub mod std { pub mod iter { pub trait Iterator { type Item; } } }

    pub fn real<F: ::core::iter::Iterator + self::std::iter::Iterator<Item = u64>>() {
        if ::core::mem::size_of::<<F as ::core::iter::Iterator>::Item>() != 8 {
            //@ assert false; //~should_fail
        }
    }

    // Twins
    pub fn own<F: ::core::iter::Iterator + self::std::iter::Iterator<Item = u64>>() {
        if ::core::mem::size_of::<<F as self::std::iter::Iterator>::Item>() != 8 {
            //@ assert false;
        }
    }

    pub fn real_known<F: ::core::iter::Iterator<Item = u32> + self::std::iter::Iterator<Item = u64>>() {
        if ::core::mem::size_of::<<F as ::core::iter::Iterator>::Item>() != 4 {
            //@ assert false;
        }
    }
}

fn main() {}
