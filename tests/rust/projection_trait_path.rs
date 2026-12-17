// In ghost code inside a module, the trait of a projection type is resolved like other paths: relative to the
// current module (and its imports), so `<T as AtomicPrimitive>::Storage` names sync::atomic::AtomicPrimitive.

mod sync {
    pub mod atomic {
        pub unsafe trait AtomicPrimitive: Sized + Copy {
            type Storage;
        }

        unsafe impl AtomicPrimitive for u8 {
            type Storage = u8;
        }

        pub struct Atomic<T: AtomicPrimitive> {
            v: T::Storage,
        }

        /*@

        fix storage_of<T>(a: Atomic<T>) -> <T as AtomicPrimitive>::Storage { a.v }

        fix storage_of_full<T>(a: Atomic<T>) -> <T as sync::atomic::AtomicPrimitive>::Storage { a.v }

        // An unknown trait is not resolved to another one.
        fix storage_of_unknown<T>(a: Atomic<T>) -> <T as NoSuchTrait>::Storage { a.v } //~should_fail

        @*/
    }
}

fn main() {}
