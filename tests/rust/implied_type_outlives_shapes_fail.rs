// From the attack on change A: which signature shapes give the fact. Over-approximation would be unsound; each
// `//~should_fail` line claims a bound that rustc does NOT imply from the signature.

pub struct W<V> { v: V }
pub trait Tr { type Out; }
pub trait Dy<X> {}

// A projection under a reference: `<T as Tr>::Out: 'a` does not imply `T: 'a`.
pub fn proj<'a, T: Tr>(x: &'a T::Out) {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true; //~should_fail
}



// A raw pointer under a reference (rustc does imply T: 'a here; VeriFast gives no fact: under-approximation, fine).
pub fn raw_under_ref<'a, T>(x: &'a *const T) {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true; //~should_fail
}

// Output only: `-> &'a T` does give T: 'a (rustc's implied bounds use inputs and output).
pub fn out_only<'a, T>(x: &'a W<T>) -> &'a T {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true;
    //@ assume(false);
    &x.v
}

// Nested: &'a [&'b T] gives T: 'b and T: 'a, and 'b: 'a.
pub fn nested<'a, 'b, T>(x: &'a [&'b T]) {
    //@ assert lifetime_inclusion('b, lft_of_type::<T>()) == true;
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true;
    //@ assert lifetime_inclusion(lft_of_type::<T>(), 'b) == true; //~should_fail
}


// Static: &'static W<T> gives T: 'static.
pub fn stat<T>(x: &'static W<T>) {
    //@ assert lifetime_inclusion('static, lft_of_type::<T>()) == true;
}

// An inherent method, bound from the impl header's self type.
pub struct H<'b, T> { r: &'b T }
impl<'b, T> H<'b, T> {
    pub fn m<'s>(&'s self) {
        //@ assert lifetime_inclusion('s, lft_of_type::<T>()) == true;
        //@ assert lifetime_inclusion('b, lft_of_type::<T>()) == true; //~should_fail
    }
}


fn main() {}
