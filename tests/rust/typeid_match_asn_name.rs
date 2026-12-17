// As typeid_pattern_name.rs, for the variables of a match in a predicate.

/*@

pred sz<T>(o: option<*_>, n: i32) = match o { none => true, some(T_typeid) => n == std::mem::size_of::<T>() }; //~should_fail

@*/

fn main() {}
