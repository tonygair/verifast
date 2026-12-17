// As typeid_pattern_name.rs, for the variables of a match in a fixpoint function.

/*@

fix sz<T>(o: option<*_>) -> i32 { match o { none => 0, some(T_typeid) => std::mem::size_of::<T>() } } //~should_fail

@*/

fn main() {}
