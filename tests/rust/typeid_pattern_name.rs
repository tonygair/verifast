// A pattern variable in the body of a predicate with a type parameter T may not be named T_typeid: it was taken for the typeid of T, so
// that the predicate did not mean what it says (sz::<u16>(1) could be closed). See also typeid_param_name.rs.

/*@

pred got(t: *_) = true;

pred sz<T>(n: i32) = got(?T_typeid) &*& T_typeid == typeid(u8) &*& n == std::mem::size_of::<T>(); //~should_fail

@*/

fn main() {}
