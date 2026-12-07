// No `use` at all: a type in an unused alias-free annotation names the crate, which links it.
pub fn f() -> u8 {
    let _x: Option<*const alloc7::A> = None::<_>;
    1
}
