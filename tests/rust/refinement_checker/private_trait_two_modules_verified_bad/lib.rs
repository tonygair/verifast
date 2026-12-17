// Two modules use one file, so one text makes two traits. The fn of one of them is used as a value, so neither may become unsafe.
#[path = "tr.rs"] mod m1;
#[path = "tr.rs"] mod m2;
impl m1::Helper for u8 { unsafe fn helper() {} }
pub const N: usize = std::mem::size_of_val(&<u8 as m1::Helper>::helper);
