#![allow(unexpected_cfgs, unused)]
fn print(n: usize) { println!("{}", n); }

unsafe fn view<'a, T, Output: ?Sized>(p: *mut Output) -> &'a mut Output {
    print(std::mem::size_of::<T>());
    unsafe { &mut *p }
}

pub unsafe fn f<T>(p: *mut [u16], q: *mut [u8], a: *mut [u16; 4], t: *mut [T]) {
    unsafe {
        print(std::mem::size_of_val(view::<u16, [u16]>(p)));
        view::<T, [T]>(t);
        view::<u8, [u16]>(p);
    }
}

fn main() { unsafe { f(&mut [0u16; 4], &mut [0u8; 4], &mut [0u16; 4], &mut [0u32; 4]) } }
