#![allow(coherence_leak_check)]

fn print(n: usize) { println!("{}", n); }

trait Number { fn number() -> usize; }
impl Number for for<'a> fn(&'a u8) { fn number() -> usize { 1 } }
impl Number for fn(&'static u8) { fn number() -> usize { 2 } }

fn view<Output: Number>(p: &mut usize) -> &mut Output {
    print(Output::number());
    unsafe { &mut *(p as *mut usize as *mut Output) }
}

// Another type, that differs only in its lifetimes
fn view__VeriFast_specialized(p: &mut usize) -> &mut for<'a> fn(&'a u8) {
    print(<for<'a> fn(&'a u8)>::number());
    unsafe { &mut *(p as *mut usize as *mut for<'a> fn(&'a u8)) }
}

pub unsafe fn f(p: &mut usize) {
    view__VeriFast_specialized(p);
}

fn main() { unsafe { f(&mut (main as fn() as usize)); } }
