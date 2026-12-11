#![allow(coherence_leak_check)]

fn print(n: usize) { println!("{}", n); }

trait Number { fn number() -> usize; }
impl Number for for<'a> fn(&'a u8) { fn number() -> usize { 1 } }
impl Number for fn(&'static u8) { fn number() -> usize { 2 } }

fn view<Output: Number>(p: &mut usize) -> &mut Output {
    print(Output::number());
    unsafe { &mut *(p as *mut usize as *mut Output) }
}

pub unsafe fn f(p: &mut usize) {
    view::<fn(&'static u8)>(p);
}

fn main() { unsafe { f(&mut (main as fn() as usize)); } }
