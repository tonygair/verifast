// SOUNDNESS: as prelude_fn.rs, with prelude.rsspec's std_transmute_u32_to_char_ (`ens result == x as char`). Linked to a fn of
// this program that returns 'z', f "proved" `result == 'a'`, and main printed z. (Under -skip_specless_fns: the #[no_mangle] fn is
// specless and skipped.)
mod imp {
    #[unsafe(no_mangle)]
    pub fn std_transmute_u32_to_char_(_x: u32) -> char {
        'z'
    }
}

unsafe extern "Rust" {
    fn std_transmute_u32_to_char_(x: u32) -> char;
}

unsafe fn f() -> char
//@ req true;
//@ ens result == 'a';
{
    unsafe { std_transmute_u32_to_char_(97) } //~should_fail
}

fn main() {
    let c = unsafe { f() };
    println!("{}", c);
}
