// See cfg_removed_ghost_after_refused.rs: two ghost commands after the removed block (both would be removed).
fn main() {
    #[cfg(kani)] { let _y = 1; } //@ assert false;
    /*@ assert false; @*/ //~should_fail
}
