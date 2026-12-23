// A ghost command written right after a statement that `#[cfg]` removes (before a closing brace) is in kept code. Its
// ghost-tail tag would make it part of the removed statement, so it would be removed too, silently: refused (before,
// `assert false` here passed). Other shapes: cfg_removed/after_*.rs. See cfg_removed_ghost.rs.

fn main() {
    #[cfg(kani)] { let _y = 1; }
    /*@ assert false; @*/ //~should_fail
}
