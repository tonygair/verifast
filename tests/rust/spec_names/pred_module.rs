// SOUNDNESS (G229). The same from a module: the name is looked up as an absolute name first.
mod m {
    //@ pred lifetime_token(k: lifetime_t;) = true; //~should_fail
}
fn main() {}
