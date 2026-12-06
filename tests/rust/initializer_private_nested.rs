// SOUNDNESS (G252). As initializer_private.rs, with a tuple struct with a pub(crate) field, in a module and inside an enum, and a static.
#![crate_type = "lib"]

pub mod m {
    pub struct Q(pub(crate) i32);
}

pub enum E { A(m::Q), B }

pub static S: E = E::A(m::Q(0)); //~should_fail
