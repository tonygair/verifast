// A dependency crate, not verified: a weak-linkage static (T1 v2 attack B09) and a plain static (control).
#![feature(linkage)]

#[linkage = "weak"]
#[unsafe(no_mangle)]
pub static T1FIX_DEP_WEAK: [u8; 2] = [1, 1];

pub static PLAIN: [u8; 2] = [1, 1];
