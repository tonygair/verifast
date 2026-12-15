// Approved 2026-12-15 (T1a link attributes). A static whose symbol the linker or loader can bind to another definition gets no value: with weak
// linkage, a strong definition of the same symbol elsewhere wins at link time, so the memory read at run time need not hold the
// initializer (T1 v2 attack B05: VeriFast proved `result == 1`, the linked program returned 2). Also for an exported or unmangled
// symbol and for a static in its own section. Each `//~should_fail` line must be refused at the read. A plain static still gets
// its value (control). Run with -skip_specless_fns (the statics with their own symbols are reported as not verified).
#![feature(linkage)]

#[linkage = "weak"]
#[unsafe(no_mangle)]
pub static T1FIX_WEAK: [u8; 2] = [1, 1];

#[unsafe(no_mangle)]
pub static T1FIX_NO_MANGLE: [u8; 2] = [1, 1];

#[unsafe(export_name = "t1fix_exported")]
pub static EXPORTED: [u8; 2] = [1, 1];

#[unsafe(link_section = "__DATA,__t1fix")]
pub static IN_SECTION: [u8; 2] = [1, 1];

static PLAIN: [u8; 2] = [1, 1];

unsafe fn b05_weak() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    T1FIX_WEAK[0] //~should_fail
}

unsafe fn no_mangle() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    T1FIX_NO_MANGLE[0] //~should_fail
}

unsafe fn export_name() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    EXPORTED[0] //~should_fail
}

unsafe fn link_section() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    IN_SECTION[0] //~should_fail
}

unsafe fn plain() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    PLAIN[0]
}

unsafe fn plain_false() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 2; //~should_fail
{
    PLAIN[0]
}
