// Approved 2026-12-15 (T1 fix). T1a attack A24: no `unsafe` anywhere. std::array::from_ref (a safe const fn) turns `&S` into a `&[(u8, u8); 1]`
// at offset 0 of the tuple static S. The prototype read the tuple's fields as array elements, with element size 0, and so proved
// `assert false`. With the fix the reference's pointee type is not S's type, so it gets no value and the read is refused.
// Run with -ignore_unwind_paths (the safe fns' thread_token specs are only accepted there, as in the attack).

static S: (u8, u8) = (1, 2);
const C: &[(u8, u8); 1] = std::array::from_ref(&S);

fn control()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = 0u8;
    //@ assert false; //~should_fail
}

fn attack()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = C[0].0; //~should_fail
    //@ assert false;
}
