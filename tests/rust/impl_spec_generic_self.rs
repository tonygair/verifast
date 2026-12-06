// Impls of a specified trait fn for generic structs, in a module: the inherited spec is instantiated at the self type with
// its generic arguments, and a direct call uses the impl fn's own (stronger) spec.
// Also: `_` in a ghost generic argument list is the argument that the call has without the list, and `'_` is the lifetime
// that a fn's signature elides.

pub mod m {
    pub unsafe trait S<'a> {
        unsafe fn next(&mut self) -> u8;
        //@ req [?q]lifetime_token('a) &*& *self |-> ?s0;
        //@ ens [q]lifetime_token('a) &*& *self |-> ?s1;

        unsafe fn twice(&mut self) -> u8
        //@ req [?q]lifetime_token('a) &*& *self |-> ?s0;
        //@ ens [q]lifetime_token('a) &*& *self |-> ?s1;
        {
            self.next();
            self.next()
        }
    }

    pub struct G<'a, C> {
        n: u8,
        h: &'a u8,
        c: C,
    }

    unsafe impl<'a, C> S<'a> for G<'a, C> {
        unsafe fn next(&mut self) -> u8
        //@ req [?q]lifetime_token('a) &*& *self |-> ?s0;
        //@ ens [q]lifetime_token('a) &*& *self |-> s0 &*& result == 7;
        {
            7
        }
    }

    unsafe fn call<'a, C>(g: &mut G<'a, C>) -> u8
    //@ req [?q]lifetime_token('a) &*& *g |-> ?s0;
    //@ ens [q]lifetime_token('a) &*& *g |-> s0 &*& result == 7;
    {
        g.next()
    }

    unsafe fn call_wrong<'a>(g: &mut G<'a, bool>) -> u8
    //@ req [?q]lifetime_token('a) &*& *g |-> ?s0;
    //@ ens [q]lifetime_token('a) &*& *g |-> s0 &*& result == 8; //~should_fail
    {
        g.next()
    }

    // The trait's lifetime argument has to be given; the self type and the lifetime of the reference need not.
    unsafe fn call_default<'a, C>(g: &mut G<'a, C>) -> u8
    //@ req [?q]lifetime_token('a) &*& *g |-> ?s0;
    //@ ens [q]lifetime_token('a) &*& *g |-> ?s1;
    {
        g.twice/*@::<_, 'a, _>@*/()
    }

    unsafe fn elided(h: &u8) -> G<'_, bool>
    //@ req [?q]lifetime_token('_);
    //@ ens [q]lifetime_token('_) &*& result.h == h;
    {
        G { n: 0, h, c: true }
    }
}

fn main() {}
