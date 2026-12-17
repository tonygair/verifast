// MIR erases the lifetime arguments of a call. VeriFast used to instantiate them as 'static before it
// looked at the arguments, so a method of S<'a> called on the caller's S<'a> required S<'static> chunks.
// The lifetime arguments are now resolved from the argument types first.

struct S<'a> {
    r: (&'a u8,),
    n: usize,
}

impl<'a> S<'a> {
    unsafe fn step(&mut self) -> usize
    //@ req (*self).n |-> ?n &*& n < 100;
    //@ ens (*self).n |-> n + 1 &*& result == n;
    {
        let k = self.n;
        self.n = k + 1;
        k
    }

    unsafe fn twice(&mut self) -> usize
    //@ req (*self).n |-> ?n &*& n < 50;
    //@ ens (*self).n |-> n + 2 &*& result == n + 1;
    {
        self.step();
        self.step()
    }

    unsafe fn twice_bad(&mut self) -> usize
    //@ req (*self).n |-> ?n &*& n < 50;
    //@ ens (*self).n |-> n + 2 &*& result == n; //~should_fail
    {
        self.step();
        self.step()
    }

    unsafe fn with_token(&mut self) -> usize
    //@ req [?q]lifetime_token('a) &*& (*self).n |-> ?n;
    //@ ens [q]lifetime_token('a) &*& (*self).n |-> n &*& result == n;
    {
        self.n
    }

    unsafe fn call_with_token(&mut self) -> usize
    //@ req [?q]lifetime_token('a) &*& (*self).n |-> ?n;
    //@ ens [q]lifetime_token('a) &*& (*self).n |-> n &*& result == n;
    {
        self.with_token()
    }
}

// The erased lifetime is the argument's, not an arbitrary one: a token for another lifetime does not do.
unsafe fn other_token<'a, 'b>(s: &mut S<'a>) -> usize
//@ req [?q]lifetime_token('b) &*& (*s).n |-> ?n;
//@ ens [q]lifetime_token('b) &*& (*s).n |-> n;
{
    s.with_token() //~should_fail
}

fn main() {}
