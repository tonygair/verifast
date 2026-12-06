// verifast_options{ignore_unwind_paths}

// G71 counterpart of impl_self_in_specs.rs: `Self` is substituted with the impl's OWN self type, not some other one.
// W's C bounds its byte, U's does not. In `impl U`, `Self` is U, so `result < 10` does not follow; it would if `Self`
// were wrongly taken to be W.

pub struct W(u8);

/*@
pred <W>.own(t, w) = w.0 < 10;
@*/

pub struct U(u8);

/*@
pred <U>.own(t, u) = true;
@*/

impl W {
    pub fn get(&mut self) -> u8
    //@ req thread_token(?t) &*& *self |-> ?w0 &*& <Self>.own(t, w0);
    //@ ens thread_token(t) &*& *self |-> w0 &*& <Self>.own(t, w0) &*& result < 10;
    {
        //@ open <Self>.own(t, w0);
        let r = self.0;
        //@ close <Self>.own(t, w0);
        r
    }
}

impl U {
    pub fn get(&mut self) -> u8
    //@ req thread_token(?t) &*& *self |-> ?u0 &*& <Self>.own(t, u0);
    //@ ens thread_token(t) &*& *self |-> u0 &*& <Self>.own(t, u0) &*& result < 10; //~ should_fail
    {
        //@ open <Self>.own(t, u0);
        let r = self.0;
        //@ close <Self>.own(t, u0);
        r
    }
}

fn main() {}
