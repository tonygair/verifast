// Nor can a program define what it means to own such a closure (G231).
/*@

pred<Id, Args> <std_opaque_closure_<Id, Args>>.own(t, v) = true; //~should_fail

@*/

fn main() {}
