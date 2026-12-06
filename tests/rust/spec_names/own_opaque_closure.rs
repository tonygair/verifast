// Nor can a program define what it means to own such a closure (G231).
/*@

pred<Id> <std_opaque_closure_<Id>>.own(t, v) = true; //~should_fail

@*/

fn main() {}
