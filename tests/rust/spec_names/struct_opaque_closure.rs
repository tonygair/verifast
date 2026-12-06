// The type of closures that are not verified is opaque, so a program cannot define it (G248, G231).
struct std_opaque_closure_<Id> { //~should_fail
    x: Id,
}

fn main() {}
