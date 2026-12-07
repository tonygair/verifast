// See datatype_in_struct.rs. A pointer doesn't contain its target, but the target can be an associated type of the pointer type: W<*F> contains an F.

pub trait Tr { type A; }
impl<T> Tr for *mut T { type A = T; }
pub struct W<T: Tr> { a: T::A }

/*@

inductive F = pk(fix(D, bool));
inductive D = other | mk(W<*F>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(h) => h(d) } }
fix diag(d: D) -> bool { match d { other => true, mk(x) => !app(x.a, d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(W::<*F> { a: pk(diag) });
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

fn main() {}
