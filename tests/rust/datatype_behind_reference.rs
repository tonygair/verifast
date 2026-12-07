// See datatype_behind_pointer.rs. Here the type is a reference, and the associated type is in a datatype G, so that D only has `&F` as a type argument of G.

pub trait Tr { type A; }
impl<'a, T> Tr for &'a T { type A = T; }

/*@

inductive G<T> = n(i32) | g(<T as Tr>::A);
inductive F = pk(fix(D, bool));
inductive D = other | mk(G<&'static F>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(h) => h(d) } }
fix app1(x: G<&'static F>, d: D) -> bool { match x { n(k) => true, g(f) => app(f, d) } }
fix diag(d: D) -> bool { match d { other => true, mk(x) => !app1(x, d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(g::<&'static F>(pk(diag)));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

fn main() {}
