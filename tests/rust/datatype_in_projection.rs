// See datatype_in_struct.rs. Here the function is in a type argument of G<W<F>>, whose projection <W<F> as Tr>::A is F.

pub struct W<T> { a: T }
pub trait Tr { type A; }
impl<T> Tr for W<T> { type A = T; }

/*@

inductive G<T> = n(i32) | g(<T as Tr>::A);
inductive F = pk(fix(D, bool));
inductive D = mk(G<W<F>>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(h) => h(d) } }
fix neg(x: G<W<F>>, d: D) -> bool { match x { n(i) => true, g(f) => !app(f, d) } }
fix diag(d: D) -> bool { match d { mk(x) => neg(x, d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(g::<W<F>>(pk(diag)));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

fn main() {}
