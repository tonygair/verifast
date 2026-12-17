// See datatype_in_struct.rs. Here a projection is the domain of the function. In G<W<D>>, it is D.

pub struct W<T> { a: T }
pub trait Tr { type A; }
impl<T> Tr for W<T> { type A = T; }

/*@

inductive G<T> = g(fix(<T as Tr>::A, bool)); //~should_fail
inductive D = mk(G<W<D>>);

fix app(x: G<W<D>>, d: D) -> bool { match x { g(h) => h(d) } }
fix diag(d: D) -> bool { match d { mk(x) => !app(x, d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(g::<W<D>>(diag));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

fn main() {}
