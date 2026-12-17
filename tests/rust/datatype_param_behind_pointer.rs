// See datatype_behind_pointer.rs. Here the type parameter T is behind the pointer, and G has a function from T.

pub trait Tr { type A; }
impl<T> Tr for *mut T { type A = T; }
pub struct W<T: Tr> { a: T::A }

/*@

inductive G<T> = g(fix(W<*T>, bool)); //~should_fail
inductive D = other | mk(G<D>);

fix app(x: G<D>, d: D) -> bool { match x { g(h) => h(W::<*D> { a: d }) } }
fix of_w(f: fix(D, bool), w: W<*D>) -> bool { f(w.a) }
fix diag(d: D) -> bool { match d { other => true, mk(x) => !app(x, d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(g::<D>((of_w)(diag)));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

fn main() {}
