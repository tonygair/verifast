// See datatype_behind_pointer.rs. Here the associated type is in a Rust enum.

pub trait Tr { type A; }
impl<T> Tr for *mut T { type A = T; }
pub enum E<T: Tr> { N(i32), I(T::A) }

/*@

inductive F = pk(fix(D, bool));
inductive D = other | mk(E<*F>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(h) => h(d) } }
fix app1(x: E<*F>, d: D) -> bool { match x { E::N(k) => true, E::I(f) => app(f, d) } }
fix diag(d: D) -> bool { match d { other => true, mk(x) => !app1(x, d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(E::I::<*F>(pk(diag)));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

// Without a use in a fn, VeriFast doesn't see the enum.
fn use_enum(_x: *const E<*mut u8>)
//@ req true;
//@ ens true;
{}

fn main() {}
