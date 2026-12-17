// A datatype cannot have a function from `any` in a type argument of a struct (G385). If D could be cast to `any`, then `any` would contain all functions from
// `any` to bool, so the cast would have no inverse (`cantor`), although it is injective. For the check at the cast itself, see any_in_struct_option.rs.

struct S<T> { a: T }

/*@

inductive P = p(fix(any, bool));
inductive D = mk(S<P>) | other; //~should_fail

fix app(x: P, a: any) -> bool { match x { p(h) => h(a) } }
fix app1(d: D, a: any) -> bool { match d { mk(s) => app(s.a, a), other => false } }

fix up(a: any) -> any { a }
fix diag(undo: fix(any, D), a: any) -> bool { !app1(undo(a), a) }

lem cantor(undo: fix(any, D))
    req undo(up(mk(S::<P> { a: p((diag)(undo)) }))) == mk(S::<P> { a: p((diag)(undo)) });
    ens false;
{
    let d = mk(S::<P> { a: p((diag)(undo)) });
    assert diag(undo, up(d)) == !diag(undo, up(d));
    if diag(undo, up(d)) {} else {}
}

@*/

fn main() {}
