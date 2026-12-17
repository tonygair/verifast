// A lifetime is not a type: a lifetime parameter cannot be given a type, and a type parameter cannot be given a lifetime (G385). The check that a datatype
// doesn't contain a function from itself (datatype_in_struct.rs) lets lifetime parameters through, since a lifetime has no values. So if 'a could become D,
// `false` would follow. These are type checking errors, which end the checking of the whole file; hence the separate files lifetime_kind_*.rs. For the
// errors in calls and ghost commands, see lifetime_kind_calls.rs. For what is accepted, see Lft in datatype_in_struct_ok.rs, and lifetime_kind_ok.rs.

struct S<T> { a: T }

/*@

inductive G<'a> = g(fix(S<'a>, bool)); //~should_fail
inductive D = other | mk(G<D>);

fix app(x: G<D>, s: S<D>) -> bool { match x { g(h) => h(s) } }
fix app1(d: D, s: S<D>) -> bool { match d { other => false, mk(x) => app(x, s) } }
fix diag(s: S<D>) -> bool { !app1(s.a, s) }

lem cantor()
    req true;
    ens false;
{
    let s = S::<D> { a: mk(g::<D>(diag)) };
    assert diag(s) == !diag(s);
    if diag(s) {} else {}
}

@*/

fn main() {}
