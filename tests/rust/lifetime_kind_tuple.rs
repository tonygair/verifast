// See lifetime_kind_struct.rs. Here a tuple takes the place of the struct.

/*@

inductive G<'a> = g(fix(('a, u8), bool)); //~should_fail
inductive D = other | mk(G<D>);

fix app(x: G<D>, s: (D, u8)) -> bool { match x { g(h) => h(s) } }
fix app1(d: D, s: (D, u8)) -> bool { match d { other => false, mk(x) => app(x, s) } }
fix diag(s: (D, u8)) -> bool { !app1(s.0, s) }

lem cantor()
    req true;
    ens false;
{
    let s = std_tuple_2_::<D, u8> { 0: mk(g::<D>(diag)), 1: 0 };
    assert diag(s) == !diag(s);
    if diag(s) {} else {}
}

@*/

fn main() {}
