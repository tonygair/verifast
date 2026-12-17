// See datatype_in_struct.rs. Here the function is in a tuple.

/*@

inductive F = pk(fix(D, bool));
inductive D = mk((F, u8)); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(g) => g(d) } }
fix diag(d: D) -> bool { match d { mk(s) => !app(s.0, d) } }

lem cantor()
    req true;
    ens false;
{
    let s = std_tuple_2_::<F, u8> { 0: pk(diag), 1: 0 };
    assert diag(mk(s)) == !diag(mk(s));
    if diag(mk(s)) {} else {}
}

@*/

fn main() {}
