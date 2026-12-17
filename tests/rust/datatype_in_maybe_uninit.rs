// See datatype_in_struct.rs. Here the struct is one of the library, whose fields VeriFast doesn't know.

/*@

inductive F = pk(fix(D, bool));
inductive D = mk(std::mem::MaybeUninit<F>); //~should_fail

fix app1(f: F, d: D) -> bool { match f { pk(g) => g(d) } }
fix app(f: option<F>, d: D) -> bool { match f { none => false, some(g) => app1(g, d) } }
fix diag(d: D) -> bool { match d { mk(m) => !app(std::mem::MaybeUninit::inner(m), d) } }

lem cantor()
    req true;
    ens false;
{
    let d = mk(std::mem::MaybeUninit::new::<F>(pk(diag)));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

fn main() {}
