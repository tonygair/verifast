// lifetime_kind_struct.rs as a whole program, which writes to freed memory.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

struct S<T> { a: T }

/*@

inductive G<'a> = g(fix(S<'a>, bool)); //~should_fail
inductive D = other | mk(G<D>);

fix app(x: G<D>, s: S<D>) -> bool { match x { g(h) => h(s) } }
fix app1(d: D, s: S<D>) -> bool { match d { other => false, mk(x) => app(x, s) } }
fix diag(s: S<D>) -> bool { !app1(s.a, s) }

lem conjure(p: *u8)
    req true;
    ens *p |-> ?v;
{
    let s = S::<D> { a: mk(g::<D>(diag)) };
    assert diag(s) == !diag(s);
    if diag(s) {} else {}
}

@*/

fn main() {
    unsafe {
        let layout = Layout::new::<u8>();
        let p = alloc(layout);
        if p.is_null() {
            handle_alloc_error(layout);
        }
        dealloc(p, layout);
        //@ conjure(p);
        p.write(1);
        //@ leak *p |-> _;
    }
}
