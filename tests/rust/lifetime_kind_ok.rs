// See lifetime_kind_struct.rs. Lifetimes for lifetime parameters, and types for type parameters, written or inferred.

pub struct R<'a, T> { r: &'a T }

/*@

inductive Lft<'a> = lft(fix(R<'a, u8>, bool));
inductive Both<'a, T> = both(Lft<'a>, R<'a, T>) | static_(R<'static, u8>);

fix id<'a>(x: Lft<'a>) -> Lft<'a> { x }
fix id_static(x: Lft<'static>) -> Lft<'static> { id(x) }
fix yes<'a>(x: R<'a, u8>) -> bool { true }
fix lft_only<'a>() -> bool { true }
fix get<'a, T>(x: Both<'a, T>, y: Lft<'a>) -> Lft<'a> { match x { both(l, r) => l, static_(l) => y } }

pred p<'a, T>(x: Lft<'a>) = true;
pred_ctor q<'a>(x: u8)() = true;

lem written<'a, T>(x: Lft<'a>)
    req p::<'a, T>(x);
    ens p::<'a, T>(id::<'a>(x));
{
    open p::<'a, T>(x);
    assert id::<'a>(x) == x;
    close p::<'a, T>(x);
    close q::<'a>(1)();
    open q::<'a>(1)();
}

lem inferred<'a, T>(x: Lft<'a>, r: R<'a, T>)
    req p::<'a, T>(x);
    ens p::<'a, T>(x);
{
    written(x);
    assert id(x) == x;
    assert get(both(x, r), x) == x;
    match both(x, r) { both(l, r1) => {} static_(l) => {} }
}

@*/

fn main() {}
