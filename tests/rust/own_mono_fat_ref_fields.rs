// verifast_options{ignore_unwind_paths}

// The generated variance obligation `S_own_mono` keeps the length of `&str`, `&[T]`, `*const str` and
// `*const [T]` fields (T without type parameters), so an invariant that mentions it can be proved covariant.
// (`&str` and raw pointer fields take the same path, but their points-to assertions are not yet supported.)

pub struct Two<'a> {
    bs: &'a [u8],
    s: &'a [bool],
}

/*@

pred<'a> <Two<'a>>.own(t, v) = v.bs.len() == v.s.len();

lem Two_own_mono<'a0, 'a1>()
    req Two_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Two_own::<'a1>(t, Two::<'a1> { bs: v.bs, s: v.s });
{
    open Two_own::<'a0>(t, v);
    close Two_own::<'a1>(t, Two::<'a1> { bs: v.bs, s: v.s });
}

lem Two_upcast_keeps_fields<'a0, 'a1>(v: Two<'a0>)
    req true;
    ens upcast::<Two<'a0>, Two<'a1>>(v).bs.len() == v.bs.len() &*& upcast::<Two<'a0>, Two<'a1>>(v).s.len() == v.s.len();
{
    Two_upcast::<'a0, 'a1>(v);
}

lem Two_upcast_wrong_len<'a0, 'a1>(v: Two<'a0>)
    req true;
    ens upcast::<Two<'a0>, Two<'a1>>(v).bs.len() == v.bs.len() + 1; //~should_fail
{
    Two_upcast::<'a0, 'a1>(v);
}

@*/

// An invariant that is not covariant still cannot be proved covariant.
pub struct Pinned<'a> {
    bs: &'a [u8],
}

/*@

pred<'a> <Pinned<'a>>.own(t, v) = v.bs.len() == 3 &*& lifetime_inclusion('static, 'a) == true;

lem Pinned_own_mono<'a0, 'a1>()
    req Pinned_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Pinned_own::<'a1>(t, Pinned::<'a1> { bs: v.bs });
{
    open Pinned_own::<'a0>(t, v);
    close Pinned_own::<'a1>(t, Pinned::<'a1> { bs: v.bs }); //~should_fail
}

@*/

fn main() {}
