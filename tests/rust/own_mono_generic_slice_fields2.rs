// Two type parameters, and fields in the other order than the parameters.
pub struct G<'a, T, U> { us: &'a [U], ts: &'a [T] }

/*@

pred<'a, T, U> <G<'a, T, U>>.own(t, v) = v.us.len() == 1 &*& v.ts.len() == 2;

lem G_own_mono<'a0, 'a1, T0, T1, U0, U1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<U0>() &*& type_interp::<U1>() &*& G_own::<'a0, T0, U0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<U0, U1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<U0>() &*& type_interp::<U1>() &*& G_own::<'a1, T1, U1>(t, G::<'a1, T1, U1> { us: v.us as *[U1], ts: v.ts as *[T1] });
{
    open G_own::<'a0, T0, U0>(t, v);
    close G_own::<'a1, T1, U1>(t, G::<'a1, T1, U1> { us: v.us as *[U1], ts: v.ts as *[T1] });
}

lem keeps_lens<'a0, 'a1, T0, T1, U0, U1>(v: G<'a0, T0, U0>)
    req true;
    ens upcast::<G<'a0, T0, U0>, G<'a1, T1, U1>>(v).us.len() == v.us.len() &*& upcast::<G<'a0, T0, U0>, G<'a1, T1, U1>>(v).ts.len() == v.ts.len();
{
    G_upcast::<'a0, 'a1, T0, T1, U0, U1>(v);
}

lem swapped_lens<'a0, 'a1, T0, T1, U0, U1>(v: G<'a0, T0, U0>)
    req true;
    ens upcast::<G<'a0, T0, U0>, G<'a1, T1, U1>>(v).us.len() == v.ts.len(); //~should_fail
{
    G_upcast::<'a0, 'a1, T0, T1, U0, U1>(v);
}

lem consistent<'a0, 'a1, T0, T1, U0, U1>(v: G<'a0, T0, U0>)
    req true;
    ens false; //~should_fail
{
    G_upcast::<'a0, 'a1, T0, T1, U0, U1>(v);
    G_upcast::<'a0, 'a0, T0, T0, U0, U0>(v);
}

@*/

fn main() {}
