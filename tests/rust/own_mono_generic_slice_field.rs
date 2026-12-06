// verifast_options{ignore_unwind_paths}

// As own_mono_fat_ref_fields.rs, for a `&[T]` field whose element type is a type parameter of the struct: the
// generated variance obligation keeps its length.

pub struct G<'a, T> {
    xs: &'a [T],
    n: usize,
}

/*@

pred<'a, T> <G<'a, T>>.own(t, v) = v.n <= v.xs.len();

lem G_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& G_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& G_own::<'a1, T1>(t, G::<'a1, T1> { xs: v.xs as *[T1], n: upcast(v.n) });
{
    open G_own::<'a0, T0>(t, v);
    upcast_usize(v.n);
    close G_own::<'a1, T1>(t, G::<'a1, T1> { xs: v.xs as *[T1], n: upcast(v.n) });
}

lem G_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& G_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& G_own::<'a, T>(t1, v);
{
    open G_own::<'a, T>(t0, v);
    close G_own::<'a, T>(t1, v);
}

lem G_upcast_keeps_len<'a0, 'a1, T0, T1>(v: G<'a0, T0>)
    req true;
    ens upcast::<G<'a0, T0>, G<'a1, T1>>(v).xs.len() == v.xs.len();
{
    G_upcast::<'a0, 'a1, T0, T1>(v);
}

lem G_upcast_wrong_len<'a0, 'a1, T0, T1>(v: G<'a0, T0>)
    req true;
    ens upcast::<G<'a0, T0>, G<'a1, T1>>(v).xs.len() == v.xs.len() + 1; //~should_fail
{
    G_upcast::<'a0, 'a1, T0, T1>(v);
}

@*/

fn main() {}
