// What stays allowed: own for the program's own structs, also generic ones, and type predicates that the program declares itself, for any type.
pub struct S { x: u32 }
pub struct G<T> { x: T, n: u32 }
/*@
pred <S>.own(t, s) = s.x < 10;
pred<T> <G<T>>.own(t, g) = (<T>.own)(t, g.x) &*& g.n < 10;

lem G_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& G_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& G_own::<T1>(t, G::<T1> { x: upcast(v.x), n: upcast(v.n) });
{
    assume(false);
}

lem G_drop<T>()
    req G_own::<T>(?_t, ?_v);
    ens (<T>.own)(_t, _v.x) &*& true;
{
    open G_own::<T>(_t, _v);
}

lem G_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& G_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& G_own::<T>(t1, v);
{
    open G_own::<T>(t0, v);
    Send::send::<T>(t0, t1, v.x);
    close G_own::<T>(t1, v);
}

type_pred_decl <Self>.small : pred(Self);
pred u8_small(x: u8) = x < 10;
type_pred_def <u8>.small = u8_small;
@*/
fn main() {}
