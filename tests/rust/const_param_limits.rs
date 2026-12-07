// The body of a real fn knows that a const parameter of an integer type is within the limits of that type: rustc checks every instantiation.
// A lemma does not know this about its parameters, because ghost code can give it other arguments (G305; see negative_array_length.rs).

#![allow(dead_code)]

struct S<const N: usize> { a: [u32; N] }
//@ pred<N> <S<N>>.own(t, s) = true;

unsafe fn fn_param<const N: usize>(p: *mut S<N>)
//@ req *p |-> ?s;
//@ ens *p |-> s &*& 0 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX;
//@ on_unwind_ens false;
{
    //@ open_points_to(p);
    //@ close_points_to(p);
}

impl<const N: usize> S<N> {
    unsafe fn impl_param(p: *mut S<N>)
    //@ req *p |-> ?s;
    //@ ens *p |-> s &*& 0 <= int_of_const(typeid(N));
    //@ on_unwind_ens false;
    {
        //@ open_points_to(p);
        //@ close_points_to(p);
    }

    unsafe fn both_params<const M: u8>()
    //@ req true;
    //@ ens 0 <= int_of_const(typeid(N)) &*& 0 <= int_of_const(typeid(M)) &*& int_of_const(typeid(M)) <= 255;
    //@ on_unwind_ens false;
    {}
}

// The trait's contract says nothing about N, and the impl needs `0 <= N`.
trait Touch {
    unsafe fn touch(this: *mut Self);
    //@ req *this |-> ?s;
    //@ ens *this |-> s;
    //@ on_unwind_ens false;
}

impl<const N: usize> Touch for S<N> {
    unsafe fn touch(this: *mut Self)
    //@ req *this |-> ?s;
    //@ ens *this |-> s;
    //@ on_unwind_ens false;
    {
        //@ open_points_to(this);
        //@ close_points_to(this);
    }
}

// The contract of a safe method is generated, so it cannot ask for `0 <= N` either.
struct Buf<const N: usize> { data: [u8; N], len: usize }
//@ pred<N> <Buf<N>>.own(t, s) = true;

impl<const N: usize> Buf<N> {
    unsafe fn clear_raw(this: *mut Buf<N>)
    //@ req *this |-> ?b;
    //@ ens *this |-> ?b1 &*& b1.len == 0;
    {
        //@ open_points_to(this);
        (*this).len = 0;
        //@ close_points_to(this);
    }

    fn clear<'a>(&'a mut self) {
        //@ open_full_borrow(_q_a, 'a, Buf_full_borrow_content::<N>(_t, self));
        //@ open Buf_full_borrow_content::<N>(_t, self)();
        //@ open Buf_own::<N>(_t, _);
        //@ open_points_to(self);
        self.len = 0;
        //@ close_points_to(self);
        //@ assert *self |-> ?s;
        //@ close Buf_own::<N>(_t, s);
        //@ close Buf_full_borrow_content::<N>(_t, self)();
        //@ close_full_borrow(Buf_full_borrow_content::<N>(_t, self));
        //@ leak full_borrow(_, _);
    }
}

unsafe fn signed<const N: i8>()
//@ req true;
//@ ens -128 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= 127;
//@ on_unwind_ens false;
{}

unsafe fn wide<const N: i128, const M: u128>()
//@ req true;
/*@
ens -170141183460469231731687303715884105728 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= 170141183460469231731687303715884105727 &*&
    0 <= int_of_const(typeid(M)) &*& int_of_const(typeid(M)) <= 340282366920938463463374607431768211455;
@*/
//@ on_unwind_ens false;
{}

// The limits are those of the parameter's own type.
unsafe fn signed_not_negative<const N: i32>()
//@ req true;
//@ ens 0 <= int_of_const(typeid(N)); //~should_fail
//@ on_unwind_ens false;
{}

unsafe fn no_smaller_max<const N: u16>()
//@ req true;
//@ ens int_of_const(typeid(N)) <= 255; //~should_fail
//@ on_unwind_ens false;
{}

// Nothing is said about other parameters.
unsafe fn char_param<const C: char>()
//@ req true;
//@ ens 0 <= int_of_const(typeid(C)); //~should_fail
//@ on_unwind_ens false;
{}

unsafe fn bool_param<const B: bool>()
//@ req true;
//@ ens 0 <= int_of_const(typeid(B)); //~should_fail
//@ on_unwind_ens false;
{}

unsafe fn type_param<T>()
//@ req true;
//@ ens 0 <= int_of_const(typeid(T)); //~should_fail
//@ on_unwind_ens false;
{}

/*@

lem lemma_param<N: ?Sized>()
    req true;
    ens 0 <= int_of_const(typeid(N)); //~should_fail
{
}

@*/

// A lemma inside a fn does not know it about its own parameters either.
unsafe fn local_lemma<const N: usize>()
//@ req true;
//@ ens true;
{
    {
        /*@
        lem inner<M: ?Sized>()
            req true;
            ens 0 <= int_of_const(typeid(M)); //~should_fail
        {
        }
        @*/
    }
}

// The limits agree with the values that callers pass: none of these calls makes the caller's state inconsistent.
unsafe fn callers_signed()
//@ req true;
//@ ens false; //~should_fail
{
    signed::<-128>();
    signed::<-1>();
    signed::<127>();
}

unsafe fn callers_wide()
//@ req true;
//@ ens false; //~should_fail
{
    wide::<{ i128::MIN }, { u128::MAX }>();
    wide::<-1, 0>();
    wide::<{ i128::MAX }, 1>();
}

unsafe fn callers_usize(p: *mut S<3>)
//@ req *p |-> ?s;
//@ ens *p |-> _ &*& false; //~should_fail
{
    fn_param::<3>(p);
    S::<3>::impl_param(p);
    S::<{ usize::MAX }>::both_params::<255>();
    S::<0>::both_params::<0>();
}

// Ghost code cannot use a real fn's contract for a value that its const parameter cannot have: it cannot choose the const arguments of a call.
unsafe fn ghost_arg()
//@ req true;
//@ ens true;
{
    S::<0>::both_params::<0>/*@::<0, 256>@*/(); //~should_fail
}

unsafe fn ghost_tparam_arg<T>()
//@ req true;
//@ ens true;
{
    S::<0>::both_params::<0>/*@::<0, T>@*/(); //~should_fail
}

/*@

fn_type Anything() = unsafe fn();
    req true;
    ens true;

@*/

unsafe fn fn_ptr()
//@ req true;
//@ ens true;
{
    //@ produce_fn_ptr_chunk Anything(signed)()() { call(); } //~should_fail
}

/*@

lem call_from_lemma<N: ?Sized>()
    req true;
    ens true;
{
    signed::<N>(); //~should_fail
}

@*/

fn main() {}
