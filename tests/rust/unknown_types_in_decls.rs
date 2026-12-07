// verifast_options{skip_specless_fns ignore_unwind_paths allow_dead_code}

// G361. In each case a type is left out in a declaration, and nothing there says what it is. The declaration has no type parameters, so its chunks have no type
// arguments. If the type stayed unknown, it would become the A of the first lemma that uses the declaration, and then be taken for the A of the others. So
// `mk` and `us` together would prove that all types have the same typeid. Such a type is now `unit`.

#![allow(dead_code)]

pub struct W<T> { x: i32, p: *mut T }

/*@

fix nul<t>() -> *t { 0 as *t }
pred tp<T>(v: T, t: *_) = t == typeid(T);
pred tl<T>(v: list<T>, t: *_) = t == typeid(T);

// In the body of a predicate, inside a pointer type.

pred in_pred(t: *_) = tp(nul(), t);

lem in_pred_mk<A>() req true; ens in_pred(typeid(*A));
{
    close tp::<*A>(0 as *A, typeid(*A));
    close in_pred(typeid(*A)); //~should_fail
}

lem in_pred_us<A>(t: *_) req in_pred(t); ens t == typeid(*A);
{
    open in_pred(t);
    open tp::<*A>(_, t); //~should_fail
}

// In the type argument of a struct.

fix nulw<t>() -> *W<t> { 0 as *W<t> }

pred in_struct(t: *_) = tp(nulw(), t);

lem in_struct_mk<A>() req true; ens in_struct(typeid(*W<A>));
{
    close tp::<*W<A>>(0 as *W<A>, typeid(*W<A>));
    close in_struct(typeid(*W<A>)); //~should_fail
}

lem in_struct_us<A>(t: *_) req in_struct(t); ens t == typeid(*W<A>);
{
    open in_struct(t);
    open tp::<*W<A>>(_, t); //~should_fail
}

// In a predicate that has a type parameter with the same name as those of the lemmas.

pred with_tparam<A>(t: *_) = tp(nul(), t);

lem with_tparam_mk<A>() req true; ens with_tparam::<u8>(typeid(*A));
{
    close tp::<*A>(0 as *A, typeid(*A));
    close with_tparam::<u8>(typeid(*A)); //~should_fail
}

lem with_tparam_us<A>(t: *_) req with_tparam::<u8>(t); ens t == typeid(*A);
{
    open with_tparam::<u8>(t);
    open tp::<*A>(_, t); //~should_fail
}

// In the body of a predicate constructor.

pred_ctor in_ctor(u: i32)(t: *_) = tp(nul(), t);

lem in_ctor_mk<A>() req true; ens in_ctor(0)(typeid(*A));
{
    close tp::<*A>(0 as *A, typeid(*A));
    close in_ctor(0)(typeid(*A)); //~should_fail
}

lem in_ctor_us<A>(t: *_) req in_ctor(0)(t); ens t == typeid(*A);
{
    open in_ctor(0)(t);
    open tp::<*A>(_, t); //~should_fail
}

// In the contract of a lemma.

lem in_post(t: *_) req tp(nul(), t); ens tp(nul(), t); {}

lem in_post_mk<A>() req true; ens true;
{
    close tp::<*A>(0 as *A, typeid(*A));
    in_post(typeid(*A)); //~should_fail
    leak tp(_, _);
}

// In the contract of a lemma type.

lem_type in_lem_type(t: *_) = lem(); req true; ens tp(nul(), t);

lem in_lem_type_us<A>(t: *_) req is_in_lem_type(?f, t); ens is_in_lem_type(f, t) &*& t == typeid(*A);
{
    f();
    open tp::<*A>(_, t); //~should_fail
}

// Accepted: a type that is left out, and that does not matter.

pred no_matter(n: i32) = n == length(nil);

lem no_matter_ok()
    req true;
    ens no_matter(0);
{
    close no_matter(0);
}

// Accepted: a type that is left out, and that follows from the rest of the declaration.

pred follows<T>(p: *T, t: *_) = tp(p, t) &*& p == nul() &*& tl(cons(p, nil), t);

lem follows_mk<A>() req true; ens follows::<A>(0 as *A, typeid(*A));
{
    close tp::<*A>(0 as *A, typeid(*A));
    close tl::<*A>(cons(0 as *A, nil), typeid(*A));
    close follows::<A>(0 as *A, typeid(*A));
}

lem follows_us<A>(p: *A, t: *_) req follows::<A>(p, t); ens t == typeid(*A);
{
    open follows::<A>(p, t);
    open tp::<*A>(p, t);
    open tl::<*A>(_, t);
}

@*/

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

// In the body of a local predicate.

unsafe fn in_local_pred()
//@ req true;
//@ ens true;
{
    {
        /*@
        pred hid(t: *_) = tp(nul(), t);
        lem mk<A>()
            req true;
            ens hid(typeid(*A));
        {
            close tp::<*A>(0 as *A, typeid(*A));
            close hid(typeid(*A)); //~should_fail
        }
        @*/
        nop();
    }
}

// The type of a variable of the fn is unknown, and the body of a local predicate mentions the variable. Both lemmas would take the type for their own *A.

unsafe fn outer_variable()
//@ req true;
//@ ens typeid(*u8) == typeid(*u16);
{
    //@ let x = nul();
    {
        /*@
        pred hid(t: *_) = tp(x, t);
        lem mk<A>() //~should_fail
            req true;
            ens hid(typeid(*A));
        {
            close tp::<*A>(x, typeid(*A));
            close hid(typeid(*A));
        }
        lem us<A>(t: *_)
            req hid(t);
            ens t == typeid(*A);
        {
            open hid(t);
            open tp::<*A>(_, t);
        }
        @*/
        nop();
        //@ mk::<u8>();
        //@ us::<u16>(typeid(*u8));
    }
}

// Accepted: the type of the variable becomes known in a local lemma, and does not mention its type parameter.

unsafe fn outer_variable_ok()
//@ req true;
//@ ens true;
{
    //@ let x = nul();
    {
        /*@
        lem mk<A>()
            req true;
            ens tp(x, typeid(*u8));
        {
            close tp::<*u8>(x, typeid(*u8));
        }
        @*/
        nop();
        //@ mk::<u16>();
        //@ open tp::<*u8>(x, _);
    }
}

fn main() {}
