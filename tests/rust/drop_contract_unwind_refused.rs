// Contracts of `drop` that are false after a panic, guards whose place is lost in a panic, and types that keep the generic drop
// (std::ptr::drop_in_place), which says nothing of what the drop does. See drop_contract_unwind.rs.

// Can panic. Then *p is 8.
unsafe fn set(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 7;
//@ on_unwind_ens *p |-> 8;
{
    *p = 7;
}

// Can panic. Then *p is lost.
unsafe fn lose(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 1;
//@ on_unwind_ens true;
{
    *p = 1;
}

// The drop can panic, but its contract denies it.

struct Denies { p: *mut i32 }

//@ pred <Denies>.own(t, g) = *g.p |-> _;

impl Drop for Denies {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Denies_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens false; //~should_fail
    //@ safety_proof { open <Denies>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { set(self.p); }
    }
}

// The contract has the wrong value after a panic.

struct Wrong { p: *mut i32 }

//@ pred <Wrong>.own(t, g) = *g.p |-> _;

impl Drop for Wrong {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Wrong_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Wrong_padding(self) &*& *g.p |-> 7; //~should_fail
    //@ safety_proof { open <Wrong>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { set(self.p); }
    }
}

// After a panic, the contract does not give the storage of the struct back.

struct Keeps { p: *mut i32 } //~should_fail

//@ pred <Keeps>.own(t, g) = *g.p |-> _;

/*@
pred kept(g: *Keeps) = (*g).p |-> _ &*& struct_Keeps_padding(g);
@*/

impl Drop for Keeps {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Keeps_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens thread_token(t) &*& kept(self) &*& *g.p |-> 8;
    //@ safety_proof { open <Keeps>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { set(self.p); }
    }
}

// The contract says nothing about a panic.

struct Silent { p: *mut i32 }

//@ pred <Silent>.own(t, g) = *g.p |-> _;

impl Drop for Silent {
    fn drop(&mut self) //~should_fail
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Silent_padding(self) &*& *g.p |-> 7;
    //@ safety_proof { open <Silent>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { *self.p = 7; }
    }
}

// The clean-up after a panic needs the place that the panic has lost.

struct Fill { p: *mut i32 }

//@ pred <Fill>.own(t, g) = *g.p |-> _;

impl Drop for Fill {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Fill_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens false;
    //@ safety_proof { open <Fill>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { *self.p = 7; }
    }
}

unsafe fn lost(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens thread_token(t);
{
    let g = Fill { p };
    lose(p);
} //~should_fail

// A field has to be dropped too: the generic drop.

struct Bell;

//@ pred <Bell>.own(t, g) = true;

impl Drop for Bell {
    fn drop(&mut self) {
        //@ open Bell_full_borrow_content(_t, self)();
        //@ open Bell_own(_t, _);
    }
}

struct Outer { p: *mut i32, inner: Bell }

//@ pred <Outer>.own(t, g) = *g.p |-> _;

impl Drop for Outer {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    /*@
    ens thread_token(t) &*& (*self).p |-> g.p &*& (*self).inner |-> g.inner &*& <Bell>.own(t, g.inner) &*& struct_Outer_padding(self) &*&
        *g.p |-> 7;
    @*/
    //@ on_unwind_ens false;
    //@ safety_proof { open <Outer>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ close <Bell>.own(t, g.inner);
        unsafe { *self.p = 7; }
    }
}

unsafe fn outer(g: Outer)
//@ req thread_token(?t) &*& <Outer>.own(t, g);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
}

unsafe fn outer_is_generic(g: Outer)
//@ req thread_token(?t) &*& <Outer>.own(t, g);
//@ ens thread_token(t) &*& *g.p |-> 7; //~should_fail
//@ on_unwind_ens thread_token(t);
{
}

// So may a field of type T.

struct Holds<T> { p: *mut i32, value: T }

/*@

pred<T> <Holds<T>>.own(t, g) = *g.p |-> _ &*& <T>.own(t, g.value);

lem Holds_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Holds_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Holds_own::<T1>(t, Holds::<T1> { p: v.p, value: upcast(v.value) });
{
    open Holds_own::<T0>(t, v);
    own_mono::<T0, T1>(t, v.value);
    close Holds_own::<T1>(t, Holds::<T1> { p: v.p, value: upcast(v.value) });
}

@*/

impl<T> Drop for Holds<T> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _ &*& <T>.own(t, g.value);
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& (*self).value |-> g.value &*& <T>.own(t, g.value) &*& struct_Holds_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens false;
    //@ safety_proof { open <Holds<T>>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { *self.p = 7; }
    }
}

unsafe fn holds<T>(p: *mut i32, value: T)
//@ req thread_token(?t) &*& *p |-> _ &*& <T>.own(t, value);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let g = Holds { p, value };
    //@ close <Holds<T>>.own(t, g);
}

unsafe fn holds_is_generic<T>(p: *mut i32, value: T)
//@ req thread_token(?t) &*& *p |-> _ &*& <T>.own(t, value);
//@ ens thread_token(t) &*& *p |-> 7; //~should_fail
//@ on_unwind_ens thread_token(t);
{
    let g = Holds { p, value };
    //@ close <Holds<T>>.own(t, g);
}

// No contract: the generic drop.

struct Plain { p: *mut i32 }

//@ pred <Plain>.own(t, g) = *g.p |-> _;

impl Drop for Plain {
    fn drop<'a>(&'a mut self)
    {
        //@ open Plain_full_borrow_content(_t, self)();
        //@ open Plain_own(_t, _);
        let p = self.p;
        unsafe { *p = 7; }
        //@ leak *p |-> _;
    }
}

unsafe fn plain(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let g = Plain { p };
    //@ close <Plain>.own(t, g);
}

unsafe fn plain_is_generic(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7; //~should_fail
//@ on_unwind_ens thread_token(t);
{
    let g = Plain { p };
    //@ close <Plain>.own(t, g);
}

fn main() {}
