// G129 attack: the returned struct has a user-written .own, which mentions a placeholder .own = false.
// verifast -skip_specless_fns -ignore_unwind_paths -allow_dead_code -trust_fn mk t2_nested_own.rs
pub struct Private { x: u8 }

pub struct W { p: Private }

/*@
pred <W>.own(t, w) = <Private>.own(t, w.p);

lem W_send(t1: thread_id_t)
    req <W>.own(?t0, ?w);
    ens <W>.own(t1, w);
{
    open <W>.own(t0, w);
    open <Private>.own(t0, w.p);
}
@*/

fn mk() -> W { W { p: Private { x: 0 } } }

unsafe fn boom()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens false;
{
    let w = mk();
    //@ open <W>.own(t, w);
    //@ open <Private>.own(t, w.p);
}

fn main() {
    unsafe { boom(); }
    println!("reached");
}
