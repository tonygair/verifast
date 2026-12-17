// G129 attack: a trusted generic fn, called at a struct with the placeholder .own = false.
// verifast -skip_specless_fns -ignore_unwind_paths -allow_dead_code -trust_fn mk t1_generic.rs
pub struct Private { x: u8 }

impl Default for Private {
    fn default() -> Private { Private { x: 0 } }
}

fn mk<T: Default>() -> T { T::default() }

unsafe fn boom()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens false;
{
    let p = mk::<Private>();
    //@ open <Private>.own(t, p);
    std::mem::forget(p);
}

fn main() {
    unsafe { boom(); }
    println!("reached");
}
