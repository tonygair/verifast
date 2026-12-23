// Must fail (the attack on 7587a9b8, probe O11, copied unchanged but for the mark): a data race that 7587a9b8 accepted because of the Option_Some discriminant rule.
// Option<NonNull<u8>> is niche-optimized: there is no tag; the discriminant read loads the payload's pointer bytes and
// compares them with null. The reader below holds half of Option_Some and NOTHING of the payload; the writer thread holds
// the other half and the whole payload chunk, and writes the payload. Both run at once: a non-atomic read and a non-atomic
// write of the same bytes, which is undefined behaviour in Rust. Before the change, the reader needed [f](*o |-> Some(_)),
// which covers those bytes, so this was refused. spawn/join are the assume_correct wrappers of
// tests/rust/purely_unsafe/std_thread.rs (run with -allow_assume, as the suite runs that file).

use std::thread::JoinHandle;
use std::ptr::NonNull;
//@ use std::thread::JoinHandle;

/*@

fn_type FuncOnce<T, U>(pre: pred(T), post: pred(T, U)) = unsafe fn(arg: T) -> U;
    req pre(arg);
    ens post(arg, result);

pred JoinHandle<U>(join_handle: JoinHandle<U>, post: pred(U));

pred_ctor post_<T, U>(post: pred(T, U), arg: T)(result: U) = post(arg, result);

pred wpre(arg: P) = [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(arg.0) &*& *std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(arg.0) |-> ?v;
pred wpost(arg: P, res: u8) = [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(arg.0) &*& *std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(arg.0) |-> ?v;

@*/

pub struct P(*mut Option<NonNull<u8>>);
unsafe impl Send for P {}

type FuncOnce<T, U> = unsafe fn(arg: T) -> U;

unsafe fn spawn<T: Send + 'static, U: Send + 'static>(f: FuncOnce<T, U>, arg: T) -> JoinHandle<U>
//@ req [_]is_FuncOnce::<T, U>(f, ?pre, ?post) &*& pre(arg);
//@ ens JoinHandle(result, post_(post, arg));
//@ on_unwind_ens false;
//@ assume_correct
{
    std::thread::spawn(move || {
        unsafe { f(arg) }
    })
}

unsafe fn join<U>(join_handle: JoinHandle<U>) -> U
//@ req JoinHandle(join_handle, ?post);
//@ ens post(result);
//@ on_unwind_ens false;
//@ assume_correct
{
    join_handle.join().unwrap()
}

// The writer thread: it owns the payload and writes it (with the value it read, so every value stays valid).
unsafe fn writer(arg: P) -> u8
//@ req wpre(arg);
//@ ens wpost(arg, result);
{
    //@ open wpre(arg);
    write_payload(arg.0);
    //@ close wpost(arg, 0);
    0
}

unsafe fn write_payload(o: *mut Option<NonNull<u8>>)
//@ req [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& *std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(o) |-> ?v;
//@ ens [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& *std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(o) |-> v;
{
    match *o {
        Some(ref mut x) => { let y = *x; *x = y; }
        None => {}
    }
}

// The reader: half of Option_Some, nothing of the payload. Its discriminant read loads the payload bytes.
unsafe fn reader(o: *const Option<NonNull<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o);
//@ ens [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& result == true;
//@ on_unwind_ens false;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn race(o: *mut Option<NonNull<u8>>) -> bool
//@ req *o |-> std::option::Option::Some(?v);
//@ ens *o |-> std::option::Option::Some(?w) &*& result == true;
{
    //@ std::option::open_points_to_Option_Some(o);
    /*@
    produce_fn_ptr_chunk FuncOnce<P, u8>(writer)(wpre, wpost)(arg) {
        let outcome = call();
        match outcome {
            returning(res) => {}
            unwinding => {}
        }
    }
    @*/
    let a = P(o);
    //@ close wpre(a);
    let h = spawn(writer, a);
    let r = reader(o);                 // runs while the writer thread writes the same bytes
    join(h);
    //@ open post_::<P, u8>(wpost, a)(_);
    //@ open wpost(a, _);
    //@ std::option::close_points_to_Option_Some(o);
    r
}

fn main() {}
