// `Result::expect` with unwinding (no -ignore_unwind_paths). An Err panics: the thread token and the permission for the message come back.
// An Ok value is returned without a panic.

unsafe fn err_gives_back<T, E: std::fmt::Debug>(x: Result<T, E>, msg: &str) -> T
//@ req thread_token(?t) &*& [?g](msg as *u8)[..msg.len()] |-> ?cs &*& is_valid_utf8(cs) == true &*& match x { Result::Ok(r) => false, Result::Err(err) => <E>.own(t, err) };
//@ ens false;
//@ on_unwind_ens thread_token(t) &*& [g](msg as *u8)[..msg.len()] |-> cs;
{
    x.expect(msg)
}

unsafe fn ok_no_panic<T, E: std::fmt::Debug>(x: Result<T, E>, msg: &str) -> T
//@ req thread_token(?t) &*& [?g](msg as *u8)[..msg.len()] |-> ?cs &*& is_valid_utf8(cs) == true &*& match x { Result::Ok(r) => true, Result::Err(err) => false };
//@ ens thread_token(t) &*& [g](msg as *u8)[..msg.len()] |-> cs &*& match x { Result::Ok(r) => result == r, Result::Err(err) => false };
//@ on_unwind_ens false;
{
    x.expect(msg)
}

// An Err does panic.
unsafe fn err_no_panic_wrong<T, E: std::fmt::Debug>(x: Result<T, E>, msg: &str) -> T
//@ req thread_token(?t) &*& [?g](msg as *u8)[..msg.len()] |-> ?cs &*& is_valid_utf8(cs) == true &*& match x { Result::Ok(r) => false, Result::Err(err) => <E>.own(t, err) };
//@ ens false;
//@ on_unwind_ens false; //~should_fail
{
    x.expect(msg)
}

// The error value is gone after the panic.
unsafe fn err_keeps_error_wrong<T, E: std::fmt::Debug>(x: Result<T, E>, msg: &str) -> T
//@ req thread_token(?t) &*& [?g](msg as *u8)[..msg.len()] |-> ?cs &*& is_valid_utf8(cs) == true &*& match x { Result::Ok(r) => false, Result::Err(err) => <E>.own(t, err) };
//@ ens false;
//@ on_unwind_ens thread_token(t) &*& [g](msg as *u8)[..msg.len()] |-> cs &*& <E>.own(t, _); //~should_fail
{
    x.expect(msg)
}

fn main() {}
