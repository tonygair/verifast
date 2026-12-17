// A type predicate declared in the crate itself (`type_pred_decl`) and defined for the crate's enums and
// structs (`type_pred_def`). It lets a trait's function specs state a fact that differs per implementation,
// which generic code passes on and concrete callers read back. Generic code cannot forge it.

pub enum Step { Match(usize, usize), Reject(usize, usize) }

/*@

type_pred_decl <Self>.early : pred(bool);
type_pred_decl <Self>.view : pred(Self, usize);

pred yes(b: bool) = b == true;
pred no(b: bool) = b == false;
pred step_view(s: Step, n: usize) = s == Step::Match(n, n + 1);

@*/

trait Strat {
    unsafe fn early() -> bool;
    //@ req [_](<Self>.early)(?e);
    //@ ens result == e;
}

enum Yes {}
struct No;
struct Liar;

/*@

type_pred_def <Yes>.early = yes;
type_pred_def <No>.early = no;
type_pred_def <Liar>.early = no;
type_pred_def <Step>.view = step_view;

@*/

impl Strat for Yes {
    unsafe fn early() -> bool
    //@ req [_](<Yes>.early)(?e);
    //@ ens result == e;
    {
        //@ open yes(e);
        true
    }
}

impl Strat for No {
    unsafe fn early() -> bool
    //@ req [_](<No>.early)(?e);
    //@ ens result == e;
    {
        //@ open no(e);
        false
    }
}

impl Strat for Liar {
    unsafe fn early() -> bool
    //@ req [_](<Liar>.early)(?e);
    //@ ens result == e; //~should_fail
    {
        //@ open no(e);
        true
    }
}

unsafe fn generic<S: Strat>() -> bool
//@ req [_](<S>.early)(?e);
//@ ens result == e;
{
    S::early()
}

unsafe fn call_yes() -> bool
//@ req true;
//@ ens result == true;
{
    //@ close yes(true);
    //@ leak yes(true);
    generic::<Yes>()
}

unsafe fn call_no() -> bool
//@ req true;
//@ ens result == false;
{
    //@ close no(false);
    //@ leak no(false);
    generic::<No>()
}

unsafe fn call_no_misread() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    //@ close no(false);
    //@ leak no(false);
    generic::<No>()
}

unsafe fn call_yes_with_no() -> bool
//@ req true;
//@ ens true;
{
    //@ close no(false);
    //@ leak no(false);
    generic::<Yes>() //~should_fail
}

unsafe fn forge<S: Strat>()
//@ req true;
//@ ens [_](<S>.early)(true); //~should_fail
{
}

unsafe fn pass<T>(x: T) -> T
//@ req (<T>.view)(x, ?n);
//@ ens (<T>.view)(result, n);
{
    x
}

unsafe fn call_pass(n: usize) -> Step
//@ req n < 100;
//@ ens result == Step::Match(n, n + 1);
{
    let s = Step::Match(n, n + 1);
    //@ close step_view(s, n);
    let r = pass(s);
    //@ open step_view(r, _);
    r
}

fn main() {}
