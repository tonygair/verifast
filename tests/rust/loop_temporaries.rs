// MIR temporaries that a loop body uses, in a loop whose invariant or specification cannot name them
// (verifast#1044 item 1(a)). VeriFast ignores StorageLive/StorageDead (#947), so the storage of such a
// temporary exists at the loop head; it is treated as if the invariant contained `t |-?-> _`.

// The example of verifast#1044: a temporary used inside the loop body.
fn count(n: usize)
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv 0 <= i;
        if i >= n { break; }
        (0usize..1).next();
        i += 1;
    }
}

// A `for` loop desugared as rustc does it, inside a loop with an invariant: the Range passed by value to
// `into_iter` is a temporary.
fn desugared(n: usize) -> usize
//@ req true;
//@ ens result == 3;
{
    let mut k = 0;
    loop {
        //@ inv iter |-?-> _ &*& 0 <= k &*& k <= 3;
        if k >= 3 { return k; }
        let mut iter = IntoIterator::into_iter(0..n);
        loop {
            //@ inv iter |-> ?r;
            let iter_ref = &mut iter;
            match iter_ref.next() {
                None => break,
                Some(_i) => {}
            }
        }
        k += 1;
    }
}

// The same with a loop specification.
fn with_spec(n: usize)
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        /*@
        req 0 <= i;
        ens true;
        @*/
        if i >= n { break; }
        (0usize..1).next();
        i += 1;
    }
}

unsafe fn eat(p: *mut u8)
//@ req *p |-> _;
//@ ens true;
{
    //@ leak *p |-> _;
}

// The temporary's storage must be owned again at the end of each iteration.
fn given_away_inv(n: usize)
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv 0 <= i; //~should_fail
        if i >= n { break; }
        unsafe { eat(&mut 0u8); }
        i += 1;
    }
}

fn given_away_spec(n: usize)
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        /*@ //~should_fail
        req 0 <= i;
        ens true;
        @*/
        if i >= n { break; }
        unsafe { eat(&mut 0u8); }
        i += 1;
    }
}

// The user's invariant is still checked.
fn wrong_inv(n: usize)
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv i == 0; //~should_fail
        if i >= n { break; }
        (0usize..1).next();
        i += 1;
    }
}

fn main() {}
