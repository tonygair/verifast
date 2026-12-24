// A ghost command right after `return`, with code after it: the tag would be what is returned, so the call of g would
// be dead code to VeriFast, but rustc calls g, whose precondition is false.
unsafe fn g()
//@ req false;
//@ ens true;
{}

fn f()
//@ req true;
//@ ens true;
{
    unsafe {
        return /*@ assert true; @*/ //~should_fail
            g();
    }
}

fn main() { f(); }
