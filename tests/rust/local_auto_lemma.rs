// SOUNDNESS (G368): a local lemma is proved under the assumptions of the fn around it. But a local autolemma was used in later fns too: here, `boom`
// verified.
#![allow(dead_code)]

pub struct Yes { x: i32 }
pub struct No { x: i32 }

/*@
pred flag(;) = true;
@*/

unsafe fn never_called()
//@ req typeid(Yes) == typeid(No);
//@ ens true;
{
    {
        /*@
        lem_auto l() //~should_fail
            req flag();
            ens flag() &*& typeid(Yes) == typeid(No);
        {
        }
        @*/
        std::process::abort();
    }
}

unsafe fn make_flag()
//@ req true;
//@ ens flag();
{
    //@ close flag();
}

unsafe fn boom()
//@ req true;
//@ ens typeid(Yes) == typeid(No); //~should_fail
{
    make_flag();
    //@ open flag();
}

fn main() {}
