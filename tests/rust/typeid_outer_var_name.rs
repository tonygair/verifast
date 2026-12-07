// SOUNDNESS (G346): VeriFast has the typeid of type parameter U in a variable named U_typeid. A lemma can be declared in a block where a
// variable of that name is in scope. That variable was taken for the typeid of the lemma's U. See also typeid_param_name.rs.

#![allow(non_snake_case)]

/*@

pred sz<T>(n: i32) = n == std::mem::size_of::<T>();

@*/

unsafe fn boom()
//@ req true;
//@ ens false;
{
    //@ let U_typeid = typeid(u8);
    {
        /*@
        lem l<U>() //~should_fail
            req true;
            ens sz::<U>(1);
        {
            close sz::<U>(1);
        }
        @*/
        //@ l::<u16>();
        //@ open sz::<u16>(1);
    }
}

// The same with a parameter of the fn
unsafe fn boom_param(U_typeid: *mut u8)
//@ req U_typeid as *_ == typeid(u8);
//@ ens false;
{
    {
        /*@
        lem l<U>() //~should_fail
            req true;
            ens sz::<U>(1);
        {
            close sz::<U>(1);
        }
        @*/
        //@ l::<u16>();
        //@ open sz::<u16>(1);
    }
}

// With another name, the lemma's U is its own.
unsafe fn other_name_bad()
//@ req true;
//@ ens false;
{
    //@ let V_typeid = typeid(u8);
    {
        /*@
        lem l<U>()
            req true;
            ens sz::<U>(1);
        {
            close sz::<U>(1); //~should_fail
        }
        @*/
        //@ l::<u16>();
        //@ open sz::<u16>(1);
    }
}

unsafe fn other_name()
//@ req true;
//@ ens true;
{
    //@ let V_typeid = typeid(u8);
    {
        /*@
        lem l<U>()
            req V_typeid == typeid(U);
            ens sz::<U>(std::mem::size_of::<u8>());
        {
            close sz::<U>(std::mem::size_of::<u8>());
        }
        @*/
        //@ l::<u8>();
        //@ open sz::<u8>(1);
    }
}

fn main() {}
