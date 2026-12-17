// A const parameter that is not of an integer type is not supported as a value. Nothing is known about the limits of int_of_const(typeid(B)).

unsafe fn value<const B: bool>() -> bool
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    B
}
