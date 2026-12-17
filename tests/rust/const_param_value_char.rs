// As const_param_value_bool.rs, for a char.

unsafe fn value<const C: char>() -> char
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    C
}
