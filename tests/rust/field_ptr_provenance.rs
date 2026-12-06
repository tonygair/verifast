// The same field of two structs at different offsets in one allocation.

/*@

lem field_ptrs_distinct(p: pointer)
    req true;
    ens field_ptr(p, typeid(i32), 0) != field_ptr(ptr_add(p, 1), typeid(i32), 0);
{}

lem field_ptrs_consistent(p: pointer)
    req true;
    ens false; //~should_fail
{
    let a = field_ptr(p, typeid(i32), 0);
    let b = field_ptr(ptr_add(p, 1), typeid(i32), 0);
}

lem last_field_ptrs_consistent(p: pointer)
    req true;
    ens false; //~should_fail
{
    let a = last_field_ptr(p, typeid(i32), 0);
    let b = last_field_ptr(ptr_add(p, 1), typeid(i32), 0);
}

@*/

fn main() {}
