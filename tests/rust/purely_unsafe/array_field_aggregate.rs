// A struct with an array field can be built by an aggregate: the field write replaces the array
// chunk at the field's address (the way a struct in memory holds an array field), rather than
// looking for a whole-field chunk.

struct S {
    n: u8,
    a: [u8; 4],
}

// Built into the return place, from an address-taken local array.
unsafe fn mk(n: u8) -> S
//@ req true;
//@ ens result.n == n;
{
    let mut a = [0u8; 4];
    let p = &raw mut a as *mut u8;
    *p = 7;
    S { n, a }
}

// Built into the return place, from a local array that is never address-taken.
unsafe fn mk_plain(n: u8) -> S
//@ req true;
//@ ens result.n == n;
{
    let a = [0u8; 4];
    S { n, a }
}

// Built into a local struct, which is freed at the end of its scope.
unsafe fn local_struct(n: u8) -> u8
//@ req true;
//@ ens result == n;
{
    let a = [0u8; 4];
    let s = S { n, a };
    s.n
}

// The array field holds the copied elements, including one written through a raw pointer.
unsafe fn read_back(n: u8) -> u8
//@ req true;
//@ ens result == 7;
{
    let mut a = [0u8; 4];
    let p = &raw mut a as *mut u8;
    *p = 7;
    let s = S { n, a };
    s.a[0] + s.a[2]
}

// A copy of a local array is a copy, not an alias: writing the original leaves the copy alone.
unsafe fn copy_not_alias() -> u8
//@ req true;
//@ ens result == 0;
{
    let mut a = [0u8; 4];
    let b = a;
    let p = &raw mut a as *mut u8;
    *p = 9;
    b[0]
}

// Reading the array field back with a wrong value is refused.
unsafe fn read_back_wrong(n: u8) -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{
    let a = [0u8; 4];
    let s = S { n, a };
    s.a[2]
}

fn main() {}
