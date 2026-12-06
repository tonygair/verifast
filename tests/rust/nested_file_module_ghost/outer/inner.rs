pub enum E { A(usize), B }

/*@

fix e_val(e: E) -> usize {
    match e {
        E::A(x) => x,
        E::B => 0
    }
}

@*/

pub unsafe fn get(e: E) -> usize
//@ req true;
//@ ens result == e_val(e);
{
    match e {
        E::A(x) => x,
        E::B => 0
    }
}

pub unsafe fn get_wrong(e: E) -> usize
//@ req true;
//@ ens result == e_val(e) + 1; //~should_fail
{
    match e {
        E::A(x) => x,
        E::B => 0
    }
}
