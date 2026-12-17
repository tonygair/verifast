pub struct Inner<F> {
    f: F,
}

pub struct HasF<F> {
    i: Inner<F>,
}

pub struct HasRaw {
    p: *mut u8,
}

/*@
lem has_f<F>()
    req true;
    ens is_Send(typeid(HasF<F>)) == true; //~should_fail
{}

lem has_raw()
    req true;
    ens is_Send(typeid(HasRaw)) == true; //~should_fail
{}

lem has_f_ok<F>()
    req is_Send(typeid(F)) == true;
    ens is_Send(typeid(HasF<F>)) == true;
{}
@*/

fn main() {}
