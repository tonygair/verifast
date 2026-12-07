// verifast_options{allow_should_fail allow_dead_code}

// If `&'a [T]` is Send, then T is Sync. Not the other way round (see G284).

/*@

lem to_sync<'a, T>()
    req is_Send(typeid(&'a [T])) == true;
    ens is_Sync(typeid(T)) == true;
{
    is_Send_slice_ref::<'a, T>();
}

lem needs_send<'a, T>()
    req true;
    ens is_Sync(typeid(T)) == true;
{
    is_Send_slice_ref::<'a, T>(); //~should_fail
}

lem not_the_other_way<'a, T>()
    req is_Sync(typeid(T)) == true;
    ens is_Send(typeid(&'a [T])) == true; //~should_fail
{}

lem consistent<'a, T>()
    req is_Send(typeid(&'a [T])) == true;
    ens false; //~should_fail
{
    is_Send_slice_ref::<'a, T>();
}

@*/

fn main() {}
