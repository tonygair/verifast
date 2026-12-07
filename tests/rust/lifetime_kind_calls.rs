// See lifetime_kind_struct.rs. Type arguments of constructors, fixpoints, lemmas, predicates and predicate constructors, written or inferred.

/*@

inductive B<'a> = b('a);
fix same<'a>(x: 'a, y: 'a) -> bool { true }
fix lft_only<'a>() -> bool { true }
fix type_only<T>() -> bool { true }
fix is_b<t>(x: t) -> bool { true }
pred p<'a>() = true;
pred px<'a>(x: 'a) = true;
pred_ctor q<'a>(x: u8)() = true;
lem l<'a>() req true; ens true; {}
lem lx<'a>(x: 'a) req true; ens true; {}

lem ctor_written(d: option<u8>) req true; ens true; {
    assert is_b(b::<option<u8> >(d)) == true; //~should_fail
}

lem ctor_inferred(d: option<u8>) req true; ens true; {
    assert is_b(b(d)) == true; //~should_fail
}

lem fix_written() req true; ens true; {
    assert lft_only::<u8>() == true; //~should_fail
}

lem fix_inferred(d: option<u8>) req true; ens true; {
    assert same(d, d) == true; //~should_fail
}

lem fix_type_param<'a>() req true; ens true; {
    assert type_only::<'a>() == true; //~should_fail
}

lem lem_written() req true; ens true; {
    l::<u8>(); //~should_fail
}

lem lem_inferred(d: option<u8>) req true; ens true; {
    lx(d); //~should_fail
}

lem pred_written() req true; ens true; {
    close p::<u8>(); //~should_fail
}

lem pred_inferred(d: option<u8>) req true; ens true; {
    close px(d); //~should_fail
}

lem pred_ctor_written() req true; ens true; {
    close q::<u8>(1)(); //~should_fail
}

@*/

fn main() {}
