// A ghost inductive type has no memory layout, so it has no size (unlike a Rust enum; see enum_size.rs).
// This is a type checking error, which ends the checking of the whole file; hence the separate file.

/*@

inductive tree = leaf | node(tree, i32, tree);

lem ghost_inductive_no_size()
    req true;
    ens std::mem::size_of::<tree>() >= 0; //~should_fail
{
}

@*/

fn main() {}
