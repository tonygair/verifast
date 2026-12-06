// `a[0]` on an array: the length in the bounds check is a typesystem constant.
fn set_first(a: &mut [u32; 3]) {
    a[0] = 1;
}

fn main() {}
