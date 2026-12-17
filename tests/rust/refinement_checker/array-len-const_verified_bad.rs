// `a[0]` on an array: the length in the bounds check is a typesystem constant.
fn set_first(a: &mut [u32; 3]) {
    let v = 1;
    a[1] = v; // another element
}

fn main() {}
