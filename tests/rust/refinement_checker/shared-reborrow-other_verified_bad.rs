// Another reference
pub fn f<'a>(x: &'a u8, z: &'a u8) -> &'a u8 {
    let y = &*z;
    y
}

fn main() {}
