#![allow(dead_code)]
pub fn f<I: PartialEq + Copy>(a: I, b: I) -> bool { eq__VeriFast_wrapper(a, a) }
fn eq__VeriFast_wrapper<I: PartialEq + Copy>(mut x: I, mut y: I) -> bool {
    <I as PartialEq>::eq(&x, &y)
}
