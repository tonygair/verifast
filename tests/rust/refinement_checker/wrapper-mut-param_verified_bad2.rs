#![allow(dead_code)]
pub fn f<I: PartialEq + Copy>(a: I, b: I) -> bool { eq__VeriFast_wrapper(a, b) }
fn eq__VeriFast_wrapper<I: PartialEq + Copy>(mut x: I, mut y: I) -> bool {
    x = y;
    <I as PartialEq>::eq(&x, &y)
}
