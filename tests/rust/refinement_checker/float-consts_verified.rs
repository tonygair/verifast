// Ch28 F1: float constants. Two constants are the same value exactly if they have the same bits.
#![feature(f16)]
fn min32() -> f32
//@ req true;
//@ ens true;
{
    f32::MIN_POSITIVE
}
fn min16() -> f16 { f16::MIN_POSITIVE }
fn lit() -> f64
//@ req true;
//@ ens true;
{
    1.5
}

fn main() {}
