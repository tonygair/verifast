// Negation of every signed type; the result has the operand's type (G173)

unsafe fn neg_i8(a: i8) -> i8
//@ req -127 <= a;
//@ ens result == 0 - a;
{
    -a
}

unsafe fn neg_i16(a: i16) -> i16
//@ req -32767 <= a;
//@ ens result == 0 - a;
{
    -a
}

unsafe fn neg_i64(a: i64) -> i64
//@ req 0 <= a;
//@ ens result == 0 - a;
{
    -a
}

unsafe fn neg_i128(a: i128) -> i128
//@ req 0 <= a;
//@ ens result == 0 - a;
{
    -a
}

unsafe fn neg_min(a: i16) -> i16
//@ req true;
//@ ens true;
{
    -a //~should_fail
}

fn main() {}
