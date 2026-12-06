// verifast_options{wrapping_arithmetic ignore_unwind_paths}

// -wrapping_arithmetic: `+ - *`, negation and shifts may overflow. A result that is provably in range is exact. Otherwise
// only the limits of the type are known: neither the mathematical value nor any other can be proved (should_fail).

macro_rules! int_tests {
    ($m:ident, $t:ident) => {
        mod $m {
            unsafe fn any(a: $t, b: $t) -> $t
            //@ req true;
            //@ ens true;
            {
                let mut x = a + b;
                x -= b;
                x *= a;
                let y = x - b * a;
                (y << b) >> a
            }
        }
    };
}

int_tests!(t_u8, u8);
int_tests!(t_u16, u16);
int_tests!(t_u32, u32);
int_tests!(t_u64, u64);
int_tests!(t_u128, u128);
int_tests!(t_usize, usize);
int_tests!(t_i8, i8);
int_tests!(t_i16, i16);
int_tests!(t_i32, i32);
int_tests!(t_i64, i64);
int_tests!(t_i128, i128);
int_tests!(t_isize, isize);

// In range: exact

unsafe fn add_exact(a: u8, b: u8) -> u8
//@ req a + b <= 255;
//@ ens result == a + b;
{
    a + b
}

unsafe fn sub_exact(a: i16, b: i16) -> i16
//@ req -32768 <= a - b &*& a - b <= 32767;
//@ ens result == a - b;
{
    a - b
}

unsafe fn mul_exact(a: usize) -> usize
//@ req a <= 1000;
//@ ens result == a * 3;
{
    a * 3
}

unsafe fn neg_exact_i8(a: i8) -> i8
//@ req a != -128;
//@ ens result == 0 - a;
{
    -a
}

unsafe fn neg_exact_isize(a: isize) -> isize
//@ req 0 <= a;
//@ ens result == 0 - a;
{
    -a
}

unsafe fn compound_exact(a: u32) -> u32
//@ req a <= 10;
//@ ens result == a + 5;
{
    let mut x = a;
    x += 5;
    x
}

// Out of range: the limits of the type

unsafe fn add_limits(a: u8, b: u8) -> u8
//@ req true;
//@ ens 0 <= result &*& result <= 255;
{
    let r = a + b;
    //@ produce_limits(r);
    r
}

unsafe fn neg_limits(a: i8) -> i8
//@ req true;
//@ ens -128 <= result &*& result <= 127;
{
    let r = -a;
    //@ produce_limits(r);
    r
}

unsafe fn add_not_mathematical(a: u8, b: u8) -> u8
//@ req true;
//@ ens result == a + b; //~should_fail
{
    a + b
}

unsafe fn sub_not_mathematical(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == a - b; //~should_fail
{
    a - b
}

unsafe fn mul_not_mathematical(a: i32, b: i32) -> i32
//@ req true;
//@ ens result == a * b; //~should_fail
{
    a * b
}

unsafe fn neg_not_mathematical(a: i64) -> i64
//@ req true;
//@ ens result == 0 - a; //~should_fail
{
    -a
}

unsafe fn compound_not_mathematical(a: u16) -> u16
//@ req true;
//@ ens result == a + 1; //~should_fail
{
    let mut x = a;
    x += 1;
    x
}

// No contradiction: an overflow that certainly happens can be reached

unsafe fn add_overflows(a: u8) -> u8
//@ req a == 255;
//@ ens false; //~should_fail
{
    a + 1
}

unsafe fn neg_overflows(a: i8) -> i8
//@ req a == -128;
//@ ens false; //~should_fail
{
    -a
}

unsafe fn shl_overflows(a: u8, n: i32) -> u8
//@ req n == -1;
//@ ens false; //~should_fail
{
    a << n
}

// Rust masks the shift amount: `a << 8` is `a` for a u8, not 0

unsafe fn shl_masked(a: u8, n: u32) -> u8
//@ req a == 1 &*& n == 8;
//@ ens result == 0; //~should_fail
{
    a << n
}

unsafe fn shr_masked(a: i32, n: u32) -> i32
//@ req a == 1 &*& n == 32;
//@ ens result == 0; //~should_fail
{
    a >> n
}

unsafe fn shr_negative(a: i8) -> i8
//@ req a == -1;
//@ ens 0 <= result; //~should_fail
{
    a >> 1
}

// One evaluation has one value, however often it is read

unsafe fn same_value(a: u8, b: u8) -> bool
//@ req true;
//@ ens result == true;
{
    let x = a + b;
    let y = x;
    x == y && x - y == 0
}

// Nothing is known about how two evaluations compare: neither that they are equal (they are) nor that they differ

unsafe fn two_evaluations_equal(a: u8, b: u8) -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let x = a + b;
    let y = a + b;
    x == y
}

unsafe fn two_evaluations_differ(a: u8, b: u8) -> bool
//@ req true;
//@ ens result == false; //~should_fail
{
    let x = a + b;
    let y = a + b;
    x == y
}

unsafe fn two_evaluations_contradict(a: u8)
//@ req a == 255;
//@ ens true;
{
    let x = a + 1;
    let y = a + 1;
    if x != y {
        //@ assert false; //~should_fail
    }
}

// A value of the type need not be more than the operand

unsafe fn grows(a: usize) -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    a + 1 > a
}

// Division and remainder are not affected: rustc's own check (a zero divisor) panics before the operation. (Signed
// division is not supported, with or without this option: the check for MIN / -1 is a `&` of two bools.)

unsafe fn quotient_plus_remainder(a: u32, b: u32) -> u32
//@ req true;
//@ ens b != 0;
{
    a / b + a % b
}

// Memory safety still needs a bound that survives the overflow

unsafe fn index_needs_bounds(p: *const u8, i: usize) -> u8
//@ req p[..10] |-> ?vs &*& i < 10;
//@ ens p[..10] |-> vs;
{
    *p.add(i + 1) //~should_fail
}

const FOLDED: u8 = 200u8.wrapping_add(100);

unsafe fn const_context() -> u8
//@ req true;
//@ ens result == 44;
{
    FOLDED
}

fn main() {}
