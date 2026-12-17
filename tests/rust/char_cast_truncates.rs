// SOUNDNESS (G413): a cast from char to a smaller integer type drops the higher bits: '\u{141}' as u8 is 65, not 321.

fn small(x: u8)
//@ req true;
//@ ens x <= 255;
{
}

fn wrong()
//@ req true;
//@ ens true;
{
    let c: char = '\u{141}';
    let v = c as u8;
    small(v);
    //@ assert false; //~should_fail
}

fn wrong_u8()
//@ req true;
//@ ens true;
{
    let c: char = '\u{141}';
    let v = c as u8;
    //@ assert v == 321; //~should_fail
}

fn wrong_i8()
//@ req true;
//@ ens true;
{
    let c: char = '\u{80}';
    let v = c as i8;
    //@ assert v == 128; //~should_fail
}

fn wrong_u16()
//@ req true;
//@ ens true;
{
    let c: char = '\u{10000}';
    let v = c as u16;
    //@ assert v == 65536; //~should_fail
}

fn wrong_i16()
//@ req true;
//@ ens true;
{
    let c: char = '\u{8000}';
    let v = c as i16;
    //@ assert v == 32768; //~should_fail
}

// Any char
unsafe fn wrong_any(c: char) -> u8
//@ req true;
//@ ens result == c as u32; //~should_fail
{
    c as u8
}

fn good()
//@ req true;
//@ ens true;
{
    let c: char = '\u{141}';
    let v = c as u8;
    //@ assert v == 65;
    let d: char = '\u{80}';
    let w = d as i8;
    //@ assert w == -128;
    let e: char = '\u{10000}';
    let x = e as u16;
    //@ assert x == 0;
    let f: char = '\u{8000}';
    let y = f as i16;
    //@ assert y == -32768;
}

// Nothing is lost if the value fits.
unsafe fn good_fits(c: char) -> u8
//@ req 0 <= c as u32 && c as u32 < 128;
//@ ens result == c as u32;
{
    c as u8
}

// Every char fits in these.
unsafe fn good_wide(c: char)
//@ req true;
//@ ens true;
{
    let a = c as u32;
    let b = c as i32;
    let d = c as u64;
    let e = c as i64;
    let f = c as u128;
    let g = c as usize;
    let h = c as isize;
    //@ assert a == c && b == c && d == c && e == c && f == c && g == c && h == c;
}

fn good_to_char(x: u8) -> char
//@ req true;
//@ ens result == x;
{
    x as char
}

fn main() {}
