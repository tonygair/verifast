// Fix round for Part A (statement-scoped `let_lft`, designs/PROPOSAL_verifast_ch21_three_limits_2026-12-16.md):
// - a char literal with a longer escape (`'\u{41}'`, `'\x41'`) in the scoped statement no longer swallows the `;` that ends
//   it (attack A02: the preprocessor took `'\u` for a lifetime and the closing quote for the start of another char literal);
// - a block that is the condition or scrutinee of an `if`, `else if`, `match` or `while` does not end the scope before the
//   body (review C2: `if { c } { .. }`).
// Each `ok_` function verifies only if the scope ends where it should: `end_lifetime(k)` right after the statement needs the
// whole lifetime token back. The should_fail lines use 'k after the scope (attack A02).
// Run with -ignore_unwind_paths -allow_should_fail -allow_dead_code.

#![allow(dead_code)]
#![allow(unused)]

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn needs_token<'a>()
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
}

unsafe fn ok_char_unicode_escape()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    let _c = '\u{41}';
    //@ end_lifetime(k);
}

unsafe fn ok_char_hex_escape()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    let _c = '\x41';
    //@ end_lifetime(k);
}

unsafe fn ok_char_quote_escape()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    let _c = ['\'', '\\', '\u{7d}'];
    //@ end_lifetime(k);
}

// Attack A02: 'k is out of scope after the statement.
unsafe fn bad_char_unicode_escape()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    let _c = '\u{41}';
    needs_token/*@::<'k>@*/(); //~should_fail
    //@ end_lifetime(k);
}

unsafe fn ok_if_block_condition(c: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if { c } { needs_token/*@::<'k>@*/(); }
    //@ end_lifetime(k);
}

unsafe fn ok_else_if_block_condition(c: bool, d: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if c { nop(); } else if { d } { needs_token/*@::<'k>@*/(); } else { nop(); }
    //@ end_lifetime(k);
}

unsafe fn ok_if_operator_block_condition(c: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if c == { true } { needs_token/*@::<'k>@*/(); }
    //@ end_lifetime(k);
}

unsafe fn ok_match_block_scrutinee(x: u8)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    match { x } { 0 => needs_token/*@::<'k>@*/(), _ => nop() }
    //@ end_lifetime(k);
}

unsafe fn ok_while_block_condition()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    while { false } { needs_token/*@::<'k>@*/(); }
    //@ end_lifetime(k);
}

pub struct P { a: u8 }

unsafe fn ok_if_let_struct_pattern(p: P)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if let P { a } = p { needs_token/*@::<'k>@*/(); }
    //@ end_lifetime(k);
}

// The scope still ends at the end of the whole `if` (here the `else` body uses 'k after a block condition).
unsafe fn bad_after_if_block_condition(c: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if { c } { nop(); } else { nop(); }
    needs_token/*@::<'k>@*/(); //~should_fail
    //@ end_lifetime(k);
}

fn main() {}
