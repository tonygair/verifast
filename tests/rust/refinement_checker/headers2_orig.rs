#![allow(warnings)]
#![feature(stmt_expr_attributes, decl_macro)]
pub trait Get { fn get(&self) -> u64; }
pub struct P(pub *const u64);
impl Get for P { fn get(&self) -> u64 { 1 } }
// The lifetime of a `dyn` type can be 'static, a lifetime param or elided
pub fn dyn_static(b: Box<dyn Get>) -> Box<dyn Get> { b }
pub fn dyn_param<'a>(b: Box<dyn Get + 'a>) -> Box<dyn Get + 'a> { b }
pub fn dyn_elided(b: &dyn Get) -> &dyn Get { b }
pub fn opaque<'a>(x: &'a u64) -> impl Get + 'a { P(x as *const u64) }
#[must_use] #[cold] pub fn attributes() -> u8 { 1 }
#[cfg(not(no_such_cfg))] #[cfg_attr(not(no_such_cfg), inline(never))] pub fn cfg_attributes() -> u8 { 1 }
pub fn closures() -> u8 { let c = #[inline] #[allow(unused)] |x: u8| x; c(1) }
// After a macro definition, fns are compared as usual
pub macro decl($n:ident) { 1 }
pub macro decl_arms { ($n:ident) => { 2 } }
pub fn after_macros() -> u8 { 1 }
// Other crates cannot use this one
macro_rules! local { ($n:ident) => { pub fn $n() -> u8 { 1 } } }
local!(from_local);
fn main() {}
