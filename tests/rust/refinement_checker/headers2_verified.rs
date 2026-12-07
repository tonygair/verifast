#![allow(warnings)]
#![feature(stmt_expr_attributes, decl_macro)]
pub trait Get { fn get(&self) -> u64; }
pub struct P(pub *const u64);
impl Get for P { fn get(&self) -> u64 { 1 } }
// The lifetime of a `dyn` type can be 'static, a lifetime param or elided
pub fn dyn_static(b: Box<dyn Get>) -> Box<dyn Get> { let r = b; r }
pub fn dyn_param<'b>(b: Box<dyn Get + 'b>) -> Box<dyn Get + 'b> { let r = b; r }
pub fn dyn_elided(b: &dyn Get) -> &dyn Get { let r = b; r }
pub fn opaque<'a>(x: &'a u64) -> impl Get + 'a { let p = P(x as *const u64); p }
#[must_use] #[cold] pub fn attributes() -> u8 { let r = 1; r }

#[cfg(not(no_such_cfg))] #[cfg_attr(not(no_such_cfg), inline(never))] pub fn cfg_attributes() -> u8 { let r = 1; r }
pub fn closures() -> u8 { let c = #[inline] #[allow(unused)] |x: u8| x; let r = c(1); r }
// After a macro definition, fns are compared as usual
pub macro decl($n:ident) { 1 }
pub macro decl_arms { ($n:ident) => { 2 } }
pub fn after_macros() -> u8 { let r = 1; r }
// Other crates cannot use this one
macro_rules! local { ($n:ident) => { pub fn $n() -> u8 { let r = 1; r } } }
local!(from_local);
fn main() {}
