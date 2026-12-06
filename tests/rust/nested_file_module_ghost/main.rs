// Ghost declarations in a module whose source file is two levels down (outer/inner.rs) belong to that module:
// they name the module's own types and enum constructors without paths.

mod outer;

fn main() {}
