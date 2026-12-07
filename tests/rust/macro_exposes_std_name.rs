// SOUNDNESS (G348): the name `todo` need not mean the macro of the standard library. Here the output of m gives it another meaning.

#[macro_export]
macro_rules! m { //~should_fail
    () => {
        macro_rules! todo { ($x:ident . $i:ident) => { $i!("/part.rs"); } }
        todo!(x.include);
    }
}

fn main() {}
