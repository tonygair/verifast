// `&P { x: 0 }` is a constant, which VeriFast does not verify. P's own is false by default, but safe code can copy a P out of the result (G280).
#![allow(dead_code)]

pub struct P { x: i32 }
impl Copy for P {}
impl Clone for P {
    fn clone(&self) -> P {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

pub fn get() -> &'static P {
    let r: &'static P = &P { x: 0 }; //~should_fail
    //@ leak <&'static P>.own(_, _);
    r
}

fn main() {}
