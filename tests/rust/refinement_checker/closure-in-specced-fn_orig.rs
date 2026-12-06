// A closure in a function whose text differs between the two crates (here: a spec added to the function).
// The closure bodies are compared on their own; their inputs are the MIR body's arguments.

pub fn byteset(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0, |a, &b| (b as u64) | a)
}

fn main() {}
