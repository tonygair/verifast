fn long(s: &str) -> bool { s.len() > 3 }
fn f(o: Option<(&str, &str)>) -> usize {
    if let Some(s) = o {
        if long(s.1) {
            return s.0.len();
        }
    }
    0
}
fn main() {}
