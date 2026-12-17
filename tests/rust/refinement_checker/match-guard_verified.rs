fn long(s: &str) -> bool { s.len() > 3 }
fn f(o: Option<&str>) -> usize {
    if let Some(s) = o {
        if long(s) {
            return s.len();
        }
    }
    0
}
fn main() {}
