fn long(s: &str) -> bool { s.len() > 3 }
fn f(o: Result<&str, &str>, p: Result<&str, &str>) -> usize {
    if let Ok(s) = o {
        if let Ok(q) = p {
            if long(q) {
                return s.len();
            }
        }
    }
    0
}
fn main() {}
