fn long(s: &str) -> bool { s.len() > 3 }
fn f(o: Result<&str, &str>, p: Result<&str, &str>) -> usize {
    match o {
        Ok(s) if long(s) => s.len(),
        _ => 0,
    }
}
fn main() {}
