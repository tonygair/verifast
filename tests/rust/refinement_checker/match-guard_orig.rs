fn long(s: &str) -> bool { s.len() > 3 }
fn f(o: Option<&str>) -> usize {
    match o {
        Some(s) if long(s) => s.len(),
        _ => 0,
    }
}
fn main() {}
