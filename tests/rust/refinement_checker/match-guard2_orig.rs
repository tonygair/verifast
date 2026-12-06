fn long(s: &str) -> bool { s.len() > 3 }
fn f(o: Option<(&str, &str)>) -> usize {
    match o {
        Some(s) if long(s.0) => s.0.len(),
        _ => 0,
    }
}
fn main() {}
