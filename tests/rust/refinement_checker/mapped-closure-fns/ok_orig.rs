#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Source<'a> {
    fn next(&mut self) -> Option<(usize, usize)>;
    fn text(&self) -> &'a str;
}

pub struct M<'a, S>(pub S, pub S, pub usize, pub &'a str);

impl<'a, S: Source<'a>> M<'a, S> {
    pub fn next(&mut self) -> Option<(usize, &'a str)> {
        self.0.next().map(|(a, b)| unsafe { (a, self.0.text().get_unchecked(a..b)) })
    }
}

fn main() {}
