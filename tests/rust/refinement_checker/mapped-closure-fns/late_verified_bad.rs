// d03 of round29-closurefn: borrowed for Some only
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Source<'a> {
    fn next(&mut self) -> Option<(usize, usize)>;
    fn text(&self) -> &'a str;
}

pub struct M<'a, S>(pub S, pub S, pub usize, pub &'a str);

impl<'a, S: Source<'a>> M<'a, S> {
    unsafe fn next__VeriFast_closure<'b>(m: &'b S, x: (usize, usize)) -> (usize, &'a str) {
        let (a, b) = x;
        unsafe { (a, m.text().get_unchecked(a..b)) }
    }

    pub fn next(&mut self) -> Option<(usize, &'a str)> {
        let r = self.0.next();
        match r {
            None => None,
            Some(x) => Some(unsafe {
                let m = &self.0;
                Self::next__VeriFast_closure(&*m, x) }),
        }
    }
}

fn main() {}
