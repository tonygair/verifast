// The named fn is called for None, too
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
        let m = &self.0;
        match r {
            None => {
                unsafe { Self::next__VeriFast_closure(&*m, (0, 0)) };
                None
            },
            Some(x) => Some(unsafe { Self::next__VeriFast_closure(&*m, x) }),
        }
    }
}

fn main() {}
