// The refinement checker on a default trait method whose verified version has a spec: its body mentions the
// trait's implicit type parameter `Self` (here through `self.next()`).

pub unsafe trait Searcher {
    fn next(&mut self) -> usize;

    fn next_twice(&mut self) -> usize
    //@ req true;
    //@ ens true;
    {
        self.next();
        self.next()
    }
}
