// verifast_options{ignore_unwind_paths}

// Slices whose element type mentions a lifetime (G124)

unsafe fn first<'a, 'b>(s: &'b [&'a u8]) -> &'a u8
//@ req [?f](s as *&'a u8)[..s.len()] |-> ?vs &*& 1 <= s.len();
//@ ens [f](s as *&'a u8)[..s.len()] |-> vs &*& result == nth(0, vs);
{
    s[0]
}

unsafe fn set<'a, 'b>(s: &'b mut [&'a u8], x: &'a u8)
//@ req (s as *&'a u8)[..s.len()] |-> ?vs &*& 1 <= s.len();
//@ ens (s as *&'a u8)[..s.len()] |-> ?_;
{
    s[0] = x;
}

// A reborrow asks for evidence that the elements are there.
unsafe fn reborrow_slice<'a, 'b>(s: &'b [&'a u8]) -> &'b [&'a u8]
//@ req [?f](s as *&'a u8)[..s.len()] |-> ?vs;
//@ ens [f](s as *&'a u8)[..s.len()] |-> vs &*& result == s;
{
    &*s
}

unsafe fn other_lifetime<'a, 'b, 'c>(s: &'b [&'a u8]) -> &'a u8
//@ req [?f](s as *&'c u8)[..s.len()] |-> ?vs &*& 1 <= s.len();
//@ ens true;
{
    s[0] //~should_fail
}

fn main() {}
