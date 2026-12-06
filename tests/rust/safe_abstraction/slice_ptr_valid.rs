// The ownership of a `&[T]` or `&mut [T]` includes `slice_ptr_valid`: the pointer is non-null and aligned, the elements take
// at most isize::MAX bytes and, if they take any bytes, they are within the limits of the allocation.

// One past the end is within limits. If the slice is empty, that does not follow from the ownership of the reference.
pub fn end<'a, T>(s: &'a [T]) -> *const T {
    let p = s.as_ptr();
    //@ open [_]slice_share::<T>()('a, _t, s);
    if size_of::<T>() == 0 || s.len() == 0 {
        p
    } else {
        unsafe { p.add(s.len()) }
    }
}

pub fn past_end<'a, T>(s: &'a [T]) -> *const T {
    let p = s.as_ptr();
    //@ open [_]slice_share::<T>()('a, _t, s);
    if size_of::<T>() == 0 || s.len() == 0 {
        p
    } else {
        unsafe { p.add(s.len()).add(1) } //~should_fail
    }
}

/*@

lem shared_facts<T>(k: lifetime_t, t: thread_id_t, l: *[T])
    req [_](<[T]>.share(k, t, l));
    ens l as usize != 0 &*& l as usize % std::mem::align_of::<T>() == 0 &*& l.len() * std::mem::size_of::<T>() <= isize::MAX;
{
    open [_]slice_share::<T>()(k, t, l);
}

lem mutable_facts<T>(t: thread_id_t, l: *[T])
    req <[T]>.full_borrow_content(t, l)();
    ens <[T]>.full_borrow_content(t, l)() &*& l as usize % std::mem::align_of::<T>() == 0;
{
    open slice_full_borrow_content::<T>(t, l)();
    close slice_full_borrow_content::<T>(t, l)();
}

// The size of T is not known to be positive, so this does not bound the length.
lem len_bound<T>(k: lifetime_t, t: thread_id_t, l: *[T])
    req [_](<[T]>.share(k, t, l));
    ens l.len() <= isize::MAX; //~should_fail
{
    open [_]slice_share::<T>()(k, t, l);
}

// The pointer of an empty slice need not be within the limits of an allocation.
lem empty_limits<T>(k: lifetime_t, t: thread_id_t, l: *[T])
    req [_](<[T]>.share(k, t, l)) &*& l.len() == 0;
    ens pointer_within_limits(strip_pointer_metadata(l as pointer) as *T) == true; //~should_fail
{
    open [_]slice_share::<T>()(k, t, l);
}

// Nor that of a slice of zero-sized elements.
lem zst_limits<T>(k: lifetime_t, t: thread_id_t, l: *[T])
    req [_](<[T]>.share(k, t, l)) &*& std::mem::size_of::<T>() == 0;
    ens pointer_within_limits(strip_pointer_metadata(l as pointer) as *T) == true; //~should_fail
{
    open [_]slice_share::<T>()(k, t, l);
}

// An empty slice at any non-null, aligned pointer is a valid slice reference.
lem empty_anywhere<T>(k: lifetime_t, t: thread_id_t, l: *[T])
    req l.len() == 0 &*& (strip_pointer_metadata(l as pointer) as *T) as usize != 0 &*&
        (strip_pointer_metadata(l as pointer) as *T) as usize % std::mem::align_of::<T>() == 0;
    ens [_](<[T]>.share(k, t, l));
{
    close array_share::<T>(k, t, strip_pointer_metadata(l as pointer) as *T, 0);
    close slice_share::<T>()(k, t, l);
    leak slice_share::<T>()(k, t, l);
}

// But not at an arbitrary pointer.
lem empty_dangling<T>(k: lifetime_t, t: thread_id_t, l: *[T])
    req l.len() == 0;
    ens [_](<[T]>.share(k, t, l));
{
    close array_share::<T>(k, t, strip_pointer_metadata(l as pointer) as *T, 0);
    close slice_share::<T>()(k, t, l); //~should_fail
}

lem empty_dangling_mut<T>(t: thread_id_t, l: *[T])
    req array::<T>(l as *T, l.len(), []) &*& l.len() == 0;
    ens <[T]>.full_borrow_content(t, l)();
{
    close foreach([], own::<T>(t));
    close slice_full_borrow_content::<T>(t, l)(); //~should_fail
}

@*/

fn main() {}
