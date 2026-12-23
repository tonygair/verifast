// Casts between slice pointers and pointers to structs with a slice tail. An `as` cast between two pointers whose pointees are both unsized
// keeps the pointer as it is: address, provenance and metadata (the Rust reference, "Pointer to pointer cast": the metadata is kept when both
// have the same kind). The metadata of a struct with a slice tail is the number of elements of the tail, not a number of bytes.
// What the cast gives depends on the layout of the struct:
// - a struct whose only field is the slice (as CStr) has the field at offset 0, so the bytes of the slice are the tail's;
// - for a struct with more fields and repr(Rust), Rust says nothing about the offset of the tail, so nothing follows.

#[repr(transparent)]
pub struct Bytes {
    inner: [u8],
}

pub struct Prefixed {
    len: usize,
    data: [u8],
}

/*@

pred <Bytes>.own(t, v) = true;

lem close_Bytes_fbc(t: thread_id_t, l: *Bytes)
    req (&(*l).inner as *u8)[..ptr_len(l)] |-> ?bs &*& slice_ptr_valid::<u8>(&(*l).inner as *u8, ptr_len(l)) == true;
    ens Bytes_full_borrow_content(t, l)();
{
    close Bytes_own(t, Bytes { inner: slice_of_elems(bs) });
    close Bytes_full_borrow_content(t, l)();
}

// The tail is the elements: as many as the metadata says, not one more (validity is given for the right length, so the array is what fails).
lem Bytes_fbc_wrong_len(t: thread_id_t, l: *Bytes)
    req (&(*l).inner as *u8)[..ptr_len(l) + 1] |-> ?bs &*& slice_ptr_valid::<u8>(&(*l).inner as *u8, ptr_len(l)) == true;
    ens Bytes_full_borrow_content(t, l)();
{
    close Bytes_own(t, Bytes { inner: slice_of_elems(bs) });
    close Bytes_full_borrow_content(t, l)(); //~should_fail
}

// The elements are u8s: an array of u16s is not the tail, even at the same address.
lem Bytes_fbc_wrong_elems(t: thread_id_t, l: *Bytes)
    req (&(*l).inner as *u8 as *u16)[..ptr_len(l)] |-> ?vs &*& slice_ptr_valid::<u8>(&(*l).inner as *u8, ptr_len(l)) == true;
    ens Bytes_full_borrow_content(t, l)();
{
    close Bytes_own(t, Bytes { inner: slice_of_elems([]) });
    close Bytes_full_borrow_content(t, l)(); //~should_fail
}

@*/

// A slice-only struct: the tail is the slice's bytes, with the slice's length.
unsafe fn bytes_from_slice(p: *const [u8]) -> *const Bytes
//@ req true;
//@ ens result as pointer == p as pointer &*& ptr_len(result) == p.len() &*& &(*result).inner as *u8 == p as *u8;
{
    p as *const Bytes
}

// From a slice of u16s: the metadata is kept, so the tail has as many bytes as the slice had u16s, not twice as many.
unsafe fn bytes_from_u16_slice(p: *const [u16]) -> *const Bytes
//@ req 1 <= p.len();
//@ ens ptr_len(result) == 2 * p.len(); //~should_fail
{
    p as *const Bytes
}

unsafe fn bytes_from_u16_slice_len(p: *const [u16]) -> *const Bytes
//@ req true;
//@ ens ptr_len(result) == p.len();
{
    p as *const Bytes
}

// A struct with a prefix and repr(Rust): the cast keeps the pointer, metadata included ...
unsafe fn prefixed_from_slice(p: *const [u8]) -> *const Prefixed
//@ req true;
//@ ens result as pointer == p as pointer &*& ptr_len(result) == p.len();
{
    p as *const Prefixed
}

// ... but where the tail is, is not known: not at the slice's address,
unsafe fn prefixed_tail_at_slice(p: *const [u8]) -> *const [u8]
//@ req pointer_within_limits(&(*(p as *Prefixed)).data) == true;
//@ ens result as *u8 == p as *u8; //~should_fail
{
    unsafe { &raw const (*(p as *const Prefixed)).data }
}

// nor right after the prefix.
unsafe fn prefixed_tail_after_len(p: *const [u8]) -> *const [u8]
//@ req pointer_within_limits(&(*(p as *Prefixed)).data) == true;
//@ ens result as *u8 as usize == p as *u8 as usize + std::mem::size_of::<usize>(); //~should_fail
{
    unsafe { &raw const (*(p as *const Prefixed)).data }
}

// The tail pointer has the struct pointer's metadata, whatever the offset.
unsafe fn prefixed_tail_len(p: *const Prefixed) -> *const [u8]
//@ req pointer_within_limits(&(*p).data) == true;
//@ ens result.len() == ptr_len(p);
{
    unsafe { &raw const (*p).data }
}

fn main() {}
