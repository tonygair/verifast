// The layout of `repr(C)` structs, as given by the Rust reference: each field is placed at the end of the previous one, rounded up to
// its own alignment; the size is the end of the last field, rounded up to the alignment of the struct.
#![feature(ptr_alignment_type)]
use std::alloc::Layout;
use std::marker::PhantomData;
use std::mem::Alignment;
use std::sync::atomic::AtomicUsize;

#[repr(C, align(2))]
struct Inner<T> {
    strong: AtomicUsize,
    weak: AtomicUsize,
    data: T,
}

struct InnerRust<T> {
    strong: AtomicUsize,
    weak: AtomicUsize,
    data: T,
}

#[repr(C, packed)]
struct InnerPacked {
    b: u8,
    n: AtomicUsize,
}

#[repr(C)]
struct Mixed {
    b: u8,
    p: PhantomData<AtomicUsize>,
    n: AtomicUsize,
    c: u8,
}

#[repr(C, align(64))]
struct Aligned {
    b: u8,
}

#[repr(C)]
struct HasHuge<T> {
    x: T,
    n: AtomicUsize,
}

#[repr(C)]
struct ThreeHuge<T> {
    x: T,
    y: T,
    z: T,
    b: u8,
}

// Positive: what Arc's `data_offset` needs. Together with `inner_data` below, the result is the offset of the field `data`.
unsafe fn data_offset<T>(ptr: *const T) -> usize
//@ req std::mem::size_of_val(ptr) <= isize::MAX &*& std::mem::align_of_val(ptr) == std::mem::align_of::<T>();
//@ ens result == align_up(16, std::mem::align_of::<T>());
{
    //@ inner_unit_layout();
    let alignment = unsafe { Alignment::of_val_raw(ptr) };
    let layout = Layout::new::<Inner<()>>();
    layout.size() + layout.padding_needed_for(alignment)
}

// The padding is not always 0.
unsafe fn padding_is_not_zero(layout: Layout, alignment: Alignment) -> usize
//@ req true;
//@ ens result == 0; //~should_fail
{
    layout.padding_needed_for(alignment)
}

// The rounded size can be isize::MAX + 1 (size isize::MAX, alignment 2).
unsafe fn rounded_size_bound_is_tight(layout: Layout, alignment: Alignment) -> usize
//@ req true;
//@ ens align_up(layout.size(), alignment.as_nonzero_usize().get()) <= isize::MAX; //~should_fail
{
    layout.padding_needed_for(alignment)
}

// `of_val_raw` needs the size of the value to fit in isize.
unsafe fn of_val_raw_too_big(ptr: *const [u8]) -> Alignment
//@ req true;
//@ ens true;
{
    Alignment::of_val_raw(ptr) //~should_fail
}

fn main() {}

/*@

lem inner_weak<T>(p: *Inner<T>)
    req true;
    ens &(*p).weak as usize == p as usize + 8;
{
    align_up_unique(8, 8, 1);
}

lem inner_data<T>(p: *Inner<T>)
    req true;
    ens &(*p).data as usize == p as usize + align_up(16, std::mem::align_of::<T>());
{
    align_up_unique(8, 8, 1);
}

lem inner_unit_layout()
    req true;
    ens std::mem::size_of::<Inner<()>>() == 16 &*& std::mem::align_of::<Inner<()>>() == 8;
{
    align_up_unique(8, 8, 1);
    align_up_unique(16, 1, 16);
    c_struct_layout::<Inner<()>>();
    align_up_unique(16, 8, 2);
}

lem mixed_layout(p: *Mixed)
    req true;
    ens &(*p).n as usize == p as usize + 8 &*& &(*p).c as usize == p as usize + 16 &*&
        std::mem::size_of::<Mixed>() == 24 &*& std::mem::align_of::<Mixed>() == 8;
{
    align_up_unique(1, 8, 1);
    align_up_unique(16, 1, 16);
    c_struct_layout::<Mixed>();
    align_up_unique(17, 8, 3);
}

lem aligned_layout()
    req true;
    ens std::mem::size_of::<Aligned>() == 64 &*& std::mem::align_of::<Aligned>() == 64;
{
    c_struct_layout::<Aligned>();
    align_up_unique(1, 64, 1);
}

// A wrong offset: the padding before `n` is forgotten.
lem mixed_wrong_offset(p: *Mixed)
    req true;
    ens true;
{
    mixed_layout(p);
    assert &(*p).n as usize == p as usize + 1; //~should_fail
}

// A wrong size: the padding at the end is forgotten.
lem mixed_wrong_size(p: *Mixed)
    req true;
    ens true;
{
    mixed_layout(p);
    assert std::mem::size_of::<Mixed>() == 17; //~should_fail
}

// A repr(Rust) struct gets no offsets, no size and no alignment.
lem rust_no_offset<T>(p: *InnerRust<T>)
    req true;
    ens true;
{
    align_up_unique(8, 8, 1);
    assert &(*p).weak as usize == p as usize + 8; //~should_fail
}

lem rust_no_layout()
    req true;
    ens true;
{
    c_struct_layout::<InnerRust<()>>(); //~should_fail
}

// A packed struct does not get the unpacked layout.
lem packed_no_offset(p: *InnerPacked)
    req true;
    ens true;
{
    align_up_unique(1, 8, 1);
    assert &(*p).n as usize == p as usize + 8; //~should_fail
}

lem packed_no_layout()
    req true;
    ens true;
{
    c_struct_layout::<InnerPacked>(); //~should_fail
}

// Consistency for types that are too big. The size of HasHuge<T> is at least isize::MAX here, since it has a field of that size. If its
// alignment were known to be 8, its size would also be at most isize::MAX - 7.
lem huge_no_layout<T>()
    req std::mem::size_of::<T>() == isize::MAX &*& std::mem::align_of::<T>() == 1;
    ens true;
{
    assert std::mem::size_of::<HasHuge<T>>() >= isize::MAX;
    assert isize::MAX == 9223372036854775807;
    align_up_unique(isize::MAX, 8, 1152921504606846976);
    assert c_struct_end(typeid(HasHuge<T>)) == 9223372036854775816;
    c_struct_layout::<HasHuge<T>>(); //~should_fail
}

// The offset of a field of such a type can exceed usize::MAX. So it must not be assumed that the address of any field fits in usize.
lem huge_offset_is_consistent<T>(p: *ThreeHuge<T>)
    req std::mem::size_of::<T>() == isize::MAX &*& std::mem::align_of::<T>() == 1 &*& 0 <= p as usize;
    ens true;
{
    align_up_unique(9223372036854775807, 1, 9223372036854775807);
    align_up_unique(18446744073709551614, 1, 18446744073709551614);
    align_up_unique(27670116110564327421, 1, 27670116110564327421);
    assert &(*p).b as usize == p as usize + 27670116110564327421;
    assert &(*p).b as usize <= usize::MAX; //~should_fail
}

@*/
