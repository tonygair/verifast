// The size of a Rust struct or enum is at least the size of each of its fields. Nothing more is known: not the sum of the field
// sizes, not an enum's tag. Ghost inductive types have no size (ghost_inductive_no_size.rs).
use std::ptr::NonNull;

enum Empty0 {
    Only,
}

enum Two {
    A(u32, u32),
    B(u64),
}

enum Gen<T> {
    A(T),
    B,
}

struct Node<T> {
    next: Option<NonNull<Node<T>>>,
    value: T,
}

struct Pair<const N: usize> {
    x: [u8; N],
    y: [u8; N],
}

struct Dup<T> {
    x: T,
    y: T,
}

struct Arrays {
    x: [u32; 3],
    y: [u64; 0],
}

trait Tr {
    type A;
}

impl Tr for u8 {
    type A = Knot;
}

struct Knot {
    x: <u8 as Tr>::A,
    y: u8,
}

// Positive: the biggest field gives the best lower bound.
fn two_at_least_8() -> usize
//@ req true;
//@ ens result >= 8;
{
    std::mem::size_of::<Two>()
}

// The variants are not added up (the real size is 16: tag and padding, then 8 bytes shared by A and B).
fn two_variants_not_summed() -> usize
//@ req true;
//@ ens result >= 16; //~should_fail
{
    std::mem::size_of::<Two>()
}

// No size is claimed for the tag (`Option<NonNull<T>>` has none).
fn no_tag_claimed() -> usize
//@ req true;
//@ ens result > std::mem::size_of::<std::ptr::NonNull<u8>>(); //~should_fail
{
    std::mem::size_of::<Option<NonNull<u8>>>()
}

// `NonNull<T>` is as big as a pointer to T, which is a fat one for a slice (the real size is 16).
fn nonnull_slice_is_not_thin() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<usize>(); //~should_fail
{
    std::mem::size_of::<NonNull<[u8]>>()
}

// A one-variant enum without fields is zero-sized.
fn empty_enum_positive_claim() -> usize
//@ req true;
//@ ens result > 0; //~should_fail
{
    std::mem::size_of::<Empty0>()
}

fn reachable_null_write() -> usize
//@ req true;
//@ ens true;
{
    let n = std::mem::size_of::<Empty0>();
    if n == 0 {
        let p = n as *mut u8;
        unsafe { *p = 1; } //~should_fail
    }
    n
}

// A generic variant says no more than its type argument does.
fn gen_positive_claim<T>() -> usize
//@ req true;
//@ ens result > 0; //~should_fail
{
    std::mem::size_of::<Gen<T>>()
}

// Positive: what safe_abstraction/linked_list needs. The bound goes through the enum, NonNull and the pointer.
fn node_positive<T>() -> usize
//@ req true;
//@ ens result > 0;
{
    std::mem::size_of::<Node<T>>()
}

// Positive: an array of known, positive length is at least as big as one element.
fn arrays_at_least_4() -> usize
//@ req true;
//@ ens result >= 4;
{
    std::mem::size_of::<Arrays>()
}

// An array of length 0 says nothing about its element type.
fn empty_array_not_counted() -> usize
//@ req true;
//@ ens result >= 8; //~should_fail
{
    std::mem::size_of::<Arrays>()
}

/*@

// The lemma std::alloc::is_valid_layout_size_of_align_of says that the size of every type is at most isize::MAX. Ghost code can
// apply it to types that are too big, which rustc refuses to lay out. If the size were also at least the sum of the field sizes,
// or at least the size of an array field, that would prove false.
lem size_at_most_isize_max<T>()
    req true;
    ens std::mem::size_of::<T>() <= isize::MAX;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    is_power_of_2_pos(std::mem::align_of::<T>());
    div_rem_nonneg(isize::MAX, std::mem::align_of::<T>());
}

lem too_big_array_is_consistent()
    req true;
    ens true;
{
    size_at_most_isize_max::<Pair<18446744073709551615>>();
    assert std::mem::size_of::<Pair<18446744073709551615>>() <= isize::MAX;
    assert std::mem::size_of::<Pair<18446744073709551615>>() >= 18446744073709551615; //~should_fail
}

lem too_big_sum_is_consistent<T>()
    req std::mem::size_of::<T>() == isize::MAX;
    ens true;
{
    size_at_most_isize_max::<Dup<T>>();
    assert std::mem::size_of::<Dup<T>>() == isize::MAX;
    assert std::mem::size_of::<Dup<T>>() >= 2 * std::mem::size_of::<T>(); //~should_fail
}

// Knot contains itself through an associated type. rustc accepts the declaration as long as no layout is needed.
lem knot_is_consistent()
    req true;
    ens true;
{
    assert std::mem::size_of::<Knot>() >= 1;
    assert std::mem::size_of::<Knot>() >= std::mem::size_of::<Knot>() + 1; //~should_fail
}

@*/

fn main() {}
