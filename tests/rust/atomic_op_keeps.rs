// atomic_and, atomic_or and atomic_xor on a slot where not every value is allowed: the caller proves that the operation keeps the invariant.
#![feature(core_intrinsics, adt_const_params)]
#![allow(dead_code, internal_features, incomplete_features)]
use std::intrinsics::{self, AtomicOrdering as AO};
//@ use std::intrinsics::{atomic_points_to, atomic_inv_true, atomic_op_keeps, is_atomic_op_keeps, atomic_and_value, atomic_or_value, atomic_xor_value};

/*@

fix is_bit(v: u8) -> bool { v == 0 || v == 1 }
fix is_zero(v: u8) -> bool { v == 0 }

lem facts()
    req true;
    ens atomic_and_value::<u8, u8>(1, 0) == 0 &*& atomic_or_value::<u8, u8>(1, 0) == 1 &*& atomic_xor_value::<u8, u8>(1, 1) == 0;
{
    std::intrinsics::atomic_and_value_bit(1, 0);
    std::intrinsics::atomic_or_value_bit(1, 0);
    std::intrinsics::atomic_xor_value_bit(1, 1);
}

lem facts_old_is_two()
    req true;
    ens true;
{
    std::intrinsics::atomic_and_value_bit(2, 1); //~should_fail
}

lem facts_src_is_two()
    req true;
    ens true;
{
    std::intrinsics::atomic_xor_value_bit(1, 2); //~should_fail
}

@*/

unsafe fn and(b: *mut u8, v: bool) -> u8
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit) &*& result == 0 || result == 1;
{
    /*@
    produce_lem_ptr_chunk atomic_op_keeps<u8, u8>(atomic_and_value, is_bit, if v { 1 } else { 0 })(old) {
        std::intrinsics::atomic_and_value_bit(old, if v { 1 } else { 0 });
    };
    @*/
    //@ leak is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    intrinsics::atomic_and::<u8, u8, { AO::SeqCst }>(b, v as u8)
}

unsafe fn or(b: *mut u8, v: bool) -> u8
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit) &*& result == 0 || result == 1;
{
    /*@
    produce_lem_ptr_chunk atomic_op_keeps<u8, u8>(atomic_or_value, is_bit, if v { 1 } else { 0 })(old) {
        std::intrinsics::atomic_or_value_bit(old, if v { 1 } else { 0 });
    };
    @*/
    //@ leak is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    intrinsics::atomic_or::<u8, u8, { AO::SeqCst }>(b, v as u8)
}

unsafe fn xor(b: *mut u8, v: bool) -> u8
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit) &*& result == 0 || result == 1;
{
    /*@
    produce_lem_ptr_chunk atomic_op_keeps<u8, u8>(atomic_xor_value, is_bit, if v { 1 } else { 0 })(old) {
        std::intrinsics::atomic_xor_value_bit(old, if v { 1 } else { 0 });
    };
    @*/
    //@ leak is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    intrinsics::atomic_xor::<u8, u8, { AO::SeqCst }>(b, v as u8)
}

// If every value is allowed, there is nothing to prove.
unsafe fn any_value<T: Copy, U: Copy>(p: *mut T, v: U)
//@ req [?f]atomic_points_to::<T>(p, 1, atomic_inv_true);
//@ ens [f]atomic_points_to::<T>(p, 1, atomic_inv_true);
{
    intrinsics::atomic_and::<T, U, { AO::Relaxed }>(p, v);
    intrinsics::atomic_or::<T, U, { AO::Relaxed }>(p, v);
    intrinsics::atomic_xor::<T, U, { AO::Relaxed }>(p, v);
}

unsafe fn and_no_proof(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    intrinsics::atomic_and::<u8, u8, { AO::SeqCst }>(b, 1); //~should_fail
}

unsafe fn or_no_proof(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    intrinsics::atomic_or::<u8, u8, { AO::SeqCst }>(b, 2); //~should_fail
}

unsafe fn xor_no_proof(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    intrinsics::atomic_xor::<u8, u8, { AO::SeqCst }>(b, 2); //~should_fail
}

unsafe fn no_slot(b: *mut u8)
//@ req true;
//@ ens true;
{
    intrinsics::atomic_and::<u8, u8, { AO::SeqCst }>(b, 1); //~should_fail
}

// A slot made from only a part of the memory: others may be reading it.
unsafe fn read_only(b: *mut u8)
//@ req atomic_points_to::<u8>(b, 1/2, atomic_inv_true);
//@ ens atomic_points_to::<u8>(b, 1/2, atomic_inv_true);
{
    intrinsics::atomic_and::<u8, u8, { AO::SeqCst }>(b, 1); //~should_fail
}

unsafe fn other_operation(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    /*@
    produce_lem_ptr_chunk atomic_op_keeps<u8, u8>(atomic_and_value, is_bit, 1)(old) {
        std::intrinsics::atomic_and_value_bit(old, 1);
    };
    @*/
    //@ leak is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    intrinsics::atomic_or::<u8, u8, { AO::SeqCst }>(b, 1); //~should_fail
}

unsafe fn other_operand(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    /*@
    produce_lem_ptr_chunk atomic_op_keeps<u8, u8>(atomic_or_value, is_bit, 1)(old) {
        std::intrinsics::atomic_or_value_bit(old, 1);
    };
    @*/
    //@ leak is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    intrinsics::atomic_or::<u8, u8, { AO::SeqCst }>(b, 3); //~should_fail
}

unsafe fn other_invariant(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_zero);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_zero);
{
    /*@
    produce_lem_ptr_chunk atomic_op_keeps<u8, u8>(atomic_or_value, is_bit, 1)(old) {
        std::intrinsics::atomic_or_value_bit(old, 1);
    };
    @*/
    //@ leak is_atomic_op_keeps::<u8, u8>(_, _, _, _);
    intrinsics::atomic_or::<u8, u8, { AO::SeqCst }>(b, 1); //~should_fail
}

// The others of this group still need a slot where every value is allowed.
unsafe fn add(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    intrinsics::atomic_xadd::<u8, u8, { AO::SeqCst }>(b, 0); //~should_fail
}

unsafe fn nand(b: *mut u8)
//@ req [?f]atomic_points_to::<u8>(b, 1, is_bit);
//@ ens [f]atomic_points_to::<u8>(b, 1, is_bit);
{
    intrinsics::atomic_nand::<u8, u8, { AO::SeqCst }>(b, 1); //~should_fail
}

fn main() {}
