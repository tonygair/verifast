// SOUNDNESS (G258). An atomic_points_to for a type without bytes can be had at any valid address, so it does not give the label that there is memory.
#![allow(dead_code)]
/*@
lem label(p: *u8)
    req atomic_mask(MaskTop) &*& p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::intrinsics::atomic_align_of::<()>() == 0;
    ens atomic_mask(MaskTop) &*& atomic_memory(p);
{
    close_points_to(p as *());
    std::intrinsics::close_atomic_points_to_m::<()>(p as *(), std::intrinsics::atomic_inv_true);
    std::intrinsics::atomic_points_to_memory(p as *()); //~should_fail
}
@*/
fn main() {}
