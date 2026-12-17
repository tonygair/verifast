// The original of three-limits-ghost_verified.rs, which adds only ghost code: a statement-scoped let_lft (Part A), a
// mid-chain ghost command with a binder (Part B) and an on_unwind (Part C). The refinement checker preprocesses read-only:
// the text must stay as it is (no tag, no helper trait).

pub fn bits(xs: &[u8]) -> u64 {
    xs.iter().fold(0, |a, &b| (1 << (b & 0x3f)) | a)
}

pub fn twice(x: u8) -> u8 {
    let y = id(x);
    id(y)
}

fn id(x: u8) -> u8 {
    x
}
