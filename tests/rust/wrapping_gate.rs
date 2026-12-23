// -wrapping_arithmetic with the paths after a panic checked is allowed only for a build without overflow checks, as rustc
// decides it from the rustc arguments (every form of -C overflow-checks, argfiles, the last one wins, else
// -C debug-assertions, which follows the opt-level). In such a build inc(255) wraps to 0 and does not unwind, so this
// verifies. In a build with overflow checks inc(255) panics, so VeriFast must refuse the run (testsuite.mysh: `!verifast`).

// The contract says that inc never unwinds.
unsafe fn inc(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    n + 1
}

fn main() {
    let n = std::env::args().count() as u8; // 1
    let r = unsafe { inc(n.wrapping_sub(2)) }; // inc(255)
    println!("returned {}", r);
}
