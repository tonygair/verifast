// -wrapping_arithmetic with the paths after a panic checked is allowed only for a run whose rustc arguments turn overflow
// checks off explicitly: the last -C overflow-checks, as rustc parses it (every spelling of off, --codegen, argfiles), is off.
// In such a build inc(255) wraps to 0 and does not unwind, so this verifies. In a build with overflow checks inc(255) panics,
// so VeriFast must refuse the run (testsuite.mysh: `!verifast`). A build without overflow checks only by default (-O, an
// opt-level of 1 or more, -C debug-assertions=off) is refused as well, though inc(255) wraps there too.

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
