// SOUNDNESS (G354): a struct of another crate can ask for more than rustc checks, also if it has only one field, which is a number. Each use of F
// closes the same file.

pub const F: std::os::fd::OwnedFd = unsafe { core::mem::transmute::<i32, std::os::fd::OwnedFd>(77) }; //~should_fail

fn main() {}
