// SOUNDNESS (G241): this fn is called when the program starts, though its precondition is false.

#![no_main]

#[unsafe(export_name = "main")]
pub unsafe extern "C" fn start() -> i32 //~should_fail
//@ req false;
//@ ens true;
{
    *(8 as *mut u8) = 1;
    0
}
