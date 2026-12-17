// SOUNDNESS (G241): on macOS, the fns in this section are called before main.

unsafe extern "C" fn init()
//@ req false;
//@ ens true;
{
    *(8 as *mut u8) = 1;
}

#[used]
#[unsafe(link_section = "__DATA,__mod_init_func")]
static INIT: unsafe extern "C" fn() = init; //~should_fail

fn main() {}
