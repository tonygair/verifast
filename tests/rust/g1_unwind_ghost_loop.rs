// G1, Approved 2026-12-17 (prototype). `on_unwind_ens` on a loop in ghost code is refused: no panic can leave it.
// Must be refused, in both runs.

/*@

lem count(n: i32)
    req 0 <= n;
    ens true;
{
    let i = 0;
    while i < n
        req 0 <= i &*& i <= n;
        ens true;
        on_unwind_ens true;
        decreases n - i;
    {
        i = i + 1;
    }
}

@*/

fn main() {}
