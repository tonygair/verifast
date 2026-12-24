// verifast_options{ignore_unwind_paths}
// ATTACK A2: a std trait fn whose impl is this crate's, on an enum (fn_specializer only resolves impls on structs).
// Expected (per the DESIGN): refused at the directive, "the callee ... is not a function of a crate with a spec file".
// If instead the verifier says "No such function std::clone::Clone::clone__alt", the resolved-impl check did not fire.

#[derive(Copy)]
enum E { A, B }

impl Clone for E {
    fn clone(&self) -> E {
        E::A
    }
}

unsafe fn caller(e: &E) -> E
//@ req [_]frac_borrow(?k, ref_initialized_::<E>(e)) &*& [?q]lifetime_token(k) &*& thread_token(?t);
//@ ens false;
{
    e.clone() //~contract_clone__alt
}

fn main() {}
