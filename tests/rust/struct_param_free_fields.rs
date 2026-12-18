// A struct parameter whose address is taken (`mut self` used as `&mut self`) and that is opened into its fields
// (`open_points_to`) is freed field by field at the end of the function, as an address-taken struct local is. Before,
// only one whole `points_to_` chunk was accepted, and VeriFast cannot close one from the fields of a struct with an
// opaque field (here a Vec), so such a parameter could not be returned (moved out) after a `&mut` use.

struct W {
    v: Vec<u8>,
}

struct P {
    v: Vec<u8>,
    n: u8,
}

impl W {
    unsafe fn bump(&mut self)
    //@ req *self |-> ?w;
    //@ ens *self |-> ?w1;
    {
    }

    // Accepted: the parameter is returned after a `&mut` use.
    unsafe fn returned(mut self) -> W
    //@ req true;
    //@ ens true;
    {
        self.bump();
        //@ open_points_to(&self);
        self
    }

    // Refused: the parameter's storage is freed at the end, so the caller cannot be promised it. (The ens is checked
    // before the parameters are freed, so the refusal is at the closing brace: the free finds the field taken.)
    unsafe fn address_escapes(mut self) -> (W, *mut W)
    //@ req true;
    //@ ens (*result.1).v |-> _;
    {
        self.bump();
        let p = &mut self as *mut W;
        //@ open_points_to(&self);
        (self, p)
    } //~should_fail

    // Refused: a field's storage is freed with the parameter; it cannot also be kept (returned by address).
    unsafe fn field_address_escapes(mut self) -> (W, *mut Vec<u8>)
    //@ req true;
    //@ ens *result.1 |-> _;
    {
        self.bump();
        let p = &mut self.v as *mut Vec<u8>;
        //@ open_points_to(&self);
        (self, p)
    } //~should_fail

    // Refused: the padding chunk is part of the storage too (P has two fields, so it has one).
    // (In impl P below.)
}

impl P {
    unsafe fn bump(&mut self)
    //@ req *self |-> ?w;
    //@ ens *self |-> ?w1;
    {
    }

    // Accepted: two fields (and the padding chunk) are freed.
    unsafe fn returned(mut self) -> P
    //@ req true;
    //@ ens true;
    {
        self.bump();
        //@ open_points_to(&self);
        self
    }

    // Refused: the padding chunk is part of the parameter's storage; it cannot also be kept.
    unsafe fn padding_kept(mut self) -> P
    //@ req true;
    //@ ens struct_P_padding(?p);
    {
        self.bump();
        //@ open_points_to(&self);
        self
    } //~should_fail
}

fn main() {}
