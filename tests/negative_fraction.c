// SOUNDNESS. The fraction of a chunk is positive. Merging a leaked fraction with a normal one relies on that, but any fraction of a
// predicate that costs nothing could be closed, put inside another predicate, and leaked.
// See also rust/negative_fraction.rs and java/NegativeFraction.java.

/*@

fixpoint real one() { return 1; }
fixpoint real m1() { return one() - 2; }

predicate T(;) = true;
predicate cell(int *p;) = *p |-> ?v;
predicate W(real c, int *p;) = [c]T() &*& cell(p);

lemma void leaked_negative(int *p)
    requires *p |-> ?v0;
    ensures false;
{
    close cell(p);
    close [m1()]T(); //~should_fail
    close W(m1(), p);
    leak W(m1(), p);
    assert [?e]W(m1(), p);
    close [1/2]T();
    open [e]W(m1(), p);
    assert [?g]T();
    assert g == 1/2 + e * m1();
    open [e]cell(p);
    assert 0 < e;
    assert 1/2 < g;
}

lemma void leaked_positive(int *p)
    requires *p |-> ?v0;
    ensures [?g]T() &*& 1/2 < g;
{
    close cell(p);
    close [one()]T();
    close W(one(), p);
    leak W(one(), p);
    assert [?e]W(one(), p);
    close [1/2]T();
    open [e]W(one(), p);
    assert [?g]T();
    open [e]cell(p);
}

lemma void auto_close_any(real r)
    requires true;
    ensures [r]T(); //~should_fail
{
}

lemma void auto_close_positive(real r)
    requires 0 < r;
    ensures [r]T();
{
}

lemma void empty_chars(char *p)
    requires pointer_within_limits(p) == true;
    ensures [m1()]chars(p, 0, nil);
{
    close [m1()]chars(p, 0, nil); //~should_fail
}

lemma void positive()
    requires [?f]T();
    ensures [f]T() &*& 0 < f;
{
}

@*/
