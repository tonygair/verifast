// SOUNDNESS. The fraction of a chunk is positive. See ../negative_fraction.c.

/*@

fixpoint real one() { return 1; }
fixpoint real m1() { return one() - 2; }

predicate T(;) = true;
predicate W(real c, NegativeFraction o;) = [c]T() &*& o.x |-> ?v;

lemma void positive()
    requires [?f]T();
    ensures [f]T() &*& 0 < f;
{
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

@*/

class NegativeFraction {

    int x;

    //@ predicate I() = true;

    void leakedNegative()
        //@ requires x |-> ?v0;
        //@ ensures false;
    {
        //@ close [m1()]T(); //~should_fail
        //@ close W(m1(), this);
        //@ leak W(m1(), this);
        //@ assert [?e]W(m1(), this);
        //@ close [1/2]T();
        //@ open [e]W(m1(), this);
        //@ assert [?g]T();
        //@ assert g == 1/2 + e * m1();
        //@ assert 0 < e;
        //@ assert 1/2 < g;
    }

    void instancePredicate()
        //@ requires true;
        //@ ensures [m1()]I();
    {
        //@ close [m1()]I(); //~should_fail
    }

    void instancePredicatePositive()
        //@ requires true;
        //@ ensures [one()]I();
    {
        //@ close [one()]I();
    }

}
