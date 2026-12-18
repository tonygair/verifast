// On the normal exit of a requires/ensures loop, the loop's `ensures` is assumed with `old_x` meaning the value of `x` at
// the start of the loop. That binding must win over a ghost local the user calls `old_x`; otherwise `ensures` is assumed
// with the wrong value (here `5 <= 1`, false) and the code after the loop is not checked.

void never()
//@ requires false;
//@ ensures true;
{
}

void ghost_named_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 5;
  while (x < 1)
  //@ requires 0 <= x &*& x <= 1;
  //@ ensures x == 1 &*& old_x <= 1;
  {
    x = x + 1;
  }
  never(); //~ should_fail
}

void ghost_named_old_after()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 5;
  while (x < 1)
  //@ requires 0 <= x &*& x <= 1;
  //@ ensures x == 1 &*& old_x <= 1;
  {
    x = x + 1;
  }
  // After the loop, `old_x` is the ghost local's (5) again: the loop's `old_x` (0) is for its `ensures` only.
  //@ assert old_x == 5 &*& x == 1;
}

// Nested requires/ensures loops: the inner loop assigns `x` (here without changing it), so it has its own `old_x`.
// That binding is gone after the inner loop: at the outer loop's back edge, `old_x` in the outer `ensures` is x at the start
// of the OUTER pass. The outer pass adds 1 to x, so its `ensures x == old_x` is false and must be refused (before, the inner
// loop's binding was still in front, and the false `ensures` was proved, also on stock VeriFast 26.10).
void nested_inner_old_outlives(int n)
//@ requires 0 <= n &*& n <= 100;
//@ ensures true;
{
  int x = 0;
  int o = 0;
  while (o < n)
  //@ requires o <= n &*& 0 <= x &*& x <= o;
  //@ ensures x == old_x; //~ should_fail
  {
    x = x + 1;
    int j = 0;
    while (j < 1)
    //@ requires 0 <= j &*& j <= 1;
    //@ ensures x == old_x;
    {
      x = x + 0;
      j = j + 1;
    }
    o = o + 1;
  }
}

// The same shape where the outer `ensures` does hold: each pass leaves x as it found it.
void nested_inner_old_ok(int n)
//@ requires 0 <= n &*& n <= 100;
//@ ensures true;
{
  int x = 0;
  int o = 0;
  while (o < n)
  //@ requires o <= n;
  //@ ensures x == old_x;
  {
    int j = 0;
    while (j < 1)
    //@ requires 0 <= j &*& j <= 1;
    //@ ensures x == old_x;
    {
      x = x + 0;
      j = j + 1;
    }
    o = o + 1;
  }
  //@ assert x == 0;
}
