// A requires/ensures loop's `old_x` must not be seen outside it. At the back edge, the next pass's `requires` is checked with
// the names it was written with: a ghost local `old_x`, or an enclosing loop's `old_x`, not this loop's (x at the start
// of the pass). Before, both programs below verified, and never() (requires false) was reached at run time. Found by the
// attack round on the old_x fix, 2026-12-18; stock VeriFast 26.10 accepts both.

void never()
//@ requires false;
//@ ensures true;
{
}

// Ghost local old_x = 0: the requires says x <= 1, false from the third pass on.
void ghost_local()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 0;
  while (x < 10)
  //@ requires x <= old_x + 1; //~ should_fail
  //@ ensures true;
  {
    if (x == 2) never();
    x = x + 1;
  }
}

// No ghost local: the inner loop's requires names the OUTER loop's old_x (0).
void outer_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int o = 0;
  while (o < 1)
  //@ requires 0 <= o &*& o <= 1 &*& x == 0;
  //@ ensures true;
  {
    while (x < 10)
    //@ requires x <= old_x + 1; //~ should_fail
    //@ ensures true;
    {
      if (x == 2) never();
      x = x + 1;
    }
    o = o + 1;
  }
}

// Ghost code in the body may assign the loop's `old_x` or a pattern variable of `requires`; `ensures` still means the
// values at the start of the pass. Before, the assignment below made the false `ensures x == old_x` provable (each pass adds
// 1 to x), and never() was reached at run time (stock 26.10 too).
void assign_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  while (x < 10)
  //@ requires true;
  //@ ensures x == old_x; //~ should_fail
  {
    x = x + 1;
    //@ old_x = x;
  }
}

//@ predicate pv(int v) = true;

void assign_pattern_variable()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ close pv(0);
  while (x < 10)
  //@ requires pv(?v) &*& v == x;
  //@ ensures pv(v) &*& x == v; //~ should_fail
  {
    x = x + 1;
    //@ open pv(_);
    //@ close pv(x);
    //@ v = x;
  }
  //@ open pv(_);
}

// A ghost local named old_x that the body assigns (second attack round on the old_x fix, 2026-12-18). An assignment adds a
// binding in front of the environment, so removing the first binding named old_x removed the assignment's and left the
// loop's own. The loop's own old_x bindings are now removed by position.

// After the loop, the ghost local has the value the body gave it (100), not the loop's old_x (x at the start of the last
// pass). Before, both asserts verified.
void ghost_local_assigned_exit()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 100;
  while (x < 2)
  //@ requires 0 <= x &*& x <= 2;
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = 100;
  }
  //@ assert old_x == x; //~ should_fail
}

void ghost_local_assigned_exit_holds()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 100;
  while (x < 2)
  //@ requires 0 <= x &*& x <= 2 &*& old_x == 100;
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = 100;
  }
  //@ assert old_x == 100;
}

// At the back edge, the next pass's requires reads the ghost local as the body left it (1000), not the loop's old_x.
// Before, this verified.
void ghost_local_assigned_back_edge()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = -1;
  while (x < 10)
  //@ requires old_x == x - 1; //~ should_fail
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = 1000;
  }
}

void ghost_local_assigned_back_edge_holds()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = -1;
  while (x < 10)
  //@ requires old_x == x - 1;
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = x - 1;
  }
}

// A REAL local named old_x, and a requires/ensures loop that assigns x: inside the body old_x is a ghost name (the loop's
// own), so ghost code could assign the real variable, and after the loop it kept the ghost value (VeriFast proved
// result == 42; compiled and run, this returns 0). Such a loop is refused (second attack round on the old_x fix).
int real_old_x_written_by_ghost()
//@ requires true;
//@ ensures result == 42;
{
  int old_x = 0;
  int x = 0;
  while (x < 1) //~ should_fail
  //@ requires x <= 1 &*& (x == 0 || old_x == 42);
  //@ ensures x == 1;
  {
    x = x + 1;
    //@ old_x = 42;
  }
  return old_x;
}

// A real local old_y is fine when the loop does not assign y.
int real_old_other_name()
//@ requires true;
//@ ensures result == 0;
{
  int old_y = 0;
  int x = 0;
  while (x < 1)
  //@ requires x <= 1;
  //@ ensures x == 1;
  {
    x = x + 1;
  }
  return old_y;
}

// The body assigns `old_x` inside a C11 `_Generic`, where a check for assignments would not see it. The assignment's
// binding stays in front (the loop's own bindings are removed by position), so at the back edge the next pass's `requires`
// reads `old_x` as the body left it (1000): `old_x == x - 1` is false. Before, the back edge removed the assignment's
// binding by name, left the loop's own `old_x` (x at the start of the pass) in front, the false `requires` was accepted,
// and never() was reached at run time.
void generic_assign_back_edge()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = -1;
  while (x < 10)
  //@ requires old_x == x - 1; //~ should_fail
  //@ ensures true;
  {
    if (x == 5) never();
    x = x + 1;
    //@ int dummy = _Generic(0, int: (old_x = 1000));
  }
}
