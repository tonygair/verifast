// Java: an exception thrown out of a requires/ensures loop leaves it; the loop's `old_x` must not reach the `catch` or the
// enclosing loop. Before, the inner loop's `old_x` hid the outer loop's at its back edge: the false outer `ensures x == old_x`
// was proved and never() looked unreachable (stock VeriFast 26.10 too). Found by the attack round on the old_x fix.

class MyEx extends Exception {
  MyEx()
  //@ requires true;
  //@ ensures true;
  { super(); }
}

class Test {
  static void never()
  //@ requires false;
  //@ ensures true;
  {}

  static void foo()
  //@ requires true;
  //@ ensures true;
  {
    int x = 0;
    int o = 0;
    while (o < 1)
    //@ requires true;
    //@ ensures x == old_x; //~ should_fail
    {
      try {
        while (true)
        //@ requires true;
        //@ ensures true;
        {
          if (x > 0) throw new MyEx();
          x = x + 1;
        }
      } catch (MyEx e) {
      }
      o = o + 1;
    }
    if (x != 0) never();
  }
}
