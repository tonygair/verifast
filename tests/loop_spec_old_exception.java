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

  // A REAL local named old_x, and a requires/ensures loop that assigns x: inside the body old_x is a ghost name (the
  // loop's own), so ghost code could assign the real variable, and after the loop it kept the ghost value (VeriFast
  // proved result == 42; run, this returns 0). Such a loop is refused (second attack round on the old_x fix).
  static int real_old()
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
  static int real_old_other_name()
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
}
