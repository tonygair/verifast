// Each expected failure below ends in the middle of the consumption of a chunk. That must not count towards the recursion depth of the
// automation rules (at most 20) in the rest of the file. Otherwise the auto-close in `auto_close` is not tried, and it fails.

/*@

pred missing() = false;

pred empty(;) = true;

lem fail1()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail2()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail3()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail4()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail5()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail6()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail7()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail8()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail9()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail10()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail11()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail12()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail13()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail14()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail15()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail16()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail17()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail18()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail19()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail20()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail21()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail22()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail23()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem fail24()
    req true;
    ens true;
{
    assert missing(); //~should_fail
}

lem auto_close()
    req true;
    ens empty();
{
}

@*/

fn main() {}
