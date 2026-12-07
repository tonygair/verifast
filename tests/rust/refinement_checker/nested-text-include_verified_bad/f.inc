pub fn f() {
    struct Guard { n: i32 }
    let guard = Guard { n: 2 };
    std::process::exit(guard.n);
}
