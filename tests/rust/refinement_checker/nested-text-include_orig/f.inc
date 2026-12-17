pub fn f() {
    struct Guard { n: i32 }
    let guard = Guard { n: 1 };
    std::process::exit(guard.n);
}
