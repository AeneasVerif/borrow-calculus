pub fn shadow(a: u32) -> u32 {
    let x = a;
    let x = x;
    let x_2 = 5u32;
    x + x_2
}

pub fn prefix(include: u32) -> u32 {
    let this = include;
    this
}

pub fn unbox<T>(b: Box<T>) -> T {
    *b
}
