pub struct Foo<'a> {
    x: &'a i32,
}

pub const ONE: u32 = 1;

pub static ZERO: u32 = 0;

pub fn promoted() -> &'static i32 {
    // `&3` is a promoted constant
    &3
}

pub fn consts() -> u32 {
    ONE + ZERO
}

pub fn borrow_promoted() {
    let _f = Foo { x: &5 };
}
