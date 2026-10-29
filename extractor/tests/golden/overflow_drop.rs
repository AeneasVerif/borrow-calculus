pub struct S<'a> {
    r: &'a mut u32,
}

impl<'a> Drop for S<'a> {
    fn drop(&mut self) {
        *self.r = 0;
    }
}

pub fn add(x: u32, y: u32) -> u32 {
    x + y
}

pub fn div(x: i32, y: i32) -> i32 {
    x / y
}

pub fn drop_gen<T>(x: T) {
    let _y = x;
}

pub fn use_s(a: &mut u32) {
    let _s = S { r: a };
}

#[derive(Clone, Copy)]
pub struct Q {
    x: u32,
    y: u32,
}

pub fn copy_q(q: &Q) -> Q {
    *q
}

pub fn copy_t<T: Copy>(t: &T) -> T {
    *t
}
