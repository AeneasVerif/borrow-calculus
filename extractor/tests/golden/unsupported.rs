pub fn chars(c: char) -> char {
    c
}

pub fn strings() -> &'static str {
    "hello"
}

pub fn closure(x: u32) -> u32 {
    let f = |y: u32| y;
    f(x)
}

pub fn traits<T: Clone>(x: &T) -> T {
    x.clone()
}

pub fn arrays(a: [u32; 3]) -> [u32; 3] {
    a
}

pub fn isize_div(a: isize, b: isize) -> isize {
    a / b
}

pub fn unchecked(a: u32, b: u32) -> u32 {
    unsafe { a.unchecked_add(b) }
}

pub trait Tr {
    fn e(&self) -> u32 {
        0
    }
}

pub struct S;

impl Tr for S {}

pub fn defaulted(s: &S) -> u32 {
    s.e()
}

// unsafe functions without body: their signatures do not state when they are sound
pub fn zeroed() -> u32 {
    unsafe { std::mem::zeroed() }
}

pub fn transmute_copy<'a>(x: &'a mut u32) -> (&'a mut u32, &'a mut u32) {
    unsafe { (std::mem::transmute_copy(&x), std::mem::transmute_copy(&x)) }
}

extern "C" {
    fn foreign(x: u32) -> u32;
}

pub fn call_foreign(x: u32) -> u32 {
    unsafe { foreign(x) }
}

// outlives bounds on types of trusted items: implied by the arguments (`T: 'a`
// for `&'a mut T`), declared (`T: 'static`)
pub fn swap<T>(x: &mut T, y: &mut T) {
    std::mem::swap(x, y)
}

pub fn type_id<T: 'static>() -> std::any::TypeId {
    std::any::TypeId::of::<T>()
}

// the bodies of unused local functions are extracted (and checked): here a
// closure (unsupported)
pub fn make_closure() {
    // a closure never called
    let _c = |x: u32| x;
}

// a derived `Clone` of a generic type has the bound `T: Clone` (traits are
// unsupported); its body is extracted (every local function with a body is)
#[derive(Clone, Copy)]
pub struct P<T> {
    x: T,
    y: T,
}

pub fn copy_p<T: Copy>(p: &P<T>) -> P<T> {
    *p
}
