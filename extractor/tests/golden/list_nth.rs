pub enum List<T> { Nil, Cons(T, Box<List<T>>) }

pub fn identity<T>(x: T) -> T { core::convert::identity(x) }

pub fn nth<'a, T>(mut l: &'a mut List<T>, mut i: u32) -> Option<&'a mut T> {
    loop {
        match l {
            List::Nil => return None,
            List::Cons(x, tl) => {
                if i == 0 { return Some(x); }
                i -= 1;
                l = tl;
            }
        }
    }
}

pub fn drop_box<T>(b: Box<T>) { let _ = b; }

pub fn main() {
    let mut x = 0u32;
    let p = &mut x;
    *p = 1;
    assert!(x == 1);
    let b = Box::new(3u32);
    drop_box(b);
}
