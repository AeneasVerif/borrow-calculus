// Function items and pointers, and erased body lifetimes.

fn id<'a>(x: &'a u32) -> &'a u32 {
    x
}

pub fn apply(f: for<'a> fn(&'a u32) -> &'a u32, x: &u32) -> u32 {
    *f(x)
}

fn generic<T>(x: T) -> T {
    x
}

pub fn main() {
    let y = 3u32;
    // a function item coerced to a function pointer
    let f: for<'a> fn(&'a u32) -> &'a u32 = id;
    let z = f(&y);
    let w = apply(id, z);
    // a function item (zero-sized) called directly
    let g = generic::<u32>;
    let _ = g(w);
}
