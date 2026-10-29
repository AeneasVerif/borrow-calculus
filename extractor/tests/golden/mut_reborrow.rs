pub fn main() {
    let mut x = 0u32;
    let p = &mut x;
    *p = 1;
    let _y = x;
}
