pub struct Counter {
    n: u32,
}

impl Counter {
    pub fn get(&self) -> u32 {
        self.n
    }
    pub fn set(&mut self, n: u32) {
        self.n = n;
    }
}

pub fn bump(c: &mut Counter) {
    c.set(c.get());
}

pub fn longest<'a, 'b: 'a>(x: &'a u32, y: &'b u32) -> &'a u32 {
    if *x > *y { x } else { y }
}

pub fn nested<'a, 'b>(x: &'a mut &'b mut u32) -> u32 {
    **x
}
