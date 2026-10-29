pub struct WithDrop;

impl Drop for WithDrop {
    fn drop(&mut self) {}
}

pub struct MyStruct<'a> {
    field: &'a mut u32,
    field2: WithDrop,
}

// the drop of `self` only drops `self.1`: `self.0` is still reborrowed
pub fn consume<'a>(s: MyStruct<'a>) -> &'a mut u32 {
    s.field
}

pub struct Wrap<'p> {
    p: &'p mut i32,
}

impl<'p> Drop for Wrap<'p> {
    // `*self.p` goes through copies of the mutable borrow `self.p`
    fn drop(&mut self) {
        *self.p += 1;
    }
}
