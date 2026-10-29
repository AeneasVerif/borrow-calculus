// Every local function with a body is extracted, used or not, except the
// initializers of globals (listed, never checked). (An unused closure, whose
// body is extracted too, is unsupported: `unsupported.rs`.)

pub struct S(pub u32);

impl S {
    // never called
    fn get(&self) -> u32 {
        self.0
    }
}

pub trait Tr {
    // a default method that no impl inherits
    fn twice(&self) -> u32 {
        2
    }
}

pub const C: u32 = 3;

pub trait Show {
    fn show(&self) -> u32;
}

impl Show for S {
    // a method of an impl, never called
    fn show(&self) -> u32 {
        self.0
    }
}
