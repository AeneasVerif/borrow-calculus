// `StorageDead(x)` ends the storage of `x`: `_xk = &mut x; _uk =
// storage_dead::<'static, '_xk, τ>(move _xk);`, whether `x` is initialized
// or moved out. (Rejected by rustc, E0597, and by BC:
// `let r: &u32; { let x = 5u32; r = &x; } *r`.)

// a block-scoped local whose borrow ends inside the block
pub fn block_scoped(b: bool) -> u32 {
    let mut n = 0u32;
    {
        let x = 5u32;
        let r = &x;
        if b {
            n = *r;
        }
    }
    n
}

// a local moved out before the end of its scope
pub fn moved_out(b: Box<u32>) -> Box<u32> {
    let x = b;
    let y = x;
    y
}

// the deallocation of an argument reborrowed by the result
pub fn reborrow<'a>(x: &'a mut u32) -> &'a mut u32 {
    &mut *x
}
