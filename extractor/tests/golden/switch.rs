// an integer `switch`
pub fn classify(n: u32) -> u32 {
    match n {
        0 => 10,
        1 | 2 => 20,
        _ => 30,
    }
}
