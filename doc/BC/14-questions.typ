#import "../helpers.typ": *
= Questions/Remarks

== Ending shared borrows

There is something subtle happening here:
```rust
struct F<'a>(&'a u32);

fn get_inner<'a, 'b>(x : &'a F<'b>) -> &'b u32 {
    &x.0
}

fn test<'a>(mut x : F<'a>) {
    let inner = get_inner(&x);
    // x internally hides a loan (after we ended the outer borrow)
    let p = &mut x;
    assert!(*inner == 0);
}
```

We can not end a share borrow if it directly contains a loan (we must enforce lifetime constraints).
Otherwise we forget some loans.