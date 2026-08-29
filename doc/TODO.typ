TODO: we forgot the type variables in the rules
TODO: define the compatibility rule. This one essentially checks that types are equivalent modulo erasing lifetimes (i.e., we compare the types but ignore lifetimes because those do not have an effect on the size of the compiled type). There is one subtlelty: we

TODO: external/axiomatized definitions

TODO: add lifetime constraints to type and function declarations

TODO: stack?

TODO: arrays/slices:
- drop: use symbolic values?
- access to field of structure

TODO: closures
TODO: constants
TODO: may_dangle
TODO: function pointers. Do we want to talk about them? Probably not.

TODO: update the statements: we have a CFG, not an AST!


```rust
let mut x = 0;
let p = &mut x;
let pp = &mut p;
// x  -> mut_loan 'a u32
// p  -> mut_loan 'b (&'a mut u32)
// pp -> &'b mut u32 (&'a mut u32|&'a mut u32)

// End 'a:
// x  -> u32
// p  -> mut_loan 'b bottom
// pp -> &'b mut u32 (bottom|bottom)
*pp = &mut ...
// pp -> &'b mut u32 (bottom|&'c mut u32)

// &'a mut T := &'a mut (T|T)
// fn f(&'a mut &'b mut T);

// dead('a)
// x  -> mut_loan 'a u32
// p  -> mut_loan 'b (&'a mut u32)
// pp -> &'b mut u32 (&'a mut u32|&'a mut u32)


// x  -> mut_loan 'a u32
// p  -> mut_loan 'b (&'a mut u32)
// pp -> &'b mut u32 (&'c mut u32|&'a mut u32)
*pp = &mut ...

// pp -> &'b mut u32 (&'a mut u32|bottom)

let mut x = 0;
let p = &mut x;
// 'b <= 'a
// x -> mut_loan 'a u32
// p -> mut_borrow 'b (u32)
```

```rust
let mut x = 0;
let p = &mut x;
let pp = &mut p;
// x  -> mut_loan 'a u32
// p  -> mut_loan 'b (&'a mut u32)
// pp -> &'b mut u32 (&'a mut u32|&'a mut u32)

// End 'a:
// x  -> u32
// p  -> mut_loan 'b bottom
// pp -> &'b mut u32 (bottom|bottom)
assert!(x == 0);

*pp = &mut x;
// x  -> mut_loan 'c u32
// p  -> mut_loan 'b bottom
// pp -> &'b mut u32 (bottom|&'c mut u32)
//
// Now, we can use the fact that:
// 'a >= b
// tau_p >= tau'_p
// tau_c <= tau'_c
// ================================================
// &'a mut (tau_p|tau_c) <= &'b mut (tau'_p|tau'_c)
//
// As bot >= &'c mut u32 (anything is a subtype of bot),
// we can turn the environment into:
// x  -> mut_loan 'c u32
// p  -> mut_loan 'b bottom
// pp -> &'b mut u32 (&'c mut u32|&'c mut u32)
//
// And now pp is fully defined again! The following succeeds:
consume_nested_borrow(move pp);
```
A risk, though, is memory leaks (I think, perhaps).
