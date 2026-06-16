#import "../helpers.typ": *
= Introductory examples

This section introduces minimal examples that illustrate subtle cases of the semantics and justify the choices we make in the formalism. All notions we introduce here are informal; see the rest of the paper for a formal treatment.

== Design Choices

We design the type system to be permissive: we want to allow more. In this regard, we introduced many design choices to allow self-referential types and the new reference types like `&own T`.
When relevant, we explain the additional constraints that need to be introduced to match the behavior of rustc's borrow-checker.

== Mutable (re-)borrows

```rust

```

== Shared (re-)borrows

== Assignments and the forgettable judgement

== Bottom

== Reserved borrows

== Mutable iterator example

== ADTs with lifetimes

TODO: well-formedness of the lifetime constraints

== Move under a borrow and unwinding

== Self-referential types

```rust
struct S<'a> {
  alloc : Box<mut_loan 'a [u32]>,
  s1 : &'a mut [u32],
  s2 : &'a mut [u32],
}

fn new() -> S {
  let alloc = Box::new([0; 4]);
  let s : S;
  s.alloc = Box::new([0; 4]);
  // s -> S { alloc : Box<[u32]>, s1 : bot(&mut [u32]), s2 : bot(&mut [u32]) }
  let (s1, s2) = (*s.alloc).split_at_mut(2);
  // s -> S {
  //   alloc : Box<mut_loan 'a [u32]>,
  //   s1 : bot(&mut [u32]),
  //   s2 : bot(&mut [u32]) }
  // s1 -> &'a mut [u32]
  // s2 -> &'a mut [u32]
  s.s1 = move s1;
  s.s2 = move s2;
  // s -> S {
  //  alloc : Box<mut_loan 'a [u32]>,
  //  s1 : &'a mut [u32],
  //  s2 : &'a mut [u32] }

  // After reorganisation to match the output type (note that we don't need to introduce a fresh
  // lifetime 'b, but we do for the purpose of showing the general case):
  // s -> S'b
  // 'b = 'a
  //
  // Note that the equality 'b = 'a comes from the fact that we have subtyping between *borrows* and *loans*:
  // - we need to have: &'a mut <: &'b mut, gives: 'a > 'b
  // - we need to have: mut_loan 'a <: mut_loan 'b, gives: 'a < 'b
  // (I think we need all ADTs to be parameterized by an implicit 'self lifetime)
}
```

== Borrow-checking a function

== New reference types
Our type system can express the following (cf #link("https://nadrieril.github.io/blog/2025/12/21/the-algebra-of-loans-in-rust.html")[this blog post]):

- `&own T` can be expressed as `&mut (bottom(T)|T)`
- `&uninit T` can be expressed as `&mut (bottom(T)|bottom(T))` (we do not promise to give back anything). Remark: the reason we need `&uninit`: `Struct::init(&uninit self) -> Result<(), Error>` is faillible. What people do instead: `Struct::init(&uninit self) -> Result<&own Self, Error>` (less clean but works).
- an interesting case: `fn (&own T) -> T`
- we can also have `&mut (T|bottom(T))`, though in practice it seems people would not need it.