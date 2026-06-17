#import "../helpers.typ": *
= Introductory examples

This section introduces minimal examples that illustrate subtle cases of the semantics and justify the choices we make in the formalism. All notions we introduce here are informal; see the rest of the paper for a formal treatment.

== Design Choices

We design the type system to be permissive: we want to allow more. We introduced some of the heaviest design choices to allow self-referential types and new reference types like `&own T`.
When relevant, we explain the additional constraints that need to be introduced to match the behavior of rustc's borrow-checker.

== Mutable (re-)borrows

Mutable borrows carry two types: the type we *promise* to give back, and the current type. Mutable loans only carry the type that we will get back when the loan ends.

```rust
let mut x = 0;
// x -> u32

let p1 = &mut x;
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|u32)

let p2 = &mut (*p1);
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|mut_loan 'b u32)
// p1 -> &'b mut (u32|u32)
```

In the example above, in the final environment we get:
- `x` is mutably borrowed for `'a` and will recover access to a `u32` when `'a` ends
- `p2` mutably borrows a `u32` for `'b`
- `p1` promises to give back a `u32` when `'a` ends, but has been reborrowed so it currently holds a `mut_loan 'b u32`. As ending a borrow requires the *current* value to be a sub-type of the *promised* value, recovering full access to `x` requires ending `'b` before ending `'a`.

#info[Why do we need to keep track of *two* types in mutable borrows? There are two reasons.

1. *Self-referential types*.
Without self-referential types, rules are clear: ending a borrow requires ending all inner loans first. For instance, if we have $stmutb(alpha, tmutl(beta, tau))$ in the environment then necessarily we must end $beta$ before ending $alpha$. Self-referential types turn loans into first-class types: it then becomes perfectly fine to end a borrow that still contains loans. We thus need more information to specify the contract that needs to be enforced by each borrow. Note that there are other ways of handling self-referential types, but the current approach with current and promised types seems quite general (in particular, it also allows defining new reference types - see below).

2. *New reference types*.
We can express types like `&own T` (as $tmutb(alpha, stbot, tau)$). See the #link(<sec-new-reference-types>)[_New reference types_] section.

*Remark:* If the goal is simply to implement a borrow checker that supports the current features of Rust then this is not necessary and the rules can be simplified (it should be relatively straightforward).
]

#info[*Relaxing the unification.*
It would be possible to relax the unification constraints to make `&mut x` and `&mut y` independent of each other below. Currently we have:

```rust
let mut x = 0;
let mut y = 1;
let mut p = &mut x;
// x -> mul_loan 'a u32
// y -> u32
// p -> &'a mut (u32|u32)

p = &mut y;
// We get:
// x -> mut_loan 'a u32
// y -> mut_loan 'b u32
// p -> &'b mut (u32|u32)
// 'a < 'b -- because we enforce: &'b mut (u32|u32) <: &'a mut (u32|u32)
```

It is possible to not enforce lifetime inclusions at assignment time. We would instead enforce them when ending borrows, while only requiring the types to be "compatible" at assignment time. The compatibility condition would only look at the layout: we only want to prevent, e.g., assigning a `u32` to a `bool`, allowing us to get rid of the `'a < 'b` constraint. At this stage, it doesn't seem to give us additional expressivity (`'b < 'a` would be problematic, but `'a < 'b` seems fine) which is why I keep things simple.
]

== Shared (re-)borrows

Shared borrows also have a promised type and a current type, for the same reasons as mutable borrows: self-referential types and reborrows.

```rust
let x = 0;
let p0 = &x;
// x  -> shared_loan 'a u32
// p0 -> &'a (u32|u32)

let p1 = &(*p0);
// x  -> shared_loan 'a u32
// p0 -> &'a (u32|shared_loan 'b u32)
// p1 -> &'b (u32|u32)
```

In the final environment, we get that ending `'a` requires ending `'b` first to turn the `shared_loan 'b u32` into `u32`.

#info[
Similarly to mutable borrows, removing support for self-referential types removes the need for the promised types.
]

== Assignments and the forgettable judgement

== Copy and shared borrows

== Bottom

== Reserved borrows

== Mutable iterator example

```rust

```

TODO: show both with promised types and simple types.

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

== New reference types <sec-new-reference-types>
Our type system can express the following (cf #link("https://nadrieril.github.io/blog/2025/12/21/the-algebra-of-loans-in-rust.html")[this blog post]):

- `&own T` can be expressed as `&mut (bottom(T)|T)`
- `&uninit T` can be expressed as `&mut (bottom(T)|bottom(T))` (we do not promise to give back anything). Remark: the reason we need `&uninit`: `Struct::init(&uninit self) -> Result<(), Error>` is faillible. What people do instead: `Struct::init(&uninit self) -> Result<&own Self, Error>` (less clean but works).
- an interesting case: `fn (&own T) -> T`
- we can also have `&mut (T|bottom(T))`, though in practice it seems people would not need it.