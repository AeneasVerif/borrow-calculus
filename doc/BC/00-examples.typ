#import "../helpers.typ": *
= Introductory examples

This section introduces minimal examples that illustrate subtle cases of the semantics and justify the choices we make in the formalism. All notions we introduce here are informal; see the rest of the document for a formal treatment.

== Design Choices

We design the type system to be permissive: we want to allow more under the constraint of providing memory safety;
for instance leakage freedom is an orthogonal direction and out of scope of the present work.
We want to go beyond Rust: some Rust features like panicking are not directly modelled in the type system - it is straightforward
to encode panicking Rust programs into our language (panicking programs essentially live in a `Result` monad);
this is what allows us to enable behaviors like moving values from mutable borrows.
Our type system is actually too permissive for Rust: for instance the signature `fn(&'a mut (mut_loan u32))` is valid for us,
while not compatible with stacked/tree borrows because of retag; this is fine, as we only need to constrain the system a bit
to make it compatible, as we do in the implementation that targets Rust.
We introduce some of the heaviest design choices to allow self-referential types and new reference types like `&own T`.
When relevant, we explain the additional constraints that need to be introduced to match the behavior of rustc's borrow-checker.

== Conventions

As we define a type system through a symbolic evaluation we will use the terms "type" and "value" interchangeably.

== Mutable (re-)borrows

Mutable borrows carry two types: the type we *promise* to give back, and the type currently held. Mutable loans carry the type that we will get back once the loan ends.

```rust
let mut x = 0;
// x -> u32

let p1 = &mut x;
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|u32)

let p2 = &mut (*p1);
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|mut_loan 'b u32)
// p2 -> &'b mut (u32|u32)
```

In the example above, in the final environment we get:
- `x` is mutably borrowed for `'a` and will recover access to a `u32` when `'a` ends
- `p2` mutably borrows a `u32` for `'b`
- `p1` promises to give back a `u32` when `'a` ends, but has been reborrowed so it currently holds a `mut_loan 'b u32`. As ending a borrow requires the *current* value to be a sub-type of the *promised* value, recovering full access to `x` requires ending `'b` before ending `'a`.

For convenience, we will omit the promised value when the promised and current values are equal (e.g., $stmutb(alpha, tau)$ is a shorthand for $tmutb(alpha, tau, tau)$).

#info[Why do we need to keep track of *two* types in mutable borrows? There are three reasons.

1. *Assignments*.
It's the most natural way I found of making the type system work in the presence of assignments. See the mutable iterator example (see the #link(<sec-mutable-iterator-example>)[_mutable iterator example_])).

2. *Self-referential types*.
Without self-referential types, rules are clear: ending a borrow requires ending all inner loans first. For instance, if we have $stmutb(alpha, tmutl(beta, tau))$ in the environment, then necessarily we must end $beta$ before ending $alpha$. As self-referential types turn loans into first-class types, it becomes perfectly fine to end a borrow that still contains loans. We thus need more information to specify the contract that needs to be enforced upon ending a borrow. Note that there are other ways of handling self-referential types, but the current approach with current and promised types seems quite general (in particular, it also allows defining new reference types).

3. *New reference types*.
We can express types like `&own T` (as $tmutb(alpha, stbot, tau)$). See the #link(<sec-new-reference-types>)[_New reference types_] section.
]

== Shared (re-)borrows

Shared borrows only have a current type: when creating a reborrow, we use a lifetime that is shorter than the last shared borrow we dereferenced.

```rust
let x = 0;
let p1 = &x;
// x  -> shared_loan 'a u32
// p1 -> &'a u32

let p2 = &(*p1);
// x  -> shared_loan 'a u32
// p1 -> &'a u32
// p2 -> &'b u32
// 'b <= 'a
```

The rule for reborrows is actually a bit sutble as we need to be able to reborrow the content of a mutable borrow that appears below a shared borrow: the lifetime of the reborrow needs to be outlived by all the lifetimes we have to dereference starting from the shared borrow we reborrow. Here is an example:

```rust
let x = 0;
let p = &mut x;
let pp1 = &p;
// x   -> mut_loan 'a u32
// p   -> shared_loan 'b (&'a mut (u32|u32))
// pp1 -> &'b (&'a mut (u32|u32))
let pp2 = &**pp1;
// x   -> mut_loan 'a u32
// p   -> shared_loan 'b (&'a mut (u32|u32))
// pp1 -> &'b (&'a mut (u32|u32))
// pp2 -> &'c u32
// 'c <= 'a, 'c <= 'b
```

#info[
At some point I considered using promised and current types for shared borrows in a manner similar to mutable borrows. The idea was to have a unified rule to create shared borrows and re-borrows (in the current state we do not use the same rule to create a fresh borrow or a re-borrow: a fresh borrow adds a shared loan in the environment, while a re-borrow is not allowed to do so). I also thought it elegant to have a single mechanism for shared and mutable borrows: they would both express the same idea, but with sligthly different permissions. In practice, it doesn't really work for the main reason that promised and current types naturally give us *invariant* types (they're covariant in the current type and contravariant in the promised type) which is what we want for mutable borrows but not for shared borrows. Tweaking the rules so that shared borrows are covariant naturally led to the current rules: my partial conclusion is, yet ever again, that shared borrows and mutable borrows are objects of a quite different nature.
]

== Borrow/loan lifetimes

In practice when creating a borrow we do not have to use the same lifetime for the borrow and the loan, and it is actually useful to do not so
(more programs are accepted):

*Example:* mutable borrow

```rust
let mut x = 0;
let p = &mut x;
// x -> mut_loan 'a u32
// p -> &'b mut u32
// 'b <= 'a
```

*Example:* shared borrows

```rust
let x = 0;
let p0 = &x;
let p1 = &x;
// x  -> shared_loan 'a u32
// p0 -> &'b u32
// p1 -> &'c u32
// 'b <= 'a
// 'c <= 'a
```

== Reorganization

=== Ending lifetimes

Similarly to LLBC, all statement evaluations are preceded by a reorganization phase that allows modifying the lifetime context and ending borrows and loans. This means that we have to anticipate what needs to be ended before evaluating the statement. For instance, before evaluating `assert!(x == 0)` we have to preemptively end all mutable loans inside `x`. Similarly, before evaluating `*p = &mut x` we have to do the necessary reorganization to make sure we will be allowed to evaluate `&mut x` then write to `*p`. Contrary to LLBC, borrows do not have a unique identifier but are controled by lifetimes: ending a borrow requires ending its corresponding lifetime first.

During a reorganization phase we are allowed to end a group of lifetimes under the following conditions:
- no lifetimes in the group are frozen (a frozen lifetime is a lifetime that must outlive the scope of a function call - typically a lifetime declared in a function signature - and that we thus "freeze" for the duration of the call)
- no lifetime outside the group is outlived by a lifetime in the group (when ending a lifetime, we also end the shorter lifetimes)
- for every mutable borrows that has a dead lifetime, the current type is a subtype of the promised type (under the assumption that the lifetime is dead - see example below)

*Example:*
```rust
let mut x = 0;
let p1 = &mut x;
let p2 = &mut (*p1);
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|mut_loan 'b u32)
// p2 -> &'b mut (u32|u32)
//
// We need to end the loan in x to evaluate the assert! below.
// In order to do that, we end both 'a and 'b at the same time:
// we are allowed to do so if for all mutable borrows with lifetime 'a or 'b,
// the current type is a subtype of the promised type.
// For p2, `u32 <= u32` trivially holds (subtyping is reflexive).
// For p1, we use the fact that `mut_loan 'b u32 <= u32` under the assumption
// that 'b is dead (dead loans can be eliminated).

assert!(x == 0);
```

In the example above, one of the important points is that we have `mut_loan 'b u32 <= u32` under the assumption that `'b` is dead
(because a dead loan can always be elimniated).
This is one of the key design points of the type system: we often subtype under the assumption that some lifetimes are dead,
and consider that ending a lifetime ends it everywhere simultaneously.

*Remark:* we refer the read to the dedicated section for precise explanations about subtyping.

=== Subtyping, lifetime constraints, etc.

Note that reorganizing the environment allows us to do more things than ending lifetimes: we can for instance
subtype the environment (in particular, it is useful to end lifetimes then subtype), we can add more live lifetimes,
add lifetime constraints, etc.

=== Empty lifetime

*What is the environment we get exactly?*
In the example above, we put under the rug what really happens when ending a lifetime.
One may expect that we eliminate loans and borrows; in fact we simply replace their lifetime with the
empty, dead lifetime $emptyset$. More specifically, the environment above becomes:

```
x  -> mut_loan Ø u32
p1 -> &Ø mut (u32|mut_loan Ø u32)
p2 -> &Ø mut (u32|u32)
```

We can eliminate a dead loan through subtyping like above: `mut_loan Ø u32 <= u32`.
We can also eliminate a dead borrow through subtyping: `&Ø mut (u32|u32) <= ⊥` ($bot$ is the invalid element).


#info[
*Subtleties about the Ø lifetime:*
When ending lifetimes, the check about mutable borrows (the current type is a subtype of the promised type) must be done
over all _dead_ borrows, that is: all borrows that use a lifetime we're about to kill _but also_ all borrows that have the
Ø lifetime. The reason is that we can always subtype a borrow to shorten its lifetime to Ø: the consequence is that Ø might
either mean we killed the borrow by ending a lifetime, or that we actually "deactivated" it through subtyping, in which case
we haven't checked that the current type is a subtype of the promised type (as to why we don't require that when
shortening a live lifetime to a dead lifetime, see the next paragraph).

*Why do we need it?* Why not direclty eliminating loans and replacing borrows with $bot$?
I tried hard and it doesn't work for several reasons.

The first reason is that the way we currently do the proofs requires subtyping (and forgettability, see below) to be preserved by subtyping.
In order words, we need
that if $Gamma tack.r tau <= tau'$, where $Gamma$ is a lifetime context, then $Gamma.#kw("kill") Alpha tack.r tau <= tau'$ (where
$Alpha$ is a group of lifetimes). To make this work, we need to make sure ending lifetimes doesn't introduce "discontinuities" -
replacing a borrow with $bot$ does in some situations (the problem arises in the promised types of nested borrows - very precisely:
the promised type of a promised type is at a covariant position, and replacing a borrow with lifetime Ø leads at such a position leads
to issues).
Requiring that $tau <= tau'$ to subtype `&'a mut (tau|tau') <= &Ø mut (tau|tau')` also introduces discontinuities.

Another reason is ADTs. For instance:

```rust
struct S<'a>(u32, shared_loan 'a u32)

// s -> S<'a>
let p = &mut s;
let x = move *p;
// s -> mut_loan 'b S<'a>
// p -> &'b mut (S<'a>|⊥)
// x -> S<'a>

// Note that S is contravariant in 'a: we can lengthen it whenever S appears in a
// covariant position, as 'a is used in a loan (see the subtyping section below:
// we can always shorten a borrow's lifetime and dually lengthen a loan's lifetime).
// In particular, we can subtype `s` to `mut_loan 'b S<'c>`:
//
// s -> mut_loan 'b S<'c>
// p -> &'b mut (S<'a>|⊥)
// x -> S<'a>
// 'c >= 'a

// Now let's end 'a, assuming ending a borrow makes it equivalent to ⊥.
// We now get:
//
// s -> mut_loan 'b S<'c>
// p -> &mut 'b (⊥|⊥)
// x -> ⊥
// 'c >= 'a
//
// The issue is that p is now allowed to give back ⊥ (we can end 'b already)
// while s expects a valid value of type S<'c>: unsound!
// By introducing the Ø lifetime we make it work nicely:
// s -> mut_loan 'b S<'c>
// p -> &'b mut (S<Ø>|⊥)
// x -> S<Ø>
// 'c >= 'a
```
]

#info[*Can we decorrelate ending a lifetime and ending the corresponding borrow?*
For instance, is it ok to end a lifetime $alpha$ then lazily end the corresponding borrows later?

Obviously no, because we made the choice of introducing lifetime constraints _lazily_.

Example: the following would work:
```rust
let mut x = 0;
let p = &mut x;
// x -> mut_loan 'a u32
// p -> &'a mut u32

// We end 'a. We can imagine just registering the fact that
// 'a is dead, and later ending `mut_loan 'a u32` and `&'a mut u32`
// independently (in a sense, if 'a is dead then we simply have that
// `mut_loan 'a u32 <-> u32` and `&'a mut u32 <-> ⊥`).
assert!(x == 0);
```

But this is more problematic:
```rust
let mut x = 0;
let p1 = &mut x;
let p2 = &mut *p1;
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|mut_loan 'b u32)
// p2 -> &'b mut (u32|u32)

// When ending 'a we must make sure we require ending 'b as well.
assert!(x == 0);
```

It would probably work if we introduced the constraint that 'b <= 'a upon creating
the reborrow.
]

#info[*Do we have to end outer borrows before inner borrows?* No.

For example:
```rust
let mut x = 0;
let p = &mut x;
let pp = &mut p;
// x  -> mut_loan 'a u32
// p  -> mut_loan 'b (&'a mut u32)
// pp -> &'b mut (&'a mut u32|&'a mut u32)

// End 'a:
// x  -> u32
// p  -> mut_loan 'b (&Ø mut u32)
// pp -> &'b mut (&Ø mut u32|&Ø mut u32)
assert!(x == 0);

*pp = &mut x;
// x  -> mut_loan 'c u32
// p  -> mut_loan 'b (&Ø mut u32)
// pp -> &'b mut (&Ø mut u32|&'c mut u32)
//
// We can use mutable-borrow subtyping:
// 'a >= 'b
// tau_p >= tau'_p
// tau_c <= tau'_c
// ================================================
// &'a mut (tau_p|tau_c) <= &'b mut (tau'_p|tau'_c)
//
// As &'c mut u32 is a subtype of &Ø mut u32 ('c >= Ø), we can turn
// the environment into:
// x  -> mut_loan 'c u32
// p  -> mut_loan 'b (&Ø mut u32)
// pp -> &'b mut (&'c mut u32|&'c mut u32)
//
// And now pp is fully defined again! The following succeeds:
consume_nested_borrow(move pp);
```
]

#info[
*Do we have to end the loans in a value before borrowing it?* No, and this is what allows us to support self-referential types and some use cases
normally covered by view types. It also allows some fun use cases, like this one:

```rust
let mut x = (0, 1);
// x -> (u32, u32)
let p1 = &mut x.0;
// x  -> (mut_loan 'a u32, u32)
// p1 -> &'a mut u32
let p2 = &x;
// For now, p2 can not access the first element of the tuple (it is borrowed):
// x  -> shared_loan 'b (mut_loan 'a u32, u32)
// p1 -> &'a mut u32
// p2 -> &'b (mut_loan 'a u32, u32)

*p1 = 2; // we can update the first component

end('a)
// Ending 'a "activates" the use access to the first element:
// x  -> shared_loan 'b (u32, u32)
// p1 -> bot
// p2 -> &'b (u32, u32)

// We can now observe the update that was performed through p1
assert!(x.0 == 2);
assert!(p2.0 == 2);
```
]

#info[*In our type system, lifetimes end instantly*.

For instance, the following is forbidden by rustc, but accepted by our type system (
we defer the complete explanations about borrow-checking functions until the relevant
section - partial explanations are enough here):
```rust
fn foo<'a, 'b>(x: &'a mut &'a u32, y: &'b u32) {
    *x = y;
    // x -> &'a mut (&'a u32 | &'b u32)
    // y -> &'b u32

    // We need to check all values are forgettable.
    // When checking the forgettability of x, we need to check that the current
    // type (&'b u32) is a subtype of the promised type.
    return
}
```
Upon reaching the #ereturn, we need to check that all local variables are forgettable.
When checking the forgettability of `x`, we need to check that the current type `&'b u32`
is a subtype of the promised type `&'a u32` _under the assumption that `'a` is dead_.
A dead lifetime is shorter than all the other lifetimes, which gives us that `&'b u32`
is indeed s subtype of `&'a u32` in this context.
]

== Assignments and compatibility

One can overwrite a place only if the type at this place doesn't contain any _outer_ loan, that is a loan that does not appear behind a borrow indirection (note that a box is not enough, because when overwriting a box we typically drop it).

Moreover, the new value must be "compatible" with the type of the destination (e.g., one may not assign a `u32` to a `bool`). One may require that the new type is a subtype of the destination type; in practice we observe that this is too strong and instead require that the new type $tau_n$ and the destination type $tau_d$) are _compatible_. We note this #jcompat($cal(D)$, $tau_n$, $tau_d$) (this is a *symmetric* relation).

Literal types are compatible if they are equal (e.g., #jcompat($cal(D)$, tu32, tu32), #jcompat($cal(D)$, tbool, tbool)).
For bottom values we actually implicitly keep track of the original type of the value (e.g., $tbot(tu32)$) so that we can use it for the compatibility relation: $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tbot(tau), tau')$, and by symmetry: $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tau, tbot(tau'))$. When checking whether bororws are compatible, we compare their promised values: $jcompat(cal(D), tau_p, tau'_p) ==> jcompat(cal(D), tmutb(alpha, tau_p, tau_c), tmutb(beta, tau'_p, tau'_c))$ (and idem for the shared borrows). We ignore loans: $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tmutl(alpha, tau), tau')$, $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tau, tmutl(alpha, tau'))$ (and idem for the shared loans). Finally, a constructor is a compatible subtype of an ADT (e.g., $jcompat(cal(D), kw("None"), kw("Option<T>"))$, and by symmetry (!) $jcompat(cal(D), kw("Option<T>"), kw("None"))$).

#info[*This seems too lax: there must be a subtyping judgement somewhere to assess lifetime inequalities, mustn't it?* Yes, there is one: we simply don't use it when assigning but when ending borrows (the current value must be a subtype of the promised value, and this is where lifetime subtyping appears).]

#info[*However,* if we simplify the type system to remove promised and current values, then we need to enforce subtyping at assignment time (the problem is nested borrows: see the mutable iterator example).]

#info[The compatibility relation is all about *layouts*, nothing more.]

*Example (independent borrows):*
```rust
let mut x = 0;
let mut y = 1;
let mut p = &mut x;
// x -> mut_loan 'a u32
// y -> u32
// p -> &'a mut (u32|u32)

// When performing the assignment below, we need to prove:
// &'b mut u32 ~= &'a mut u32
// This is trivially true and does not imply lifetime constraints: the borrows
// of x and y are independent!
//
// If we required subtyping, we would need to add the constraint (we explain
// subtyping in the next section, but the rules are the ones you expect): 'a <= 'b
// (this is actually not necessarily a problem: it doesn't seem to reduce the
// expressivity - it would not be the case if we had to introduce 'b <= 'a).
p = &mut y;
// x -> mut_loan 'a u32
// y -> mut_loan 'b u32
// p -> &'b mut (u32|u32)

// The borrows can be ended independently: reading x only ends 'a.
assert!(x == 0);
*p = 2;
assert!(y == 2);
```

*Example (bottom):*

The bottom type contains itself a type to prevent problematic transmutes.
```rust
let mut x : u32 = 0;
// x -> u32
let y = move x;
// x -> bottom(u32)
// y -> u32
x = true; // Rejected because we do not have: bool ~ bottom(u32)
// (note that: bool ~ bottom(u32) <=> bool ~ u32)
```

#info[*Reinforcing the assignment subtyping constraints:*

The goal of having weak subtyping requirements when performing assignments is not to maximize expressivity but to follow the principle of keeping constraints minimal.
In the example above, keeping the borrows of `x` and `y` independent does not provide additional expressivity
($beta <= alpha$ would be problematic, but $alpha <= beta$ seems fine).
It would nonetheless be interesting to find a non-trivial example that borrow-checks with the minimal constraints and doesn't with with the stricter subtyping requirements.

From an implementation point of view, it might however make sense to have stricter constraints, as otherwise it might be counterintuitive to the user. Consider the following:
```rust
fn f<'a, T>(mut p : &'a mut T, mut x : T) {
  p = &mut x;
}
```
This is rejected by rustc ("`x` does not live long enough") while actually being sound as `p` lives only for the scope of the function, while the fact that we updated `p` is not visible from the outside (it would not be the same if we did `*p = &mut x`). However, the function borrow-checks fine with our relaxed constraints:
```rust
// Initial environment:
// p -> &'a mut T
// x -> T

// Evaluating the assignment:
// &mut x gives:
// x -> mut_loan 'b T
// rvalue:
//   &'b mut T
//
// We need to enforce (trivially true):
// &'b mut T ~= &'a mut T
p = &mut x;
// p -> &'b mut T
// x -> mut_loan 'b T

// When returning from the function, we need to drop `x`, which
// requires ending `'b`: as `'a` and `'b` are independent, we
// are allowed to do it (the function borrow-checks).
```

At the same time, there is no strong incentive to be able to borrow-check this function (the fact that it provides strictly more expressivity in practice is unclear). On the contrary, allowing it might actually confuse the user as to what borrow-checking does, in which case enforcing stricter constraints would be a reasonable usability design choice (despite being a soudness requirement).
]

== Subtyping

Ending a borrow requires the current value $tau_c$ to be a subtype of the promised value $tau_p$, noted $Gamma tack.r tau_0 subtype tau_1$.
Subtyping is also performed given a lifetime context $Gamma$, that contains lifetime inequalities (e.g., $alpha <= beta$) as well as information about dead lifetimes $ldead(alpha)$ (not used in this section). Lifetime inequalities are transitive. A dead lifetime is smaller than or equal to any lifetime.

We highlight the most important rules below. Subtyping borrows is contravariant in the lifetime, *contravariant* in the *promised* type, and covariant in the current type:

$ #nrule(
  $Gamma tack.r alpha >= beta quad Gamma tack.r tau_p >= tau'_p quad Gamma tack.r tau_c <= tau'_c$,
  $Gamma tack.r tmutb(alpha, tau_p, tau_c) <= tmutb(beta, tau'_p, tau'_c)$,
) $

#info[Pay attention to the fact that there is *no invariance* in the mutable borrows. In rustc, mutable borrows are invariant in the inner type: it comes from the fact that once reinterpreted in our borrow-calculus, the promised type and the current type are the same.]

A non-loaned value is a subtype of a loaned value (we show the rule for mutable loans, a similar rule exists for shared loans):
$ #nrule(
  $Gamma tack.r tau <= tau'$,
  $Gamma tack.r tau <= tmutl(alpha, tau')$,
) $

When comparing loans, subtyping is covariant in both the inner type *and the lifetime* (that is we can _lengthen_ the lifetime - this is different from borrows -
we show the rule for mutable loans, the rule for shared loans is similar). The reason is that by lengthening a loan's lifetime, we restrict the use of the values
(we delay further the moment at which we get full access back).
$ #nrule(
  $Gamma tack.r alpha <= beta$,
  $Gamma tack.r tau <= tau'$,
  $Gamma tack.r tmutl(alpha, tau) <= tmutl(beta, tau')$,
) $

An ADT constructor (e.g., #kw("None")) is a subtype of the ADT type itself (e.g., #kw("Option<u32>")), provided some conditions on the type parameters
(the field types must be subtypes of the properly instantiated fields of the type declaration for the proper variant).

*Example (nested borrows):*
```rust
let mut x = 0;
let mut y = 1;
let mut p = &mut x;
let mut pp = &mut p;
// x  -> mut_loan 'a u32
// y -> u32
// p  -> mut_loan 'b (mut_borrow 'a u32)
// pp -> mut_borrow 'b (mut_borrow 'a u32|mut_borrow 'a u32)

*pp = &mut y;
// x  -> mut_loan 'a u32
// y  -> mut_loan 'c u32
// p  -> mut_loan 'b (mut_borrow 'a u32)
// pp -> mut_borrow 'b (mut_borrow 'a u32|mut_borrow 'c u32)

// After reorganization (end lifetime + subtyping):
// dead('a), dead('b), 'a <= 'c
// x  -> u32
// y  -> mut_loan 'c u32
// p  -> bot
// pp -> bot
assert!(x == 0);
```

During the reorganization phase, we need to end the loan in `x` (i.e., $tmutl(alpha, tu32)$), which requires ending $alpha$, forcing us to end $tmutl(beta, stmutb(alpha, tu32))$ (because of `p`), finally forcing us to end $tmutb(beta, ..., ...)$ (because of `pp`).
Ending this last borrows requires that $stmutb(gamma, tu32)$ is a subtype of $stmutb(alpha, tu32)$; this is where lifetime comparisons happen, forcing us to introduce $alpha <= gamma$ in the lifetime context.

== Assignments: outer loans

We are not allowed to override a value that contains outer loans (that is, loans
that are not themselves inside borrows or *boxes*):

```rust
let mut x = 0;
let p = &mut x;
// x -> mut_loan 'a u32
// p -> &'a mut u32

x = 1;
// We can not override `mut_loan 'a u32`, we need to end 'a first:
// x -> u32
// p -> bot
//
// We can now perform the assignment (which leaves the environment unchanged).
```

#info[*Boxed loans*: forgetting a box does not require ending its inner loans.
However, deallocating it with #box[Eval-Free] requires checking the inner type for
forgettability (that is, the box must not contain outer loans)]

== Assignments: forgettable judgement <sec-example-forgettable>

Overriding a value that contains inner loans is allowed, but it introduces lifetime constraints into the context (or rather: it requires the proper lifetime constraints to be in the context):

```rust
let mut x = 0;
let mut p0 = &mut x;
let p1 = &mut (*p0);
// x  -> mut_loan 'a u32
// p0 -> &'a mut (u32|mut_loan 'b u32)
// p1 -> &'b mut u32

let mut y = 0;
p0 = &mut y;
// After evaluating the righ-hand side:
// x  -> mut_loan 'a u32
// p0 -> &'a mut (u32|mut_loan 'b u32)
// p1 -> &'b mut u32
// y  -> mut_loan 'c u32
//
// while the rvalue evaluated to:
//   &'c mut u32
//
// There remains to perform the assignment to the destination place,
// that is we need to override `&'a mut (u32|mut_loan 'b u32)` with `&'c mut u32`.
// If we were allowed to directly override we would get:
// x  -> mut_loan 'a u32
// p0 -> &'c mut u32
// p1 -> &'b mut u32
// y  -> mut_loan 'c u32
// The problem is that now we can end 'a without ending 'b (bad: x and p1 would
// both have a write access to the same place!).
```

We now evaluate the assignment to the lvalue (i.e., `p0`).
We can not simply override it, because we would forget that there is a borrow of lifetime
$beta$ that reborrows a borrow of lifetime $alpha$.
We solve this by adding a precondition to the assignment rule that in the present case forces the constraint $beta <= alpha$ to be in the context.

It works the following way:
- as with any statement, we reorganize the context before evaluating assignments to, e.g., end loans and borrows, or add lifetime constraints.
- when assigning to a place, the overwritten value mut be "forgettable". The forgettable judgement is defined so that it holds when
  the lifetime constraints *implied* by the presence of the value in the environment are
  subsumed by the constraints (of the shape $alpha <= beta$) explicitly registered in this environment; this allows us to "forget" the value.
  In practice, this means that one must add all required lifetime constraints to the environments
  before evaluating an assignment (that is, before even evaluating the rhs) so that the value that
  gets overriden is forgettable (note that LLBC works the same way: we reorganize before evaluating statements).

The forgettable judgement requires recursively exploring the value and checking that, for every borrow, the current value is a subtype of the promised value *under the assumption that the borrow has ended*. This allows us to ensure that the contract between the promised value and current value holds at the (exact) time we end the borrow.

Going back to the example above, as we override value $tmutb(alpha, tu32, tmutl(beta, tu32))$, we must make sure that, under the condition $alpha$ ended, then $tmutl(beta, tu32))$ is a subtype of $tu32$. We will introduce the rules for subtyping later; all we need here is the following (intuitive) rules:
- if $alpha$ is dead and $beta <= alpha$ ($beta$ ends before $alpha$), then $beta$ is dead
- if $beta$ is dead then $tmutl(beta, tu32)$ is a subtype of (actually: is equivalent to) $tu32$ (loans count for nothing after their corresponding lifetime ended)

Based on these two rules, it is enough to add constraint $beta <= alpha$ to the context before evaluating `p0 = &mut y`.

*Self-reborrowing:* This example comes from the original Aeneas paper.

```rust
let mut x = 0;
let mut p = &mut x;
p = &mut (*p);

// Because of the forgettable condition over `mut_borrow 'a (mut_loan 'b u32)`,
// we get:
// x -> mut_loan 'a u32
// p -> mut_borrow 'b u32
// 'b <= 'a
```

*Subtype of $bot$:* a type is a subtype of $bot$ exactly when it is forgettable.

#info[
Forgettable and outer loans: the forgettable judgement actually mixes in one the forgettability conditions we describe above and the absence of outer loans.
We need this because the "no outer loans" constraint is important when subtyping a current type with a promised type that requires bottom.
We refer the reader to the formal rules for all the details.
]

== Moves, copies and shared borrows

We can move a value as long as all its loans are behind a borrow or a pointer (e.g., box) indirection.
Being permissive is necessary for self-referential types.

*Example:* moving a bottom
```rust
let mut x = (0, 1);
// x -> (u32, u32)
let y = move x.0;
// x -> (bottom, u32)
// y -> u32
let z = move x; // technically, this is legal, though perhaps not expected
// x -> bottom
// y -> u32
// z -> (bottom, u32)

// We would catch problems with bottom values at function calls boundaries:.
// Here, assuming that: `fn f((u32, u32))`
f (move z); // this would be ILLEGAL
```

*Example:* moving a loan (needed for self-referential types)
```rust
let mut x = Box::new(0);
// x -> Box u32
let p = &mut *x;
// x -> Box (mut_loan 'a u32)
// p -> &'a mut u32
let y = move x; // this is legal
// x -> bottom
// p -> &'a mut u32
// y -> Box (mut_loan 'a u32)
```

*Example:* moving a reborrowed value
```rust
let mut x = 0;
let mut p0 = &mut x;
// x  -> mut_loan 'a u32
// p0 -> &'a mut u32
let p1 = &mut *p0;
// x  -> mut_loan 'a u32
// p0 -> &'a mut (u32|mut_loan 'b u32)
// p1 -> &'b mut u32
let p2 = move p0;
// x  -> mut_loan 'a u32
// p0 -> bottom
// p1 -> &'b mut u32
// p2 -> &'a mut (u32|mut_loan 'b u32)
```

#info[*The type system is permissive* for the purpose of being expressive. In practice, we'll probably need to use a restricted version in the implementation for the purpose of having sensible error messages. For instance, it makes sense to forbid moving a value that contains bottom, or to forbid moving a value that contains a loan.
]

When copying a value we ignore shared loans (shared loans are copyable), as the copied value will live at a different address in memory, until we reach a shared borrow, as these introduce an indirection
Note that copying a borrow that contains a loan is a valid scenario in the presence of self-referential types.

*Example:* copying a shared loan

```rust
let x = 0;
let p = &x;
// x -> shared_loan 'a u32
// p -> &'a u32
let y = copy x;
// x -> shared_loan 'a u32
// p -> &'a u32
// y -> u32
```

*Example:* self-referential types

```rust
let x = (0, 1);
let p = &x.0;
// x -> (shared_loan 'a u32, u32)
// p -> &'a u32

// Here we do not *have to* end the shared loan.
// In practice, in an implementation, we'll probably need to make
// it explicit that we want to borrow `x` while preserving the loan.
let pp = &x;
// x  -> shared_loan 'b (shared_loan 'a u32, u32)
// p  -> &'a u32
// pp -> &'b (shared_loan 'a u32, u32)

let pp1 = copy pp;
// x   -> shared_loan 'b (shared_loan 'a u32, u32)
// p   -> &'a u32
// pp  -> &'b (shared_loan 'a u32, u32)
// pp1 -> &'b (shared_loan 'a u32, u32)
```

Mutable loans are not copyable (the same as mutable borrows, etc.).

We allow copying tuples, but otherwise *do not allow copying ADTs* (this would take us into trait territory, which is orthogonal to the problem of borrow-checking).

#info[*Copying ADTs:* of course the implementation will have to be more general than that.]

== Reserved borrows

Reserved borrows combine a loan (they are not activated initially) and a borrow. Dually, reserved loans
combine a borrow (the value needs to satisfy a promised type upon activation) with a mutable loan.
As the borrow needs to be activated, at which point it turns into a mutable borrow, we track two lifetimes: the activation
lifetime and the borrow lifetime.

The grammar is:
```
reserved_loan alpha_activation (tau_promised|tau_current) beta_borrow tau_future
&res alpha_activation tau_promised beta_borrow tau_future
```
After activation, we get:
```
mut_loan beta_borrow tau_future
&mut beta_borrow (tau_future|tau_promised)
```

*Example:*

```rust
let mut x = 0;
let p0 = &res x;
// x  -> reserved_loan 'a (u32|u32) 'b u32
// p0 -> reserved_borrow 'a u32 'b u32

let p1 = &x;
// x  -> reserved_loan 'a (u32|shared_loan 'c u32) 'b u32
// p0 -> reserved_borrow 'a u32 'b u32
// p1 -> &'c u32

f(move p1);
// x  -> reserved_loan 'a (u32|shared_loan 'c u32) 'b u32
// p0 -> reserved_borrow 'a u32 'b u32
// p1 -> bot

// We activate the borrow to use p0: we need to have (we kill 'c): shared_loan 'c u32 <= u32
// We get:
// x  -> mut_loan 'b u32
// p0 -> &'b mut (u32|u32)
*p0 = 1;
```

== ADTs with lifetimes

Rust's ADT lifetime constraints mostly enforce that outer borrows end before inner borrows.
Such constraints don't really make sense in our type system.
We do support constraints, but they are really justified only in some weird cases like the following one:
```rust
struct S<'a, 'b, T> where 'b <= 'a {
  x : &'a mut (T|mut_loan 'b T)
}
```

In practice, we ask constraints to hold only when ending lifetimes, and only if the ADT uses a lifetime that is
being ended or that is already dead.

Also, ADT constructors (e.g., `Some`, `None`) are first-class types and have type parameters, but only for layout purposes;
they do not have lifetime parameters (only folded ADTs do).

== Move under a borrow, drops and unwinding

We support moving values from under borrows (and this is necessary for the #link(<sec-mutable-iterator-example>)[_mutable iterator example_]).

```rust
let mut x = 0;
let p = &mut x;
let y = move *p;
// x -> mut_loan 'a u32
// p -> &'a mut (u32|bot)
// y -> u32
*p = 1;
// x -> mut_loan 'a u32
// p -> &'a mut (u32|u32)
// y -> u32
```

We make this sound by borrow-checking the unwind paths (rustc actually does something similar): unwindind is just a special return
path (we can encode it by using a special `Result` type).

#todo[*Arrays:*

Code that manipulates arrays often contains the following pattern:
```rust
drop(a[i]);
a[i] = x;
```

We need to encode this properly. Our current solution is to use symbolic values to model the indices,
and use a special type for an array at which the value at some index `i` has a type different from the
rest of the array.
]

== Polymorphism

Our type system is too permissive for Rust.
For instance, it allows the following, which is not compatible with stack/tree borrows:
```rust
fn f<'a, 'b>(x : &'a mut (shared_loan 'b u32)) {
  let px : &u32 = &*x; // problem because of retag
}

let mut b = Box::new(42);
let pb = &*b;
f(&mut *b);
assert!(*pb == 42);
```

The retag is not a problem for the proof that our type system implies memory safety, but we have to
constrain the implementation of the borrow-checker for Rust.

Also, our function signatures keep track of the types that are _moveable_ or _forgettable_:
in Rust, all types are moveable and forgettable, but we make this fact explicit.
A type variable is moveable or droppable if it is explicitly declared as such.
`Box<T>` and `&mut T` are always moveable. `&mut T` is droppable, while `Box<T>` is droppable only if `T` is droppable.
On the other hand `mut_loan 'a T` and `shared_loan 'a T` are not moveable nor droppable.

This solves the following `drop` issue:
```rust
fn f<T : Forget>(x : Box<T>) {
  // forget x
}

let mut b = Box::new(42);
let pb = &mut *b;
f(move b); // NOT LEGAL because loans are not droppable
*pb = 0;
```

*Example: Swap*

We can implement the `swap` function without unsafe code, but it requires its
input types to be both moveable and forgettable. A consequence is that we
cannot swap loans because loans are not moveable (nor forgettable):
```rust
fn swap<'a, T : Move + Forget>(x : &'a mut T, y : &'a mut T) {
  // We need T to be moveable to do any of the following operations,
  // and loans are not moveable.
  let tmp = move *x;
  *x = move *y;
  *y = move tmp;
}
```

*ADTs*: ADTs have have special clauses that state whether they are moveable and under which conditions,
as well as forgettability conditions about their input parameters (we do not model linear ADTs
for now: all ADTs must be forgettable). We also allow updating their type parameters when ending lifetimes.

*Example:*

```rust
let x = Box::new(0);
let p = &mut *x;
let v = Vec::new();
v.push(move x); // let's say we keep the loan
// v -> Vec<Box<mut_loan 'a u32>>
let y = v.get_mut(0);
// We're allowed to wait until this point to end the loan.
// When ending it, it changes the type of v from Vec<Box<mut_loan 'a u32>> to Vec<Box<u32>>.
// It's actually fine.
**y = 1;
```

Our treatment of ADTs is quite fine-grained.
For instance we support this (rejected by rustc):
```rust
struct Wrapper<T>(T);

let mut x = 0;
let mut w = Wrapper((&x, 0)); // use lifetime 'a
// w -> Wrapper((&'a u32, u32))
x = 0; // ends 'a
// w -> Wrapper((&Ø u32, u32))
assert!(w.0.1 == 0);
w.0.0 = &x;
// w -> Wrapper((&'b u32, u32)) <= Wrapper<(&'b u32, u32)>
drop(w);
```

== Joins

=== Joins (inlined choose)

```rust
let mut x = 0;
let mut y = 1;
let p;
if b {
  p = &mut x;
  // x -> mut_loan 'a u32
  // y -> u32
  // p -> &'a mut u32
}
else {
  p = &mut y;
  // x -> u32
  // y -> mut_loan 'b u32
  // p -> &'b mut u32
}
// Join:
// x -> join (mut_loan 'a u32) u32 ~> mut_loan 'a u32
// y -> join u32 (mut_loan 'b u32) ~> mut_loan 'b u32
// p -> join (&'a mut u32) (&'b mut u32) ~> &'c mut u32, 'a >= 'c, 'b >= 'c

// Result:
// 'c <= 'a, 'c <= 'b
// x -> mut_loan 'a u32
// y -> mut_loan 'b u32
// p -> &'c mut u32
```

=== Joins (overlapping selection) <sec-joins-overlapping-selection>

This one requires a precise join and is not currently supported by Aeneas.
More precisely, we need to make sure that getting access to `x` doesn't require ending `p1`.
In Aeneas, the join is a bit too coarse so we have to end `p0` and `p1` at the same time - the reason is technical, not deep, but with the new formalism getting the full precision is straightforward.

Also pay attention to the lifetime constraints (joining loans gives constraints that are in a reversed direction compared to joining borrows).

```rust
let mut x = 0;
let mut y = 1;
let mut z = 2;
let p0, p1;
if b {
  p0 = &mut x;
  p1 = &mut y;
  // x -> mut_loan 'a0 u32
  // y -> mut_loan 'a1 u32
  // z -> u32
  // p0 -> &'a0 mut u32
  // p1 -> &'a1 mut u32
}
else {
  p0 = &mut y;
  p1 = &mut z;
  // x -> u32
  // y -> mut_loan 'b0 u32
  // z -> mut_loan 'b1 u32
  // p0 -> &'b0 mut u32
  // p1 -> &'b1 mut u32
}
// Join:
// x -> join (mut_loan 'a0 u32) u32 ~> mut_loan 'a0 u32
// y -> join (mut_loan 'a1 u32) (mut_loan 'b0 u32)
//      ~> mut_loan 'c0 u32, 'a1 <= 'c0, 'b0 <= 'c0
// z -> join u32 (mut_loan 'b1 u32) ~> mut_loan 'b1 u32
// p0 -> join (&'a0 mut u32) (&'b0 mut u32) ~> &'d0 mut u32, 'a0 >= 'd0, 'b0 >= 'd0
// p1 -> join (&'a1 mut u32) (&'b1 mut u32) ~> &'d1 mut u32, 'a1 >= 'd1, 'b1 >= 'd1
//
// Result:
// 'a1 <= 'c0, 'b0 <= 'c0
// 'd0 <= 'a0, 'd0 <= 'b0
// 'd1 <= 'a1, 'd1 <= 'b1
// x -> mut_loan 'a0 u32
// y -> mut_loan 'c0 u32
// z -> mut_loan 'b1 u32
// p0 -> &'d0 mut u32
// p1 -> &'d1 mut u32
//
// Simplifying a bit (by eliminating the unnecessary lifetimes):
// 'd0 <= 'a0,
// 'd0 <= 'c0, 'd1 <= 'c0
// 'd1 <= 'b1
// x -> mut_loan 'a0 u32
// y -> mut_loan 'c0 u32
// z -> mut_loan 'b1 u32
// p0 -> &'d0 mut u32
// p1 -> &'d1 mut u32
```

=== Joins (mutable loan and bottom)
It happens in practice and requires a hack in Aeneas.

```rs
let mut x = 0;
let mut y = 1;
let mut p = &mut x;
// x -> mut_loan 'a u32
// y -> u32
// p -> &'a mut u32
if b {
  p = &mut y;
  // x -> mut_loan 'a u32
  // y -> mut_loan 'b u32
  // p -> &'b mut u32
}
else {
  drop(y);
  // x -> mut_loan 'a u32
  // y -> bot
  // p -> &'a mut u32
}
// After join (the interesting part is y):
// 'c <= 'a, 'c <= 'b
// x -> mut_loan 'a u32
// y -> mut_loan 'b bot
// p -> &'c mut u32
```

=== Joins (shared loan and bottom)

Similar to above.

```rs
let x = 0;
let y = 1;
let mut p = &x;
// x -> shared_loan 'a u32
// y -> u32
// p -> &'a u32
if b {
  p = &y;
  // x -> shared_loan 'a u32
  // y -> shared_loan 'b u32
  // p -> &'b u32
}
else {
  drop(y);
  // x -> shared_loan 'a u32
  // y -> bot
  // p -> &'a u32
}
// After join (the interesting part is y):
// 'c <= 'a, 'c <= 'b
// x -> shared_loan 'a u32
// y -> shared_loan 'b bot
// p -> &'c u32
```

=== Joins (enumerations)

```rs
enum E<'a, 'b, T> {
  Left(&'a mut T),
  Right(&'b mut T),
}

let mut x = 0;
let mut y = 1;
let e;
if b {
  e = E::Left(&mut x);
  // x -> mut_loan 'a u32
  // y -> u32
  // e -> Left(&'a mut u32)
}
else {
  e = E::Right(&mut y);
  // x -> u32
  // y -> mut_loan 'b u32
  // e -> Right(&'b mut u32)
}
// Join:
// x -> mut_loan 'a u32
// y -> mut_loan 'b u32
// e -> join (Left(&'a mut u32)) (Right(&'b mut u32)) ~>
//      (collapsing to E and introducing fresh "meta-variables"
//      for the missing lifetimes:)
//      join (E<'a, 'b0, u32>) (E<'a0, 'b, u32>) ~>
//      E<'a1, 'b1, u32>, 'a = 'a1 = 'a0, 'b = 'b1 = 'b0
// 'a = 'a1 = 'a0, 'b = 'b1 = 'b0
// x -> mut_loan 'a u32
// y -> mut_loan 'b u32
// e -> E<'a1, 'b1, u32>
```

In the example above: in the borrow-checker implementation it would be nice to keep track of covariance/contravariance/invariant of the parameters (lifetimes and types).

=== Joins (ADTs with loans) <sec-example-joins-adt-loans>

We carefully crafted the type system to allow joining different ADT constructors that contain loans, so that we can do the following
(if a constructor contains a borrowed value, we need to push the loan outside to pretend the whole ADT is borrowed):

```rust
join None Some(mut_loan 'a u32) = mut_loan 'a Option<u32>
join None Some(shared_loan 'a u32) = shared_loan 'a Option<u32>
```

We do it in two ways:
- `Subtype-MutableLoan-RightForget` allows us to wrap a type $tau$ inside a mutable loan for lifetime $alpha$ and subtype the inner value
  _under the assumption that $alpha$ is dead_ (this is important to eliminate the mutable loans inside) provided $tau$ is forgettable.
  In practice, it is as if we created a fake mutable borrow and forgot it (the conditions are similar). Note that we also provide
  `Subtype-MutableLoan-Right`, that wraps $tau$ inside a mutable loan but subtypes it in the ambient context (without the assumption
  that $alpha$ is dead)
- for shared loans, the subtyping judgement keeps track of the lifetimes of the shared loans we dived into. This allows us to eliminate
  the shared loans that are subsumed by outer shared loans by means of `Subtype-SharedLoan-Subsumed` (as the outer shared loan, if it
  lives long enough, accounts for the immutability of the inner values). Of course, we need to filter the set of lifetimes when diving
  into mutable borrows (see `Subtype-MutableBorrow`), because if we end the borrow too soon, the inner value gets moved elsewhere, potentially outside any shared loan.

== Lifetime resurrection

Our lifetime context only tracks the live lifetimes; we do not keep track of the lifetimes that were once live
and are now dead. This is important to support the use cases below.
In this regard, our lifetimes should really be interpreted as "bags of loans" (or abstract constraints between sets of borrows and
sets of loans) rather than as instants in time.


=== End in one branch

Our lifetime context only tracks the live lifetimes; we do not keep track of the lifetimes that were once live
and are now dead. This is important for this kind of use cases:

```rust
let x = 0;
let p = &mut x;
// x -> mut_loan 'a u32
// p -> &'a mut u32
if b {
  x = 1;
  // x -> u32
  // p -> bot

  // Below: when doing the join, we want
  // to be able ignore the fact that 'a was ended in
  // this branch (otherwise we have to consider
  // it was ended in the other branch, thus
  // invalidating p).
  p = &mut x;
  // x -> mut_loan 'b u32
  // p -> &'b mut u32
  // The join gives us that necessarily: 'b = 'a
  // (and 'a is allowed to live).
}
else {
  // do nothing
}
```

=== Invariant join (Polonius legacy) <sec-example-invariant-join>

The following is adapted from the official rustc test suite
(#link("https://github.com/rust-lang/rust/blob/48ebae9cef6fdb1af495e692a0811634f308e447/tests/ui/nll/polonius/flow-sensitive-invariance.rs")[`tests/ui/nll/polonius/flow-sensitive-invariance.rs`]) and is supported by Polonius
legacy (but not by NLL nor Polonius next).

```rust
struct Invariant<'a>; // invariant in 'a
fn create<'a>() -> Invariant<'a>;

fn choose<'a, 'b>(choice: bool) -> Result<Invariant<'a>, Invariant<'b>> {
    let value = create();
    if choice { out = Ok(value) } else { out = Err(value) };
    return
}
```

We support it in a very subtle way, by leveraging `Reorg-CollapseLifetimes`, which allows us to fuse lifetimes
(if `'c = 'a` then we can eliminate `'c` from the context and the environment by replacing it everywhere with `'a`).
We show the typing derivation below:
```rust
fn choose<'a, 'b>(choice: bool) -> Result<Invariant<'a>, Invariant<'b>> {
  let value = create();
  // 'a, 'b, 'c
  // value -> Invariant<'c>
  if choice {
    out = Ok(value);
    // 'a, 'b, 'c = 'a
    // value -> bot
    // out -> Result<Invariant<'a>, Invariant<'b>>
    // Now we need to eliminate 'c: we can fuse it with 'a
    // because 'c = 'a
    // 'a, 'b
    // value -> bot
    // out -> Result<Invariant<'a>, Invariant<'b>>
   } else {
    out = Err(value);
    // Similar, but we fuse 'c with 'b
   };
  return
}
```

== Loops

```rust
enum List<T> {
  Nil,
  Cons(T, List<T>), // simplified by removing the Box wrapping the recursive occurrence
}

// i -> usize
// l -> &'a mut List<T>

loop {
  match *l {
    Nil => {
      panic!()
    }
    Cons => {
      let hd = &mut (*l as Cons).0;
      let tl = &mut (*l as Cons).1;
      // i -> usize
      // l -> &'a mut (List<T> | Cons(mut_loan 'b T, mut_loan 'c List<T>))
      // hd -> &'b mut T
      // tl -> &'c mut List<T>
      if i == 0 {
        out = move hd;
        // The break is not the interesting part but we keep it here.
        // Note that if there are several breaks we need to join the environments at the
        // various breaks.
        // i -> usize
        // l -> &'a mut (List<T> | Cons(mut_loan 'b T, mut_loan 'c List<T>))
        // hd -> bot
        // tl -> &'c mut List<T>
        // out -> &'b mut T
        //
        // Note that once we have the fixed-point (at the continue) we will need to
        // re-evaluate the loop starting from the fixed-point to compute the break
        // environments. We should get almost the same as the environment above.
        break;
      }
      else {
        i -= 1;
        l = move tl;
        // 'b <= 'a, 'c <= 'a
        // i -> usize
        // l -> &'c mut List<T>
        // hd -> &'b mut T
        // tl -> bot
        continue;
        // Joining with the loop entry:
        // 'b <= 'a, 'c <= 'a, 'd <= 'c, 'd <= 'a
        // i -> usize
        // l -> &'d mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // Lifetimes 'b and 'c are not useful anymore: we can remove them.
        // We get (1):
        // 'd <= 'a
        // i -> usize
        // l -> &'d mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // If we do one more iteration, we get:
        // 'e <= 'd <= 'a
        // i -> usize
        // l -> &'e mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // As 'd is now useless, we can simplify to (2):
        // 'e <= 'a
        // i -> usize
        // l -> &'e mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // And this environment is actually equivalent to (1) (that's a fixed-point).
        //
        // A different way of getting to this environment might be to not join but
        // "unify" at the second iteration (in practice I conjecture all fixed-points
        // will converge within a single iteration).
      }
    }
  }
}
```

== Disjoint borrows in slices

#todo[
For now, our formalism does not model the following:
```rust
fn disjoint_borrows_in_slice() {
    struct Test {
        a: i32,
        b: i32,
    }

    let inputs: &mut [_] = &mut [Test { a: 0, b: 0 }];
    let a = &mut inputs[0].a;
    let b = &mut inputs[0].b;

    *a = 0;
    *b = 1;
}
```

We can probably do it by tweaking the slice values: if we treat indexing like a field projection, then we can talk about sub-places like `inputs[0].a` and `inputs[0].b`.
]

== View types

We do not strictly support view types, but our loans as first class types allow us to support some common use cases of view types.
We do not support the more advanced examples, however.

#todo[
We don't support the following example, that comes from here: (https://smallcultfollowing.com/babysteps//blog/2021/11/05/view-types/

```rust
impl WonkaShipmentManifest {
    fn example_c(&mut self) {
        let self1 = &{golden_tickets) self;

        for bar in &mut self.bars {
            println!("tickets = {:#?}", self1.golden_tickets);
        }
    }
}
```

If we want to extend the type system, the easiest is probably to parameterize mutable borrows with a set of accessible paths
(and similarly, mutable loans would be parameterized by a set of borrowed paths).
]

== Self-referential types

We support self-referential types through the combination loans as first-class types and existentially quantified lifetimes.

```rust
struct S {
  exists 'a,
  alloc : Box<mut_loan 'a [u32]>,
  s1 : &'a mut [u32],
  s2 : &'a mut [u32],
}

fn new() -> S {
  let alloc = Box::new([0; 4]);
  let (s1, s2) = (*alloc).split_at_mut(2);
  // alloc -> Box<mut_loan 'a [u32]>
  // s1 -> &'a mut [u32]
  // s2 -> &'a mut [u32]

  let s = S { alloc : move alloc, s1 : move s1, s2 : move s2 };
  // alloc, s1, s2 -> bot
  // s -> S {
  //  alloc : Box<mut_loan 'a [u32]>,
  //  s1 : &'a mut [u32],
  //  s2 : &'a mut [u32] }

  // We can then fold `s` into `S`
}

// The interesting case is the following one:
fn reborrow<'b>(s : &'b mut S) -> &'b mut [u32] {
  out = &mut s.s1;
  // s -> &'b mut (S | S {
  //  alloc : Box<mut_loan 'a [u32]>,
  //  s1 : &'a mut ([u32] | mut_loan 'b [u32]),
  //  s2 : &'a mut [u32] })
  // out -> &'b mut [u32]
  //
  // We need to drop s before returning, meaning s needs to be
  // forgettable. The problem is s1, for which we need to have:
  // mut_loan 'b [u32] <= [u32]
  //
  // We're seemingly stuck, because we would need to add the constraint
  // 'b <= 'a, but then we would not be allowed to bind 'b in the existential
  // because the constraint 'b <= 'a would need to hold globally.
  // The trick we're using is that 'b can only be used in a subtree,
  // which is inside a mutable borrow (for 'b) that we're forgetting.
  // This means that we are about to lose access to the loans/borrows that use
  // lifetime 'b, and we will not get access back before ending 'b (before ending
  // the borrow, so that the loan recovers this access). This allows us to assume
  // that 'b <= 'a when subtyping the fields of S, which in turn gives us that
  // s is forgettable.
  return;
}
```

Note that we support the `reborrow` example only for mutable borrows for now: shared borrows are even trickier. Also, folding constructors that have existential lifetimes is done through reorganization rules: rule `Reorg-Fold` allows folding a constructor at a given path (that's what we use when borrow-checking `new`), while rule `Reorg-Forget-MutableBorrow` allows forgetting a mutable borrow at a given place, while folding constructors beneath with some outlive assumptions (that's what we use for `reborrow`). At some point we attempted doing it by extending the subtyping judgement to also manipulate a linear context (for the lifetimes that are consumed by folding, and thus must only appear in some sub-values) but it proved unnecessarily complex.

== Borrow-checking a function

When borrow-checking a function we evaluate the function body starting with an environment given by the signature inputs and check that: 1. we do not get stuck, 2. upon reaching a return, the lifetime constraints in the environment are implied by the lifetime constraints of the signature. Also, we mark all signature lifetimes as frozen for the duration of the function scope (a frozen lifetime can not be ended).

*Example:* lifetime $alpha$ doesn't live long enough

```rust
fn id<'a, 'b, T>(x : &'a mut T) -> &'b mut T {
  // frozen('a), frozen('b)
  // x -> &'a mut T
  out = x;
  // frozen('a), frozen('b)
  // x  -> bot
  // out -> &'a mut T

  // We reorganize the context to turn 'a into 'b.
  // We are only allowed to do so if 'b <= 'a, so we add the constraint
  // to the lifetime context.
  // We end up with:
  // frozen('a), frozen('b), 'b <= 'a
  // out -> &'b mut T
  //
  // The lifetime constraint 'b <= 'a is not implied by the constraints of the
  // function signature (there are none): we have a borrow checking error.
  return;
}
```

*Example:* forgetting a value

```rust
fn consume_move<'a, T>(x : &'a mut T) {
  // frozen('a)
  // x -> &'a mut T
  let y = move *x;
  // x -> &'a mut (T|bot)
  drop(x); // equivalent to: x := bot
  // But `&'a mut (T|bot)` is not fogettable (`bot` is not a subtype of `T`),
  // so we have a *borrow checking error*.
  return;
}
```

== Closures and lifetime inference

Borrow-checking closures requires inferring their signature at borrow-checking time. This is straightforward in our case: in opposition to regular functions (see previous section), rather than checking that borrow-checking closure bodies does not introduce constraints that are unnacounted for in their signature, we simply propagate the constraints that were introduced when evaluating their body.

#todo[Can we have mutual recursion issues that would require computing fixed-points? Probably not: we can have mutual recursion between a regular function and a closure, but it's fine because the signature of the regular function is fully specified (we can't have the really problematic case of a recursive closure that directly calls itself).]

#info[The use of `impl` in a function signature also requires infering lifetimes, and it is possible to create a situation that requires computing a fixed-point (note that rustc does not
compute such fixed-points).

*Example:* (not supported by rustc)
```rust
fn foo<'a, 'b>(x: &'a u32, y: &'b u32) -> impl Copy {
    if true {
        (x, y)
    } else {
        let (a, b): (&u32, &u32) = foo(x, y);
        (x, a)
    }
}
```
]

== Mutable iterator example <sec-mutable-iterator-example>

*Example 1:* with promised and current types.
```rust
enum List<T> {
  Nil,
  Cons(T, List<T>), // simplified by removing the Box wrapping the recursive occurrence
}

// We make the lifetime constraints explicit in the where clause
fn next<'a, 'b, T>(it : &'a mut &'b mut List<T>) -> Option<&'b mut T> where 'a <= 'b {
  // frozen('a), frozen('b)
  // 'a <= 'b
  // it -> &'a mut (&'b mut List<T>)
  match discriminant(**it) {
    Nil => None,
    Cons => {
      // frozen('a), frozen('b)
      // 'a <= 'b
      // it -> &'a mut (&'b mut List<T>| &'b mut (List<T>| Cons T (List<T>)))
      let hd = &mut (**it as Cons).0;
      let tl = &mut (**it as Cons).1;
      // frozen('a), frozen('b)
      // 'a <= 'b
      // it -> &'a mut (&'b mut List<T>|
      //                &'b mut (List<T>|
      //                         Cons (mut_loan 'b1 T) (mut_loan 'b2 List<T>)))
      // hd -> &'b1 mut T
      // tl -> &'b2 mut List<T>
      *it = move tl;
      // We need the overwritten value to be forgettable, that is:
      // |- forgettable (&'b mut List<T>|
      //                 &'b mut (List<T>|
      //                          Cons (mut_loan 'b1 T) (mut_loan 'b2 List<T>)))
      // This requires (skipping the details - what matters here is that at
      // the moment 'b ends - i.e., 'b is dead -, then the current type must
      // be a subtype of the promised type; this requires in particular that
      // under the assumption that 'b is dead then the loans can be ignored,
      // which is possible if their corresponding liftimes are dead):
      // 'b1 <= 'b
      // 'b2 <= 'b
      //
      // We get:
      // frozen('a), frozen('b)
      // 'a <= 'b, 'b1 <= 'b, 'b2 <= 'b
      // it -> &'a mut (&'b mut List<T>| &'b2 mut List<T>)
      // hd -> &'b1 mut T
      // tl -> bottom

      out = Some(move hd); // out is the (reserved) output variable
      // frozen('a), frozen('b)
      // 'a <= 'b, 'b1 <= 'b, 'b2 <= 'b
      // out -> Some(&'b1 mut T)
      // it -> &'a mut (&'b mut List<T>| &'b2 mut List<T>)
      // hd -> bottom
      // tl -> bottom

      return;
      // We need to drop the local values (this is equivalent to writing
      // bottom to them, which in return requires the values to be forgettable).
      // Dropping `it` in particular adds the constraint: 'b <= 'b2
      // (again, simplifying a bit, the current value must be a subtype of the
      // promised value).
      //
      // We get:
      //
      // frozen('a), frozen('b)
      // 'a <= 'b, 'b1 <= 'b, 'b2 <= 'b, 'b <= 'b2
      // out -> Some(&'b1 mut T)
      // it -> bottom
      // hd -> bottom
      // tl -> bottom
      //
      // Finally, we need to update the `out` value so that it matches the output
      // type. We can change the type of `out` to `Some(&'b mut T)` if 'b <= 'b1
      // (subtyping). We get:
      //
      // frozen('a), frozen('b)
      // 'a <= 'b, 'b1 <= 'b, 'b2 <= 'b, 'b <= 'b2, 'b <= 'b1
      // out -> Some(&'b mut T)
      // it -> bottom
      // hd -> bottom
      // tl -> bottom
      //
      // In the present lifetime context, we have that:
      //   'b1 = 'b
      //   'b2 = 'b
      //
      // This allows us to substitute 'b1 and 'b2 with 'b and remove
      // the corresponding constraints (borrow-checking is done!):
      // 'a <= 'b
      // out -> Some(&'b mut T)
      // it -> bottom
      // hd -> bottom
      // tl -> bottom
    }
  }
}
```

== New reference types <sec-new-reference-types>
Our type system can express the following (cf #link("https://nadrieril.github.io/blog/2025/12/21/the-algebra-of-loans-in-rust.html")[this blog post]):

- `&own T` can be written as `&mut (bottom(T)|T)`
- `&uninit T` can be written as `&mut (bottom(T)|bottom(T))` (we do not promise to give back anything). Remark: the reason we need it is that `&uninit`: `Struct::init(&uninit self) -> Result<(), Error>` is faillible. What people do instead: `Struct::init(&uninit self) -> Result<&own Self, Error>` (less clean but works).
- an interesting case: `fn (&own T) -> T`
- we can also have `&mut (T|bottom(T))`, though in practice it seems people would not need it.

#pagebreak()
