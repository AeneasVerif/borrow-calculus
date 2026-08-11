#import "../helpers.typ": *
= Introductory examples

This section introduces minimal examples that illustrate subtle cases of the semantics and justify the choices we make in the formalism. All notions we introduce here are informal; see the rest of the document for a formal treatment.

== Design Choices

We design the type system to be permissive: we want to allow more. We introduced some of the heaviest design choices to allow self-referential types and new reference types like `&own T`.
When relevant, we explain the additional constraints that need to be introduced to match the behavior of rustc's borrow-checker.

== Conventions

As we define a type system through a symbolic evaluation we will use the terms "type" and "value" interchangeably.

== Mutable (re-)borrows

Mutable borrows carry two types: the type we *promise* to give back, and the type currently held. Mutable loans only carry the type that we will get back when the loan ends.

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

#todo[Update. Shared borrows now don't use promised/current types. Also add the following explanations:

At some point I considered using promised and current types for shared borrows in a manner similar to mutable borrows. The idea was to have a unified rule to create shared borrows and re-borrows (in the current state we do not use the same rule to create a fresh borrow or a re-borrow: a fresh borrow adds a shared loan in the environment, while a re-borrow is not allowed to do so). I also thought it elegant to have a single mechanism for shared and mutable borrows: they would both express the same idea, but with sligthly different permissions. In practice, it doesn't really work for the main reason that promised and current types naturally give us *invariant* types (we're covariant in the current type and contravariant in the promised type) which is what we want for mutable borrows but not for shared borrows. Tweaking the rules so that shared borrows are covariant naturally led to the current rules: my partial conclusion is, yet ever again, that shared borrows and mutable borrows are objects of a quite different nature.
]

Shared borrows also have a promised type and a current type, for the same reasons as mutable borrows: self-referential types and reborrows.

```rust
let x = 0;
let p1 = &x;
// x  -> shared_loan 'a u32
// p1 -> &'a (u32|u32)

let p2 = &(*p1);
// x  -> shared_loan 'a u32
// p1 -> &'a (u32|shared_loan 'b u32)
// p2 -> &'b (u32|u32)
```

In the final environment, we get that ending `'a` requires ending `'b` first to turn the `shared_loan 'b u32` into `u32`. Not enforcing this would allow the following code snippet to borrow-check:

```rust
let x = 0;
let p1 = &x;
// x  -> shared_loan 'a u32
// p1 -> &'a (u32|u32)

let p2 = &(*p1);
// x  -> shared_loan 'a u32
// p1 -> &'a (u32|shared_loan 'b u32)
// p2 -> &'b (u32|u32)

// End 'a:
// x -> u32
// p1 -> bottom
// p2 -> &'b (u32|u32)
drop(x);
// x -> bottom
// p1 -> bottom
// p2 -> &'b (u32|u32)
// p2 points to an invalid value!
```

Similarly to mutable borrows, we will omit the promised value when the promised and current values are equal (e.g., $stshrb(alpha, tau)$ instead of $tshrbOld(alpha, tau, tau)$).

#info[
Same as with mutable borrows: removing support for self-referential types removes the need for promised types.
]

== Ending lifetimes, borrows and loans

Similarly to LLBC, all statement evaluations are preceded by a reorganization phase that allows modifying the lifetime context and ending borrows and loans. This means that we have to anticipate what needs to be ended before evaluating the statement. For instance, before evaluating `assert!(x == 0)` we have to preemptively end all mutable loans inside `x`. Similarly, before evaluating `*p = &mut x` we have to do the necessary reorganization to make sure we will be allowed to evaluate `&mut x` then write to `*p`. Contrary to LLBC, borrows do not have a unique identifier but are controled by lifetimes: ending a borrow requires ending its corresponding lifetime first.

During a reorganization phase we are allowed to end as many lifetimes, borrows and loans as we want, one at a time, in the order we want (and subject to the rules to end borrows and loans). However, there is a global consistency check at the end of the phase: all borrows and loans remaining in the environment must have a lifetime that is live, and no live lifetime must be outlived by a dead lifetime. The reorganization phase has to be understood as something happening within a single instant: it must preserve the well-formedness of the environment *after the phase is over*, but the order of the reorganization operations within a phase does not really matter (morally they happen at the same time).

Ending borrows and loans are subject to the expected constraints:
- ending a borrow is possible only if the current value is a subtype of the promised value
- it is not possible to end a borrow that is itself inside a loan: we must end the loan first (e.g., we must end $alpha$ before $beta$ in $tmutl(alpha, stmutb(beta, tu32))$)

*Example:*
```rust
let mut x = 0;
let p1 = &mut x;
let p2 = &mut (*p1);
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|mut_loan 'b u32)
// p2 -> &'b mut (u32|u32)

// After reorganization:
// x  -> mut_loan 'a u32
// p1 -> &'a mut (u32|mut_loan 'b u32)
// p2 -> &'b mut (u32|u32)

// **Beginning of reorganization.**
// We anticipate on the assert by ending the mut_loan in x.
// We want to end `mut_loan 'a u32`: we first end `'a`, then
// 

assert!(x == 0);
```

In the example above, we need to reorganize the environment before the assertion so that `x` recovers full access to its value. We want to end $tmutl(alpha, tu32)$: we first end lifetime $alpha$, then end the mutable loan itself. We get (making explicit which lifetimes are live and dead):

$
&ldead(alpha), beta \
x &arrow.r.bar tu32 \
p_1 &arrow.r.bar tmutb(alpha, tu32, tmutl(beta, tu32)) \
p_2 &arrow.r.bar tmutb(beta, tu32, tu32)
$

This environment is ill-formed: `p1` contains a borrow for lifetime $alpha$ while $alpha$ is dead.
We do not have that $tmutl(beta, tu32)$ is a subtype of $tu32$: we need to end the loan.
We thus end $beta$, then turn $tmutl(beta, tu32)$ into $tu32$, which in return allows us to end the borrow in `p1`; we get:

$
&ldead(alpha), ldead(beta) \
x &arrow.r.bar tu32 \
p_1 &arrow.r.bar stbot \
p_2 &arrow.r.bar tmutb(beta, tu32, tu32)
$

The environment is still ill-formed because of `p2`! As $beta$ is already dead, we can end it directly, resulting in the final (well-formed) environment:

$
&ldead(alpha), ldead(beta) \
x &arrow.r.bar tu32 \
p_1 &arrow.r.bar stbot \
p_2 &arrow.r.bar stbot
$

We can now end the reorganization phase and proceed with the evaluation of the assertion.

#info[I considered a different design choice at one point: ending all the lifetimes at once (and this is subject to a global well-formedness check), then ending the borrows and loans individually. I believe this is would make the proofs easier. The current version seems however more natural both in terms of explanations and implementation.]

#info[*Can we decorrelate ending a lifetime and ending the corresponding borrow?* For instance, is it ok to end a lifetime $alpha$ then lazily end the corresponding borrows later?

In practice no, because there are conditions about ending borrows that are hard to assess if we allow doing this.
Example: the following would work:
```rust
let mut x = 0;
let p = &mut x;
// x -> mut_loan 'a u32
// p -> &'a mut u32

// We end 'a. We can imagine just registering the fact that
// 'a is dead, and later ending `mut_loan 'a u32` and `&'a mut u32`
// independently (in a sense, if 'a is dead then we simply have that
// `mut_loan 'a u32 <-> u32` and `&'a mut u32 <-> bot`).
assert!(x == 0);
```

But this is more problematic:
```rust
let mut x = 0;
let p = &mut x;
let pp = &mut p;
// x  -> mut_loan 'a u32
// p  -> mut_loan 'b (&'a mut u32)
// pp -> &'b mut u32 (&'a mut u32)

// We may end 'a before ending 'b. But then, we must make sure we forbid
// using the mutable borrow inside of *pp.
assert!(x == 0);
```
]

#info[*What about allowing to end inner borrows _before_ outer borrows?*

This is allowed. For example:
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
// We can use mutable-borrow subtyping together with Subtype-Bot:
// 'a >= b
// tau_p >= tau'_p
// tau_c <= tau'_c
// ================================================
// &'a mut (tau_p|tau_c) <= &'b mut (tau'_p|tau'_c)
//
// As &'c mut u32 is a subtype of bottom, we can turn
// the environment into:
// x  -> mut_loan 'c u32
// p  -> mut_loan 'b bottom
// pp -> &'b mut u32 (&'c mut u32|&'c mut u32)
//
// And now pp is fully defined again! The following succeeds:
consume_nested_borrow(move pp);
```
]

== Assignments and compatibility

One can overwrite a place only if the type at this place doesn't contain any _outer_ loan, that is a loan that does not appear behind a borrow indirection (note that a box is not enough, because when overwriting a box we typically drop it).

Moreover, the new value must be "compatible" with the type of the destination (e.g., one may not assign a `u32` to a `bool`). One may require that the new type is a subtype of the destination type; in practice we observe that this is too strong and instead require that the new type $tau_n$ and the destination type $tau_d$) are _compatible_. We note this #jcompat($cal(D)$, $tau_n$, $tau_d$) (this is a *symmetric* relation).

Literal types are compatible if they are equal (e.g., #jcompat($cal(D)$, tu32, tu32), #jcompat($cal(D)$, tbool, tbool)).
For bottom values we actually implicitly keep track of the original type of the value (e.g., $tbot(tu32)$) so that we can use it for the compatibility relation: $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tbot(tau), tau')$, and by symmetry: $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tau, tbot(tau'))$. When checking whether bororws are compatible, we compare their promised values: $jcompat(cal(D), tau_p, tau'_p) ==> jcompat(cal(D), tmutb(alpha, tau_p, tau_c), tmutb(beta, tau'_p, tau'_c))$ (and idem for the shared borrows). We ignore loans: $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tmutl(alpha, tau), tau')$, $jcompat(cal(D), tau, tau') ==> jcompat(cal(D), tau, tmutl(alpha, tau'))$ (and idem for the shared loans). Finally, a constructor is a compatible subtype of an ADT (e.g., $jcompat(cal(D), kw("None"), kw("Option<T>"))$, and by symmetry (!) $jcompat(cal(D), kw("Option<T>"), kw("None"))$).

#info[*This seems too lax: there must be a subtyping judgement somewhere to assess lifetime inequalities, mustn't it?* Yes, there is one: we simply don't use it when assigning but when ending borrows (the current value must be a subtype of the promised value, and this is where lifetime subtyping appears).]

#info[*However,* if we simplify the type system to remove promised and current values, then we need to enforce subtyping at assignment time (the problem is nested borrows: see the mutable iterator example).]

#info[The compatibility relation is all about *layouts*, nothing more. We should need it only in the proof that relates a low-level memory model (with bytes) to the high-level types.]

*Example (independent borrows):*
```rust
let mut x = 0;
let mut y = 1;
let mut p = &mut x;
// x -> mul_loan 'a u32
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

At the same time, there is no strong incentive to be able to borrow-check this function (the fact that it provides strictly more expressivity in practice is unclear). On the contrary, allowing it might actually confuse the user as to what borrow-checking, in which case enforcing stricter constraints would be a reasonable usability design choice (despite being a soudness requirement).
]

== Subtyping and equivalence

Ending a borrow requires the current value $tau_c$ to be a subtype of the promised value $tau_p$, noted $Gamma tack.r tau_0 subtype tau_1$.
Subtyping is also performed given a lifetime context $Gamma$, that contains lifetime inequalities (e.g., $alpha <= beta$) as well as information about dead lifetimes $ldead(alpha)$ (not used in this section). Lifetime inequalities are transitive, and two lifetimes $alpha$ and $beta$ are equivalent (noted $Gamma tack.r alpha = beta$) iff $Gamma tack.r alpha <= beta$ and $Gamma tack.r beta <= alpha$. A dead lifetime is smaller than or equal to any lifetime. Because of mutable borrows, we also need an equivalence rule, noted: $Gamma tack.r alpha equiv beta$.

We highlight the most important rules below. Subtyping borrows is contravariant in the lifetime, *contravariant* in the *promised* type, and covariant in the current type:

$ #nrule(
  $Gamma tack.r alpha >= beta quad Gamma tack.r tau_p >= tau'_p quad Gamma tack.r tau_c <= tau'_c$,
  $Gamma tack.r tmutb(alpha, tau_p, tau_c) <= tmutb(beta, tau'_p, tau'_c)$,
) $

#info[Pay attention to the fact that there is *no invariance* in the mutable borrows. In rustc, mutable borrows are invariant in the inner type: it comes from the fact that once reinterpreted in our borrow-calculus, the promised type and the current type are the same.]

The equivalence rule is straigtforward:

$ #nrule(
  $Gamma tack.r alpha = beta quad Gamma tack.r tau_p equiv tau'_p quad Gamma tack.r tau_c equiv tau'_c$,
  $Gamma tack.r tmutb(alpha, tau_p, tau_c) equiv tmutb(beta, tau'_p, tau'_c)$,
) $

A non-loaned value is a subtype of a loaned value (we show the rule for mutable loans, a similar rule exists for shared loans):
$ #nrule(
  $Gamma tack.r tau <= tau'$,
  $Gamma tack.r tau <= tmutl(alpha, tau')$,
) $

When comparing loans, subtyping is covariant in both the inner type *and the lifetime* (this is different from borrows - we show the rule for mutable loans, the rule for shared loans is similar):
$ #nrule(
  $Gamma tack.r alpha <= beta$,
  $Gamma tack.r tau <= tau'$,
  $Gamma tack.r tmutl(alpha, tau) <= tmutl(beta, tau')$,
) $

An ADT constructor (e.g., #kw("None")) is a subtype of the ADT type itself (e.g., #kw("Option<u32>")), provided some conditions on the type parameters (the instantiation must be consistent between the two - not shown here).

Similarly to loans, we ignore bottom values appearing on the right of the sub-typing relation:
$ #nrule(
  $Gamma tack.r tau <= tau'$,
  $Gamma tack.r tau <= tbot(tau')$,
) $

$ #nrule(
  $Gamma tack.r tau <= tau'$,
  $Gamma tack.r tbot(tau) <= tbot(tau')$,
) $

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

// After reorganization:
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

We are not allowed to override a value that contains outer loans (that is, loans that are not themselves inside borrows or *boxes* - LLBC would forbid the latter but it is sound):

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

#info[*Boxed loans*: note that overwriting boxed loans is not that useful as doing it will generally trigger a drop. Moreover, it will probably require ending the loan anyway because of the forgettable judgement.]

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
let p1 = &mut *px;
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
// it explicit that we want to borrow `p` while preserving the loan.
let pp = &p;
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

== Reorganizations

Reorganizations are not useful only to end borrows, loans, and lifetimes.
For instance, they allow replacing a value with $stbot$ (under some conditions), adding lifetime constraints, shortening a borrow under some conditions (e.g., to replace $stmutb(alpha, tau)$ with $stmutb(beta, tau)$ provided $Gamma tack.r beta <= alpha$), extending a loan under some conditions (e.g., to replace $tmutl(alpha, tau)$ with $tmutl(beta, tau)$ provided $Gamma tack.r beta >= alpha$), etc.

== Creating borrows

In practice when creating a borrow we do not have to use the same lifetime for the borrow and the loan, and it is probably useful to do not so.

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

== Reserved borrows

In LLBC creating a reserved borrow would create a shared loan. Then, when promoting the reserved borrow we would use the fact that loans have a unique identifier to eliminate all borrows of the same loan but one (the reserved borrow we want to promote). With BC it is not that convenient as we link loans and borrows with lifetimes, that are coarser than LLBC's loan identifiers. We thus allow shared loans to have an optional unique id.

*Example:*

```rust
let mut x = 0;
let p0 = &reserved x;
// x  -> shared_loan 'a l0 u32
// p0 -> reserved_borrow l0 u32

let p1 = &x;
// x  -> &'a shared_loan l0 u32
// p0 -> reserved_borrow l0 u32
// p1 -> &'a u32

// We request to end 'a before promoting shared loans
// The rule is that:
// - if 'a is dead
// - the context contains a `shared_loan 'a l tau` which is not inside a shared borrow/loan
// - the context contains a `reserved_borrow l tau`
// Then we can turn the `shared_loan 'a l tau` into `mut_borrow 'b tau` and the
// reserved borrow into `&'b mut tau`.
// Note that it is possible to have several reserved borrows with the same loan
// identifier in the context: we are only allowed to end one.
// Also, one can end a (non-promoted) reserved borrow at any time.
f(move p1);
```

#info[A different possibility is to have a dedicated reserved borrow type.]


== ADTs with lifetimes

ADTs can have lifetime constraints (though often not written explicitly by the programmer), and these constraints can not be arbitrary. For instance:

```rust
struct Wrapper<'a, 'b, T> where 'a <= 'b {
  x : &'a mut &'b mut T
}
```

It is not completely clear yet how these will play out in the proofs, but a possible well-formedness criteria is to request that the lifetime constraints completely capture the constraints that would be implied by having the expanded form of the ADT in the environment. This is very similar to what we want from the *forgettable* judgement. In the case above, in terms of lifetime constraints, having $alpha <= beta, kw("Wrapper")(alpha, beta, T)$ (collapsed form) or $kw("Wrapper") { stmutb(alpha, stmutb(beta, T)) }$ (expanded form) in the context is intuitively equivalent.

== Move under a borrow, drops and unwinding

We support moving values from under borrows (and this is necessary for the #link(<sec-mutable-iterator-example>)[_mutable iterator example_]).

```rust
let mut x = 0;
let p = &mut x;
let y = move *p;
// x -> mut_loan 'a u32
// p -> &'a mut bot
// y -> u32
*p = 1;
// x -> mut_loan 'a u32
// p -> &'a mut u32
// y -> u32
```

#todo[
It is still unclear how we should handle that. I see two possibilities.

1. Borrow-check a CFG that includes the unwind paths, that is then not fundamentally different from the rest. This would be rather elegant because general. We would treat the drop instructions as having signature `fn drop<'a>(&'a mut bottom)`, and assume drop elaboration is independent from borrow-checking and correct (the theorem is slightly unclear but that should be doable) - we can't do too precise about the drops because of branching. I wonder about whether it would lead to performance issues.

Example:
```rust
let x = Box::new(0):
if b { drop(x); } // or move x
// rustc will introduce a drop of x here, but that will dynamically
// check whether x has already been dropped or not.
```

2. Whenever evaluating a statement that can panic, check whether it is valid to pop the current stack (dropping all the local variables). This mimicks the unwinding path, without being too precise.
]

#todo[*Arrays:*

Code that manipulates arrays often contains the following pattern:
```rust
drop(a[i]);
a[i] = x;
```

It is unclear how to properly handle it. Should we model arrays containing bottom values (there shouldn't be more than one at a given time), with all the complexity it introduces (we would need to keep track of symbolic values to assess that we write to the same index)? Or should we ignore this but then what is the theorem we prove about the code? Should we model drops or completely ignore them (cf previous section)? If we model drops, which drops should we model? If we don't, how can we have a treatment of moves under borrows that makes sense?
]

== Polymorphism

We have to be careful with the following example:
```rust
fn f<T>(x : Box<T>) {
  let px : &T = &x; // problem because of retag
  drop(x) // automatically introduced
}

let mut b = Box::new(42);
let pb = &mut *b;
f(move b);
*pb = 0;
```

The retag is not stricly a problem for the proof that our type system implies memory safety, so perhaps we can put it aside. The `drop` however is a real issue.

Implicity, all type parameters used in Rust are *moveable* and *droppable* (we need the latter to drop values when they go out of scope but also when _overwritting a value_ during an assignment). In our type system, we will make this explicit with traits (or rather: markers - we will not model traits) and dedicated judgements. A type variable is moveable or droppable if it is explicitly declared as such. `Box<T>` and `&mut T` are always moveable. `&mut T` is droppable, while `Box<T>` is droppable only if `T` is droppable. On the other hand `mut_loan 'a T` and `shared_loan 'a T` are not moveable nor droppable.

This would solve the `drop` issue:
```rust
fn f<T : Drop>(x : Box<T>) {
  drop(x);
}

let mut b = Box::new(42);
let pb = &mut *b;
f(move b); // NOT LEGAL because loans are not droppable
*pb = 0;
```

Note that the following is legal:
```rust
fn f<T>(x : Box<T>) {
  let _ = x.leak();
}

let mut b = Box::new(42);
let pb = &mut *b;
f(move b); // LEGAL!
*pb = 0;
```

As well as the following:
```rust
fn f<T : Move>(x : T) -> T { x }

// Note that here x must actually be moveable because otherwise there is no way
// of calling g, though that doesn't prevent us from defining g and type-checking it.
fn g<T : Drop>(x : T) {
  let p = &x;
  // we need `T : Drop` because otherwise we can't drop x here
}
```

#todo[Do we need also *borrowable* (would solve the retag issue)? I don't think it's necessary (I don't think it would solve an unsoundness contrary to moveable and droppable).]

#info[*Swap*.

One cannot swap loans because loans are not moveable:
```rust
fn swap<'a, T : Moveable>(x : &'a mut T, y : &'a mut T) {
  // We need T to be moveable to do any of the following operations,
  // and loans are not moveable.
  let tmp = move *x;
  *x = move *y;
  *y = move tmp;
}
```
]

#todo[

We need to think about what happens with data-structures. For instance, what about the following (let's forget that `Vec<T>` can only manipulate moveable and droppable types):
```rust
let x = Box::new(0);
let p = &mut *x;
let v = Vec::new();
v.push(move x); // let's say we keep the loan
let y = v.get_mut(0);
// Technically, we're allowed to wait until this point to end the loan,
// but on the other hand it would also change the type of v
// (from Vec<mut_loan 'a u32> to Vec<u32>) and
// I'm not completely sure what is legal and what is not in such cases.
// It will probably depend on the lifetime/type constraints we put in the
// declaration of Vec.
**y = 1;
```

How to deal with this (rejected by the borrow-checker today)?
```rust
struct Wrapper<T>(x : T);

let x = 0;
let w : Wrapper<&'a mut u32> = Wrapper(&mut x);
assert!(x == 0); // ends 'a
drop(w); // technically, it's fine because drops ignore borrows
```

And this (rejected as well):
```rust
let mut x = 0;
let mut w : Wrapper<&mut u32> = Wrapper(&mut x);
assert!(x == 0); // ends 'a
w.0 = &mut x; // HERE
drop(w)
```

And this (rejected as well):
```rust
struct Wrapper<T>(T);

fn main () {
    let mut x = 0;
    let mut w = Wrapper((&x, 0));
    x = 0; // ends 'a
    assert!(w.0.1 == 0);
    w.0.0 = &x;
    drop(w);
}
```
]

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
// p -> join (&'a mut u32) ('b mut u32) ~> 'c mut u32, 'a >= 'c, 'b >= 'c

// Result:
// 'c <= 'a, 'c <= 'b
// x -> mut_loan 'a u32
// y -> mut_loan 'b u32
// z -> mut_borrow 'c u32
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

== Joins (mutable loan and bottom)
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

== Joins (shared loan and bottom)

Similar to above.

```rs
let x = 0;
let y = 1;
let mut p = &x;
// x -> shared_loan 'a u32
// y -> u32
// p -> &'a u32
if b {
  p = &mut y;
  // x -> shared_loan 'a u32
  // y -> shared_loan 'b u32
  // p -> &'b u32
}
else {
  drop(y);
  // x -> mut_loan 'a u32
  // y -> bot
  // p -> &'a u32
}
// After join (the interesting part is y):
// 'c <= 'a, 'c <= 'b
// x -> shared_loan 'a u32
// y -> shared_loan 'b bot
// p -> &'c u32
```

== Joins (enumerations)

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
  // e -> Right(&'a mut u32)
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

In the example above: in the borrow-checker implementation it would be nice to keep track of covariance/contravariance/invariant of the parameters (lifetimes and types). In the mechanization we'll probably treat them all as invariant.

#todo[Write an example with ADTs where we need to keep track of covariance/contravariance of lifetime and type parameters.]

== Loops

```rust
enum List<T> {
  Nil,
  Cons(T, List<T>), // simplified by removing the Box wrapping the recursive occurrence
}

// i -> usize
// l -> &'a mut List<T>

loop {
  match l {
    Nil => {
      panic!()
    }
    Cons => {
      let hd = &mut (l as Cons).0;
      let tl = &mut (l as Cons).1;
      // i -> usize
      // l -> &'a mut (List<T> | Cons(mut_loan 'b, mut_loan 'c)
      // hd -> &'b mut T
      // tl -> &'c mut List<T>
      if i = 0 {
        out = move hd;
        // The break is not the interesting part but we keep it here.
        // Note that if there are several breaks we need to join the environments at the
        // various breaks.
        // i -> usize
        // l -> &'a mut (List<T> | Cons(mut_loan 'b, mut_loan 'c)
        // hd -> bot
        // tl -> &'c mut List<T>
        // out -> &'b mut T
        //
        // Note that once we have the fixed-point (at the continue) we will need to re-evaluate
        // the loop starting from the fixed-point to compute the break environments. We should
        // get almost the same as the environment above.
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
        // 'b <= 'a, 'c <= 'a, 'd >= 'c, 'd >= 'a
        // i -> usize
        // l -> &'d mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // Lifetimes 'b and 'c are not useful anymore: we can remove them.
        // We get (1):
        // 'd >= 'a
        // i -> usize
        // l -> &'d mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // If we do one more iteration, we get:
        // 'e >= 'd >= 'a
        // i -> usize
        // l -> &'e mut List<T>
        // hd -> bot
        // tl -> bot
        //
        // As 'd is now useless, we can simplify to (2):
        // 'e >= 'a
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

#todo[nested loops with breaks/continues to outer loops. Not fundamentally hard but we will need to think a bit to write the implementation in a not too inefficient way.]

== Disjoint borrows in slices

#todo[
We need to support the following:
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

#todo[I see quite a few ways of adding support for this but at the same time I'm not sure it's worth doing it - new references like `&own T` are naturally supported by our type system, but view types would need to tweak.]

== Self-referential types

#todo[lifetime needs to be existential (example: we can put it in a static/Vec)]

```rust
struct S<'a> {
  alloc : Box<mut_loan 'a [u32]>,
  s1 : &'a mut [u32],
  s2 : &'a mut [u32],
}

fn new() -> S {
  let alloc = Box::new([0; 4]);
  let (s1, s2) = (*s.alloc).split_at_mut(2);
  // alloc -> Box<[u32]>
  // s1 -> &'a mut [u32]
  // s2 -> &'a mut [u32]
  
  let s = S { alloc : move alloc, s1 : move s1, s2 : move s2 }
  // s -> S {
  //  alloc : Box<mut_loan 'a [u32]>,
  //  s1 : &'a mut [u32],
  //  s2 : &'a mut [u32] }

  // After reorganisation to match the output type (note that we don't
  // need to introduce a fresh lifetime 'b, but it is useful to show
  // the general case):
  // s -> S'b
  // 'b = 'a
  //
  // Note that the equality 'b = 'a comes from the fact that we have
  // subtyping between *borrows* and *loans*:
  // - we need to have: &'a mut <: &'b mut, gives: 'a >= 'b
  // - we need to have: mut_loan 'a <: mut_loan 'b, gives: 'a <= 'b
}

// TODO: do something that drops S
```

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

#todo[I think the rule must be that, under the final lifetime context, the output value must be a subtype of the output type in the signature. Moreover, for all the lifetimes appearing in the signature (we may introduce fresh lifetimes during the symbolic execution, see the #link(<sec-mutable-iterator-example>)[_mutable iterator example_]) then the constraints coming from the signature imply an inequality iff the final lifetime context implies an inequality.]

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
      // which is possibile if their corresponding liftimes are dead):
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

#todo[update reorganization section to mention subtyping (we can do strong updates, as long as the old type is a subtype of the new type), and update borrow-checking example]

#todo[Don't add dead lifetime tokens in the context (cleaner). When a lifetime is dead, simply remove it.]

*Example 2:* with simplified types (no promised/current types)

#todo[This example is not fully worked out yet. There are still subtleties with assignments and subtyping.]

```rust
enum List<T> {
  Nil,
  Cons(T, Box<List<T>>), // let's simplify to: Cons(T, List<T>)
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
      // it -> &'a mut (&'b mut (List<T>| Cons T (List<T>)))
      let hd = &mut (**it as Cons).0;
      let tl = &mut (**it as Cons).1;
      // frozen('a), frozen('b)
      // 'a <= 'b
      // it -> &'a mut (&'b mut (Cons (mut_loan 'b1 T) (mut_loan 'b2 List<T>)))
      // hd -> &'b1 mut T
      // tl -> &'b2 mut List<T>
      *it = move tl;
      // In the simplified versions we need two things.
      // First, the overriden value is forgettable:
      // |- forgettable (&'b mut (Cons (mut_loan 'b1 T) (mut_loan 'b2 List<T>)))
      // This requires (skipping the details - what matters here is that inner
      // loans must end before outer borrows):
      // 'b1 <= 'b
      // 'b2 <= 'b
      //
      // Moreover, we must ensure that the new type is a subtype of the old type.
      // I'm not completely sure how to do that:
      // - there are loans in the old type
      // - the old type uses Cons, and List is not a subtype of Cons (!)
      // But it should give us: 'b <= 'b2
      //
      // We get:
      // frozen('a), frozen('b)
      // 'a <= 'b, 'b1 <= 'b, 'b2 <= 'b, 'b <= 'b2
      // it -> &'a mut (&'b2 mut List<T>)
      // hd -> &'b1 mut T
      // tl -> bottom

      out = Some(move hd); // out is the (reserved) output variable
      // frozen('a), frozen('b)
      // 'a <= 'b, 'b1 <= 'b, 'b2 <= 'b
      // out -> Some(&'b1 mut T)
      // it -> &'a mut (&'b2 mut List<T>)
      // hd -> bottom
      // tl -> bottom

      return;
      // We need to drop the local values (this is equivalent to writing
      // bottom to them, and this requires the values to be forgettable).
      // Dropping `it` adds the (redundant) constraint 'a <= 'b2 (we skip it).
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