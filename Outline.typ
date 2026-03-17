#import "@preview/curryst:0.6.0": rule, prooftree, rule-set

#set heading(numbering: "1.")
//#show link: underline
#show link: set text(blue)

= Language

== Grammar

// Types
#let tbool = $#raw("bool")$
#let tu32 = $#raw("u32")$
#let ti32 = $#raw("i32")$

// Capabilities
#let kmut = $#raw("mut")$
#let kimmut = $#raw("immut")$

#let lfrozen(lifetime) = $#raw("frozen") (#lifetime)$
#let lstatic = `'static`
#let lerased = `'_`

// "Simple" mutable borrow
#let stmutb(l, t) = $\&#l #raw("mut") #t$
#let tmutb(l, promise, actual) = $\&#l #raw("mut") (#promise|#actual)$
#let tshrb(l, t) = $\&#l #raw("shr") #t$
#let tbrw(l, t) = $\&#l {#raw("shr"),#raw("mut")} #t$
#let tmutl(l, t) = $\^#l #raw("mut") #t$
#let tshrl(l, t) = $\^#l #raw("shr") #t$
#let tloan(l, t) = $\^#l {#raw("shr"),#raw("mut")} #t$
#let tbox(t) = $#raw("Box") #t$
#let tadt(l, t) = $#raw("Adt")<#l, #t>$
#let tcons(t) = $#raw("Cons") #t$
#let tbot = $bot$

*Static lifetime*: we choose a lifetime identifier for #lstatic. This lifetime doesn't have a treatment different from other lifetimes at the exception that:
- we start the execution with #lfrozen(lstatic) in the lifetime context, meaning we can never end it
- whenever we see `'static` in a type we substitute it with our #lstatic identifier
- we allow forgetting $alpha <= #lstatic$ constraints (all lifetimes end before #lstatic ends)

*TODO:* we need "simple" types to type the values in the environment

Types:
$
  tau ::=& &"               "& "types" \
    & tbool | #raw("u32") | #raw("i32") | ... && "literal types" \
    & a, b, ... && "type variables" \
    & (arrow(tau)) && "tuple (or unit)" \
    & #tmutb($alpha$, $tau_"promised"$, $tau_"actual"$) && "mutable borrow" \
    & #tshrb($alpha$, $tau$) && "shared borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$overline(alpha)$][$overline(tau)$] && "ADT" \
    & #raw("fn")<overline(alpha),overline(tau)>(overline(tau)) arrow.r tau && "arrow type" \
    & #tmutl($alpha$, $tau$) && "mutable loan" \
    & #tshrl($alpha$, $tau$) && "shared loan" \
    & #tbot && "bottom (invalid) value"\
    & #tcons($overline(tau)$) && "ADT constructor" \
$
where:
$
  alpha, beta "lifetimes" \
  #lerased "erased lifetime" \
  #lstatic "static lifetime"
$

The first types are the obvious Rust types: literal types, variables, tuples, borrows, box and ADTs. The #tmutb($alpha$, $tau_"promised"$, $tau_"actual"$) is our mutable borrow type. It is special in that it takes two types: $ tau_"actual"$ is the type of the value currently hold by the mutable borrow while $tau_"promised"$ is the type that must hold upon ending the borrow.
The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.

What really makes our type system special is the types for loans, bottom, and for ADT constructors:
- #tmutl($alpha$, $tau$) states that the place (or value?) is mutably loaned for lifetime $alpha$ and that we will get access to a value of type $tau$ upon ending the loan.
- #tshrl($alpha$, $tau$): similarly, this represents a shared loan for lifetime $alpha$. We retrieve full access to a value of type $tau$ upon ending the loan.
- #tbot: bottom, invalid value. For instance, a borrow that was ended or a value that was moved.
- #tcons($overline(tau)$): constructor application. We need this in addition to #tadt[$overline(alpha)$][$overline(tau)$] to properly handle projections.

We do not model traits, that we see as an orthogonal problem.

*Remark:*
Importantly, lifetimes are to be seen as an overapproximation of the duration validity of loans: we can end borrows anytime (under some conditions over the borrowed values) but can end a loan only when all borrows of the same lifetime have ended. Intuitively: if we have a loan of lifetime $alpha$, we have to consider that the underneath value is borrowed for as long as there exists a borrow for $alpha$.

Statements: TODO

We define three different relations between types:
- $~$: "compatible": this simply assesses that some types have the same size (for instance, we can technically write a u32 to an i32). We need this constraint only when going to the PL (Pointer Language), which explicitly models the heap.
- $<=$: subtype
- $equiv$: equivalent type

*Important:*
When writing some type $tau$ to a place P, we need to check two things:
- the "simple" type $tau$ is compatible with the simple type of the place P. The simple type of the place P is derived from the type of the variable (all variable have a type).
- $tau$ is a subtype of the type at P

*Remark:* do we need anonymous values? Probably in HLPL. If yes, anonymous values should also have a simple type.

Those are better understood with examples:
- (TODO: are we characterizing a class of strong updates?) when assigning to a local value which is not below a mutable borrow (TODO: box? adt?), we request that the types are compatible. Compatible essentially means that they will be compiled the same way. For instance, when type-checking the assignment below we only request that $#tmutl($alpha_1$, tu32)$ and $#tmutl($alpha_0$, tu32)$ are compatible, which they are:
$
  &x : tu32 arrow tu32 \
  &p arrow #stmutb($alpha_0$,tu32) \
  &#raw("p = &mut x") \
  &x arrow #tmutl($alpha_1$, tu32) \
  &p arrow #stmutb($alpha_1$,tu32) \
$
- when updating a mutably borrowed value, the new type must be a subtype of the promised type (note that we could relax this as the promised type needs to be satisfied only later when the lifetime ends, but in practice this is precise enough).
  - this is ok because $beta_1$ outlives $beta_0$:
$
  & beta_0 <= beta_1 \
  &x arrow #stmutb($beta_1$,tu32) \
  &p arrow #stmutb($alpha$, stmutb($beta_0$,tu32)) \
  &#raw("*p = move x") \
  & beta_0 <= beta_1 \
  &x arrow #tbot \
  &p arrow #stmutb($alpha$, stmutb($beta_0$,tu32)) \
$

Lifetime constraints:
$
  "constr" ::= & &"                 "& "lifetime constraint" \
    & alpha < beta " " && alpha "ends before" beta \
    & alpha = beta " " && alpha "ends at the same time as" beta \
  
  cal(C) ::= & { "constr"_0, ..., "constr"_n} && "set of lifetime constraints"
$

Note that I removed the $#raw("move")$ capability: it is ok to move a value from under a borrow.
$
  k in {kmut, kimmut}
$

Remark: no more environment lookups because of shared loans!

Reading/place access judgement:
$
  #prooftree(rule(
    $
      Omega[x] = \
      v tack p arrow.r.double^(k) v', V[.]
    $,
    $Omega tack p arrow.r.double^(k) v, Omega'[.]$
  ))\ \
  Omega tack p arrow.r.double^(k) v, Omega'[.] \
  v tack p arrow.r.double^(k) v', V[.]
$

$cal(D)$: declarations context (the crate)\
$Tau$: type variables\
$Gamma$: lifetimes (ended and live)\
where: $Gamma ::= { macron(alpha), alpha, #raw("frozen") (alpha) }$\
where $macron(alpha)$ means $alpha$ has ended and $#raw("frozen") (alpha)$ means $alpha$ is frozen (we can't end it - we use it to make sure some lifetimes outlive function calls).

$
#prooftree(rule($1$, $2 or C_2 or C_3$))
$

= Interesting Questions

== Conditions about values in borrows that need to hold when we unwind
In particular we want to allow moving values from under borrows. Can we borrow-check unwinding paths?
For instance, the type of `drop` could be:\
$#raw("fn") #raw("drop") (\& alpha #raw("mut") #raw("T")) arrow.r (), \& alpha #raw("mut") bot$\
Or maybe: $#raw("fn") #raw("drop") (\& alpha #raw("mut") (bot | #raw("T")))$

In order to make this work, we would need a special kind of borrow (remark: see Guillaume's #link("https://nadrieril.github.io/blog/2025/12/21/the-algebra-of-loans-in-rust.html")[blog post]):
```rust
let p = &move x;
```
The evaluation rule would state that rather than introducing a loan for type $tau$ we would introduce a loan for $bot$. All the different kinds of mutable borrows could be subsumed by a single rule, that we would specialize for `&mut` and `&move`. Implementation-wise we would need a micro-pass prior to borrow-checking the code to detect the borrows which are introduced for the calls to `drop` (shouldn't be too hard).

*We should borrow-check drops and unwinding paths* as it allows to completely remove the constraint of moving a value from under a borrow: we are allowed to do that as long as the code containing the unwinding paths and after drop elaboration borrow-checks! Note that it doesn't remove the need to use functions like `fn take_mut::take<T>(mut_ref: &mut T, closure: FnOnce(T) -> T)` (which aborts the program if the closure panics) because in some situations we might want to abort if some function panics and we can't make some mutable borrows valid again (but in our case the borrow-checker if the user missed that our borrow-checker would catch the problem and reject the program).

*Remark:* this would also solve an annoying issue I have to deal with in Aeneas which is that assignments like `*x = move y` are desugared to something like this:
```rust
drop(*x);
// here, we get: x -> MB l bot
*x = move y;
```
The consequence is that Aeneas' symbolic evaluation does manipulate environments where bottoms appear below mutable borrows. For now I do not do any sanity check. In particular I do not check that no bottoms appear below mutable borrows upon evaluating an operation which may panic.

*Update:* the reality is a bit more complex: the `drop` function should not _move_ the value. It is called by the `drop_in_place<T>(*mut T)` function. But we could nonetheless model special kinds of borrows (e.g., `&mov T`) with our type system.

Interesting example:
```rust
struct Wrapper(Box<u32>);

impl Drop for Wrapper {
    fn drop(&mut self) {}
}

fn f_drop(x : &mut Wrapper) {
    *x = Wrapper(Box::new(0));
}
```

#link("https://rustc-dev-guide.rust-lang.org/mir/drop-elaboration.html")[Drop elaboration in rustc]

*Guillaume's #link("https://nadrieril.github.io/blog/2025/12/21/the-algebra-of-loans-in-rust.html")[blog post]:*
- `&own T` looks like `&mut (bottom|T)`
- `&uninit T` looks like `&mut bottom` (we do not promise to give back anything). The reason: `Struct::init(&uninit self) -> Result<(), Error>` is faillible. What people do instead: `Struct::init(&uninit self) -> Result<&own Self, Error>` (less clean but works).
- an interesting case: `fn (&own T) -> T`


== Conditional types for unwinding

```rust
fn g() {}

fn f<T>(p : &mut T, x : T) {
    *p = x;
    g()
}
```

gets (approximately) elaborated to the following:
```rust
fn g() {}

fn f<T>(b : bool, p : &mut T, x : T, y : T) {
    let b1 : bool;
    if b {
        *p = x;
        b1 = false;
    }
    else {
      b1 = true;
    }
    g() unwind: 'b0

    'b0 {
      if b1 { drop(x); ... }
    }
}
```

we need the following type:
- `bool(b)`: boolean of value `b`
- `cond b T`: if `b` is true then type `T` else $bot$

We would need to introduce such types when doing joins. Fortunately, in most situations we could just not use them: it should be possible to spot which booleans are introduced for conditional drops and mark them to be precisely tracked upon doing joins.

Other example:
```rust
fn g() {}

enum Cases {
    Case1, Case2, Case3, Case4
}

fn f<T>(c : Cases, p : &mut T, x : T, y : T) {
    // This introduces two booleans: one for x and one for y.
    // So it seems that rustc is a bit clever: it introduces one boolean per potentially dropped *place*.
    match c {
        Cases::Case1 => *p = x,
        Cases::Case2 => *p = y,
        Cases::Case3 => *p = y, // same as previous case
        Cases::Case4 => (),
    }
    g()
}
```

== Self-referential types
See this blog post: https://blog.yoshuawuyts.com/self-referential-types/

== View types
https://smallcultfollowing.com/babysteps/blog/2021/11/05/view-types/

== The borrow-checker within
https://smallcultfollowing.com/babysteps/blog/2024/06/02/the-borrow-checker-within/

== Pin RFC
https://rust-lang.github.io/rfcs/2349-pin.html
Comparison between Pin and Move : https://rust-lang.github.io/rfcs/2349-pin.html#comparison-to-move

== Subtyping

*Question:* if we assign to a variable $x : \& alpha #raw("mut") T$, do we have to enforce the lifetime constraint (i.e., that the borrow we put in $x$ lives at least for $alpha$)? The Rust compiler does (I tried with the current borrow-checker and Polonius: we get the same result):

```rust
fn f0<'a, T>(mut x : &'a mut T, mut y : T) {
    x = &mut y; // error: y does not live long enough
}

fn f1<'a, T>(mut x : &'a mut T, mut y : &'a mut T) {
    x = &mut (*y); // works
}

fn f2<'a, T>(mut x : &'a mut T, y : &'a mut T, mut z : T) {
    x = &mut z; // error: z does not live long enough
    x = y;
}
```

*Question:* but what about the local variables with erased lifetimes?

```rust
let mut x = 0;
let mut y = 1;
let mut p = &mut x; // p has type &'a mut u32 for some fresh 'a
p = &mut y;         // we don't want to unify the types
assert!(x == 0);
assert!(*p == 1); // this borrow-checks
```

If we want to make the assignments general I think we need to depart from the borrow-checker and ignore the lifetime annotations in the locals. We would use the lifetime annotations to initialize the environment (and check the output value) when borrow-checking a function, but we would ignore them during the symbolic execution itself. This means that `f0` and `f2` would borrow-check. Note that this is not a question of soundness but of taste.

For now, I'm making the choice of ignoring the lifetime annotations and accepting more programs. I believe we can enforce the current borrow-checker's behavior by adding a type-checking condition to the assignment rule (we would add a type-checking condition based on the original type of the local - this means we only need to tweak the assignment rule, we don't need to add additional concepts/modify type-checking in-depth).

= ADTs with lifetimes

Do we need to characterize the lifetime constraints introduced by rustc?
I don't think: it seems we only need to borrow-check the code which uses the ADTs (in particular, code which "opens" the ADTs and code which constructs the ADTs) and if the constraints infered by rustc are wrong there will be a borrow-checking error.

But did I miss something? For instance, some invariant required by the drops?

= Type "at drop/out of scope time"

One key idea for mutable borrows is for them to carry two types: the _current_ type (the type of the value borrowed at present) and the _promised_ type (the type the borrowed value need to have upon ending the borrow). We write this as: $\&alpha #raw("mut") (#raw("promise")|#raw("actual"))$? Would it make sense to define the type $(#raw("promise")|#raw("actual"))$ separately? Would it allow more things?

= Soundness hole in rustc borrow-checker

https://github.com/rust-lang/rust/issues/25860

= Equal or subtype below mutable borrows?

This works:
```rust
fn f<'a, 'b, 'c>(x : &'a mut &'b mut u32, y : &'c mut u32) where 'c : 'b {
    *x = y   
}
```

Can cast `&'a mut u32` to `&'b mut u32` if `'b < 'a`

Why can't cast `x : &'a mut &'b mut u32` to `&'a mut &'c mut u32` if `'c` $!=$ `'b` ?
- if `'c > 'b`: obvious, we can then derive from `&'b mut u32` a `&'c mut u32` which is valid for too long (the problem is more or less linked to *reading*). Ex.:
```rust
fn cast<'a, 'b, 'c>(x : &'a mut &'b mut u32) -> &'c mut u32 where 'c > 'b {
  let x : &'a mut &'c mut u32 = x; // cast
  &mut **x // in effect we casted a &'b mut u32 to a &'c mut u32
}
```
- if `'c < 'b`: because if we do the cast we can then put a `&'c mut T` into `*x`, but this reference doesn't live long enough (the problem is *writing*).
```rust
fn f<'a, 'b, 'c>(x : &'a mut &'b mut u32, y : &'c mut u32) where 'c < 'b {
  let x : &'a mut &'c mut u32 = x; // cast
  *x = y; // in effect we casted a &'c mut u32 to a &'b mut u32
}
```

= Tests with Typst (I'm learning :P)

#let tree = rule(
  label: [Label],
  name: [Rule name],
  [Premise 1],
  [Premise 2],
  [Premise 3],
  [Conclusion],
)

#prooftree(tree)

#prooftree(
  rule(
    name: $R$,
    rule(
      name: $A$,
      rule(
        $Pi_1$,
        $C_1 or L$,
      ),
      $C_1 or C_2 or L$,
    ),
    rule(
      $Pi_2$,
      $C_2 or overline(L)$,
    ),
    $C_1 or C_2 or C_3$,
  )
)

= Move and deallocation
https://hackmd.io/@Amanieu/Sy6b-gFvWl

= Drops and indexing
Example: https://github.com/AeneasVerif/aeneas/issues/802