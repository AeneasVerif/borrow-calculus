#import "../helpers.typ": *
== Callable types <sec-callable>

Because function pointers describe _computations_, in contrast with the other
types that only describe data, we can only safely add support for function pointers
if we constrain the types that are used in their signature.
The issue is that otherwise, ending lifetimes changes the signature of a function
pointer after its creation, and it may then no longer be safe to call (see
information snippet below).

#info[
Loans can not be callable without restrictions.
Counter-example:
```rust
// Allocates a box, mutably borrows the content, then calls
// continuation f on it (below, we use `f = Box::free`).
fn g<'a>(f: fn(Box<mut_loan 'a u32>)) {
    let mut b: Box<u32> = Box::new(0);
    let r = &'a mut *b;
    // b -> Box<mut_loan 'a u32>
    // r -> &'a mut u32

    // f is not allowed to deallocate b as it contains a loan
    f(move b);

    // we can still use r here
    *r = 1;
}

let g = g::<'a>;
// g -> fn(fn(Box<mut_loan 'a u32))
end('a);
// g -> fn(fn(Box<u32))

// We can now call g with Box::free (!)
let f: fn(Box<u32>) = free<u32>;
g(move f) // use after free
```
]

In order to avoid such issues, we require function pointers
to manipulate types that are `Callable`: we can only create a function
pointer from a function that manipulates callable types, and upon using
the function pointer (i.e., calling it) we need to check that its types
are still callable.
A type is callable essentially
if the combination of lifetime ending and subtyping can not change it
(or rather weaken it) too much. More specifically, we forbid the
use of $bot$, loans, reserved borrows and loans,
symbolic values, and conditional types. Separately, we require all lifetimes to be live
($#jalllive($Gamma$, $tau$)$, @sec-lifetimes; example above).
In practice, upon using a function pointer (i.e., calling it) we check that
it only manipulates callable types with live lifetimes and that its lifetime constraints
are satisfied.

As ADTs use type variables in an opaque manner, an ADT may have an (optional)
`Callable` marker, and marks each of its type parameters as `Callable` or not
(its callable clause, @sec-type-declarations): an ADT is `Callable` if and only if
it has the marker and all its type arguments are `Callable`.

*Definition ($#box[#raw("callable")]$):*
#[
  #show math.equation: set block(breakable: true)
$
&#pcallable($cal(D)$, $Delta$, $tau_"lit"$) = #kw("true") \
&#pcallable($cal(D)$, $Delta$, $a$) = #jtycallable($Delta$, $a$) \
&#pcallable($cal(D)$, $Delta$, $(#ov($tau_i$))$) =
  forall i. #pcallable($cal(D)$, $Delta$, $tau_i$) \
&#pcallable($cal(D)$, $Delta$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) =
  #pcallable($cal(D)$, $Delta$, $tau_p$)
  and #pcallable($cal(D)$, $Delta$, $tau_c$) \
&#pcallable($cal(D)$, $Delta$, $#tshrb($alpha^?$, $tau$)$) =
  #pcallable($cal(D)$, $Delta$, $tau$) \
&#pcallable($cal(D)$, $Delta$, $#tbox($tau$)$) =
  #pcallable($cal(D)$, $Delta$, $tau$) \
&#pcallable($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) = \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and
  #dfield($T_d$, "hasCallable") and
  (forall j. thin #pcallable($cal(D)$, $Delta$, $tau_j$)) \
&#pcallable($cal(D)$, $Delta$,
  tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)) =
  forall k. #pcallable($cal(D)$, $Delta$, $upsilon_k$) \
&#pcallable($cal(D)$, $Delta$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) = \
&quad exists #ov($beta$). thin
  #pfreshv($n$, $#ov($beta$)$, $#plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$) and \
&quad quad (forall k. #pcallable($cal(D)$, $Delta$, $#topen($#ov($beta$)$, $tau_k$)$))
  and #pcallable($cal(D)$, $Delta$, $#topen($#ov($beta$)$, $tau$)$) \
&#pcallable($cal(D)$, $Delta$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $#tmutl($alpha^?$, $tau$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $#tbot($tau$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$) = #kw("false")
$
]
