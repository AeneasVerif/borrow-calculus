#import "../helpers.typ": *
== Callable types <sec-callable>

Because function pointers describe _computations_, in contrast with the other
types that only describe data, we can only safely add support for function pointers
if we constrain the types that are used in their signature.
The issue is that otherwise, ending lifetimes can make us lose track of some
important typing information in the signature:

```rust
fn f<'a, 'b>(&'a mut &'b mut u32) { ... }
fn g<'a>(&'a mut bot(&'_ mut u32)) { ... }

fn h() {
  let f : fn(&'a mut &'b mut u32) = f<'a, 'b>;
  let g : fn(&'a mut bot(&'_ mut u32)) = g<'a>;

  // end('a): now f and g have the same type:
  // f -> fn(&'a mut bot(&'_ mut u32))
  // g -> fn(&'a mut bot(&'_ mut u32))
  //
  // However only `g` can safely be called with an input of
  // type `&'a mut bot(&'_ mut u32)`: `f` requires the inner
  // borrow to be valid!
  // How do we differentiate the two cases?
}
```

In order to avoid such issues, we require function pointers
to manipulate types that are `Callable`: we can only create a function
pointer from a function that manipulates callable types, and upon using
the function pointer (i.e., calling it) we need to check that its types
are still callable.
A type is callable essentially
if the combination of lifetime ending and subtyping can not change it
(or rather weaken it) too much. More specifically, we forbid the
use of $bot$ (example above), reserved borrows, reserved loans (the problem ),
symbolic values, and conditional types. We also require all lifetimes to be live.

As ADTs use type variables in an opaque manner, we have to add special clauses for them:
- an ADT declaration must declare all type variables that are used in function pointer
  types as `Callable`
- an ADT may itself have an (optional) `Callable` clause
- for an ADT to be `Callable`, it must have the clause, and all the type parameters
  marked as `Callable` must be `Callable`

#todo[
For now we actually also forbid loans in `Callable`, we need to update that.

To support loans, we will need to pay attention to the fact that
SharedSubtype-MutableLoan-Right, unlike Subtype-MutableLoan-Right, does not require
the type to be forgettable.

Also, I think we can allow reserved borrows.
]

*Definition ($#box[#raw("callable")]$):*
#[
  #show math.equation: set block(breakable: true)
$
&#pcallable($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$) = #kw("true") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $a$) = #jtycallable($Delta$, $a$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $(#ov($tau_i$))$) =
  forall i. #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_i$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) = \
&quad #jlftlive($Gamma$, $alpha^?$)
  and #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_p$)
  and #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_c$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$) =
  #jlftlive($Gamma$, $alpha^?$) and #pcallable($cal(D)$, $Delta$, $Gamma$, $tau$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tbox($tau$)$) =
  #pcallable($cal(D)$, $Delta$, $Gamma$, $tau$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) = \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and
  #dfield($T_d$, "hasCallable") and \
&quad quad (forall i. thin #jlftlive($Gamma$, $alpha^?_i$)) and
  (forall j. thin #jalllive($Gamma$, $tau_j$)) and \
&quad quad (forall j. thin #dat($T_d$, "callable", $j$) arrow.r.double
  #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_j$)) \
&#pcallable($cal(D)$, $Delta$, $Gamma$,
  tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)) =
  forall k. #pcallable($cal(D)$, $Delta$, $Gamma$, $upsilon_k$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tfnptr($#ov($tau_k$)$, $tau$)$) =
  (forall k. #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_k$))
  and #pcallable($cal(D)$, $Delta$, $Gamma$, $tau$) \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tbot($tau$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tsymb($s$, $tau_"lit"$)$) = #kw("false") \
&#pcallable($cal(D)$, $Delta$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$) = #kw("false")
$
]
