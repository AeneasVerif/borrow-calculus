#import "../helpers.typ": *
== Compatibility

#todo[I don't like this compatibility predicate, but we need something like this to allow writing, e.g., a mutable borrow for alpha to a local containing a mutable borrow for beta, while forbidding, e.g., writing a bool to a u32. Similarly, we need it to control writing to $bot$ (we can write any value to $bot$, which means we could move a value from a place then write to this place to turn, e.g., a u32 into a bool).

A possibility I considered was to find a way of expressing it in terms of subtyping (by taking into account the erased lifetimes). This works with lifetimes, but there remains the issue of $bot$.

My expectation is that the compatibility premise in the assignment rule will only be
necessary in the proof that models the heap (as long as we don't talk about the heap and
value sizes, there is no need for the compatibility predicate).]

Compatibility ($jcompat(tau_1, tau_2)$) checks that two types have the same memory layout, ignoring lifetimes.
This is a symmetric relation. We need this to assess whether we're allowing to write a value to a place
(we must not be able to change a place from, e.g., a bool into a u32). There is one subtlety: a constructor is compatible with an ADT if the ADT can expand to that constructor.

*Example:* writing to a bottom value.

```rust
// We "transmute" x from bool to u32
x = true;
// x : bool -> bool
drop(x);
// x -> bot
x : u32 = 3; // u32 <= bot !
// x -> u32

// We "transmute" x from &mut bool to &mut u32
// x : &mut (bot|true)
drop(*x);
// x : &mut (bot|bot)
*x = 3;
// x : &mut (bot(bool)|u32)
drop(*x);
// x : &mut (bot|bot)
end(x);
// x : bot
```

#todo[No need for recursion in compatibility when comparing pointers (i.e., box, borrows)?]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Compat-Refl],
      $$,
      $jcompat(tau, tau)$,
    ) $,
    $ #nrule(
      name: [Compat-Symm],
      $jcompat(tau', tau)$,
      $jcompat(tau, tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $forall i. quad jcompat(tau_i, tau'_i)$,
      $jcompat((#ov($tau$)), (#ov($tau'$)))$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $jcompat(tau_2, tau'_2)$,
      $jcompat(#tmutb($alpha$, $tau_1$, $tau_2$), #tmutb($beta$, $tau'_1$, $tau'_2$))$,
    ) $,
    $ #nrule(
      name: [Compat-MutableSharedBorrow],
      $jcompat(tau_2, tau')$,
      $jcompat(#tmutb($alpha$, $tau_1$, $tau_2$), #tshrb($beta$, $tau'$))$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $jcompat(tau, tau')$,
      $jcompat(#tshrb($alpha$, $tau$), #tshrb($beta$, $tau'$))$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $jcompat(tau, tau')$,
      $jcompat(#tbox($tau$), #tbox($tau'$))$,
    ) $,
    $ #nrule(
      name: [Compat-Adt],
      $forall i. quad jcompat(tau_i, tau'_i)$,
      $jcompat(#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$], #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$])$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $jcompat(tau, tau')$,
      $jcompat(#tmutl($alpha$, $tau$), tau')$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $jcompat(tau, tau')$,
      $jcompat(#tshrl($alpha$, $tau$), tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $jcompat(tau, tau')$,
      $jcompat(#tbot($tau$), tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Cons],
      $forall i. quad jcompat(tau_i, tau'_i)$,
      $jcompat(#tcons($#ov($tau$)$), #tcons($#ov($tau'$)$))$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-Cons-Adt],
      $C_i in #tadt[$Tau$][$#ov($rho$)$][$#ov($tau$)$] quad #ov($tau$)' = #ov($tau$) [#ov($rho'$) \/ #ov($rho$), #ov($tau'$) \/ #ov($tau$)] quad forall j. quad
      jcompat(sigma_j, tau'_j)$,
      $jcompat(#tcons($#ov($sigma$)$), #tadt[$Tau$][$#ov($rho'$)$][$#ov($tau'$)$])$,
    ) $),
  ),
  caption: [Compatibility rules],
)

#remark[Rule Compat-MutableBorrow only constrains the current type. This is on purpose. Similarly, a mutable borrow is compatible with a shared borrow (Compat-MutableSharedBorrow): in terms of memory layout, both are pointers.]