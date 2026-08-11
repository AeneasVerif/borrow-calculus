#import "../helpers.typ": *
== Compatibility <sec-compatibility>

#todo[I don't like this compatibility predicate, but we need something like this to allow writing, e.g., a mutable borrow for alpha to a local containing a mutable borrow for beta, while forbidding, e.g., writing a bool to a u32. Similarly, we need it to control writing to $bot$ (we can write any value to $bot$, which means we could move a value from a place then write to this place to turn, e.g., a u32 into a bool).

A possibility I considered was to find a way of expressing it in terms of subtyping (by taking into account the erased lifetimes). This works with lifetimes, but there remains the issue of $bot$.

My expectation is that the compatibility premise in the assignment rule will only be
necessary in the proof that models the heap (as long as we don't talk about the heap and
value sizes, there is no need for the compatibility predicate).]

Compatibility ($jcompat(cal(D), tau_1, tau_2)$) checks that two types have the same memory layout, ignoring lifetimes.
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
      $jcompat(cal(D), tau, tau)$,
    ) $,
    $ #nrule(
      name: [Compat-Var],
      $$,
      $jcompat(cal(D), a, a)$,
    ) $,
    $ #nrule(
      name: [Compat-Symm],
      $jcompat(cal(D), tau', tau)$,
      $jcompat(cal(D), tau, tau')$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $jcompat(cal(D), tau_1, tau'_1)
        quad jcompat(cal(D), tau_2, tau'_2)$,
      $jcompat(cal(D), #tmutb($alpha^?$, $tau_1$, $tau_2$), #tmutb($beta^?$, $tau'_1$, $tau'_2$))$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $jcompat(cal(D), tau, tau')$,
      $jcompat(cal(D), #tshrb($alpha^?$, $tau$), #tshrb($beta^?$, $tau'$))$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $jcompat(cal(D), tau, tau')$,
      $jcompat(cal(D), #tbox($tau$), #tbox($tau'$))$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $jcompat(cal(D), tau, tau')$,
      $jcompat(cal(D), #tmutl($alpha^?$, $tau$), tau')$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $jcompat(cal(D), tau, tau')$,
      $jcompat(cal(D), #tshrl($alpha^?$, $tau$), tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $jcompat(cal(D), tau, tau')$,
      $jcompat(cal(D), #tbot($tau$), tau')$,
    ) $,

    $ #nrule(
      name: [Compat-Tuple],
      $forall i. quad jcompat(cal(D), tau_i, tau'_i)$,
      $jcompat(cal(D), (#ov($tau$)), (#ov($tau'$)))$,
    ) $,
    $ #nrule(
      name: [Compat-Adt],
      $forall j. quad jcompat(cal(D), tau_j, tau'_j)$,
      $jcompat(cal(D), #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$], #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$])$,
    ) $,    [],


    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-Cons],
      $forall j. quad jcompat(cal(D), tau_j, tau'_j)
        quad forall k. quad jcompat(cal(D), upsilon_k, upsilon'_k)$,
      $jcompat(cal(D),
        #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        #tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon'$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad forall j. quad jcompat(cal(D), tau_j, tau'_j)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad jcompat(cal(D), upsilon_k,
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $jcompat(cal(D),
        #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$])$,
    ) $),),
  caption: [Compatibility rules],
)
