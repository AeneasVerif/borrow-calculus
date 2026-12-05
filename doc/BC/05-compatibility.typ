#import "../helpers.typ": *
== Compatibility <sec-compatibility>

The compatibility judgement $jcompat(cal(D), tau_1, tau_2)$ states that two types have the same memory layout, ignoring lifetimes.
This is an equivalence relation: it is reflexive (`Compat-Refl`), symmetric (`Compat-Symm`) and
transitive (`Compat-Trans`). We need this to assess, for instance, whether we're allowing to write
a value to a place (we must not be able to change a place from, e.g., a bool into a u32).

#info[I don't like this compatibility predicate, but we need something like this to allow
writing, e.g., a mutable borrow for alpha to a local containing a mutable borrow for
beta, while forbidding, e.g., writing a bool to a u32. Similarly, we need it to control
writing to $bot$ (we can write any value to $bot$, which means we could move a value from
a place then write to this place to turn, e.g., a u32 into a bool).]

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
      name: [Compat-Symm],
      $jcompat(cal(D), tau', tau)$,
      $jcompat(cal(D), tau, tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Trans],
      $jcompat(cal(D), tau, tau'') quad jcompat(cal(D), tau'', tau')$,
      $jcompat(cal(D), tau, tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad jcompat(cal(D), tau_i, tau'_i)$,
      $jcompat(cal(D), (#ov($tau_i$)), (#ov($tau'_i$)))$,
    ) $,
    $ #nrule(
      name: [Compat-Literal-Value],
      $$,
      $#jcompat($cal(D)$, $l i t$, $tau_(l i t)$)$,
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
      name: [Compat-ReservedBorrow],
      $#jcompat($cal(D)$, $#tmutb($beta^?$, $tau_f$, $tau_p$)$, $tau$)$,
      $#jcompat($cal(D)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$, $tau$)$,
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
      name: [Compat-ReservedLoan],
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jcompat($cal(D)$, $tau_c$, $tau$)$,
      $#jcompat($cal(D)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $jcompat(cal(D), tau, tau')$,
      $jcompat(cal(D), #tbot($tau$), tau')$,
    ) $,
    $ #nrule(
      name: [Compat-Adt],
      $#ov($alpha^?$).#kw("length") = #ov($alpha'^?$).#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall j. quad jcompat(cal(D), tau_j, tau'_j)$,
      $jcompat(cal(D), #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$], #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'_j$)$])$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad jcompat(cal(D), tau_j, tau'_j)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad jcompat(cal(D), upsilon_k,
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $jcompat(cal(D),
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$])$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-FnPtr],
      $#ov($gamma$).#kw("length") = n
        quad #ov($gamma'$).#kw("length") = n'
        quad #ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")$,
      $#pclosed($#topen($#ov($gamma$)$, $cal(C)$)$)
        quad #pclosed($#topen($#ov($gamma'$)$, $cal(C)'$)$)$,
      $forall k. quad jcompat(cal(D), #topen($#ov($gamma$)$, $tau_k$), #topen($#ov($gamma'$)$, $tau'_k$))
        quad jcompat(cal(D), #topen($#ov($gamma$)$, $tau$), #topen($#ov($gamma'$)$, $tau'$))$,
      $jcompat(cal(D), #tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$), #tfnptr($n'$, $cal(C)'$, $#ov($tau'_k$)$, $tau'$))$,
    ) $),
    $ #nrule(
      name: [Compat-Symbolic],
      $#jcompat($cal(D)$, $tau_"lit"$, $tau$)$,
      $#jcompat($cal(D)$, $#tsymb($s$, $tau_"lit"$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-IfThenElse],
      $#jcompat($cal(D)$, $tau_0$, $tau'$)
        quad #jcompat($cal(D)$, $tau_1$, $tau'$)$,
      $#jcompat($cal(D)$, $#tite($s$, $tau_0$, $tau_1$)$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-Variants-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad jcompat(cal(D), tau_j, tau'_j)$,
      $V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        #ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        forall k. thin jcompat(cal(D), upsilon_k,
          #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $jcompat(cal(D),
        #tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $n$)$),
        #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$])$,
    ) $),
    ),
  caption: [Compatibility rules],
)
