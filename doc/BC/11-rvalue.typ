#import "../helpers.typ": *
== Rvalue

The evaluation of rvalues uses the same judgement as operands: $#jeval($Gamma$, $Omega$, $r v$, $tau$, $Gamma'$, $Omega'$)$.
Note that operands are also rvalues. We only show an excerpt of the rules for unary and binary operations.

// DONE: we don't actually need to enforce the constraint about the fact that borrowed values do not contain loans:
// - Move the rules about creating mutable/shared/reserved borrows to a new figure "Derived borrowing rules".
// - Introduce similar rules back in "Rvalue evaluation rules" but with no constraints about the borrowed value τ. Name these "Rv-MutableBorrow-General", etc.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow-General],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$) quad alpha in.not Gamma$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$alpha$][$tau$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#stshrb[$alpha$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#stshrb[$alpha$][$tau$]$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Fresh-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Loaned-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau$]$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($Gamma$, $Omega$, $o p$, $sans("bool")$, $Gamma'$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $!o p$, $sans("bool")$, $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($Gamma$, $Omega$, $o p_1$, $sans("u32")$, $Gamma_1$, $Omega_1$) quad #jeval($Gamma_1$, $Omega_1$, $o p_2$, $sans("u32")$, $Gamma_2$, $Omega_2$)$,
      $#jeval($Gamma$, $Omega$, $o p_1 + o p_2$, $sans("u32")$, $Gamma_2$, $Omega_2$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-New],
      $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Omega'$, $Gamma'$)$,
      $#jeval($Gamma$, $Omega$, $#enew($o p$)$, $#tbox($tau$)$, $Omega'$, $Gamma'$)$,
    ) $),
  ),
  caption: [Rvalue evaluation rules],
) <fig-rvalue-eval>

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau quad alpha in.not Gamma$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$alpha$][$tau$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#stshrb[$alpha$][$tau'$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#stshrb[$alpha$][$tau'$]$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Fresh],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau'$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Loaned],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau'$]$, $Gamma$, $Omega$)$,
    ) $),
  ),
  caption: [Derived borrowing rules],
) <fig-derived-borrowing>

*Remark:* we provide two sets of rules to evaluate borrows: the rules in @fig-rvalue-eval are general rules that go beyond what the current borrow-checker can do, while the rules in @fig-derived-borrowing are derived rules that match closely rustc's behavior. For mutable borrows in particular, we actually don't need to forbid the presence of a $bot$ or loans inside the value, and we will need this to be allowed in some cases (for instance, self-referential types will require borrowing loans).

