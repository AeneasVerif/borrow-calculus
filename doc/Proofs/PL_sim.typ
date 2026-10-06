#import "../helpers.typ": *

#let iff = sym.arrow.l.r.double
#let implies = sym.arrow.r.double
#let compat(t, u) = jcompat($cal(D)$, t, u)
#let layout(v) = llbcLayout($cal(D)$, v)
#let wf(v) = $#kw("layout_wf")_cal(D)(#v)$
#let inv(o) = $#kw("env_inv")_cal(D)(#o)$
#let sim(s, o) = $#kw("SimInv")_cal(D)(#s, #o)$
#let ptr(p, t) = $#kw("ptr") thin #p thin #t$
#let read(h, p, v) = $tack.r #h [#p] = #v$
#let rel(n, p, v, w) = $cal(D), H, Omega, #p tack.r_sigma^#n #v ~ #w$
#let erel(n, l, r) = $cal(D), H, Omega tack.r_sigma^#n #l ~ #r$
#let loc(r, l) = $Omega_l, Omega_r tack.r_sigma #r mapsto #l$
#let occurs(p, v) = jenvread($Omega$, p, v)
#let target(l, p, v, r) = $#kw("shared_target") (Omega, #l, #p, #v, #r)$
#let shared-view(r, v, p, w, s) = $Omega tack.r #r, #v [#p] =>_"view" #w, #s$
#let in-place(r, ps, s) = $#kw("in_place") (Omega_r, #r, #ps, #s)$
#let place(p, v, ps, w, q) = $
  cal(D), (H, []) tack.r #p, #v [#ps] => #w, #q$
#let rules(..rs) = grid(columns: 1, row-gutter: 1.3em, ..rs)

= LLBC layout well-formedness

Layouts ignore lifetimes. Well-formedness below is not BC typing.
For either language, $#compat($v$, $tau$)$ abbreviates
$exists tau'. thin #layout($v$) = tau' and #compat($tau'$, $tau$)$.

Let $#kw("children") (v)$ list the immediate stored values:
$
  #kw("children") ((#ov($v$))) &:= [#ov($v$)] \
  #kw("children") (#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v$)$)) &:= [#ov($v$)] \
  #kw("children") (#vmb($ell$, $v$)) &:= [v] \
  #kw("children") (#vcmb($ell$, $tau$, $v$)) &:= [v] \
  #kw("children") (#vsl($ell$, $v$)) &:= [v] \
  #kw("children") (#vrl($ell$, $v$, $tau$)) &:= [v] \
  #kw("children") (#vcrl($ell$, $tau$, $v$)) &:= [v] \
  #kw("children") (#vbox($id_"box"$, $v$)) &:= [v] \
  #kw("children") (v) &:= [] quad ("otherwise").
$
$
  #wf($v$) := (exists tau. thin #layout($v$) = tau)
    and (forall w in #kw("children") (v). thin #wf($w$))
    and #kw("local_layout")_cal(D)(v).
$
The additional local conditions are:
$
  #kw("local_layout")_cal(D)(#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v$)$)) &:=
    exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  &quad #ov($tau$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length") and
    c < #dfield($T_d$, "constructors").#kw("length") and \
  &quad #kw("let") #ov($upsilon$) =
    #dfield($T_d$, "fieldTypes") (c,
      (#ov($#lerased$))_(#dfield($T_d$, "lifetimes").#kw("length")),
      #ov($tau$)) #kw("in") \
  &quad #ov($v$).#kw("length") = #ov($upsilon$).#kw("length")
    and forall i < #ov($v$).#kw("length"). thin #compat($v_i$, $upsilon_i$) \
  #kw("local_layout")_cal(D)(#vcmb($ell$, $tau$, $v$)) &:=
    exists alpha^?, tau_p, tau_c. thin
      #compat($tau$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) and \
  &quad #compat($tau_p$, $tau_c$) and #compat($v$, $tau_c$) \
  #kw("local_layout")_cal(D)(#vrl($ell$, $v$, $tau$)) &:= #compat($v$, $tau$) \
  #kw("local_layout")_cal(D)(#vcrl($ell$, $tau$, $v$)) &:= #compat($v$, $tau$) \
  #kw("local_layout")_cal(D)(v) &:= #kw("true") quad ("otherwise").
$

= LLBC environment invariant

All occurrences below are physical reads, including anonymous bindings and
outer frames. Define the root recognizers:
$
  #kw("loan") (v) = ell &iff
    v in {#vml($ell$, $tau$), #vcml($ell$, $tau$),
      #vsl($ell$, $w$), #vrl($ell$, $w$, $tau$), #vcrl($ell$, $tau$, $w$)}
      " for some " tau, w \
  #kw("exclusive") (v) = ell &iff
    v in {#vmb($ell$, $w$), #vcmb($ell$, $tau$, $w$),
      #vrb($ell$, $tau$), #vcrb($ell$, $tau$)}
      " for some " tau, w \
  #kw("current") (v) = (ell, w) &iff
    v in {#vmb($ell$, $w$), #vcmb($ell$, $tau$, $w$),
      #vrl($ell$, $w$, $tau$), #vcrl($ell$, $tau$, $w$)}
      " for some " tau.
$

The matching exclusive endpoints and their layout conditions are:
#table(
  columns: (1fr, 1fr, 1fr),
  [Loan], [Borrow], [Condition],
  [$#vml($ell$, $tau_l$)$], [$#vmb($ell$, $v$)$],
  [$#compat($v$, $tau_l$)$],
  [$#vcml($ell$, $tau_l$)$], [$#vcmb($ell$, $tau_b$, $v$)$],
  [$#compat($v$, $tau_l$)$],
  [$#vrl($ell$, $v$, $tau_l$)$], [$#vrb($ell$, $tau_b$)$],
  [$#compat($tau_l$, $tau_b$) and #compat($v$, $tau_b$)$],
  [$#vcrl($ell$, $tau_l$, $v$)$], [$#vcrb($ell$, $tau_b$)$],
  [$#compat($tau_l$, $tau_b$) and #compat($v$, $tau_b$)$],
)
Write $#kw("linked")_cal(D)(v_l, v_b)$ for this table.

Shared projections use a read-only view that also follows loan proxies and
pending reserved pointers. These are proof helpers, not LLBC evaluation rules;
they anticipate reorganization. Bottom and ended CMB pointers are not followed.
#figure(rules(
  $ #nrule(name: [SharedView-Base], $$,
    $#shared-view($rho$, $v$, $[]$, $v$, $rho$)$) $,
  $ #nrule(name: [SharedView-Field],
    $v " is a tuple or ADT with field " i " equal to " v_i$,
    $#shared-view($rho pconcat [.i]$, $v_i$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $v$, $.i :: P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-Box],
    $#shared-view($rho pconcat [*]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vbox($b$, $v$)$, $* :: P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-MutableBorrow],
    $#shared-view($rho pconcat [*]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vmb($ell$, $v$)$, $* :: P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-SharedBorrow],
    $#occurs($rho_l$, $#vsl($ell$, $v$)$)$,
    $#shared-view($rho_l pconcat [#ploan]$, $v$, $P_b pconcat P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vsb($ell$, $P_b$, $tau$)$, $* :: P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-ReservedBorrow],
    $#occurs($rho_l$, $#vrl($ell$, $v$, $tau_l$)$)$,
    $#shared-view($rho_l pconcat [#ploan]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vrb($ell$, $tau_b$)$, $* :: P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-CyclicReservedBorrow],
    $#occurs($rho_l$, $#vcrl($ell$, $tau_l$, $v$)$)$,
    $#shared-view($rho_l pconcat [#ploan]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vcrb($ell$, $tau_b$)$, $* :: P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-TransparentLoan],
    $v_l in {#vsl($ell$, $v$), #vrl($ell$, $v$, $tau$), #vcrl($ell$, $tau$, $v$)}$,
    $#shared-view($rho pconcat [#ploan]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $v_l$, $P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-MutableLoan],
    $#occurs($rho_b$, $#vmb($ell$, $v$)$)$,
    $#shared-view($rho_b pconcat [*]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vml($ell$, $tau$)$, $P$, $w$, $rho'$)$) $,
  $ #nrule(name: [SharedView-CyclicMutableLoan],
    $#occurs($rho_b$, $#vcmb($ell$, $tau_b$, $v$)$)$,
    $#shared-view($rho_b pconcat [#pcycle]$, $v$, $P$, $w$, $rho'$)$,
    $#shared-view($rho$, $#vcml($ell$, $tau_l$)$, $P$, $w$, $rho'$)$) $,
), caption: [Shared projection views])
$
  #target($ell$, $P$, $w$, $rho'$) := exists rho_l, v. thin
    #occurs($rho_l$, $#vsl($ell$, $v$)$) and \
    #shared-view($rho_l pconcat [#ploan]$, $v$, $P$, $w$, $rho'$).
$

== Zero-indirection acyclicity

$
  d(*) := 1 quad d(#pcycle) := 1 quad d(.i) := 0 quad d(#ploan) := 0 \
  d(Pi) := sum_(q in Pi) d(q).
$
Let $#kw("exclusive_loan") (v)$ recognize ML, CML, RL, and CRL.
#figure(rules(
  $ #nrule(name: [BorrowDep-Borrow],
    $#occurs($rho$, $v_b$) quad #kw("current") (v_b) = (ell, v)$,
    $#jreadty($v$, $Pi$, $w$) quad #kw("exclusive") (w) = ell'$,
    $Omega tack.r ell arrow.r^(1 + d(Pi)) ell'$) $,
  $ #nrule(name: [BorrowDep-Loan],
    $#occurs($rho$, $v_b$) quad #kw("current") (v_b) = (ell, v)$,
    $#jreadty($v$, $Pi$, $w$) quad #kw("exclusive_loan") (w) = ell'$,
    $Omega tack.r ell arrow.r^d(Pi) ell'$) $,
  $ #nrule(name: [BorrowDep-Trans],
    $Omega tack.r ell arrow.r^k ell'' quad Omega tack.r ell'' arrow.r^m ell'$,
    $Omega tack.r ell arrow.r^(k + m) ell'$) $,
), caption: [Counted loan dependencies])

*Definition ($#kw("env_inv")$):* $#inv($Omega$)$ is the conjunction of:
$
  &forall (b, v) in #ebindings($Omega$). thin #wf($v$); \
  &forall rho, rho', v, v', ell. thin
    #occurs($rho$, $v$) and #occurs($rho'$, $v'$) and
    #kw("loan") (v) = ell and #kw("loan") (v') = ell implies rho = rho'; \
  &forall rho, rho', v, v', ell. thin
    #occurs($rho$, $v$) and #occurs($rho'$, $v'$) and
    #kw("exclusive") (v) = ell and #kw("exclusive") (v') = ell implies rho = rho'; \
  &forall rho, v_l, ell. thin #occurs($rho$, $v_l$) and
    #kw("exclusive_loan") (v_l) = ell implies
    exists rho', v_b. thin #occurs($rho'$, $v_b$) and #kw("linked")_cal(D)(v_l, v_b); \
  &forall rho, v_b, ell. thin #occurs($rho$, $v_b$) and
    #kw("exclusive") (v_b) = ell implies
    exists rho', v_l. thin #occurs($rho'$, $v_l$) and #kw("linked")_cal(D)(v_l, v_b); \
  &forall rho_b, rho_l, ell, P, tau, v_l. thin
    #occurs($rho_b$, $#vsb($ell$, $P$, $tau$)$) and
    #occurs($rho_l$, $v_l$) and #kw("loan") (v_l) = ell implies \
  &quad exists v. thin v_l = #vsl($ell$, $v$); \
  &forall rho_b, ell, P, tau, w, rho'. thin
    #occurs($rho_b$, $#vsb($ell$, $P$, $tau$)$) and
    #target($ell$, $P$, $w$, $rho'$) implies #compat($w$, $tau$); \
  &forall rho, rho', id_"box", v, w. thin
    #occurs($rho$, $#vbox($id_"box"$, $v$)$) and
    #occurs($rho'$, $#vbox($id_"box"$, $w$)$) implies rho = rho'; \
  &forall ell, k. thin (Omega tack.r ell arrow.r^k ell) implies 0 < k.
$
Shared projections may be dangling, including through an intermediate missing loan.

= Identifier substitutions and storage

$
  sigma.#kw("box") &: id_"box" -> #kw("Option") (id_"block") \
  sigma.#kw("loan") &: (ell, #kw("Option") (P)) -> #kw("Option") (pi) \
  sigma.#kw("box") (b) = #psome($id_"block"$) and
  sigma.#kw("box") (b') = #psome($id_"block"$) &implies b = b'.
$
Write $sigma(b)$, $sigma(ell)$, and $sigma(ell, P)$ for
$sigma.#kw("box") (b)$, $sigma.#kw("loan") (ell, #pnone)$, and
$sigma.#kw("loan") (ell, #psome($P$))$.
A block identifier denotes its empty-projection path. In premises,
$sigma(a) = pi$ abbreviates $sigma(a) = #psome($pi$)$.

*Shared-projection consistency:* Projections resolving in the shared view are
active, including pending reservations. An ended link can leave a stale pointer.
$
  #kw("shared_consistent")_cal(D)(H, Omega, sigma) :=
  forall ell, P, pi, pi', v, w, pi'', v_r, rho'. thin \
  #target($ell$, $P$, $v_r$, $rho'$) and \
  sigma(ell) = pi and sigma(ell, P) = pi' and #read($H$, $pi$, $v$) and
  #place($pi$, $v$, $P$, $w$, $pi''$) implies pi'' = pi'.
$

== Storage separation

The following physical-location relation does not read PL memory.
Named roots match the environments in order, preserving frames and skipping
only anonymous LLBC bindings. Their LLBC positions count all list elements.
It is the least relation closed under:
$
  &(x |-> id_"block") " matched with the binding at " rho
    implies #loc($rho$, $id_"block"$); \
  &#jenvread($Omega_r$, $rho$, $v$) and #kw("loan") (v) = ell and sigma(ell) = pi
    implies #loc($rho$, $pi$); \
  &#jenvread($Omega_r$, $rho$, $#vmb($ell$, $v$)$) and sigma(ell) = pi
    implies #loc($rho pconcat [*]$, $pi$); \
  &#jenvread($Omega_r$, $rho$, $#vcmb($ell$, $tau$, $v$)$) and sigma(ell) = pi
    implies #loc($rho pconcat [#pcycle]$, $pi$); \
  &#jenvread($Omega_r$, $rho$, $#vbox($b$, $v$)$) and sigma(b) = id_"block"
    implies #loc($rho pconcat [*]$, $id_"block"$); \
  &#loc($rho$, $pi$) and #jenvread($Omega_r$, $rho$, $v$) and
    v " is a tuple or ADT with field " i
    implies #loc($rho pconcat [.i]$, $pi pconcat [.i]$); \
  &#loc($rho$, $pi$) and #jenvread($Omega_r$, $rho$, $v$) and
    v in {#vsl($ell$, $w$), #vrl($ell$, $w$, $tau$), #vcrl($ell$, $tau$, $w$)}
    implies #loc($rho pconcat [#ploan]$, $pi$).
$
A concrete cell is any value other than ML, CML, SL, RL, or CRL.
In-place containment follows fields and loan proxies, but never dereferences
an actual borrow or box:
#figure(rules(
  $ #nrule(name: [InPlace-Base], $$, $#in-place($rho$, $[]$, $rho$)$) $,
  $ #nrule(name: [InPlace-Field],
    $#jenvread($Omega_r$, $rho$, $v$) quad v " has tuple or ADT field " i$,
    $#in-place($rho pconcat [.i]$, $Pi$, $rho'$)$,
    $#in-place($rho$, $.i :: Pi$, $rho'$)$) $,
  $ #nrule(name: [InPlace-TransparentLoan],
    $#jenvread($Omega_r$, $rho$, $v$)$,
    $v in {#vsl($ell$, $w$), #vrl($ell$, $w$, $tau$), #vcrl($ell$, $tau$, $w$)}$,
    $#in-place($rho pconcat [#ploan]$, $Pi$, $rho'$)$,
    $#in-place($rho$, $Pi$, $rho'$)$) $,
  $ #nrule(name: [InPlace-MutableLoan],
    $#jenvread($Omega_r$, $rho$, $#vml($ell$, $tau$)$)
      quad #jenvread($Omega_r$, $rho_b$, $#vmb($ell$, $w$)$)$,
    $#in-place($rho_b pconcat [*]$, $Pi$, $rho'$)$,
    $#in-place($rho$, $Pi$, $rho'$)$) $,
  $ #nrule(name: [InPlace-CyclicMutableLoan],
    $#jenvread($Omega_r$, $rho$, $#vcml($ell$, $tau$)$)
      quad #jenvread($Omega_r$, $rho_b$, $#vcmb($ell$, $tau_b$, $w$)$)$,
    $#in-place($rho_b pconcat [#pcycle]$, $Pi$, $rho'$)$,
    $#in-place($rho$, $Pi$, $rho'$)$) $,
), caption: [In-place LLBC containment])

Define $#kw("separated") (Omega_l, Omega_r, sigma)$ by:
$
  &forall rho, pi, pi'. thin
    #loc($rho$, $pi$) and #loc($rho$, $pi'$) implies pi = pi'; \
  &forall rho, rho', pi, Pi, v, v'. thin
    #loc($rho$, $pi$) and #loc($rho'$, $pi pconcat Pi$) and
    #jenvread($Omega_r$, $rho$, $v$) and #jenvread($Omega_r$, $rho'$, $v'$) and \
  &quad v, v' " are concrete cells" implies #in-place($rho$, $Pi$, $rho'$); \
  &forall b, id_"block", x. thin sigma(b) = id_"block"
    implies (x |-> id_"block") in.not Omega_l; \
  &"the block identifiers of named PL bindings are pairwise distinct."
$
Every PL prefix overlap between concrete cells must reflect in-place containment
in LLBC. This includes storage hidden by bottom; aggregate fields may be borrowed.

= Depth-indexed relation

Depth counts pointer dereferences and CML lookups, not fields or transparent
loan wrappers. Every positive-depth value rule additionally requires
$
  exists tau_l, tau_r. thin #layout($v_l$) = tau_l and
    #layout($v_r$) = tau_r and #compat($tau_l$, $tau_r$).
$
The rules use one fixed $sigma$ and one ambient $Omega$, including anonymous
bindings. In `Rel-SharedBorrow`, only successfully resolved shared views
require a corresponding PL read. An ended CMB's stale pointer is not followed;
its retained value is checked when traversing the matching CML.

#figure(rules(
  $ #nrule(name: [Rel-Zero], $$, $#rel($0$, $pi$, $v_l$, $v_r$)$) $,
  $ #nrule(name: [Rel-Literal], $$,
    $#rel($n + 1$, $pi$, $v_"lit"$, $v_"lit"$)$) $,
  $ #nrule(name: [Rel-Tuple],
    $#ov($v_l$).#kw("length") = #ov($v_r$).#kw("length")$,
    $forall i < #ov($v_l$).#kw("length"). thin
      #rel($n + 1$, $pi pconcat [.i]$, $v_(l,i)$, $v_(r,i)$)$,
    $#rel($n + 1$, $pi$, $(#ov($v_l$))$, $(#ov($v_r$))$)$) $,
  $ #nrule(name: [Rel-Adt],
    $#ov($v_l$).#kw("length") = #ov($v_r$).#kw("length")$,
    $forall i < #ov($v_l$).#kw("length"). thin
      #rel($n + 1$, $pi pconcat [.i]$, $v_(l,i)$, $v_(r,i)$)$,
    $#rel($n + 1$, $pi$, $#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v_l$)$)$,
      $#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v_r$)$)$)$) $,
  $ #nrule(name: [Rel-Bottom],
    $#compat($v_l$, $tau$)$,
    $#rel($n + 1$, $pi$, $v_l$, $#vbot($tau$)$)$) $,
  $ #nrule(name: [Rel-SharedLoan],
    $sigma(ell) = pi quad #rel($n + 1$, $pi$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $v_l$, $#vsl($ell$, $v_r$)$)$) $,
  $ #nrule(name: [Rel-MutableLoan],
    $sigma(ell) = pi quad #occurs($rho_b$, $#vmb($ell$, $v_r$)$)$,
    $#rel($n + 1$, $pi$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $v_l$, $#vml($ell$, $tau$)$)$) $,
  $ #nrule(name: [Rel-MutableBorrow],
    $sigma(ell) = pi' quad #read($H$, $pi'$, $v_l$)$,
    $#rel($n$, $pi'$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $#ptr($pi'$, $tau$)$, $#vmb($ell$, $v_r$)$)$) $,
  $ #nrule(name: [Rel-SharedBorrow],
    $sigma(ell, P) = pi'$,
    $forall v_r, rho'. thin #target($ell$, $P$, $v_r$, $rho'$) implies
      exists pi_l, rho_l, u_l, u_r, v_l. thin sigma(ell) = pi_l and \
      quad #occurs($rho_l$, $#vsl($ell$, $u_r$)$) and
      quad #read($H$, $pi_l$, $u_l$) and #read($H$, $pi'$, $v_l$) and
      #place($pi_l$, $u_l$, $P$, $v_l$, $pi'$) and \
      quad ([], Omega tack.r_sigma rho' mapsto pi') and
      #compat($v_l$, $tau_r$) and #rel($n$, $pi_l$, $u_l$, $u_r$) and \
      quad
      #rel($n$, $pi'$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $#ptr($pi'$, $tau_l$)$,
      $#vsb($ell$, $P$, $tau_r$)$)$) $,
  $ #nrule(name: [Rel-ReservedLoan],
    $sigma(ell) = pi quad #rel($n + 1$, $pi$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $v_l$, $#vrl($ell$, $v_r$, $tau$)$)$) $,
  $ #nrule(name: [Rel-ReservedBorrow],
    $sigma(ell) = pi' quad #occurs($rho_l$, $#vrl($ell$, $v_r$, $tau_f$)$)$,
    $#read($H$, $pi'$, $v_l$) quad #compat($v_l$, $tau_r$)$,
    $#rel($n$, $pi'$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $#ptr($pi'$, $tau_l$)$, $#vrb($ell$, $tau_r$)$)$) $,
  $ #nrule(name: [Rel-CyclicMutableLoan],
    $sigma(ell) = pi quad #occurs($rho_b$, $#vcmb($ell$, $tau_b$, $v_r$)$)$,
    $#rel($n$, $pi$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $v_l$, $#vcml($ell$, $tau_l$)$)$) $,
  $ #nrule(name: [Rel-CyclicMutableBorrow],
    $#compat($v_l$, $tau_r$)$,
    $#rel($n + 1$, $pi$, $v_l$,
      $#vcmb($ell$, $tau_r$, $v_r$)$)$) $,
  $ #nrule(name: [Rel-CyclicReservedLoan],
    $sigma(ell) = pi quad #rel($n + 1$, $pi$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $v_l$, $#vcrl($ell$, $tau$, $v_r$)$)$) $,
  $ #nrule(name: [Rel-CyclicReservedBorrow],
    $sigma(ell) = pi' quad #occurs($rho_l$, $#vcrl($ell$, $tau_f$, $v_r$)$)$,
    $#read($H$, $pi'$, $v_l$) quad #compat($v_l$, $tau_r$)$,
    $#rel($n$, $pi'$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $#ptr($pi'$, $tau_l$)$, $#vcrb($ell$, $tau_r$)$)$) $,
  $ #nrule(name: [Rel-Box],
    $sigma(b) = id_"block" quad #read($H$, $id_"block"$, $v_l$)$,
    $#rel($n$, $id_"block"$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $#ptr($id_"block"$, $tau$)$, $#vbox($b$, $v_r$)$)$) $,
), caption: [PL / LLBC value relation])

#figure(rules(
  $ #nrule(name: [Rel-EnvZero], $$, $#erel($0$, $Omega_l$, $Omega_r$)$) $,
  $ #nrule(name: [Rel-Empty], $$, $#erel($n + 1$, $[]$, $[]$)$) $,
  $ #nrule(name: [Rel-Frame],
    $#erel($n + 1$, $Omega_l$, $Omega_r$)$,
    $#erel($n + 1$, $#eframe :: Omega_l$, $#eframe :: Omega_r$)$) $,
  $ #nrule(name: [Rel-Binder],
    $#read($H$, $id_"block"$, $v_l$) quad
      #rel($n + 1$, $id_"block"$, $v_l$, $v_r$)$,
    $#erel($n + 1$, $Omega_l$, $Omega_r$)$,
    $#erel($n + 1$, $(x |-> id_"block") :: Omega_l$, $(x |-> v_r) :: Omega_r$)$) $,
  $ #nrule(name: [Rel-Anon],
    $#erel($n + 1$, $Omega_l$, $Omega_r$)$,
    $#erel($n + 1$, $Omega_l$, $(underscore |-> v_r) :: Omega_r$)$) $,
), caption: [PL / LLBC environment relation])

= Simulation invariant and theorem

$
  #sim($(H, Omega_l)$, $Omega_r$) :=
    #inv($Omega_r$) and #kw("closed") (H, Omega_l) and \
  quad exists sigma. thin
    #kw("shared_consistent")_cal(D)(H, Omega_r, sigma) and
    #kw("separated") (Omega_l, Omega_r, sigma) and \
  quad quad forall n. thin
    cal(D), H, Omega_r tack.r^n_sigma Omega_l ~ Omega_r.
$
Here $#kw("closed")$ is PL's closed-state predicate. The same $sigma$ works
at every depth; a subsequent execution may use a different substitution.

$
  #kw("out_rel")_cal(D)(o_l, #oabort) &:= o_l = #oabort \
  #kw("out_rel")_cal(D)(o_l, #ooutoffuel) &:= o_l = #ooutoffuel \
  #kw("out_rel")_cal(D)(o_l, (r, Omega'_r)) &:=
    exists S'. thin o_l = (r, S') and #sim($S'$, $Omega'_r$).
$

*Statement simulation (target):*
$
  forall cal(D), S, Omega, k, s, o_r. thin \
  #sim($S$, $Omega$) implies \
  #llbcEvalStmt($cal(D)$, $Omega$, $k$, $s$, $o_r$) implies \
  exists o_l. thin
    #plEvalStmt($cal(D)$, $S$, $k$, $s$, $o_l$) and
    #kw("out_rel")_cal(D)(o_l, o_r).
$

*Block simulation (target):*
$
  forall cal(D), S, Omega, k, b, o_r. thin \
  #sim($S$, $Omega$) implies \
  #llbcEvalStmt($cal(D)$, $Omega$, $k$, $b$, $o_r$) implies \
  exists o_l. thin
    #plEvalStmt($cal(D)$, $S$, $k$, $b$, $o_l$) and
    #kw("out_rel")_cal(D)(o_l, o_r).
$

The call case remains open: unrestricted LLBC functions can return a borrow of
a local retained anonymously after return, whereas PL frees its stack block.
The theorem statements impose no additional program-safety hypothesis.
