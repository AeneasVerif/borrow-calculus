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
#let in-place(r, ps, s) = $#kw("in_place") (Omega_r, #r, #ps, #s)$
#let rules(..rs) = grid(columns: 1, row-gutter: 1.3em, ..rs)

We relate a PL state $(H, Omega_l)$ to an LLBC environment $Omega_r$ through a
map $sigma$ from LLBC box and loan identifiers to PL storage and a
depth-indexed value relation, and state that PL simulates LLBC evaluation.

= LLBC layout well-formedness

Layouts erase lifetimes: $#kw("layout_wf")$ constrains layouts only and is not
BC typing. In both languages, $#compat($v$, $tau$)$ abbreviates
$exists tau'. thin #layout($v$) = tau' and #compat($tau'$, $tau$)$.

$#kw("children") (v)$ lists the values stored directly in $v$:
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
The local conditions check ADT arities and field layouts, and the layouts
annotating CMB, RL and CRL. ADT values do not record lifetime arguments, so the
fields are checked against the field types at some lifetime arguments of the
declared arity, the existential lifetimes of the constructor being instantiated
with $emptyset$:
$
  #kw("local_layout")_cal(D)(#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v_i$)$)) &:=
    exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  &quad #ov($tau$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length") and
    c < #dfield($T_d$, "constructors").#kw("length") and \
  &quad exists #ov($alpha^?$). thin
    #ov($alpha^?$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length") and \
  &quad #kw("let") #ov($upsilon_i$) =
    #dfield($T_d$, "fieldTypes") (c, #ov($alpha^?$), #ov($tau$), #ov($emptyset$)) #kw("in") \
  &quad m = #ov($v_i$).#kw("length") = #ov($upsilon_i$).#kw("length")
    and forall i < m. thin #compat($v_i$, $upsilon_i$) \
  #kw("local_layout")_cal(D)(#vcmb($ell$, $tau$, $v$)) &:=
    exists alpha^?, tau_p, tau_c. thin
      #compat($tau$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) and \
  &quad #compat($tau_p$, $tau_c$) and #compat($v$, $tau_c$) \
  #kw("local_layout")_cal(D)(#vrl($ell$, $v$, $tau$)) &:= #compat($v$, $tau$) \
  #kw("local_layout")_cal(D)(#vcrl($ell$, $tau$, $v$)) &:= #compat($v$, $tau$) \
  #kw("local_layout")_cal(D)(#vfnptr($f$, $#ov($tau$)$)) &:=
    exists f_d. thin #dlookup($cal(D)$, $f$) = f_d and
    #ov($tau$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length") \
  #kw("local_layout")_cal(D)(v) &:= #kw("true") quad ("otherwise").
$

= LLBC environment invariant

Occurrences $#occurs($rho$, $v$)$ range over all physical paths $rho$, which
reach anonymous bindings and outer frames. Root recognizers:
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

Matching endpoints of an exclusive loan, with their layout conditions:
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

A shared borrow $#vsb($ell$, $tau$)$ carries no projection: it denotes the
whole value $v$ of $#vsl($ell$, $v$)$. A shared reborrow writes a fresh shared
loan at the reborrowed place (Rv-SharedBorrow-Borrow, Rv-SharedBorrow-Loan).

== Zero-indirection acyclicity

$d$ counts the dereferences and cycle entries of a path.

$
  d(*) := 1 quad d(#pcycle) := 1 quad d(.i) := 0 quad d(#ploan) := 0 \
  d(Pi) := sum_(q in Pi) d(q).
$
$#kw("exclusive_loan") (v)$ recognizes ML, CML, RL and CRL.
$Omega tack.r ell arrow.r^k ell'$ holds when the value currently held for
$ell$ reaches $ell'$ with weight $k$; the last clause of $#kw("env_inv")$ rules
out dependency cycles of weight $0$.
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
  &forall rho_b, rho_l, ell, tau, v_l. thin
    #occurs($rho_b$, $#vsb($ell$, $tau$)$) and
    #occurs($rho_l$, $v_l$) and #kw("loan") (v_l) = ell implies \
  &quad exists v. thin v_l = #vsl($ell$, $v$) and #compat($v$, $tau$); \
  &forall rho, rho', id_"box", v, w. thin
    #occurs($rho$, $#vbox($id_"box"$, $v$)$) and
    #occurs($rho'$, $#vbox($id_"box"$, $w$)$) implies rho = rho'; \
  &forall ell, k. thin (Omega tack.r ell arrow.r^k ell) implies 0 < k.
$
The shared-borrow clause does not require the loan to exist: a shared borrow
dangles once its loan ends. While it occurs, $ell$ cannot be reused, because
fresh loan identifiers ($ell in.not Omega$) also avoid those held by shared
borrows.

= Identifier substitutions and storage

$sigma$ partially maps LLBC boxes to PL blocks and loans to the PL paths of the
borrowed places.
$
  sigma.#kw("box") &: id_"box" -> #kw("Option") (id_"block") \
  sigma.#kw("loan") &: ell -> #kw("Option") (pi) \
  sigma.#kw("box") (b) = #psome($id_"block"$) and
  sigma.#kw("box") (b') = #psome($id_"block"$) &implies b = b'.
$
We write $sigma(b)$ and $sigma(ell)$ for $sigma.#kw("box") (b)$ and
$sigma.#kw("loan") (ell)$. $sigma.#kw("loan")$ need not be injective: a loan
nested at the place of another, e.g. after a reborrow, has the same path.
A block identifier denotes its empty-projection path. In premises,
$sigma(a) = pi$ abbreviates $sigma(a) = #psome($pi$)$.

== Storage separation

$#loc($rho$, $pi$)$ maps the LLBC physical path $rho$ to the PL path $pi$ of the
same storage; it uses $sigma$ and the binding structure, not the PL heap.
A named PL binding is matched with an LLBC binding by traversing both
environments in order: frames match frames, named bindings match named
bindings of the same name, and anonymous LLBC bindings are skipped. The matched
LLBC position counts all list elements. The relation is the least one closed
under:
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
$#in-place($rho$, $Pi$, $rho'$)$ holds when the field projections $Pi$ lead
from $rho$ to $rho'$ within the same storage. SL, RL and CRL are entered through
$#ploan$; an ML (CML) continues through the matching MB (CMB), whose content is
the loan's storage. No other borrow or box is dereferenced:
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

$#kw("separated") (Omega_l, Omega_r, sigma)$ is the conjunction of:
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
The second clause rules out PL aliasing that LLBC does not record: if the PL
location of a concrete cell ($#vbot($tau$)$ included) extends that of another,
the first is nested in place in the second in LLBC.

= Depth-indexed relation

$#rel($n$, $pi$, $v_l$, $v_r$)$ relates the PL value $v_l$ stored at $pi$ to
the LLBC value $v_r$ up to depth $n$. Depth decreases when following a borrow,
a box or a CML, and is preserved by every other rule. Every value rule with a
conclusion at depth $n + 1$ has the additional premise
$
  exists tau_l, tau_r. thin #layout($v_l$) = tau_l and
    #layout($v_r$) = tau_r and #compat($tau_l$, $tau_r$).
$
$sigma$ and $Omega$ are fixed; $Omega$ is the whole LLBC environment,
anonymous bindings included. In Rel-SharedBorrow, if no $#vsl($ell$, $v_r$)$
remains, the borrow dangles and only $sigma(ell) = pi'$ is required.
Rel-CyclicMutableBorrow does not relate its retained value $v_r$; $v_r$ is
related where the matching CML is traversed (Rel-CyclicMutableLoan).

#figure(rules(
  $ #nrule(name: [Rel-Zero], $$, $#rel($0$, $pi$, $v_l$, $v_r$)$) $,
  $ #nrule(name: [Rel-Literal], $$,
    $#rel($n + 1$, $pi$, $v_"lit"$, $v_"lit"$)$) $,
  $ #nrule(name: [Rel-Tuple],
    $m = #ov($v_(l,i)$).#kw("length") = #ov($v_(r,i)$).#kw("length")$,
    $forall i < m. thin
      #rel($n + 1$, $pi pconcat [.i]$, $v_(l,i)$, $v_(r,i)$)$,
    $#rel($n + 1$, $pi$, $(#ov($v_(l,i)$))$, $(#ov($v_(r,i)$))$)$) $,
  $ #nrule(name: [Rel-Adt],
    $m = #ov($v_(l,i)$).#kw("length") = #ov($v_(r,i)$).#kw("length")$,
    $forall i < m. thin
      #rel($n + 1$, $pi pconcat [.i]$, $v_(l,i)$, $v_(r,i)$)$,
    $#rel($n + 1$, $pi$, $#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v_(l,i)$)$)$,
      $#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v_(r,i)$)$)$)$) $,
  $ #nrule(name: [Rel-FnPtr], $$,
    $#rel($n + 1$, $pi$, $#vfnptr($f$, $#ov($tau$)$)$, $#vfnptr($f$, $#ov($tau$)$)$)$) $,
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
    $sigma(ell) = pi'$,
    $forall rho_l, v_r. thin #occurs($rho_l$, $#vsl($ell$, $v_r$)$) implies
      exists v_l. thin #read($H$, $pi'$, $v_l$) and \
      quad #compat($v_l$, $tau_r$) and #rel($n$, $pi'$, $v_l$, $v_r$)$,
    $#rel($n + 1$, $pi$, $#ptr($pi'$, $tau_l$)$,
      $#vsb($ell$, $tau_r$)$)$) $,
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
  #kw("wf_decls") (cal(D)) :=
    (forall Tau, T_d. thin #dlookup($cal(D)$, $Tau$) = T_d implies
      #pwfdecl($cal(D)$, $T_d$)) and
    (forall f, f_d. thin #dlookup($cal(D)$, $f$) = f_d implies
      #pwffundecl($cal(D)$, $f_d$))
$
$
  #sim($(H, Omega_l)$, $Omega_r$) :=
    #kw("wf_decls") (cal(D)) and
    #inv($Omega_r$) and #kw("closed") (H, Omega_l) and \
  quad exists sigma. thin
    #kw("separated") (Omega_l, Omega_r, sigma) and \
  quad quad forall n. thin
    cal(D), H, Omega_r tack.r^n_sigma Omega_l ~ Omega_r.
$
$#kw("wf_decls")$ is BC well-formedness of the declaration context. Op-Cons
needs it: PL instantiates constructor field types with the signature
substitution and LLBC with $#dfield($T_d$, "fieldTypes")$, which agree when
every lifetime of a field type is bound by its declaration (a consequence of
$#pwfdecl($cal(D)$, $T_d$)$). Evaluation never changes $cal(D)$.
$#kw("closed")$ is the closed-state predicate of PL. One $sigma$ serves all
depths; since $sigma$ is quantified inside $#kw("SimInv")$, the final state of
an execution may be related by a different substitution.

$
  #kw("out_rel")_cal(D)(o_l, #oabort) &:= o_l = #oabort \
  #kw("out_rel")_cal(D)(o_l, #ooutoffuel) &:= o_l = #ooutoffuel \
  #kw("out_rel")_cal(D)(o_l, (r, Omega'_r)) &:=
    exists S'. thin o_l = (r, S') and #sim($S'$, $Omega'_r$).
$

*Theorem (statement simulation).*
$
  forall cal(D), S, Omega, k, s, o_r. thin \
  #sim($S$, $Omega$) implies \
  #llbcEvalStmt($cal(D)$, $Omega$, $k$, $s$, $o_r$) implies \
  exists o_l. thin
    #plEvalStmt($cal(D)$, $S$, $k$, $s$, $o_l$) and
    #kw("out_rel")_cal(D)(o_l, o_r).
$

*Theorem (block simulation).*
$
  forall cal(D), S, Omega, k, b, o_r. thin \
  #sim($S$, $Omega$) implies \
  #llbcEvalStmt($cal(D)$, $Omega$, $k$, $b$, $o_r$) implies \
  exists o_l. thin
    #plEvalStmt($cal(D)$, $S$, $k$, $b$, $o_l$) and
    #kw("out_rel")_cal(D)(o_l, o_r).
$

Because $#kw("SimInv")$ contains $#kw("wf_decls") (cal(D))$, both theorems are
about well-formed declaration contexts.
Both theorems are proved in Lean.
