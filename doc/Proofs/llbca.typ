#import "../helpers.typ": *

= LLBC^α

#let llbca = $"LLBC"^alpha$
#let avml(l, a0, a, t_f, ts) = $#kw("ML") #l thin #a0 thin #a thin #t_f thin #ts$
#let avdml(a, v) = $#kw("DML") #a thin #v$
#let avvml(a0, a, v, t_f, ts) = $#kw("VML") #a0 thin #a thin #v thin #t_f thin #ts$
#let avfml(a, v) = $#kw("FML") #a thin #v$
// The variadic tails retain the old arities used only in the frozen reorganization section.
#let avmb(l, a0, a, tp, ..rest) = {
  if rest.pos().len() == 0 {
    $#kw("MB") #l thin #a0 thin (#a | #tp)$
  } else {
    let vc = rest.pos().at(0)
    $#kw("MB") #l thin #a0 thin #a thin (#tp | #vc)$
  }
}
#let avdmb(tp, vc) = $#kw("DMB") (#tp | #vc)$
#let avrl(l, v) = $#kw("RL") #l thin #v$
#let avrb(l) = $#kw("RB") #l$
#let avsl(l, a, v) = $#kw("SL") #l thin #a thin #v$
#let avsb(l, p, a0, t0, ..rest) = {
  if rest.pos().len() == 0 {
    $#kw("SB") #l thin #p thin #a0 thin #t0$
  } else {
    let a = rest.pos().at(0)
    let t = rest.pos().at(1)
    $#kw("SB") #l thin #p thin #a0 thin #t0 thin #a thin #t$
  }
}
#let avdsb(t) = $#kw("DSB") #t$
#let avbox(v) = $#kw("Box") #v$
#let avcons(v) = $#kw("Cons") (#v)$
#let avbot(v, t) = $bot(#v, #t)$
#let loansOf(x) = $#kw("loans_of") (#x)$
#let pnone = $#kw("none")$
#let psome(v) = $#kw("some") (#v)$
#let pnolft(a, x) = $#kw("no_lifetime_for") (#a, #x)$
#let jreorgend(gamma, a, omega, omega2) = $#gamma tack.r #omega arrow.r.triple^(#ldeadset(a)) #omega2$
#let pretgtfixed(gamma, a_s, a, g) = $#kw("retarget_fixed_lft") (#gamma, #a_s, #a, #g)$
#let pending_has_type(gamma, a, v, tau) = $#kw("EndingHasType") (#gamma, #a, #v, #tau)$
#let psubtype_sequence(gamma, tau, taus) = $#kw("subtypeSequence") (#gamma, #tau, #taus)$
#let platest(tau, taus) = $(#tau :: #taus).#kw("last")$
#let pprefix(taus, taus2) = $#taus #kw("prefixOf") #taus2$

/// Access projection on value: Γ, Ω, π ⊢ v[P] ⇒^k v', Π
#let jplaceval(gamma, omega, pi, ty, projs, k, ty2, path) = $#gamma, #omega, #pi tack.r #ty [#projs] =>^#k #ty2, #path$
#let jshared_type(gamma, v_or_omega, tau_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#gamma tack.r #v_or_omega ssubtype #tau_or_v$
  } else {
    // Compatibility notation for the frozen reorganization section.
    let tau = rest.pos().at(0)
    $#gamma, #v_or_omega tack.r #tau_or_v ssubtype #tau$
  }
}
#let jacopy(gamma, v_or_omega, v2_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#gamma tack.r #kw("copy") (#v_or_omega) = #v2_or_v$
  } else {
    // Compatibility notation for the frozen reorganization section.
    let v2 = rest.pos().at(0)
    $#gamma, #v_or_omega tack.r #kw("copy") (#v2_or_v) = #v2$
  }
}
#let jsubv(gamma, lambda_or_omega, v_or_lambda, v2_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#gamma, #lambda_or_omega tack.r #v_or_lambda <= #v2_or_v$
  } else {
    // Compatibility notation for the frozen reorganization section.
    let v2 = rest.pos().at(0)
    $#gamma, #lambda_or_omega, #v_or_lambda tack.r #v2_or_v <= #v2$
  }
}
#let jtypev(gamma, v, tau) = $#gamma tack.r #v <= #tau$
#let jforgetv(gamma, lft, inside, v) = $#gamma, #lft tack.r_#inside #v <= bot$

$"LLBC"^alpha$ is LLBC with type annotations. The types $tau$ referred to below are BC types.
Note that we make all typing explicit. For instance, the $bot$ value contains a type _and_ an optional value (e.g., $#avbot($v^?$, $tau$)$): if it contains no value, then it is a "real" bottom (that is, an uninitialized value, a moved value, or a borrow that ended), while if it contains a value then it means it is a value that we type as a bottom. We also introduce "virtual" mutable loans (e.g., $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$) for the same reason (we sometimes want to type a value as a mutable loan).
Fake mutable loans $#avfml($alpha^?$, $v$)$ represent the simpler
`Subtype-MutableLoan-Same` case: they store only the target lifetime and the
wrapped value.

*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & (#ov($v$)) && "tuple" \
    & #avml($ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$) && "mutable loan" \
    & #avdml($alpha^?$, $v$) && "dead mutable loan" \
    & #avmb($ell$, $alpha_0$, $alpha^?$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avdmb($tau_"promise"$, $v_"cur"$) && "dead mutable borrow" \
    & #avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $(#ov($tau_f^i$))$) && "\"virtual\" mutable loan" \
    & #avfml($alpha^?$, $v$) && "fake mutable loan" \
    & #avsl($ell$, $alpha^?$, $v$) && "shared loan" \
    & #avsb($ell$, $p$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) && "shared borrow (p is a list of projection elements)" \
    & #avdsb($tau$) && "dead shared borrow" \
    & #avrl($ell$, $v$) && "reserved loan" \
    & #avrb($ell$) && "reserved borrow" \
    & #avbox($v$) && "box" \
    & #avcons($#ov($v$)$) && "constructor" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
$

where $ell$ is a unique loan identifier, $alpha_0, alpha$ are lifetimes, and
$alpha^? ::= alpha | emptyset$ is an optional lifetime.

Mutable and virtual mutable loans store a base future type followed by the
successive future-type snapshots produced by subtyping. The snapshots form a
subtype sequence:
$
  #psubtype_sequence($Gamma$, $tau$, $[]$) &::= top \
  #psubtype_sequence($Gamma$, $tau$, $tau' :: tau_s$)
    &::= (Gamma tack.r tau subtype tau')
      and #psubtype_sequence($Gamma$, $tau'$, $tau_s$).
$
The most up-to-date future view is
$#platest($tau_f$, $tau_s$)$. Since $tau_f :: tau_s$ is nonempty, this operation
is total. Sequence extension uses prefix inclusion, written
$#pprefix($tau_s$, $tau'_s$)$.
Note that shared borrows point to a shared loan (uniquely identified by $ell$), and inside this shared loan a sub-value identified by the list of projections $p$.
In a mutable loan, $alpha_0$ is the immutable initial lifetime agreed with
the matching mutable borrow, while $alpha$ is the current loan lifetime.
The type $tau_f$ is the base future type and $tau_s$ records every subsequent
future-type view. A mutable borrow stores the same $alpha_0$ and an optional
current observer lifetime $alpha^?$.

A dead mutable loan is $#avdml($alpha^?$, $v$)$. Its returned value $v$ is
hidden from ordinary path access, and $alpha^?$ remembers the last current
loan lifetime. A dead mutable borrow $#avdmb($tau_p$, $v_c$)$ keeps
no lifetime at all: it converts to BC with target lifetime $emptyset$, and
retains only its promise type $tau_p$ and current #llbca value $v_c$. A dead
shared borrow $#avdsb($tau$)$ likewise keeps no lifetime and retains only its
current type $tau$; it also converts to BC with target lifetime $emptyset$.

#let vcur(l) = $#box[#raw("cur")$(#l)$]$
#let vty(v) = $#box[#raw("type_of")$(#v)$]$
#let strip_shared_loans_v(v) = $#box[#raw("strip_shared_loans")$(#v)$]$
#let vboolneg(v) = $#box[#raw("bool_neg")$(#v)$]$
#let vu32add(v1, v2) = $#box[#raw("u32_add")$(#v1, #v2)$]$

== Path Access

Similarly to BC, an access is controlled by a capability
$k in {#kmut, #kimmut, #knoshrderef, #kderef($alpha$)}$.
The rules operate on _values_ rather than types. Note that mutable loans
(`ML ℓ α₀ α τ_& τ_f`) contain only lifetime and type annotations (not a
value): they cannot be projected into. A dead mutable loan's hidden returned
value can still be reached through loan traversal, exactly like a virtual
mutable loan.
Path elements distinguish loan traversal $arrow.b$ from virtual-bottom traversal
$arrow.b_"bot"$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $Omega[x] = v quad #jreadty($v$, $Pi$, $v'$)$,
      $#jread($Omega$, $(x, Pi)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($v$, $#pempty$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avbox($v$))$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_c$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualMutableLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FakeMutableLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avfml($alpha^?$, $v$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DeadMutableLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avdml($alpha^?$, $v$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualBottom],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avsl($ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $#jreadty($v_f$, $Pi$, $v'$)$,
      $#jreadty($(#avcons(ov($v$)))$, $.f :: Pi$, $v'$)$,
    ) $,
  ),
  caption: [#llbca path read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1em,
    $ #nrule(
      name: [Write-Base],
      $Omega[x] = v$,
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwrite($Omega$, $(x, Pi)$, $v_n$, $Omega[x := v']$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#pempty$, $v_n$, $v_n$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avbox($v$))$, $* :: Pi$, $v_n$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_n$, $v'_"cur"$)$,
      $#jwritety(
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_"cur"$))$,
        $* :: Pi$, $v_n$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v'_"cur"$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety(
        $(#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$))$,
        $#ploan :: Pi$, $v_n$,
        $#avvml($alpha^?_0$, $alpha^?$, $v'$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FakeMutableLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avfml($alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_n$, $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-DeadMutableLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avdml($alpha^?$, $v$))$, $#ploan :: Pi$, $v_n$,
        $#avdml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v_n$, $#avbot($v'$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avsl($ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_n$, $#avsl($ell$, $alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avrl($ell$, $v$))$, $#ploan :: Pi$, $v_n$, $#avrl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#ov($v$))$, $.i :: Pi$, $v_n$, $(v_0, ..., v', ..., v_m)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldCons],
      $#jwritety($v_f$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#avcons(ov($v$))$, $.f :: Pi$, $v_n$, $#avcons($v_0, ..., v', ..., v_m$)$)$,
    ) $,
  ),
  caption: [#llbca path write rules],
)

= Place Evaluation

In #llbca, similarly to LLBC, when dereferencing shared borrows we might have
to jump to a shared loan elsewhere in the environment. For this reason, the
judgement that evaluates projections over a value is additionally
parameterized by an environment and a path prefix:
$#jplaceval($Gamma$, $Omega$, $pi$, $v$, $P$, $k$, $w$, $pi'$)$. Place
evaluation through values remains value-valued: it never produces a
read-only BC-type view. The top-level `Place-Base` rule reads the starting
variable from $Omega$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = v
        quad #jplaceval($Gamma$, $Omega$, $(x, [])$, $v$, $P$, $k$, $w$, $pi$)$,
      $#jplaceg($Gamma$, $Omega$, $(x, P)$, $k$, $w$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $v$, $#pempty$, $k$, $v$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#tbox($v$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $k in {#kmut, #kimmut, #knoshrderef}$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v_c$, $P$,
        $#kderef($gamma$)$, $v'$, $pi'$)$,
      $Gamma tack.r gamma <= alpha_0$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: P$, $#kderef($gamma$)$, $v'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $alpha^? != emptyset
        quad k = #kimmut
        quad or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= alpha_0)$,
      $#jread($Omega$, $pi_l$, $#avsl($ell$, $beta^?$, $v_l$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$,
        $v_l$, $P_b pconcat P'$, $k$, $v'$, $pi''$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))$,
        $* :: P'$, $k$, $v'$, $pi''$)$,
    ) $),
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != kmut
        quad #jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
          $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avsl($ell$, $alpha^?$, $v$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualMutableLoan],
      $k = #kimmut or (exists beta, k = #kderef($beta$))$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-FakeMutableLoan],
      $k = #kimmut or (exists beta, k = #kderef($beta$))$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avfml($alpha^?$, $v$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbot($v$, $tau$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.i]$,
        $v_i$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#ov($v_i$))$,
        $.i :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.f]$,
        $v_f$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#tcons($#ov($v_f$)$))$,
        $.f :: P$, $k$, $v'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca place evaluation rules],
)

`PlaceProj-Deref-SharedBorrow` looks up the matching shared loan by $ell$
anywhere in $Omega$ (at some path $pi_l$, disjoint from the borrow's own
path), then continues evaluation through the loan's hidden value, composing
the stored projection $P_b$ (recorded in the shared borrow) with the further
projection $P'$. Its capability check compares directly against the shared
borrow's own stored initial lifetime $alpha_0$, exactly like
`PlaceProj-Deref-MutableBorrow-DerefCapa`.

== Conversion from #llbca to BC

#let jtobc(v, t) = $tack.r #v arrow.squiggly #t$

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToBc-Literal],
      $$,
      $#jtobc($v_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Tuple],
      $forall i. quad #jtobc($v_i$, $tau_i$)$,
      $#jtobc($(#ov($v_i$))$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan],
      $$,
      $#jtobc(
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#tmutl($alpha$, $#platest($tau_f$, $tau_s$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadMutLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc(
        $#avdml($alpha^?$, $v$)$,
        $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_c$, $tau_c$)$,
      $#jtobc(
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadMutBorrow],
      $#jtobc($v_c$, $tau_c$)$,
      $#jtobc($#avdmb($tau_p$, $v_c$)$,
        $#tmutb($emptyset$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-VirtualMutLoan],
      $#jtobc(
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$,
        $#tmutl($alpha^?$, $#platest($tau_f$, $tau_s$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-FakeMutableLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc(
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avsl($ell$, $alpha^?$, $v$)$,
        $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc(
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadSharedBorrow],
      $$,
      $#jtobc($#avdsb($tau$)$,
        $#tshrb($emptyset$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-ReservedLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avrl($ell$, $v$)$, $#tresl($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-ReservedBorrow],
      $$,
      $#jtobc($#avrb($ell$)$, $#tresb($ell$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Box],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avbox($v$)$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Cons],
      $forall i. quad #jtobc($v_i$, $tau_i$)$,
      $#jtobc($#avcons($#ov($v_i$)$)$, $#tcons($#ov($tau_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Bottom],
      $$,
      $#jtobc($#avbot($v^?$, $tau$)$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [Conversion from $"LLBC"^alpha$ to BC],
)

The conversion of an environment is defined as the conversion of its values, ignoring the anonymous variables (that should always be subtype of $bot$).

== Compatibility and typing

=== Basic
*Definition (compatibility between #llbca values):*\
$Gamma tack.r v ~ v' := exists tau thin tau', #jtobc($v$, $tau$) and #jtobc($v'$, $tau'$) and #jcompat($tau$, $tau'$)$.

*Definition (compatibility between an #llbca value and a BC type):*\
$v ~ tau := exists tau', #jtobc($v$, $tau'$) and #jcompat($tau'$, $tau$)$.

*Definition ((sub-)typing of an #llbca value as a BC type):*\
The judgement is derived from environment-free value subtyping:
$
  #jtypev($Gamma$, $v$, $tau$)
  &::= exists v',
    #jsubv($Gamma$, $#loansOf($v$)$, $v$, $v'$)
    and #jtobc($v'$, $tau$).
$

*Definition (forgettable #llbca value):*\
The structural judgement
$#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$)$ mirrors BC
forgettability. The optional lifetime is the most recent mutable-borrow
lifetime and `inside` records whether the current position is inside a mutable
borrow. It has no environment parameter and performs no loan lookup.

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#jshared_type($Gamma$, $v$, $tau$)$ is defined directly.
Live mutable/shared borrows use their stored initial lifetime/type views;
dead mutable/shared borrows retain no lifetime and use only their remaining
current data; no rule looks up a matching loan.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Literal],
      $vty(v_"lit") = tau_"lit"$,
      $#jshared_type($Gamma$, $v_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#jcompat($tau_p$, $tau'_p$)
        quad #jshared_type($Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type($Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $#jcompat($tau_p$, $tau'_p$)
        quad #jshared_type($Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type($Gamma$,
        $#avdmb($tau_p$, $v_c$)$,
        $#tmutb($emptyset$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha_0 >= beta^?
        quad Gamma tack.r tau_0 ssubtype tau'$,
      $#jshared_type($Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $#jcompat($tau$, $tau'$)$,
      $#jshared_type($Gamma$,
        $#avdsb($tau$)$,
        $#tshrb($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha_0 <= beta^?
        quad tau_"&" in tau_f :: tau_s
        quad Gamma tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableLoan],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$,
        $#avdml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha^?_0 <= beta^?
        quad tau_"&" in tau_f :: tau_s
        quad Gamma tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha_0$)
        quad tau_"&" in tau_f :: tau_s
        quad Gamma tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableLoan-Left],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$,
        $#avdml($alpha^?$, $v$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $Gamma tack.r alpha^? >= beta^?
        quad #jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $#avsl($ell$, $alpha^?$, $v$)$,
        $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $#avbox($v$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad #jshared_type($Gamma$, $v_i$, $tau'_i$)$,
      $#jshared_type($Gamma$,
        $(#ov($v_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($tau$, $tau_b$)$,
      $#jshared_type($Gamma$, $#avbot($v^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $#avbot($v$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $v ~ tau_b$,
      $#jshared_type($Gamma$, $v$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $#avsl($ell$, $alpha^?$, $v$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jshared_type($Gamma$, $v$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $v ~ #tshrb($alpha^?$, $tau$)$,
      $#jshared_type($Gamma$, $v$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $forall i. quad #jshared_type($Gamma$, $v_i$, $tau'_i$)$,
      $#jshared_type($Gamma$,
        $#avcons($#ov($v_i$)$)$, $#tcons($#ov($tau'_i$)$)$)$,
    ) $,
    ),
    caption: figure.caption(
      position: top,
      [Shared subtyping from #llbca values to BC types],
    ),
  )
]

=== Almost-equal shared subtyping of BC types

The almost-equal shared subtyping judgement
$#jeqssubtype($Gamma$, $tau$, $tau'$)$ is an auxiliary relation used by the
#llbca proofs. Although it relates BC types, it is not part of BC: it records
how the shared component of an #llbca mutable loan may evolve.

The types are equal except that shared loans not protected by a shared borrow
may have a longer lifetime in $tau'$, or new exposed shared loans may be added
on the right. The relation is directed: it permits those transformations but
not their reverses. Shared borrows are opaque, so their lifetime and complete
inner type can only be related by reflexivity.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EqSharedSubtype-Refl],
      $$,
      $#jeqssubtype($Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-MutableBorrow],
      $#jeqssubtype($Gamma$, $tau_c$, $tau'_c$)$,
      $#jeqssubtype($Gamma$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-MutableLoan],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$,
        $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$,
        $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan-Right],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Box],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Tuple],
      $forall i. quad #jeqssubtype($Gamma$, $tau_i$, $tau'_i$)$,
      $#jeqssubtype($Gamma$,
        $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Bot],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Adt],
      $forall j. quad Gamma tack.r tau_j equiv tau'_j$,
      $#jeqssubtype($Gamma$,
        $#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau'$)$]$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Cons],
      $forall i. quad #jeqssubtype($Gamma$, $tau_i$, $tau'_i$)$,
      $#jeqssubtype($Gamma$,
        $#tcons($#ov($tau_i$)$)$,
        $#tcons($#ov($tau'_i$)$)$)$,
    ) $,
  ),
  caption: [Almost-equal shared subtyping rules],
)

The relation is transitive. It is also included in regular subtyping in the
forward direction and in shared subtyping in the reverse direction:
$
  #jeqssubtype($Gamma$, $tau$, $tau'$)
  ==> (Gamma tack.r tau <= tau')
  quad "and" quad
  (Gamma tack.r tau' ssubtype tau).
$
The reverse shared-subtyping property preserves an older shared observation
when the shared component of an #llbca value evolves (for instance, a mutable loan).

=== Subtyping of #llbca values

#todo["subtyping" is not the proper word]

The value relation is parameterized by a lifetime context and a set of loan
identifiers that we use to express the freshness of the loan identifiers we introduce.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jsubv($Gamma$, $Lambda$, $v$, $v$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Gamma tack.r tau_p >= tau'_p
        quad #jsubv($Gamma$, $Lambda$, $v_c$, $v'_c$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#avmb($ell$, $alpha_0$, $beta^?$, $tau'_p$, $v'_c$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $Gamma tack.r tau_p >= tau'_p
        quad #jsubv($Gamma$, $Lambda$, $v_c$, $v'_c$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avdmb($tau_p$, $v_c$)$,
        $#avdmb($tau'_p$, $v'_c$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Gamma tack.r tau ssubtype tau'$,
      $#jsubv($Gamma$, $Lambda$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $Gamma tack.r tau ssubtype tau'$,
      $#jsubv($Gamma$, $Lambda$,
        $#avdsb($tau$)$,
        $#avdsb($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#psubtype_sequence($Gamma$, $tau_f$, $tau'_s$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#avml($ell$, $alpha_0$, $beta$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-DeadMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avdml($alpha^?$, $v$)$,
        $#avdml($beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#psubtype_sequence($Gamma."kill"(beta^? )$, $tau_f$, $tau'_s$)$,
      $#jtypev($Gamma."kill"(beta^? )$, $v'$, $tau_f$)
        quad #jforgetv($Gamma$, $alpha^?_0$, $#kw("true")$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$,
        $#avvml($alpha^?_0$, $beta^?$, $v'$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avfml($alpha^?$, $v$)$,
        $#avfml($beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avfml($alpha^?$, $v$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avsl($ell$, $alpha^?$, $v$)$,
        $#avsl($ell$, $beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#tbox($v$)$, $#tbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad #jsubv($Gamma$,
        $Lambda union loansOf({ v'_j | j < i })$, $v_i$, $v'_i$)$,
      $#jsubv($Gamma$, $Lambda$,
        $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v'$)$,
      $v' ~ tau_b$,
      $#jsubv($Gamma$, $Lambda$, $v$,
        $#avbot($#psome($v'$)$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v'$)$,
      $v' ~ #tmutb($emptyset$, $tau_p$, $tau_c$)$,
      $#jsubv($Gamma$, $Lambda$, $v$,
        $#avdmb($tau_p$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v'$)$,
      $v' ~ #tshrb($emptyset$, $tau$)$,
      $#jsubv($Gamma$, $Lambda$, $v$,
        $#avdsb($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($tau$, $tau_b$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Same-Value],
      $#jcompat($tau$, $tau_b$)
        quad #jtobc($v$, $tau_v$)
        quad #jcompat($tau_v$, $tau_b$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($v$)$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      $#jcompat($tau$, $tau'$)$,
      $#jsubv($Gamma$, $Lambda$, $v$, $w$)$,
      $#jforgetv($Gamma$, $emptyset$, $#kw("false")$, $w$)$,
      $w ~ tau'$,
      $#jsubv($Gamma$, $Lambda$,
        $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($w$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-DeadMutableLoan-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avdml($alpha^?$, $v$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#avsl($ell$, $alpha^?$, $v$)$, $v'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      $Gamma tack.r alpha^?$,
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("true")$, $v'$)$,
      $#jtypev($Gamma."kill"(alpha^? )$, $v'$, $tau_f$)$,
      $#psubtype_sequence($Gamma."kill"(alpha^? )$, $tau_f$, $tau_s$)$,
      $#jsubv($Gamma$, $Lambda$, $v$,
        $#avvml($alpha^?$, $alpha^?$, $v'$, $tau_f$, $tau_s$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Right],
      $#jsubv($Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$, $v$,
        $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Lambda$,
      $#jsubv($Gamma$, $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Lambda$, $v$,
        $#avsl($ell$, $alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad #jsubv($Gamma$,
        $Lambda union loansOf({ v'_j | j < i })$, $v_i$, $v'_i$)$,
      $#jsubv($Gamma$, $Lambda$,
        $#tcons($#ov($v_i$)$)$, $#tcons($#ov($v'_i$)$)$)$,
    ) $,
  ),
  caption: [#llbca subtyping rules],
  )
]

The initial fields $alpha_0$ (mutable loan/borrow) and $tau_0$ (shared
borrow) are immutable under ordinary subtyping, as is the VML's fixed
lifetime $alpha^?_0$. Dead mutable and shared borrows retain no lifetime
field at all, so there is nothing initial left to keep fixed. Current borrow
lifetimes are contravariant, current loan lifetimes are covariant, promise
types are contravariant, and future-view sequences grow by prefix extension.
Ending a lifetime is not encoded by changing constructors through these
rules; the dedicated ending phase introduces dead values.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v_i$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $(#ov($v_i$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Cons],
      $forall i. quad #jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v_i$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avcons($#ov($v_i$)$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jtypev($Gamma."kill"(beta^?)$, $v_c$, $tau_p$)
        quad #jforgetv($Gamma$, $beta^?$, $#kw("true")$, $v_c$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_p$, $v_c$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jtypev($Gamma$, $v_c$, $tau_p$)
        quad #jforgetv($Gamma$, $emptyset$, $#kw("true")$, $v_c$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avdmb($tau_p$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avml($ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avdml($beta^?$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#jforgetbc($Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$)
        quad #jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avvml($beta^?_0$, $beta^?$, $v$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avfml($beta^?$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avsl($ell$, $beta^?$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avsb($ell$, $P$, $beta_0$, $tau_0$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avdsb($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $#kw("inside")$,
        $#avbot($v^?$, $tau$)$)$,
    ) $,
  ),
  caption: [#llbca forgettability rules],
)

`Forgettable-MutableBorrow` is the structural counterpart of the canonical BC
rule.

#info[
The relation satisfies the following generalized transitivity property:
$
  #jsubv($Gamma$, $Lambda$, $v$, $v'$)
  and #jsubv($Gamma$, $Lambda'$, $v'$, $v''$)
  and #loansOf($v$) subset.eq Lambda
  and Lambda subset.eq Lambda'
  and #loansOf($v'$) subset.eq Lambda'
  ==> #jsubv($Gamma$, $Lambda$, $v$, $v''$).
$
]

=== Sanity-check theorems

In the statements below, $Gamma$ and every displayed value, BC type, optional
lifetime, path, and loan set are well formed. Every existential witness is
required to be well formed in the stated result context. Write $x."kill"(Alpha)$
for the structural lifetime-ending map on a BC type or #llbca value; this is a
meta-level map used by these sanity statements and does not change the
reorganization rules below.

Write $#kw("SubtypingInvariant") (Gamma, v)$ for the recursive obligations
needed to retarget $v$: every mutable loan satisfies
`subtypeSequence` for its stored future views; every VML satisfies its
subtype-sequence, hidden-value typing, and forgettability contracts; and
retained virtual-bottom payloads are forgettable with the current track.

*Theorem (subtyping transport to BC).*
$
  #kw("LftCtxWf") (Gamma)
  quad
  #jtobc($v$, $tau$)
  quad Gamma tack.r tau subtype tau'
  quad Gamma tack.r tau'
  quad #kw("SubtypingInvariant") (Gamma, v)
$
implies that there exists $v'$ such that
$
  #jsubv($Gamma$, $#loansOf($v$)$, $v$, $v'$)
  quad #jtobc($v'$, $tau'$).
$
Here $Gamma tack.r tau'$ is *Definition (all live)* from the BC reference:
every lifetime used by $tau'$ is live in $Gamma$; an absent optional lifetime
is allowed, and lifetimes inside bottom annotations are ignored.
`LftCtxWf(Γ)` is *Definition (well-formed lifetime context)* from the
LLBCα-to-BC invariant: liveness is closed along lifetime constraints.

*Theorem (shared subtyping composition with BC).* No general well-formedness
side condition on $v$ or $tau'$ is required, but the current BC view of $v$
must be compatible with the intermediate type. This premise is necessary
because a shared borrow's stored initial view may differ from its current
`toBC` type.
$
  #jshared_type($Gamma$, $v$, $tau$)
  quad v ~ tau
  quad Gamma tack.r tau ssubtype tau'
  arrow.r.double #jshared_type($Gamma$, $v$, $tau'$).
$
The conclusion intentionally refers to $v$, not to an unbound $v'$.

*Theorem (subtyping preservation under ending).*
$
  #pisendlftgroup($Gamma$, $Alpha$)
  quad #jtypev($Gamma$, $v$, $tau$)
  arrow.r.double
  #jtypev($Gamma."kill"(Alpha)$,
    $v."kill"(Alpha)$, $tau."kill"(Alpha)$).
$

*Theorem (shared-subtyping preservation under ending).*
$
  #pisendlftgroup($Gamma$, $Alpha$)
  quad #jshared_type($Gamma$, $v$, $tau$)
  arrow.r.double
  #jshared_type($Gamma."kill"(Alpha)$,
    $v."kill"(Alpha)$, $tau."kill"(Alpha)$).
$

*Theorem (forgettability transport from BC typing).* One direction of the
forgettability equivalence: if $v$ has a forgettable BC type, then $v$ is
#llbca forgettable.
$
  #kw("LftCtxWf") (Gamma)
  quad Gamma tack.r tau
  quad
  #jtypev($Gamma$, $v$, $tau$)
  quad #jforgetbc($Gamma$, $alpha^?$, $#kw("inside")$, $tau$)
  arrow.r.double
  #jforgetv($Gamma$, $alpha^?$, $#kw("inside")$, $v$).
$

The proof transports forgettability backwards through the #llbca subtyping
derivation contained in the typing premise. At a `DML`, `ToBc-DeadMutLoan`
preserves the tracked optional lifetime, so BC `Forgettable-MutableLoan`
supplies the same `inside = true` or `dead(β^?)` gate as
`Forgettable-DeadMutableLoan`.

*Theorem (`EqSharedSubtype` ending preservation).*
If
$
  #pisendlftgroup($Gamma$, $Alpha$)
  quad #jeqssubtype($Gamma$, $tau$, $tau'$),
$
then
$
  #jeqssubtype($Gamma."kill"(Alpha)$,
    $tau."kill"(Alpha)$, $tau'."kill"(Alpha)$).
$

*Theorem (`subtypeSequence` prefix extension).* If
$#psubtype_sequence($Gamma$, $tau_f$, $tau'_s$)$ and
$#pprefix($tau_s$, $tau'_s$)$, then the latest view of the shorter sequence is
a subtype of the latest view of the longer sequence:
$
  Gamma tack.r #platest($tau_f$, $tau_s$)
    subtype #platest($tau_f$, $tau'_s$).
$

*Theorem (`subtypeSequence` base-to-latest).* If
$#psubtype_sequence($Gamma$, $tau_f$, $tau_s$)$, then
$
  Gamma tack.r tau_f subtype #platest($tau_f$, $tau_s$).
$

== Copy

There is no separate #llbca `Copyable` predicate. It was redundant and mixed
BC types with #llbca values. A value is copyable exactly when the `Copy`
judgement below has a result. In particular, `Copy-SharedBorrow` requires a
concrete current lifetime, so an ended shared borrow is not copyable.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jacopy($Gamma$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $Gamma tack.r tau_0 ssubtype tau'
        quad Gamma tack.r alpha_0 >= beta$,
      $#jacopy($Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha$, $tau$)$,
        $#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jacopy($Gamma$, $v_i$, $v'_i$)$,
      $#jacopy($Gamma$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($Gamma$, $v$, $v'$)$,
      $#jacopy($Gamma$, $#avsl($ell$, $alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($Gamma$, $v$, $v'$)$,
      $#jacopy($Gamma$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FakeMutableLoan-Skip],
      $#jacopy($Gamma$, $v$, $v'$)$,
      $#jacopy($Gamma$, $#avfml($alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($Gamma$, $v$, $v'$)$,
      $#jacopy($Gamma$, $#avbot($v$, $tau$)$, $v'$)$,
    ) $,
  ),
  caption: [#llbca copy rules],
)

== Moveable and Assignable

A type is *moveable* (i.e., we can evaluate $#move tau$) if all loans appear behind a pointer indirection (a borrow _or_ a box).

A type is *assignable* (i.e., can be overwritten) if all loans appear behind a borrow (a box is not enough). This is stronger than moveable because overwriting a box entails dropping it, which would require ending any loan inside.

*Definition ($#box[#raw("is_loan")]$):*
$
&#pisloan($#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) = #kw("true") \
&#pisloan($#avdml($alpha^?$, $v$)$) = #kw("true") \
&#pisloan($#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$) = #kw("true") \
&#pisloan($#avfml($alpha^?$, $v$)$) = #kw("true") \
&#pisloan($#avsl($ell$, $alpha^?$, $v$)$) = #kw("true") \
&#pisloan($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_borrow")]$):*
$
&#pisborrow($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$) = #kw("true") \
&#pisborrow($#avdmb($tau_p$, $v_c$)$) = #kw("true") \
&#pisborrow(
  $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) = #kw("true") \
&#pisborrow($#avdsb($tau$)$) = #kw("true") \
&#pisborrow($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_box")]$):*
$
&#pisbox($#tbox($tau$)$) = #kw("true") \
&#pisbox($\_$) = #kw("false")
$

*Definition (moveable):*
$
&#pmoveable($tau_"lit"$) = #kw("true") \
&#pmoveable($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$) = #kw("true") \
&#pmoveable($#avdmb($tau_p$, $v_c$)$) = #kw("true") \
&#pmoveable(
  $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) = #kw("true") \
&#pmoveable($#avdsb($tau$)$) = #kw("true") \
&#pmoveable($#tbox($tau$)$) = #kw("true") \
&#pmoveable($#avbot($v^?$, $tau$)$) = #kw("true") \
&#pmoveable($(tau_1, tau_2)$) = #pmoveable($tau_1$) and #pmoveable($tau_2$) \
&#pmoveable($#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) = #kw("false") \
&#pmoveable($#avdml($alpha^?$, $v$)$) = #kw("false") \
&#pmoveable($#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$) = #kw("false") \
&#pmoveable($#avfml($alpha^?$, $v$)$) = #kw("false") \
&#pmoveable($#avsl($ell$, $alpha^?$, $v$)$) = #kw("false")
$

*Definition (assignable):*
$
&#passignable($tau_"lit"$) = #kw("true") \
&#passignable($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$) = #kw("true") \
&#passignable($#avdmb($tau_p$, $v_c$)$) = #kw("true") \
&#passignable(
  $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) = #kw("true") \
&#passignable($#avdsb($tau$)$) = #kw("true") \
&#passignable($#avbot($v^?$, $tau$)$) = #kw("true") \
&#passignable($(tau_1, tau_2)$) = #passignable($tau_1$) and #passignable($tau_2$) \
&#passignable($#tbox($tau$)$) = #passignable($tau$) \
&#passignable($#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) = #kw("false") \
&#passignable($#avdml($alpha^?$, $v$)$) = #kw("false") \
&#passignable($#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$) = #kw("false") \
&#passignable($#avfml($alpha^?$, $v$)$) = #kw("false") \
&#passignable($#avsl($ell$, $alpha^?$, $v$)$) = #kw("false")
$

== Operand evaluation rules

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $pi$)
        quad #pmoveable($v$)$,
      $#jtobc($v$, $tau_v$) quad #jcompat($tau_v$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $v$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $pi$)
        quad #jacopy($Gamma$, $v$, $v'$)$,
      $#jsubv($Gamma$, $#loansOf($Omega$)$, $v'$, $v_c$)$,
      $#jeval($Gamma$, $Omega$, $#ecopy($p$)$, $v_"c"$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Gamma$, $Omega$, $l i t$, $v_(l i t)$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $Omega = Omega_0$,
      $forall i. quad #jeval($Gamma$, $Omega_(i-1)$, $o p_i$, $v_i$, $Omega'_i$) and Omega_i = \_ -> v_i, Omega'_i$,
      $Omega_n = \_ -> v_n, ..., \_ -> v_1, Omega'$,
      $#jeval($Gamma$, $Omega$, $C(o p_1, ..., o p_n)$,
        $#avcons($v_1, ..., v_n$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $Omega = Omega_0$,
      $forall i. quad #jeval($Gamma$, $Omega_(i-1)$, $o p_i$, $v_i$, $Omega'_i$) and Omega_i = \_ -> v_i, Omega'_i$,
      $Omega_n = \_ -> v_n, ..., \_ -> v_1, Omega'$,
      $#jeval($Gamma$, $Omega$, $(o p_1, ..., o p_n)$, $(v_1, ..., v_n)$, $Omega'$)$,
    ) $),
  ),
  caption: [#llbca operand evaluation rules],
) <fig-operand-eval>

#info[For the tuple and constructor evaluation, we need to temporarily push the intermediate values into anonymous variables as evaluating the operand afterwards may need to access some of their shared loans. Note however that this should leave the values unchanged: we forbid creating new loans through borrow indirections.]

== Rvalues

Below, by $ell$ fresh we mean that $ell$ does not occur in $Omega$. Borrow
creation always uses concrete, non-empty lifetimes; optional empty lifetimes
are introduced only by ending.

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_c$, $pi$)$,
      $#jtobc($v_c$, $tau_c$)
        quad #jcompat($tau_p$, $tau_c$)
        quad Gamma tack.r tau_p$,
      $Gamma tack.r beta
        quad Gamma tack.r alpha >= beta
        quad ell in.not Omega$,
      $#jwrite($Omega$, $pi$,
        $#avml($ell$, $alpha$, $alpha$, $tau_p$, $[]$)$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$,
        $#avmb($ell$, $alpha$, $beta$, $tau_p$, $v_c$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jsubv($Gamma$, $#loansOf($Omega$)$, $v$, $v_l$)
        quad #jshared_type($Gamma$, $v_l$, $tau_c$)$,
      $Gamma tack.r v_l quad Gamma tack.r tau_c$,
      $ell in.not Omega quad ell in.not v_l$,
      $#jwrite($Omega$, $pi$, $#avsl($ell$, $alpha$, $v_l$)$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$,
        $#avsb($ell$, $#pempty$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha$, $tau$)$,
        $pi_b$)$,
      $#jplacetyg($Gamma$, $tau_0$, $P$, $#kderef($beta$)$, $tau_c$, $Pi$)$,
      $Gamma tack.r alpha_0 >= beta
        quad Gamma tack.r tau_c ssubtype tau'_c$,
      $#jeval($Gamma$, $Omega$, $#ebrw($(p pconcat (* :: P))$)$,
        $#avsb($ell$, $(P_b pconcat P)$,
          $beta$, $tau'_c$, $beta$, $tau'_c$)$,
        $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avsl($ell$, $alpha$, $v_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($Gamma$, $v$, $tau_c$)
        quad Gamma tack.r tau_c$,
      $#jeval($Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$,
        $#avsb($ell$, $P$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #jtobc($v$, $sans("bool")$)$,
      $#jeval($Gamma$, $Omega$, $!o p$, $#vboolneg($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #jtobc($v_1$, $sans("u32")$)$,
      $#jeval($Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #jtobc($v_2$, $sans("u32")$)$,
      $#jeval($Gamma$, $Omega$, $o p_1 + o p_2$,
        $#vu32add($v_1$, $v_2$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($Gamma$, $Omega$, $o p$, $v$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#enew($o p$)$,
        $#avbox($v$)$, $Omega'$)$,
    ) $,
    $... #text("(remaining unops, binops, etc.)")$
  ),
  caption: [#llbca rvalue evaluation rules],
)

== Assignment

At the difference of BC, we move the value that would be overwritten to an anonymous value. The
rvalue and destination values must be compatible.

#figure(
  $ #nrule(
    name: [Eval-Assign],
    $#jeval($Gamma$, $Omega$, $r v$, $v_"rv"$, $Omega_1$)
      quad #jplaceg($Gamma$, $Omega_1$, $p$, $#kmut$,
        $v_"dest"$, $pi_"dest"$)$,
    $#passignable($v_"dest"$)
      quad #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v_"dest"$)
      quad #jtobc($v_"dest"$, $tau_"dest"$)
      quad #jforgetbc(
        $Gamma$, $emptyset$, $#kw("false")$, $tau_"dest"$)
      quad Gamma tack.r v_"rv" ~ v_"dest"$,
    $#jwrite($Omega_1$, $pi_"dest"$, $v_"rv"$, $Omega_2$)$,
    $Omega' = \_ -> v_"dest", Omega_2$,
    $Gamma, Omega tack.r #eassign($p$, $r v$) arrow.b.double Gamma, Omega'$,
  ) $,
  caption: [Assignment rule],
)

== Reorganizations

The predicate $#pnolft($Alpha$, $tau$)$ checks recursively that no BC loan or
borrow in $tau$ carries a lifetime from $Alpha$:

$
  #pnolft($Alpha$, $tau_"lit"$) &::= top \
  #pnolft($Alpha$, $(tau_0, tau_1)$)
    &::= #pnolft($Alpha$, $tau_0$) and #pnolft($Alpha$, $tau_1$) \
  #pnolft($Alpha$, $#tbox($tau$)$) &::= #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$)
    &::= alpha in.not Alpha
      and #pnolft($Alpha$, $tau_p$) and #pnolft($Alpha$, $tau_c$) \
  #pnolft($Alpha$, $#tshrb($alpha$, $tau$)$)
    &::= alpha in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tmutl($alpha$, $tau$)$)
    &::= alpha in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tshrl($alpha$, $tau$)$)
    &::= alpha in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tbot($tau$)$) &::= top.
$

The value predicate is analogous. It checks every lifetime field carried by
an #llbca loan or borrow and recurses through nested #llbca values. BC-type
fields are intentionally ignored here: they are cleaned by the subsequent
lifetime-ending judgement.

$
  #pnolft($Alpha$, $v_"lit"$) &::= top \
  #pnolft($Alpha$, $x$) &::= top \
  #pnolft($Alpha$, $(#ov($v_i$))$)
    &::= forall i, #pnolft($Alpha$, $v_i$) \
  #pnolft($Alpha$,
      $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= alpha_0 in.not Alpha and alpha in.not Alpha \
  #pnolft($Alpha$,
      $#avdml($alpha^?$, $v$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$)
    &::= alpha_0 in.not Alpha and alpha^? in.not Alpha
      and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avdmb($tau_p$, $v$)$)
    &::= #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$)
    &::= alpha^?_0 in.not Alpha and alpha^? in.not Alpha
      and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avfml($alpha^?$, $v$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avsl($ell$, $alpha^?$, $v$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= alpha_0 in.not Alpha and alpha^? in.not Alpha \
  #pnolft($Alpha$, $#avdsb($tau$)$) &::= top \
  #pnolft($Alpha$, $#avbox($v$)$) &::= #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pnolft($Alpha$, $v_f$) \
  #pnolft($Alpha$, $#avrl($ell$, $v$)$) &::= #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avrb($ell$)$) &::= top \
  #pnolft($Alpha$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pnolft($Alpha$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #pnolft($Alpha$, $v$).
$

For environments:
$
  #pnolft($Alpha$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #pnolft($Alpha$, $v$).
$

The BC lifetime-ending judgement from `doc/BC/11-reorganization.typ` is
lifted structurally to #llbca values. We overload the notation
$#jend($Alpha$, $v$, $v'$)$ for this value judgement. The purpose of this
judgement is, after we ended all borrows and loans for a given lifetime group,
to eliminate the occurrences remaining in their _types_. This judgement
leaves the concrete values unmodified.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-Literal],
      $$,
      $#jend($Alpha$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Symbolic],
      $$,
      $#jend($Alpha$, $x$, $x$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Tuple],
      $forall i. quad #jend($Alpha$, $v_i$, $v'_i$)$,
      $#jend($Alpha$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [EndValue-MutLoan],
      $#jend($Alpha$, $tau_f$, $tau'_f$)
        quad forall i. #jend($Alpha$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($Alpha$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadMutLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avdml($alpha^?$, $v$)$,
        $#avdml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($Alpha$, $tau_p$, $tau'_p$)
        quad #jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau'_p$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadMutBorrow],
      $#jend($Alpha$, $tau_p$, $tau'_p$)
        quad #jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avdmb($tau_p$, $v$)$,
        $#avdmb($tau'_p$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-VirtualMutLoan],
      $#jend($Alpha$, $v$, $v'$)
        quad #jend($Alpha$, $tau_f$, $tau'_f$)
        quad forall i. #jend($Alpha$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($Alpha$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avvml($alpha^?_0$, $alpha^?$, $v'$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-FakeMutableLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avfml($alpha^?$, $v$)$,
        $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avsl($ell$, $alpha^?$, $v$)$,
        $#avsl($ell$, $alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedBorrow],
      $#jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow],
      $#jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$,
        $#avdsb($tau$)$,
        $#avdsb($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Box],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avbox($v$)$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Constructor],
      $forall f. quad #jend($Alpha$, $v_f$, $v'_f$)$,
      $#jend($Alpha$, $#avcons($(#ov($v_f$))$)$,
        $#avcons($(#ov($v'_f$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-ReservedLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avrl($ell$, $v$)$, $#avrl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-ReservedBorrow],
      $$,
      $#jend($Alpha$, $#avrb($ell$)$, $#avrb($ell$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-None],
      $$,
      $#jend($Alpha$, $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-Some],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($v'$)$, $tau$)$)$,
    ) $,
  ),
  caption: [#llbca lifetime-ending rules],
)

Existing bottom annotations are left unchanged. Because
$#pnolft($Alpha$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation.

*Definition ($#box[#raw("all_endable")]$):*
$#pallendable($Gamma$, $Alpha$, $Omega$)$ requires every mutable borrow whose
current lifetime is already empty or belongs to $Alpha$ to be forgettable
after killing $Alpha$:
$
#pallendable($Gamma$, $Alpha$, $Omega$) &::= \
&forall pi thin ell thin alpha_0 thin alpha^? thin tau_p thin v_c,
  #jread($Omega$, $pi$,
    $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
  arrow.r.double \
&(alpha^? = emptyset or alpha^? in Alpha) arrow.r.double \
&#jforgetv(
  $#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$,
  $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
$

The main reorganization rules are:

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($Gamma$, $Omega$, $Gamma_1$, $Omega_1$)
        quad #jreorg($Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($Gamma$, $Omega$, $Omega'$)$,
      $forall (b, v) in Omega', thin Gamma tack.r v$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pisendlftgroup($Gamma$, $Alpha$)$,
      $#pallendable($Gamma$, $Alpha$, $Omega$)$,
      $#jreorgend(
        $#lkill($Gamma$, $Alpha$)$,
        $Alpha$, $Omega$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)
        without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
      $#jreorg($Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    ),
    caption: [#llbca reorganization rules],
  )
]

The auxiliary judgement
$#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$ ends individual loans and
borrows for $Alpha$. Its rules do not impose a global order; an existence proof
may choose any sequence that reaches an environment satisfying
$#pnolft($Alpha$, $Omega'$)$.

The surviving fixed lifetime used by the keep-loan rule is:
$
  #pretgtfixed($Gamma$, $alpha_"&"$, $alpha$, $gamma$)
  &::= ((Gamma tack.r alpha_"&") and gamma = alpha_"&") \
  &quad or ((Gamma tack.r #ldead($alpha_"&"$)) and gamma = alpha).
$

`ReorgEnd-MutBorrow-KeepLoan` and `ReorgEnd-MutBorrow-KillLoan` use
ending-aware typing for the value returned to the matching loan's future type.
The stored promise of the mutable borrow is not used to type the returned
value: it is a ghost annotation that may contain lifetimes ended out of order.
It remains part of the erased BC borrow type used to choose a compatible
bottom annotation.

$
  #pending_has_type($Gamma$, $Alpha$, $v$, $tau$)
  &::= exists tau_v tau'_v tau',
    #jtobc($v$, $tau_v$)
    and #jend($Alpha$, $tau_v$, $tau'_v$)
    and #jend($Alpha$, $tau$, $tau'$)
    and Gamma tack.r tau'_v subtype tau'.
$
The value-subtyping and shared-view premises remain explicit in the
rules below. KillLoan and VML also state their exact common future endpoint
directly rather than hiding it in a retargeting package.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 1,
      row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-Refl],
      $$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-Trans],
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega_1$)
        quad #jreorgend($Gamma$, $Alpha$, $Omega_1$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow],
      $#jread($Omega$, $pi$,
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jtobc(
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
          $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      $#jread($Omega$, $pi_l$, $#avsl($ell$, $alpha^?_l$, $v$)$)$,
      $#jread($Omega$, $pi_b$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $beta^?$, $tau$)$)$,
      $Gamma tack.r #ldead($beta^?$)
        quad Gamma tack.r alpha'
        quad Gamma tack.r alpha' <= alpha^?_l$,
      $#jtobc(
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha'$, $tau$)$,
          $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi_b$,
        $#avbot(
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha'$, $tau$)$,
          $tau_"bot"$)$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      $#jread($Omega$, $pi$, $#avsl($ell$, $alpha$, $v$)$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#jwrite($Omega$, $pi$, $v$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KeepLoan],
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
        quad #jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $beta^?$, $tau_p$, $v$)$)$,
      $Gamma tack.r #ldead($beta^?$) quad Gamma tack.r alpha$,
      $#pretgtfixed($Gamma$, $alpha_0$, $alpha$, $gamma$)$,
      $#jsubv($Gamma$, $#loansOf($Omega$)$, $v$, $v'$)$,
      $#psubtype_sequence($Gamma."kill"(alpha)$, $tau_f$, $tau_s$)
        quad #pending_has_type(
          $Gamma."kill"(alpha)$, $Alpha$, $v'$, $tau_f$)$,
      $#jwrite($Omega$, $pi_l$,
          $#avvml($gamma$, $alpha$, $v'$, $tau_f$, $tau_s$)$,
          $Omega'$)$,
      $#jtobc(
          $#avmb($ell$, $alpha_0$, $beta^?$, $tau_p$, $v$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)
        quad #jwrite($Omega'$, $pi_b$,
          $#avbot($#pnone$, $tau_"bot"$)$, $Omega''$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KeepBorrow],
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
        quad #jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $beta^?$, $tau_p$, $v$)$)$,
      $Gamma tack.r #ldead($beta^?$) quad Gamma tack.r alpha_0$,
      $#jtobc(
          $#avmb($ell$, $alpha_0$, $beta^?$, $tau_p$, $v$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)
        quad #jwrite($Omega$, $pi_b$,
          $#avbot(
            $#avmb($ell$, $alpha_0$, $alpha_0$, $tau_p$, $v$)$,
            $tau_"bot"$)$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KillLoan],
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
        quad #jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $beta^?$, $tau_p$, $v$)$)$,
      $Gamma tack.r #ldead($beta^?$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#jsubv($Gamma$, $#loansOf($Omega$)$, $v$, $v'$)$,
      $#psubtype_sequence($Gamma."kill"(alpha)$, $tau_f$, $tau_s$)
        quad #pending_has_type(
          $Gamma."kill"(alpha)$, $Alpha$, $v'$, $tau_f$)$,
      $#jtobc($v'$, $tau''_f$)
        quad #jend($Alpha$, $tau''_f$, $tau'_f$)
        quad #jend($Alpha$, $#platest($tau_f$, $tau_s$)$, $tau'_f$)
        quad #jwrite($Omega$, $pi_l$, $v'$, $Omega'$)$,
      $#jtobc(
          $#avmb($ell$, $alpha_0$, $beta^?$, $tau_p$, $v$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)
        quad #jwrite($Omega'$, $pi_b$,
          $#avbot($#pnone$, $tau_"bot"$)$, $Omega''$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan-RetargetFixed],
      $#jread($Omega$, $pi$,
        $#avvml($alpha^?_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
        quad Gamma tack.r #ldead($alpha^?_0$)
        quad Gamma tack.r alpha$,
      $#jwrite($Omega$, $pi$,
        $#avvml($alpha$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      $#jread($Omega$, $pi$,
        $#avvml($alpha^?_0$, $alpha^?$, $v$, $tau_f$, $tau_s$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jsubv($Gamma$, $#loansOf($Omega$)$, $v$, $v'$)
        quad #jtobc($v'$, $tau''_f$)
        quad #jend($Alpha$, $#platest($tau_f$, $tau_s$)$, $tau'_f$)
        quad #jend($Alpha$, $tau''_f$, $tau'_f$)$,
      $#jwrite($Omega$, $pi$, $v'$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-FakeMutableLoan],
      $#jread($Omega$, $pi$, $#avfml($alpha^?$, $v$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$, $#avfml($emptyset$, $v$)$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    ),
    caption: [Rules for ending individual #llbca loans and borrows],
  )
]

#info[
We deliberately do not force to end outer borrows before inner borrows - the
rule, that we need for the subtyping relation in BC to be sound, is that if we end
an inner borrow then by the time we reach the end of the reorganization phase we
will have ended its outer borrows.

Note that otherwise we would get into deadlock situations.
Example:

```rust
fn counterexample() {
    let base = false;
    let mut p: (bool, &bool) = (true, &base);

    let ra: &mut &bool = &mut p.1; // mutable loan a
    let whole: &(bool, &bool) = &p; // shared loan b over p
    let rb: &bool = &whole.0;       // SB b with projection .0

    *ra = rb;                       // creates the cycle
    // After we end mutable borrow ra, p has a value that looks like: `SL l (0, SB l [.0])`
}
```
]

The keep-loan rule is the five-field counterpart of the older
`VML gamma v'` rule. The current lifetime $alpha$ survives. If the fixed
shared lifetime also survives, it is retained as $gamma$; otherwise all
observations tied to that dead lifetime must be ended earlier in the chosen
sequence, and $gamma$ is retargeted to the surviving current lifetime
$alpha$. In both cases, the returned value is stored in
$#avvml($gamma$, $alpha$, $v'$, $tau_f$, $tau_s$)$.

A pre-existing VML has no matching mutable borrow, so it needs the separate
`ReorgEnd-VirtualMutLoan-RetargetFixed` rule when only its fixed lifetime dies.
After all observations tied to the dead fixed lifetime have ended, this rule
retargets that field to the surviving current lifetime without changing the
VML's BC conversion or its future contracts.
