#import "../helpers.typ": *

= LLBC^α

#let llbca = $"LLBC"^alpha$
#let avml(l, a_s, a, t_s, t_f) = $#kw("ML") #l thin #a_s thin #a thin #t_s thin #t_f$
#let avvml(a_s, a, v, t_s, t_f) = $#kw("VML") #a_s thin #a thin #v thin #t_s thin #t_f$
#let avmb(l, a, tp, vc) = $#kw("MB") #l thin #a thin (#tp | #vc)$
#let avrl(l, v) = $#kw("RL") #l thin #v$
#let avrb(l) = $#kw("RB") #l$
#let avsl(l, a, v) = $#kw("SL") #l thin #a thin #v$
#let avsb(l, p, a, tc) = $#kw("SB") #l thin #p thin #a thin #tc$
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

/// Access projection on value: Γ, Ω, π ⊢ v[P] ⇒^k v', Π
#let jplaceval(gamma, omega, pi, ty, projs, k, ty2, path) = $#gamma, #omega, #pi tack.r #ty [#projs] =>^#k #ty2, #path$
#let jshared_type(gamma, omega, v, tau) = $#gamma, #omega tack.r #v ssubtype #tau$
#let jacopy(gamma, omega, v, v2) = $#gamma, #omega tack.r #kw("copy") (#v) = #v2$
#let jpartialsub(gamma, tau, tau2) = $#gamma tack.r #tau <=^#kw("p") #tau2$
#let jpartialforget(gamma, lft, tau) = $#gamma, #lft tack.r #tau <=^#kw("p") bot$
#let jsubv(gamma, omega, lambda, v, v2) = $#gamma, #omega, #lambda tack.r #v <= #v2$
#let jtypev(gamma, omega, v, tau) = $#gamma, #omega tack.r #v <= #tau$
#let jforgetv(gamma, omega, lft, v) = $#gamma, #omega, #lft tack.r #v <= bot$

$"LLBC"^alpha$ is LLBC with type annotations. The types $tau$ referred to below are BC types.
Note that we make all typing explicit. For instance, the $bot$ value contains a type _and_ an optional value (e.g., $#avbot($v^?$, $tau$)$): if it contains no value, then it is a "real" bottom (that is, an uninitialized value, a moved value, or a borrow that ended), while if it contains a value then it means it is a value that we type as a bottom. We also introduce "virtual" mutable loans (e.g., $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$) for the same reason (we sometimes want to type a value as a mutable loan).

*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & (#ov($v$)) && "tuple" \
    & #avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$) && "mutable loan" \
    & #avmb($ell$, $alpha$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$) && "\"virtual\" mutable loan" \
    & #avsl($ell$, $alpha$, $v$) && "shared loan" \
    & #avsb($ell$, $p$, $alpha$, $tau$) && "shared borrow (p is a list of projection elements)" \
    & #avrl($ell$, $v$) && "reserved loan" \
    & #avrb($ell$) && "reserved borrow" \
    & #avbox($v$) && "box" \
    & #avcons($#ov($v$)$) && "constructor" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
$

where $ell$ is a unique loan identifier and $alpha$ is a lifetime.
Note that shared borrows point to a shared loan (uniquely identified by $ell$), and inside this shared loan a sub-value identified by the list of projections $p$.
In a mutable loan, $alpha_"&"$ and $tau_"&"$ are the shared lifetime and type,
while $alpha$ and $tau_f$ are the current lifetime and future type.
The shared lifetime and type are used to express the invariant between shared borrows
and the view they have over the mutable loan. The shared lifetime is fixed when the loan
is created. The current lifetime and both types may evolve through subtyping, subject to
the rules below.

#let vcur(l) = $#box[#raw("cur")$(#l)$]$
#let vty(v) = $#box[#raw("type_of")$(#v)$]$
#let strip_shared_loans_v(v) = $#box[#raw("strip_shared_loans")$(#v)$]$
#let vboolneg(v) = $#box[#raw("bool_neg")$(#v)$]$
#let vu32add(v1, v2) = $#box[#raw("u32_add")$(#v1, #v2)$]$

== Path Access

Similarly to BC, an access is controlled by a capability
$k in {#kmut, #kimmut, #knoshrderef, #kderef($alpha$)}$.
The rules operate on _values_ rather than types. Note that mutable loans
(`ML ℓ α_& α τ_& τ_f`) contain only lifetime and type annotations (not a
value): they cannot be projected into.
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
      $#jreadty($(#avmb($ell$, $alpha$, $tau_p$, $v_c$))$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualMutableLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualBottom],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avsl($ell$, $alpha$, $v$))$, $#ploan :: Pi$, $v'$)$,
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
      $#jwritety($(#avmb($ell$, $alpha$, $tau_p$, $v_"cur"$))$, $* :: Pi$, $v_n$, $#avmb($ell$, $alpha$, $tau_p$, $v'_"cur"$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$))$, $#ploan :: Pi$, $v_n$, $#avvml($alpha_"&"$, $alpha$, $v'$, $tau_"&"$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v_n$, $#avbot($v'$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avsl($ell$, $alpha$, $v$))$, $#ploan :: Pi$, $v_n$, $#avsl($ell$, $alpha$, $v'$)$)$,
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

In #llbca, similarly to LLBC, when dereferencing shared borrows we might have to jump to a shared loan elsewhere in the environment.
For this reason, the judgement that evaluates projections over a value is
additionally parameterized by an environment and a path prefix.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = v quad #jplaceval($Gamma$, $Omega$, $(x, [])$, $v$, $P$, $k$, $v'$, $pi$)$,
      $#jplaceg($Gamma$, $Omega$, $(x, P)$, $k$, $v'$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $v$, $#pempty$, $k$, $v$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#tbox($v$))$, $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $k in {#kmut, #kimmut, #knoshrderef}$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avmb($ell$, $beta$, $tau_p$, $v_c$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v_c$, $P$,
        $#kderef($gamma$)$, $v'$, $pi'$)$,
      $#jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
        quad Gamma tack.r gamma <= alpha_"&"$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avmb($ell$, $beta$, $tau_p$, $v_c$))$,
        $* :: P$, $#kderef($gamma$)$, $v'$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $#jread($Omega$, $pi'$, $#avsl($ell$, $beta$, $v$)$)$,
      $k = #kimmut
        quad or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= beta)$,
      $#jplaceval($Gamma$, $Omega$, $pi'$, $v$, $P pconcat P'$, $k$, $v'$, $pi''$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avsb($ell$, $P$, $alpha$, $tau$))$, $* :: P'$, $k$, $v'$, $pi''$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != kmut quad #jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avsl($ell$, $alpha$, $v$))$, $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualMutableLoan],
      $k = #kimmut or (exists beta, k = #kderef($beta$))$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$))$, $P$,
        $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbot($v$, $tau$))$, $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.i]$, $v_i$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#ov($v_i$))$, $.i :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.f]$, $v_f$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#tcons($#ov($v_f$)$))$, $.f :: P$, $k$, $v'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca place evaluation rules],
)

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
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$,
        $#tmutl($alpha$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_c$, $tau_c$)$,
      $#jtobc($#avmb($ell$, $alpha$, $tau_p$, $v_c$)$, $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-VirtualMutLoan],
      $#jtobc($#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$, $#tmutl($alpha$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avsl($ell$, $alpha$, $v$)$, $#tshrl($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc($#avsb($ell$, $P$, $alpha$, $tau$)$, $#tshrb($alpha$, $tau$)$)$,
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

*Definition ((sub-)typing of an #llbca value as a BC type):*\
The environment-aware judgement is derived from value-to-value subtyping:
$
  #jtypev($Gamma$, $Omega$, $v$, $tau$)
  &::= exists v',
    #jsubv($Gamma$, $Omega$, $#loansOf($Omega$)$, $v$, $v'$)
    and #jtobc($v'$, $tau$).
$

*Definition (partial typing of an #llbca value as a BC type):*\
$
  #kw("PartialHasType") (Gamma, Omega, v, tau)
  &::= #jpartialsub($Gamma$, $v."toBC"$, $tau$)
  and #kw("PartialMutBorrowLinked") (Gamma, Omega, v).
$

Here `PartialMutBorrowLinked` requires every mutable borrow reachable inside
$v$ to have a matching mutable loan in $Omega$, with the borrow lifetime no
longer than the loan's shared lifetime $alpha_"&"$. This derived judgement is the
non-circular typed fragment of the stronger simulation-only
`PartialSubtypeVT` relation.

*Definition (forgettable #llbca value):*\
The judgement $#jforgetv($Gamma$, $Omega$, $alpha^?$, $v$)$ is defined
structurally below. Unlike BC forgettability, it follows mutable-loan
identifiers in $Omega$ and checks a mutable borrow's current value against the
type expected by its matching loan. The stored promise inside the mutable
borrow is not authoritative.

The partial BC relations used below compare mutable-borrow promises by
compatibility. Partial forgettability uses partial subtyping in its
current-to-promise premise.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PartialSubtype-Refl],
      $$,
      $#jpartialsub($Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableBorrow],
      $Gamma tack.r alpha >= beta
        quad #jcompat($tau_p$, $tau'_p$)
        quad #jpartialsub($Gamma$, $tau_c$, $tau'_c$)$,
      $#jpartialsub($Gamma$,
        $#tmutb($alpha$, $tau_p$, $tau_c$)$,
        $#tmutb($beta$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedBorrow],
      $Gamma tack.r alpha >= beta
        quad Gamma tack.r tau ssubtype tau'$,
      $#jpartialsub($Gamma$,
        $#tshrb($alpha$, $tau$)$, $#tshrb($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableLoan],
      $Gamma tack.r alpha <= beta
        quad #jpartialsub(
          $Gamma."kill"(beta)$, $tau$, $tau'$)$,
      $#jpartialsub($Gamma$,
        $#tmutl($alpha$, $tau$)$, $#tmutl($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedLoan],
      $Gamma tack.r alpha <= beta
        quad #jpartialsub($Gamma$, $tau$, $tau'$)$,
      $#jpartialsub($Gamma$,
        $#tshrl($alpha$, $tau$)$, $#tshrl($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Box],
      $#jpartialsub($Gamma$, $tau$, $tau'$)$,
      $#jpartialsub($Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Tuple],
      $#jpartialsub($Gamma$, $tau_0$, $tau'_0$)
        quad #jpartialsub($Gamma$, $tau_1$, $tau'_1$)$,
      $#jpartialsub($Gamma$,
        $(tau_0, tau_1)$, $(tau'_0, tau'_1)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Cons],
      $forall i. quad #jpartialsub($Gamma$, $tau_i$, $tau'_i$)$,
      $#jpartialsub($Gamma$,
        $#tcons($#ov($tau_i$)$)$,
        $#tcons($#ov($tau'_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Bot],
      $#jcompat($tau_b$, $tau$)$,
      $#jpartialsub($Gamma$, $tau$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha$)
        quad #jcompat($tau$,
          $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
      $#jpartialsub($Gamma$, $tau$,
        $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha$)
        quad #jcompat($tau$, $#tshrb($alpha$, $tau_b$)$)$,
      $#jpartialsub($Gamma$, $tau$, $#tshrb($alpha$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$)
        quad #jpartialsub($Gamma$, $tau$, $tau'$)$,
      $#jpartialsub($Gamma$, $#tmutl($alpha$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$)
        quad #jpartialsub($Gamma$, $tau$, $tau'$)$,
      $#jpartialsub($Gamma$, $#tshrl($alpha$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableLoan-Right],
      $#jpartialsub($Gamma."kill"(alpha)$, $tau$, $tau'$)
        quad #jpartialforget($Gamma$, $alpha$, $tau$)$,
      $#jpartialsub($Gamma$, $tau$, $#tmutl($alpha$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedLoan-Right],
      $#jpartialsub($Gamma$, $tau$, $tau'$)$,
      $#jpartialsub($Gamma$, $tau$, $#tshrl($alpha$, $tau'$)$)$,
    ) $,
  ),
  caption: [BC partial-subtyping rules],
)

#info[
Initially, the #llbca forgettability was defined in terms of BC's forgettability.
However, the key property that forgettability must satisfy in the invariant is that if a type $tau$ is forgettable and we end some lifetimes, $tau$ remains forgettable (we need this in the simulation proof). This property does not hold for BC's forgettability.

*Example:*
Given `δ ≤ γ`, the following type is forgettable:
```
MB α
  (MB β
    (MB γ u32 (bot u32))
    (MB γ u32 u32))
  (MB β
    (MB δ u32 (bot u32))
    (MB γ u32 u32))
```

If we end `δ` we get:
```
MB α
  (MB β
    (MB γ u32 (bot u32))
    (MB γ u32 u32))
  (MB β
    bot
    (MB γ u32 u32))
```

and this type is not forgettable anymore because we need to establish:
```
MB β bot (MB γ u32 u32) <= MB β (MB γ u32 (bot u32)) (MB γ u32 u32)
```
which requires (constraint about the promised types):
```
bot >= MB γ u32 (bot u32)
```
that is, we need `MB γ u32 (bot u32)` to be forgettable, which is not the case (because we don't have: `bot <= u32`).
]

#info[
The simulation proof refers to this BC-type-level judgement as
`BCPartialSubtype`, to distinguish it from its environment-aware
#llbca value-level `PartialSubtype` judgement.
]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PartialForgettable-Box],
      $#jpartialforget($Gamma$, $alpha^?$, $tau$)$,
      $#jpartialforget($Gamma$, $alpha^?$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-Tuple],
      $#jpartialforget($Gamma$, $alpha^?$, $tau_0$)
        quad #jpartialforget($Gamma$, $alpha^?$, $tau_1$)$,
      $#jpartialforget($Gamma$, $alpha^?$, $(tau_0, tau_1)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-Cons],
      $forall i. quad #jpartialforget($Gamma$, $alpha^?$, $tau_i$)$,
      $#jpartialforget($Gamma$, $alpha^?$,
        $#tcons($#ov($tau_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-Literal],
      $$,
      $#jpartialforget($Gamma$, $alpha^?$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-MutableBorrow],
      $#jpartialsub($Gamma."kill"(beta)$, $tau_c$, $tau_p$)
        quad #jpartialforget($Gamma$, $beta$, $tau_c$)$,
      $#jpartialforget($Gamma$, $alpha^?$,
        $#tmutb($beta$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-SharedBorrow],
      $$,
      $#jpartialforget($Gamma$, $alpha^?$,
        $#tshrb($beta$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-MutableLoan-Outer],
      $#jpartialforget($Gamma$, $emptyset$, $tau$)
        quad Gamma tack.r #ldead($beta$)$,
      $#jpartialforget($Gamma$, $emptyset$,
        $#tmutl($beta$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-MutableLoan-Inner],
      $#jpartialforget($Gamma."kill"(beta)$, $alpha$, $tau$)$,
      $#jpartialforget($Gamma$, $alpha$,
        $#tmutl($beta$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-SharedLoan-Outer],
      $#jpartialforget($Gamma$, $emptyset$, $tau$)
        quad Gamma tack.r #ldead($beta$)$,
      $#jpartialforget($Gamma$, $emptyset$,
        $#tshrl($beta$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-SharedLoan-Inner],
      $#jpartialforget($Gamma$, $alpha$, $tau$)$,
      $#jpartialforget($Gamma$, $alpha$,
        $#tshrl($beta$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [PartialForgettable-Bot],
      $$,
      $#jpartialforget($Gamma$, $alpha^?$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [BC partial-forgettability rules],
)

#info[
The simulation proof refers to this BC-type-level judgement as
`BCPartialForgettable`, to distinguish it from its environment-aware
#llbca value-level `PartialForgettable` judgement.
]

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#jshared_type($Gamma$, $Omega$, $v$, $tau$)$ is defined directly,
rather than through conversion, so that shared borrows can follow their loan.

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
      $#jshared_type($Gamma$, $Omega$, $v_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $#jread($Omega$, $pi$, $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)$,
      $Gamma tack.r alpha_"&" >= gamma$,
      $#jcompat($tau_p$, $tau'_p$)
        quad #jshared_type($Gamma$, $Omega$, $v_c$, $tau'_c$)$,
      $#jshared_type($Gamma$, $Omega$,
        $#avmb($ell$, $beta$, $tau_p$, $v_c$)$,
        $#tmutb($gamma$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jread($Omega$, $pi$, $#avsl($ell$, $alpha'$, $v_l$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $tau'$)
        quad Gamma tack.r alpha' >= beta$,
      $#jshared_type($Gamma$, $Omega$,
        $#avsb($ell$, $P$, $alpha$, $tau_b$)$,
        $#tshrb($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha_"&" <= beta
        quad (Gamma without {beta}) union {#ldead($beta$)}
          tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$, $Omega$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$,
        $#tmutl($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha_"&" <= beta
        quad (Gamma without {beta}) union {#ldead($beta$)}
          tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$, $Omega$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$,
        $#tmutl($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha_"&"$)
        quad Gamma tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$, $Omega$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $Gamma tack.r alpha >= beta
        quad #jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $#avsl($ell$, $alpha$, $v$)$,
        $#tshrl($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $#avbox($v$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $#jshared_type($Gamma$, $Omega$, $v_1$, $tau'_1$)
        quad #jshared_type($Gamma$, $Omega$, $v_2$, $tau'_2$)$,
      $#jshared_type($Gamma$, $Omega$, $(v_1, v_2)$, $(tau'_1, tau'_2)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($tau$, $tau_b$)$,
      $#jshared_type($Gamma$, $Omega$, $#avbot($v^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $#avbot($v$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau$)
        quad #jcompat($tau$, $tau_b$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau_0$)
        quad Gamma tack.r #ldead($alpha$)
        quad #jcompat($tau_0$,
          $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
      $#jshared_type($Gamma$, $Omega$, $v$,
        $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau_0$)
        quad Gamma tack.r #ldead($alpha$)
        quad #jcompat($tau_0$, $#tshrb($alpha$, $tau$)$)$,
      $#jshared_type($Gamma$, $Omega$, $v$,
        $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha_"&"$)
        quad Gamma tack.r tau_"&" ssubtype tau'$,
      $#jshared_type($Gamma$, $Omega$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $#avsl($ell$, $alpha$, $v$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($(Gamma without {alpha}) union {#ldead($alpha$)}$,
        $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $#tmutl($alpha$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha$)
        quad #jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $#tshrl($alpha$, $tau'$)$)$,
    ) $,
    ),
    caption: figure.caption(
      position: top,
      [Shared subtyping from #llbca values to BC types],
    ),
  )
]

#info[
The premises of `SharedSubtype-Bot` slightly differs from its BC equivalent.
The reason behind that choice is that it makes #llbca shared subtyping
transitive without any well-formedness assuming about the environment,
which is quite convenient in practice.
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
        $#tmutb($alpha$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha$, $tau_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-MutableLoan],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$,
        $#tmutl($alpha$, $tau$)$,
        $#tmutl($alpha$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan],
      $Gamma tack.r alpha <= beta
        quad #jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$,
        $#tshrl($alpha$, $tau$)$,
        $#tshrl($beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan-Right],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $tau$, $#tshrl($alpha$, $tau'$)$)$,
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
when the shared component of an #llbca mutable loan evolves.

=== Subtyping of #llbca values

#todo["subtyping" is not the proper word]

The subtyping relation between #llbca values is parameterized by a lifetime context $Gamma$ but also by a set of loan identifiers - this allows us to precisely define what we mean by "fresh" loans.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$, $v$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_"&"$, $alpha_l$, $tau_"&"$, $tau_f$)$)$,
      $Gamma tack.r alpha >= beta
        quad Gamma tack.r tau'_p <= tau_p
        quad #jsubv($Gamma$, $Omega$, $Lambda$, $v_c$, $v'_c$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avmb($ell$, $alpha$, $tau_p$, $v_c$)$,
        $#avmb($ell$, $beta$, $tau'_p$, $v'_c$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha >= beta quad jssubtype(Gamma, tau, tau')$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avsb($ell$, $P$, $alpha$, $tau$)$,
        $#avsb($ell$, $P$, $beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta
        quad Gamma."kill"(alpha_"&") tack.r
          tau_"&" ⊑^"&" tau'_"&"$,
      $Gamma."kill"(beta) tack.r tau'_"&" <= tau'_f
        quad Gamma."kill"(beta) tack.r tau_f <= tau'_f$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$,
        $#avml($ell$, $alpha_"&"$, $beta$, $tau'_"&"$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha <= beta
        quad Gamma."kill"(alpha_"&") tack.r
          tau_"&" ⊑^"&" tau'_"&"$,
      $Gamma."kill"(beta) tack.r tau'_"&" <= tau'_f
        quad Gamma."kill"(beta) tack.r
          tau'_"&" ssubtype tau'_f$,
      $Gamma."kill"(beta) tack.r tau_f <= tau'_f
        quad #jsubv(
          $Gamma."kill"(beta)$, $Omega$, $Lambda$, $v$, $v'$)$,
      $#jtypev($Gamma."kill"(beta)$, $Omega$, $v'$, $tau'_f$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$,
        $#avvml($alpha_"&"$, $beta$, $v'$, $tau'_"&"$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha <= beta
        quad #jsubv($Gamma$, $Omega$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avsl($ell$, $alpha$, $v$)$,
        $#avsl($ell$, $beta$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#tbox($v$)$, $#tbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad #jsubv($Gamma$, $Omega$,
        $Lambda union loansOf({ v'_j | j < i })$, $v_i$, $v'_i$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$, $v'$)$,
      $#jtobc($v'$, $tau'$)
        quad #jpartialforget($Gamma$, $emptyset$, $tau'$)
        quad #jforgetv($Gamma$, $Omega$, $emptyset$, $v'$)
        quad #jcompat($tau'$, $tau$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$,
        $#avbot($#psome($v'$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $jcompat(tau, tau_#kw("b"))$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau_#kw("b")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Same-Value],
      $#jcompat($tau$, $tau_#kw("b")$)
        quad #jtobc($v$, $tau_v$)
        quad #jcompat($tau_v$, $tau_#kw("b")$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($v$)$, $tau_#kw("b")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      $jcompat(tau, tau_#kw("b"))$,
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$, $w$)
        quad #jtobc($w$, $tau_w$)$,
      $#jpartialforget($Gamma$, $emptyset$, $tau_w$)
        quad #jforgetv($Gamma$, $Omega$, $emptyset$, $w$)
        quad #jcompat($tau_w$, $tau_#kw("b")$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($w$)$, $tau_#kw("b")$)$)$,
    ) $,
    /*$ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $Gamma, Lambda tack.r #ldead($alpha$) quad Gamma, Lambda tack.r tau <= tau'$,
      $Gamma, Lambda tack.r #tmutl($alpha$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma, Lambda tack.r #ldead($alpha$) quad Gamma, Lambda tack.r tau <= tau'$,
      $Gamma, Lambda tack.r #tshrl($alpha$, $tau$) <= tau'$,
    ) $,*/
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $#jsubv(
        $Gamma."kill"(alpha)$, $Omega$, $Lambda$, $v$, $v'$)$,
      $Gamma tack.r alpha_"&" <= alpha$,
      $Gamma."kill"(alpha) tack.r tau_"&" <= tau_f
        quad Gamma."kill"(alpha) tack.r
          tau_"&" ssubtype tau_f$,
      $#jtypev($Gamma."kill"(alpha)$, $Omega$, $v'$, $tau_f$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha$, $v$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$,
        $#avvml($alpha_"&"$, $alpha$, $v'$, $tau_"&"$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Lambda$,
      $#jsubv($Gamma$, $Omega$, $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$, $v$,
        $#avsl($ell$, $alpha$, $v'$)$)$,
    ) $,
    /*$ #nrule(
      name: [Subtype-ReservedBorrow-Bot],
      $$,
      $Gamma, Lambda tack.r #tresb_old($l$, $tau$) <= #stbot$,
    ) $,*/
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad #jsubv($Gamma$, $Omega$,
        $Lambda union loansOf({ v'_j | j < i })$, $v_i$, $v'_i$)$,
      $#jsubv($Gamma$, $Omega$, $Lambda$,
        $#tcons($#ov($v_i$)$)$, $#tcons($#ov($v'_i$)$)$)$,
    ) $,
  ),
  caption: [#llbca subtyping rules],
)

`Subtype-MutableBorrow` evolves promises contravariantly with ordinary BC
subtyping. Together with the matching loan invariant
$tau_p <= tau_"&" <= tau_f$, its promise premise ensures
$tau'_p <= tau_"&" <= tau_f$. Ordinary BC subtyping recursively constrains
nested promise types, unlike compatibility or partial subtyping's
mutable-borrow compatibility premise. The separate
`PartialMutBorrowLinked` component of `PartialHasType` continues to establish
that nested concrete mutable borrows have matching loans.

The mutable-loan rules likewise use ordinary BC subtyping for future-type
evolution. Canonical `Subtype` is an operational retargeting relation, so its
annotation changes must preserve recursive promise structure. The weaker
`PartialSubtype` is used by ending-stable partial typing and forgettability
certificates and by the `ReorgEnd-MutBorrow-KeepLoan` /
`ReorgEnd-MutBorrow-KillLoan` current-value retarget. Ordinary source
subtyping and `ReorgEnd-VirtualMutLoan` retain canonical `Subtype`.

#info[Some of the subtyping judgements used in the rules above compare #llbca values,
while some others compare an #llbca value and a BC type: one has to be careful.]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $#jforgetv($Gamma$, $Omega$, $alpha^?$, $v_0$)
        quad #jforgetv($Gamma$, $Omega$, $alpha^?$, $v_1$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$, $(v_0, v_1)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Cons],
      $forall i. quad #jforgetv($Gamma$, $Omega$, $alpha^?$, $v_i$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avcons($#ov($v_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)$,
      $#kw("PartialHasType") (
        Gamma."kill"(beta)."kill"(alpha), Omega, v_c, tau_f)$,
      $#jforgetv($Gamma$, $Omega$, $beta$, $v_c$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avmb($ell$, $beta$, $tau_p$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jpartialforget($Gamma$, $alpha^?$,
        $#tmutl($alpha$, $tau_f$)$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan-Outer],
      $#jpartialforget($Gamma$, $emptyset$,
          $#tmutl($alpha$, $tau_f$)$)
        quad #jforgetv($Gamma$, $Omega$, $emptyset$, $v$)$,
      $#jforgetv($Gamma$, $Omega$, $emptyset$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan-Inner],
      $#jpartialforget($Gamma$, $beta$,
          $#tmutl($alpha$, $tau_f$)$)
        quad #jforgetv(
          $Gamma."kill"(alpha)$, $Omega$, $beta$, $v$)$,
      $#jforgetv($Gamma$, $Omega$, $beta$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jtobc($v$, $tau_v$)
        quad #jpartialforget($Gamma$, $alpha^?$,
          $#tshrl($alpha$, $tau_v$)$)
        quad #jforgetv($Gamma$, $Omega$, $alpha^?$, $v$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avsl($ell$, $alpha$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avsb($ell$, $P$, $alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($Gamma$, $Omega$, $alpha^?$, $v$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom-None],
      $$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avbot($#pnone$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom-Some],
      $#jforgetv($Gamma$, $Omega$, $alpha^?$, $v$)$,
      $#jforgetv($Gamma$, $Omega$, $alpha^?$,
        $#avbot($#psome($v$)$, $tau$)$)$,
    ) $,
  ),
  caption: [#llbca forgettability rules],
)

In `Subtype-MutableBorrow`, the matching-loan read deliberately uses only the
loan identifier: the full loan contract is maintained by `EnvWf`, while this
rule needs only to ensure that the promise-erasing cast concerns a concrete
matched borrow.

In `Forgettable-MutableBorrow`, the lifetime context kills the borrow and loan
lifetimes hypothetically, but the environment is unchanged. The subtyping
judgement uses the environment only for structural loan lookup; it does not
assume that every value in that intermediate environment is all-live.

#info[
The relation satisfies the following generalized transitivity property:
$
  #jsubv($Gamma$, $Omega$, $Lambda$, $v$, $v'$)
  and #jsubv($Gamma$, $Omega$, $Lambda'$, $v'$, $v''$)
  and #loansOf($v$) subset.eq Lambda
  and Lambda subset.eq Lambda'
  and #loansOf($v'$) subset.eq Lambda'
  ==> #jsubv($Gamma$, $Omega$, $Lambda$, $v$, $v''$).
$
]

== Copyable types

We define the $#pcopyable($tau$)$ predicate for _copyable_ types.

#todo[The copyable predicate is out of sync with the copy judgement (there are missing rules). Perhaps we should remove it (it's redundant)?]

#figure(
  grid(
    columns: 4,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copyable-Literal],
      $$,
      $#pcopyable($tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#pcopyable($#avsb($ell$, $p$, $alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $forall i. quad #pcopyable($tau_i$)$,
      $#pcopyable($(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $forall i. quad #pcopyable($tau$)$,
      $#pcopyable($#avsl($ell$, $alpha$, $v$)$)$,
    ) $,
  ),
  caption: [#llbca copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), ...).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jacopy($Gamma$, $Omega$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $#jread($Omega$, $pi$, $#avsl($ell$, $alpha'$, $v_l$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $v_l$, $P$, $#kimmut$, $v$, $pi'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $tau'$)
        quad Gamma tack.r alpha' >= beta$,
      $#jacopy($Gamma$, $Omega$,
        $#avsb($ell$, $P$, $alpha$, $tau$)$,
        $#avsb($ell$, $P$, $beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jacopy($Gamma$, $Omega$, $v_i$, $v'_i$)$,
      $#jacopy($Gamma$, $Omega$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($Gamma$, $Omega$, $v$, $v'$)$,
      $#jacopy($Gamma$, $Omega$, $#avsl($ell$, $alpha$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($Gamma$, $Omega$, $v$, $v'$)$,
      $#jacopy($Gamma$, $Omega$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($Gamma$, $Omega$, $v$, $v'$)$,
      $#jacopy($Gamma$, $Omega$, $#avbot($v$, $tau$)$, $v'$)$,
    ) $,
  ),
  caption: [#llbca copy rules],
)

== Moveable and Assignable

A type is *moveable* (i.e., we can evaluate $#move tau$) if all loans appear behind a pointer indirection (a borrow _or_ a box).

A type is *assignable* (i.e., can be overwritten) if all loans appear behind a borrow (a box is not enough). This is stronger than moveable because overwriting a box entails dropping it, which would require ending any loan inside.

*Definition ($#box[#raw("is_loan")]$):*
$
&#pisloan($#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$) = #kw("true") \
&#pisloan($#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$) = #kw("true") \
&#pisloan($#avsl($ell$, $p$, $alpha$)$) = #kw("true") \
&#pisloan($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_borrow")]$):*
$
&#pisborrow($#avmb($ell$, $alpha$, $v$, $tau$)$) = #kw("true") \
&#pisborrow($#avsb($ell$, $p$, $alpha$, $tau$)$) = #kw("true") \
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
&#pmoveable($#avmb($ell$, $alpha$, $v$, $tau$)$) = #kw("true") \
&#pmoveable($#avsb($ell$, $p$, $alpha$, $tau$)$) = #kw("true") \
&#pmoveable($#tbox($tau$)$) = #kw("true") \
&#pmoveable($#avbot($v^?$, $tau$)$) = #kw("true") \
&#pmoveable($(tau_1, tau_2)$) = #pmoveable($tau_1$) and #pmoveable($tau_2$) \
&#pmoveable($#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$) = #kw("false") \
&#pmoveable($#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$) = #kw("false") \
&#pmoveable($#avsl($ell$, $p$, $alpha$)$) = #kw("false")
$

*Definition (assignable):*
$
&#passignable($tau_"lit"$) = #kw("true") \
&#passignable($#avmb($ell$, $alpha$, $v$, $tau$)$) = #kw("true") \
&#passignable($#avsb($ell$, $p$, $alpha$, $tau$)$) = #kw("true") \
&#passignable($#avbot($v^?$, $tau$)$) = #kw("true") \
&#passignable($(tau_1, tau_2)$) = #passignable($tau_1$) and #passignable($tau_2$) \
&#passignable($#tbox($tau$)$) = #passignable($tau$) \
&#passignable($#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$) = #kw("false") \
&#passignable($#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$) = #kw("false") \
&#passignable($#avsl($ell$, $p$, $alpha$)$) = #kw("false")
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
        quad #jacopy($Gamma$, $Omega$, $v$, $v'$)$,
      $#jsubv($Gamma$, $Omega$, $#loansOf($Omega$)$, $v'$, $v_c$)$,
      $#jeval($Gamma$, $Omega$, $#ecopy($p$)$, $v_"c"$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Gamma$, $Omega$, $l i t$, $tau_(l i t)$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $Omega = Omega_0$,
      $forall i. quad #jeval($Gamma$, $Omega_(i-1)$, $o p_i$, $v_i$, $Omega'_i$) and Omega_i = \_ -> v_i, Omega'_i$,
      $Omega_n = \_ -> v_n, ..., \_ -> v_1, Omega'$,
      $#jeval($Gamma$, $Omega$, $C(o p_1, ..., o p_n)$, $#tcons($v_1, ..., v_n$)$, $Omega'$)$,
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

Below, by $ell$ fresh we mean that $ell$ doesn't appear in the environment (i.e., $Omega$).

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_c$, $pi$)$,
      $#jcompat($tau_p$, $v_c$) quad Gamma tack.r tau_p$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta quad ell in.not Omega$,
      $#jwrite($Omega$, $pi$,
        $#avml($ell$, $alpha$, $alpha$, $tau_p$, $tau_p$)$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#avmb($ell$, $beta$, $tau_p$, $v_c$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jsubv($Gamma$, $Omega$, $#loansOf($Omega$)$, $v$, $v_l$)
        quad #jshared_type($Gamma$, $Omega$, $v_"l"$, $tau_"c"$)$,
      $Gamma tack.r v_"l" quad Gamma tack.r tau_"c"$,
      $ell in.not Omega quad ell in.not v_"l"$,
      $#jwrite($Omega$, $pi$, $#avsl($ell$, $alpha$, $v_"l"$)$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#avsb($ell$, $emptyset$, $beta$, $tau_"c"$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $avsb(ell, P_"b", alpha, tau_b)$, $pi_b$)$,
      $#jread($Omega$, $pi_l$, $#avsl($ell$, $alpha'$, $v_l$)$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha' >= beta$,
      $#jplaceval($Gamma$, $Omega$, $pi_l$, $v_l$,
        $P_"b" pconcat P$, $#kderef($beta$)$, $v$, $pi$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $tau_"c"$)
        quad Gamma tack.r tau_"c"$,
      $#jeval($Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#avsb($ell$, $(P_"b" pconcat P)$, $beta$, $tau_"c"$)$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $avsl(ell, alpha, v_l)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $tau_"c"$)
        quad Gamma tack.r tau_"c"$,
      $#jeval($Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#avsb($ell$, $P$, $beta$, $tau_"c"$)$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($Gamma$, $Omega$, $o p$, $sans("bool")$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $!o p$, $sans("bool")$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($Gamma$, $Omega$, $o p_1$, $sans("u32")$, $Omega_1$) quad #jeval($Gamma$, $Omega_1$, $o p_2$, $sans("u32")$, $Omega_2$)$,
      $#jeval($Gamma$, $Omega$, $o p_1 + o p_2$, $sans("u32")$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#enew($o p$)$, $#tbox($tau$)$, $Omega'$)$,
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
      quad #jforgetv($Gamma$, $Omega_1$, $emptyset$, $v_"dest"$)
      quad #jtobc($v_"dest"$, $tau_"dest"$)
      quad #jforget($Gamma$, $emptyset$, $tau_"dest"$)
      quad #jcompat($v_"rv"$, $v_"dest"$)$,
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
      $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
    &::= alpha_"&" in.not Alpha and alpha in.not Alpha \
  #pnolft($Alpha$, $#avmb($ell$, $alpha$, $tau_p$, $v$)$)
    &::= alpha in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    &::= alpha_"&" in.not Alpha and alpha in.not Alpha
      and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avsl($ell$, $alpha$, $v$)$)
    &::= alpha in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avsb($ell$, $P$, $alpha$, $tau$)$)
    &::= alpha in.not Alpha \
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
      $#jend($Alpha$, $tau_"&"$, $tau'_"&"$)
        quad #jend($Alpha$, $tau_f$, $tau'_f$)$,
      $#jend($Alpha$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau'_"&"$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($Alpha$, $tau_p$, $tau'_p$)
        quad #jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avmb($ell$, $alpha$, $tau_p$, $v$)$,
        $#avmb($ell$, $alpha$, $tau'_p$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-VirtualMutLoan],
      $#jend($Alpha$, $v$, $v'$)
        quad #jend($Alpha$, $tau_"&"$, $tau'_"&"$)
        quad #jend($Alpha$, $tau_f$, $tau'_f$)$,
      $#jend($Alpha$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$,
        $#avvml($alpha_"&"$, $alpha$, $v'$, $tau'_"&"$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avsl($ell$, $alpha$, $v$)$,
        $#avsl($ell$, $alpha$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedBorrow],
      $#jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#avsb($ell$, $P$, $alpha$, $tau$)$,
        $#avsb($ell$, $P$, $alpha$, $tau'$)$)$,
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
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-ClearConstraint],
      $Gamma tack.r #ldead($alpha$)
        quad c = (alpha <= beta) or c = (beta <= alpha)$,
      $#jreorg($Gamma$, $Omega$, $Gamma without {c}$, $Omega$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pisendlftgroup($Gamma$, $Alpha$)$,
      $#jreorgend(
        $(Gamma without Alpha) union #ldeadset($Alpha$)$,
        $Alpha$, $Omega$, $Omega'$)$,
      $#pnolft($Alpha$, $Omega'$)
        quad #jend($Alpha$, $Omega'$, $Omega''$)$,
      $#jreorg($Gamma$, $Omega$,
        $(Gamma without Alpha) union #ldeadset($Alpha$)$, $Omega''$)$,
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
The partial value-subtyping and shared-view premises remain explicit in the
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
      $#jread($Omega$, $pi$, $#avsb($ell$, $P$, $alpha$, $tau$)$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#jtobc($#avsb($ell$, $P$, $alpha$, $tau$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      $#jread($Omega$, $pi_l$, $#avsl($ell$, $alpha$, $v$)$)$,
      $#jread($Omega$, $pi_b$, $#avsb($ell$, $P$, $beta$, $tau$)$)$,
      $Gamma tack.r #ldead($beta$) quad Gamma tack.r alpha' quad Gamma tack.r alpha' <= alpha$,
      $#jtobc($#avsb($ell$, $P$, $alpha'$, $tau$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi_b$,
        $#avbot($#avsb($ell$, $P$, $alpha'$, $tau$)$, $tau_"bot"$)$, $Omega'$)$,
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
          $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
        quad #jread($Omega$, $pi_b$,
          $#avmb($ell$, $beta$, $tau_p$, $v$)$)$,
      $Gamma tack.r #ldead($beta$) quad Gamma tack.r alpha$,
      $#pretgtfixed($Gamma$, $alpha_"&"$, $alpha$, $gamma$)$,
      $#kw("PartialSubtype") (
        Gamma, Omega, #loansOf($Omega$), v, v')
        quad #kw("PartialForgettable") (Gamma, Omega, alpha, v)$,
      $#jshared_type($Gamma."kill"(alpha)$, $Omega$, $v'$, $tau_"&"$)
        quad #pending_has_type(
          $Gamma."kill"(alpha)$, $Alpha$, $v'$, $tau_f$)$,
      $#jwrite($Omega$, $pi_l$,
          $#avvml($gamma$, $alpha$, $v'$, $tau_"&"$, $tau_f$)$,
          $Omega'$)$,
      $#jtobc($#avmb($ell$, $beta$, $tau_p$, $v$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)
        quad #jwrite($Omega'$, $pi_b$,
          $#avbot($#pnone$, $tau_"bot"$)$, $Omega''$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KeepBorrow],
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
        quad #jread($Omega$, $pi_b$,
          $#avmb($ell$, $beta$, $tau_p$, $v$)$)$,
      $Gamma tack.r #ldead($beta$) quad Gamma tack.r alpha_"&"$,
      $#jtobc($#avmb($ell$, $beta$, $tau_p$, $v$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)
        quad #jwrite($Omega$, $pi_b$,
          $#avbot($#avmb($ell$, $alpha_"&"$, $tau_p$, $v$)$, $tau_"bot"$)$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KillLoan],
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
        quad #jread($Omega$, $pi_b$,
          $#avmb($ell$, $beta$, $tau_p$, $v$)$)$,
      $Gamma tack.r #ldead($beta$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#kw("PartialSubtype") (
        Gamma, Omega, #loansOf($Omega$), v, v')$,
      $#jshared_type($Gamma."kill"(alpha)$, $Omega$, $v'$, $tau_"&"$)
        quad #pending_has_type(
          $Gamma."kill"(alpha)$, $Alpha$, $v'$, $tau_f$)$,
      $#jtobc($v'$, $tau''_f$)
        quad #jend($Alpha$, $tau''_f$, $tau'_f$)
        quad #jend($Alpha$, $tau_f$, $tau'_f$)
        quad #jwrite($Omega$, $pi_l$, $v'$, $Omega'$)$,
      $#jtobc($#avmb($ell$, $beta$, $tau_p$, $v$)$, $tau_b$)
        quad #jcompat($tau_b$, $tau_"bot"$)
        quad #jwrite($Omega'$, $pi_b$,
          $#avbot($#pnone$, $tau_"bot"$)$, $Omega''$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan-RetargetFixed],
      $#jread($Omega$, $pi$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
        quad Gamma tack.r #ldead($alpha_"&"$)
        quad Gamma tack.r alpha$,
      $#jwrite($Omega$, $pi$,
        $#avvml($alpha$, $alpha$, $v$, $tau_"&"$, $tau_f$)$,
        $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      $#jread($Omega$, $pi$,
        $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#jsubv($Gamma$, $Omega$, $#loansOf($Omega$)$, $v$, $v'$)
        quad #jtobc($v'$, $tau''_f$)
        quad #jend($Alpha$, $tau_f$, $tau'_f$)
        quad #jend($Alpha$, $tau''_f$, $tau'_f$)$,
      $#jwrite($Omega$, $pi$, $v'$, $Omega'$)$,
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
$#avvml($gamma$, $alpha$, $v'$, $tau_"&"$, $tau_f$)$.

A pre-existing VML has no matching mutable borrow, so it needs the separate
`ReorgEnd-VirtualMutLoan-RetargetFixed` rule when only its fixed lifetime dies.
After all observations tied to the dead fixed lifetime have ended, this rule
retargets that field to the surviving current lifetime without changing the
VML's BC conversion or its future contracts.
