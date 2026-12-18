#import "../helpers.typ": *
= Well-Formedness <sec-well-formed>

*Definition ($#box[#raw("well_formed")]$):*
A type is well formed in a type-variable context $Delta$ when every type
variable it mentions is bound by $Delta$, all lifetimes are properly bound
(or free), the promised and current types of
every mutable borrow and the two branches of every conditional are compatible,
every ADT type, every ADT constructor and every set of variants have
the proper number of arguments, and every constructor application (and every variant of a set of variants) has fields
compatible with the types declared by the type declaration.
#[
  #show math.equation: set block(breakable: true)
$
#pwellformed($cal(D)$, $Delta$, $tau_"lit"$) &::= #kw("true") \
#pwellformed($cal(D)$, $Delta$, $a$) &::= #tyvarcontains($Delta$, $a$) \
#pwellformed($cal(D)$, $Delta$, $(#ov($tau_i$))$) &::=
  forall i, #pwellformed($cal(D)$, $Delta$, $tau_i$) \
#pwellformed($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) &::=
  exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length") and \
  & quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") and \
  & quad forall j. thin #pwellformed($cal(D)$, $Delta$, $tau_j$) \
#pwellformed($cal(D)$, $Delta$, $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$) &::=
  (forall j. thin #pwellformed($cal(D)$, $Delta$, $tau_j$)) and \
  & quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") and \
  & quad quad n < #dfield($T_d$, "constructors").#kw("length") and \
  & quad quad #dfield(dcons($T_d$, $n$), "fields").#kw("length") = #ov($upsilon_k$).#kw("length") and \
  & quad quad #kw("let") sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset, \
  & quad quad quad #dat($T_d$, "typeVars", $j$) |-> tau_j} \
  & quad quad #kw("in") \
  & quad quad quad forall k. thin jcompat(cal(D), #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), upsilon_k) and \
  & quad forall k. thin #pwellformed($cal(D)$, $Delta$, $upsilon_k$) \
#pwellformed($cal(D)$, $Delta$, $#tbox($tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_c$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_p$) and #pwellformed($cal(D)$, $Delta$, $tau_c$) \
#pwellformed($cal(D)$, $Delta$, $#tshrb($alpha^?$, $tau$)$) &::=
  #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$,
  $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_f$) and \
  &quad #pwellformed($cal(D)$, $Delta$, $tau_p$) and
    #pwellformed($cal(D)$, $Delta$, $tau_f$) \
#pwellformed($cal(D)$, $Delta$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$,
  $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_c$) and \
  &quad #jcompat($cal(D)$, $tau_p$, $tau_f$) and \
  &quad #pwellformed($cal(D)$, $Delta$, $tau_p$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_c$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_f$) \
#pwellformed($cal(D)$, $Delta$, $#tbot($tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$) &::= #kw("true") \
#pwellformed($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$)
  &::= #jcompat($cal(D)$, $tau_0$, $tau_1$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_0$)
    and #pwellformed($cal(D)$, $Delta$, $tau_1$) \
#pwellformed($cal(D)$, $Delta$, $#tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $n$)$)$) &::=
  (forall j. thin #pwellformed($cal(D)$, $Delta$, $tau_j$)) and \
  & quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") and \
  & quad quad #dfield($T_d$, "constructors").#kw("length") = V.#kw("length") and \
  & quad quad #kw("let") sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset, \
  & quad quad quad #dat($T_d$, "typeVars", $j$) |-> tau_j} \
  & quad quad #kw("in") \
  & quad quad quad (forall n, #ov($upsilon_k$). thin #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double \
  & quad quad quad quad #dfield(dcons($T_d$, $n$), "fields").#kw("length") = #ov($upsilon_k$).#kw("length")) and \
  & quad quad quad (forall n, #ov($upsilon_k$). thin #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double \
  & quad quad quad quad forall k. thin jcompat(cal(D), #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), upsilon_k)) and \
  & quad forall n, #ov($upsilon_k$). thin #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
    forall k. thin #pwellformed($cal(D)$, $Delta$, $upsilon_k$)
$
$
  & #pwellformed($cal(D)$, $Delta$, $#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$) ::= \
  & quad exists #ov($beta$). thin #ov($beta$).#kw("length") = n and \
  & quad #pclosed($#topen($#ov($beta$)$, $cal(C)$)$) and \
  & quad (forall k, #pwellformed($cal(D)$, $Delta$, $#topen($#ov($beta$)$, $tau_k$)$)) and \
  & quad #pwellformed($cal(D)$, $Delta$, $#topen($#ov($beta$)$, $tau$)$)
$
]

We lift well-formedness pointwise to environments:
$
#pwellformed($cal(D)$, $Delta$, $Omega$) ::= forall (x, tau) in Omega,
  #pwellformed($cal(D)$, $Delta$, $tau$).
$
