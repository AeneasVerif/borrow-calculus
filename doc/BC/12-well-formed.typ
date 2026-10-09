#import "../helpers.typ": *
= Well-Formedness <sec-well-formed>

*Definition ($#box[#raw("well_formed")]$):*
A type is well formed in a type-variable context $Delta$ when every type
variable it mentions is bound by $Delta$, the promised and current types of
every mutable borrow and the two branches of every conditional are compatible,
every ADT type (folded or unfolded) has
the proper number of arguments, and every constructor application has fields
compatible with the types declared by the type declaration.
#[
  #show math.equation: set block(breakable: true)
$
#pwellformed($cal(D)$, $Delta$, $tau_"lit"$) &::= #kw("true") \
#pwellformed($cal(D)$, $Delta$, $a$) &::= #tyvarcontains($Delta$, $a$) \
#pwellformed($cal(D)$, $Delta$, $(#ov($tau_i$))$) &::=
  forall i, #pwellformed($cal(D)$, $Delta$, $tau_i$) \
#pwellformed($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$) &::=
  exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and \
  & quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") and \
  & quad forall j. thin #pwellformed($cal(D)$, $Delta$, $tau_j$) \
#pwellformed($cal(D)$, $Delta$, $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$) &::=
  (forall j. thin #pwellformed($cal(D)$, $Delta$, $tau_j$)) and \
  & quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") and \
  & quad quad n < #dfield($T_d$, "constructors").#kw("length") and \
  & quad quad #dfield(dcons($T_d$, $n$), "fields").#kw("length") = #ov($upsilon_k$).#kw("length") and \
  & quad quad #kw("let") sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
    #dat($T_d$, "typeVars", $j$) |-> tau_j} #kw("in") \
  & quad quad quad forall k. thin jcompat(cal(D), #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), upsilon_k) and \
  & quad forall k. thin #pwellformed($cal(D)$, $Delta$, $upsilon_k$) \
#pwellformed($cal(D)$, $Delta$, $#tbox($tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_c$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_p$) and #pwellformed($cal(D)$, $Delta$, $tau_c$) \
#pwellformed($cal(D)$, $Delta$, $#tshrb($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tmutl($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$,
  $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_f$) and \
  &quad #pwellformed($cal(D)$, $Delta$, $tau_p$) and
    #pwellformed($cal(D)$, $Delta$, $tau_f$) \
#pwellformed($cal(D)$, $Delta$,
  $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_c$) and
    #jcompat($cal(D)$, $tau_p$, $tau_f$) and \
  &quad #pwellformed($cal(D)$, $Delta$, $tau_p$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_c$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_f$) \
#pwellformed($cal(D)$, $Delta$, $#tbot($tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tfnptr($#ov($tau_k$)$, $tau$)$) &::=
  (forall k, #pwellformed($cal(D)$, $Delta$, $tau_k$))
  and #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$) &::= #kw("true") \
#pwellformed($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$)
  &::= #jcompat($cal(D)$, $tau_0$, $tau_1$) and \
  & quad #pwellformed($cal(D)$, $Delta$, $tau_0$)
    and #pwellformed($cal(D)$, $Delta$, $tau_1$)
$
]

We lift well-formedness pointwise to environments:
$
#pwellformed($cal(D)$, $Delta$, $Omega$) ::= forall (x, tau) in Omega,
  #pwellformed($cal(D)$, $Delta$, $tau$).
$
