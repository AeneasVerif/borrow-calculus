#import "../helpers.typ": *
= Well-Formedness <sec-well-formed>

*Definition ($#box[#raw("well_formed")]$):*
A type is well formed in a type-variable context $Delta$ when every type
variable it mentions is bound by $Delta$, the promised and current types of
every mutable borrow are compatible, every ADT type (folded or unfolded) refers
to a declared type with the arity declared for it, and every constructor
application selects a declared constructor whose fields have the layout that
constructor declares. The predicate recursively checks both sides of mutable
borrows, the type recorded by a bottom annotation, and all other types.
$
#pwellformed($cal(D)$, $Delta$, $tau_"lit"$) &::= #kw("true") \
#pwellformed($cal(D)$, $Delta$, $a$) &::= #tyvarcontains($Delta$, $a$) \
#pwellformed($cal(D)$, $Delta$, $(#ov($tau_i$)$)) &::=
  forall i, #pwellformed($cal(D)$, $Delta$, $tau_i$) \
#pwellformed($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) &::=
  exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and \
  & quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length") and \
  & quad forall j. thin #pwellformed($cal(D)$, $Delta$, $tau_j$) \
#pwellformed($cal(D)$, $Delta$, $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$) &::=
  #pwellformed($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) and \
  & quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad quad n < #dfield($T_d$, "constructors").#kw("length") and \
  & quad quad #dfield(dcons($T_d$, $n$), "fields").#kw("length") = #ov($upsilon$).#kw("length") and \
  & quad quad #kw("let") sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
    #dat($T_d$, "typeVars", $j$) |-> tau_j} #kw("in") \
  & quad quad quad forall k. thin jcompat(cal(D), #tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), upsilon_k) and \
  & quad forall k. thin #pwellformed($cal(D)$, $Delta$, $upsilon_k$) \
#pwellformed($cal(D)$, $Delta$, $#tbox($tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_c$) and
  #pwellformed($cal(D)$, $Delta$, $tau_p$) and #pwellformed($cal(D)$, $Delta$, $tau_c$) \
#pwellformed($cal(D)$, $Delta$, $#tshrb($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tmutl($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$) \
#pwellformed($cal(D)$, $Delta$, $#tbot($tau$)$) &::= #pwellformed($cal(D)$, $Delta$, $tau$)
$

We lift well-formedness pointwise to environments:
$
#pwellformed($cal(D)$, $Delta$, $Omega$) ::= forall (x, tau) in Omega,
  #pwellformed($cal(D)$, $Delta$, $tau$).
$
