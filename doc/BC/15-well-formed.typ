#import "../helpers.typ": *
= Well-Formedness

*Definition ($#box[#raw("well_formed")]$):*
A type is well formed when the promised and current types of every mutable
borrow are compatible, and every ADT type (folded or unfolded) refers to a
declared type with the arity declared for it. The predicate recursively checks
both sides of mutable borrows and all other type payloads. Bottom annotations
are ignored.
$
#pwellformed($cal(D)$, $tau_"lit"$) &::= #kw("true") \
#pwellformed($cal(D)$, $a$) &::= #kw("true") \
#pwellformed($cal(D)$, $(#ov($tau_i$)$)) &::=
  forall i, #pwellformed($cal(D)$, $tau_i$) \
#pwellformed($cal(D)$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) &::=
  (#dmem($cal(D)$, $Tau$) and
    #dfield(dlookup($cal(D)$, $Tau$), "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and \
  & quad quad #dfield(dlookup($cal(D)$, $Tau$), "typeVars").#kw("length") = #ov($tau$).#kw("length")) and \
  & quad forall j. thin #pwellformed($cal(D)$, $tau_j$) \
#pwellformed($cal(D)$, $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$) &::=
  (#dmem($cal(D)$, $Tau$) and
    #dfield(dlookup($cal(D)$, $Tau$), "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and \
  & quad quad #dfield(dlookup($cal(D)$, $Tau$), "typeVars").#kw("length") = #ov($tau$).#kw("length")) and \
  & quad forall j. thin #pwellformed($cal(D)$, $tau_j$) and
  forall k. thin #pwellformed($cal(D)$, $upsilon_k$) \
#pwellformed($cal(D)$, $#tbox($tau$)$) &::= #pwellformed($cal(D)$, $tau$) \
#pwellformed($cal(D)$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  #jcompat($cal(D)$, $tau_p$, $tau_c$) and
  #pwellformed($cal(D)$, $tau_p$) and #pwellformed($cal(D)$, $tau_c$) \
#pwellformed($cal(D)$, $#tshrb($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $tau$) \
#pwellformed($cal(D)$, $#tmutl($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $tau$) \
#pwellformed($cal(D)$, $#tshrl($alpha^?$, $tau$)$) &::= #pwellformed($cal(D)$, $tau$) \
#pwellformed($cal(D)$, $#tbot($tau$)$) &::= #kw("true")
$

We lift well-formedness pointwise to environments:
$
#pwellformed($cal(D)$, $Omega$) ::= forall (x, tau) in Omega,
  #pwellformed($cal(D)$, $tau$).
$
