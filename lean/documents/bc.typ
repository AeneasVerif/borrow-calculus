#import "../../doc/helpers.typ": *
#import "dctx-shim.typ": *
#set page(paper: "a4", margin: 1.2cm)
#set figure(gap: 1.5em)
#set heading(numbering: "1.")
#show figure: set block(breakable: true)

= Borrow Calculus (BC)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [TyVar-Copy],
      $#tyvarconstraint($"name"$, $#tycapcopy$) in Delta."constraints"$,
      $#jtycopy($Delta$, $"name"$)$,
    ) $,
    $ #nrule(
      name: [TyVar-Move],
      $#tyvarconstraint($"name"$, $#tycapmove$) in Delta."constraints"$,
      $#jtymove($Delta$, $"name"$)$,
    ) $,
    $ #nrule(
      name: [TyVar-Forget],
      $#tyvarconstraint($"name"$, $#tycapforget($"inside"$)$) in Delta."constraints"$,
      $#jtyforget($Delta$, $"name"$, $"inside"$)$,
    ) $,
  )
],
  caption: [Type-variable constraint rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Refl],
      $$,
      $#jlftle($Gamma$, $beta^?$, $beta^?$)$,
    ) $,
    $ #nrule(
      name: [Lft-Assum],
      $(#lconstr($alpha$, $beta$)) in Gamma."constraints"$,
      $#jlftle($Gamma$, $alpha$, $beta$)$,
    ) $,
    $ #nrule(
      name: [Lft-Trans],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jlftle($Gamma$, $beta^?$, $gamma^?$)$,
      $#jlftle($Gamma$, $alpha^?$, $gamma^?$)$,
    ) $,
    $ #nrule(
      name: [Lft-Eq],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jlftle($Gamma$, $beta^?$, $alpha^?$)$,
      $#jlftEq($Gamma$, $alpha^?$, $beta^?$)$,
    ) $,
    $ #nrule(
      name: [Lft-Dead-Le],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#jlftle($Gamma$, $alpha^?$, $beta^?$)$,
    ) $,
  )
],
  caption: [Lifetime constraint rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Dead],
      $alpha in.not Gamma."live"$,
      $#jlftdead($Gamma$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [Lft-Empty-Dead],
      $$,
      $#jlftdead($Gamma$, $emptyset$)$,
    ) $,
  )
],
  caption: [Dead lifetime rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Compat-Refl],
      $$,
      $#jcompat($D$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-Symm],
      $#jcompat($D$, $tau'$, $tau$)$,
      $#jcompat($D$, $tau$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Trans],
      $#jcompat($D$, $tau$, $tau''$) quad #jcompat($D$, $tau''$, $tau'$)$,
      $#jcompat($D$, $tau$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jcompat($D$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jcompat($D$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $#jcompat($D$, $tau_(1)$, $tau'_(1)$) quad #jcompat($D$, $tau_(2)$, $tau'_(2)$)$,
      $#jcompat($D$, $#tmutb($alpha^?$, $tau_(1)$, $tau_(2)$)$, $#tmutb($beta^?$, $tau'_(1)$, $tau'_(2)$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jcompat($D$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jcompat($D$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jcompat($D$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jcompat($D$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jcompat($D$, $#tbot($tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(alpha s\) = #kw("len")\(alpha s'\)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jcompat($D$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Compat-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #jcompat($D$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad n < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $n$, $alpha s'$, $tau s'$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jcompat($D$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $)
],
  caption: [Compatibility rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Refl],
      $$,
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$)$, $#jssubtype($D$, $Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jssubtype($D$, $Delta$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($D$, $tau$, $tau_(p)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $#tbot($tau_(p)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $v_(0)$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $v_(0)$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jssubtype($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(alpha s'\) quad forall i < #kw("len")\(alpha s\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $alpha s_(i)$, $alpha s'_(i)$)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #vssubtype($D$, $Delta$, $Gamma$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jssubtype($D$, $Delta$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $alpha s'$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad n < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $n$, $alpha s'$, $tau s'$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jssubtype($D$, $Delta$, $Gamma$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$, $#dfieldtypes($T_(d)$, $0$, $alpha s$, $tau s$) = tau f quad #kw("len")\(tau f\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(tau f\), #jssubtype($D$, $Delta$, $Gamma$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tcons($T$, $0$, $alpha s'$, $tau s'$, $upsilon s$)$)$,
    ) $)
],
  caption: [Shared subtyping rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $v_(0)$, $v_(1)$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $v_(1)$, $v_(2)$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $v_(0)$, $v_(2)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jsubtype($D$, $Delta$, $Gamma$, $#fsetinsert($beta^?$, $Α$)$, $tau$, $tau'$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Subsumed],
      grid(columns: 1, align: center, row-gutter: 0.5em, $beta^? in Α quad #jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $tau$) quad #jcompat($D$, $tau_(b)$, $tau$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $v_(0)$)$, $#jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $v_(0)$)$, $#jcompat($D$, $v_(0)$, $#tshrb($alpha^?$, $tau$)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $v_(0)$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $Α$, $tau$, $tau'$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $tau$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Same],
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jsubtype($D$, $Delta$, $Gamma$, $#fsetinsert($alpha^?$, $Α$)$, $tau$, $tau'$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(alpha s'\) quad forall i < #kw("len")\(alpha s\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $alpha s_(i)$, $alpha s'_(i)$)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #vsubtype($D$, $Delta$, $Gamma$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $alpha s'$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad n < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $n$, $alpha s'$, $tau s'$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$, $#dfieldtypes($T_(d)$, $0$, $alpha s$, $tau s$) = tau f quad #kw("len")\(tau f\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(tau f\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $alpha s$, $tau s$)$, $#tcons($T$, $0$, $alpha s'$, $tau s'$, $upsilon s$)$)$,
    ) $)
],
  caption: [Subtyping rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau$)$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $"name"$, $"inside"'$) quad "inside"' arrow.r.double "inside"$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i < #kw("len")\(tau s\), #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau s_(i)$)$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($D$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $tau_(c)$, $tau_(p)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#lltrue$, $tau_(c)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$)$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tmutl($beta^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$) or (exists gamma, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$))$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tshrl($beta^?$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad T_(d)."forget" = #psome($C$)$, $C."inside" arrow.r.double "inside" quad #padtlftforgettable($D$, $Gamma$, $T$, $alpha s$)$, $forall j < #kw("len")\(tau s\), forall "inside"_(j), C."vars"_(j) = "inside"_(j) arrow.r.double #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $"inside"_(j)$, $tau s_(j)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tadt($T$, $alpha s$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\)$, $#kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\)$, $forall k < #kw("len")\(upsilon s\), #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $upsilon s_(k)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\)$, $#kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad #kw("len")\(T_(d)."constructors"\) = 1$, $#dfieldtypes($T_(d)$, $0$, $alpha s$, $tau s$) = tau f$, $forall k < #kw("len")\(tau f\), #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau f_(k)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tadt($T$, $alpha s$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tbot($tau$)$)$,
    ) $,
  )
],
  caption: [Forgettable rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $#elookup($Omega$, $π."pos"$) = tau quad #jreadty($tau$, $π."projs"$, $tau'$)$,
      $#jenvread($Omega$, $π$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($tau$, $#nil$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tbox($tau$))$, $#pderef :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($tau_(c)$, $Pi$, $tau'$)$,
      $#jreadty($(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $#pderef :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tmutl($alpha^?$, $tau$))$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tshrb($alpha^?$, $tau$))$, $#pderef :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrl($alpha^?$, $tau$)$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $tau s_(i) = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#ttuple($tau s$)$, $#pfield($i$) :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $upsilon s_(f) = upsilon_(f) quad #jreadty($upsilon_(f)$, $Pi$, $tau'$)$,
      $#jreadty($(#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $tau'$)$,
    ) $,
  )
],
  caption: [Path read rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $#elookup($Omega$, $π."pos"$) = tau quad #jwritety($tau$, $π."projs"$, $tau_(n)$, $tau'$)$,
      $#jenvwrite($Omega$, $π$, $tau_(n)$, $#eupdate($Omega$, $π."pos"$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($tau$, $#nil$, $tau_(n)$, $tau_(n)$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tbox($tau$))$, $#pderef :: Pi$, $tau_(n)$, $#tbox($tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($tau_(c)$, $Pi$, $tau_(n)$, $tau'_(c)$)$,
      $#jwritety($(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $#pderef :: Pi$, $tau_(n)$, $#tmutb($alpha^?$, $tau_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-MutableLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tmutl($alpha^?$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tshrb($alpha^?$, $tau$))$, $#pderef :: Pi$, $tau_(n)$, $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($#tshrl($alpha^?$, $tau$)$, $#ploan :: Pi$, $tau_(n)$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-FieldTuple],
      $tau s_(i) = tau quad #jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($#ttuple($tau s$)$, $#pfield($i$) :: Pi$, $tau_(n)$, $#ttuple($#kw("set")\(tau s, i, tau'\)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-FieldCons],
      $upsilon s_(f) = upsilon_(f) quad #jwritety($upsilon_(f)$, $Pi$, $tau_(n)$, $upsilon'$)$,
      $#jwritety($(#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $tau_(n)$, $#tcons($T$, $n$, $alpha s$, $tau s$, $#kw("set")\(upsilon s, f, upsilon'\)$)$)$,
    ) $)
],
  caption: [Path write rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#efindpos($Omega$, $p."var"$) = i quad #elookup($Omega$, $i$) = tau$, $#jplacetyg($Gamma$, $tau$, $p."elems"$, $k$, $tau'$, $Pi$)$),
      $#jplaceg($Gamma$, $Omega$, $p$, $k$, $tau'$, $#tpath($i$, $Pi$)$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplacetyg($Gamma$, $tau$, $#nil$, $k$, $tau$, $#nil$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#tbox($tau$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $k = #kmut or k = #kimmut or k = #knoshrderef or (exists beta, k = #kderef($beta$) and #jlftle($Gamma$, $beta$, $alpha$)) quad #jplacetyg($Gamma$, $tau_(c)$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or (exists beta, k = #kderef($beta$) and #jlftle($Gamma$, $beta$, $alpha$))$, $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$),
      $#jplacetyg($Gamma$, $(#tshrb($alpha$, $tau$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != #kmut quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#tshrl($rho^?$, $tau$)$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-MutableLoan],
      $#jlftdead($Gamma$, $alpha^?$) quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#tmutl($alpha^?$, $tau$))$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $tau s_(i) = tau quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#ttuple($tau s$)$, $#pfield($i$) :: P$, $k$, $tau'$, $#pfield($i$) :: Pi$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Field-Cons],
      $upsilon s_(f) = upsilon_(f) quad #jplacetyg($Gamma$, $upsilon_(f)$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: P$, $k$, $tau'$, $#pfield($f$) :: Pi$)$,
    ) $)
],
  caption: [Place evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copyable-Literal],
      $$,
      $#jcopyable($Delta$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Var],
      $#jtycopy($Delta$, $"name"$)$,
      $#jcopyable($Delta$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#jcopyable($Delta$, $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $forall i < #kw("len")\(tau s\), #jcopyable($Delta$, $tau s_(i)$)$,
      $#jcopyable($Delta$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $#jcopyable($Delta$, $tau$)$,
      $#jcopyable($Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
  )
],
  caption: [Copyable types],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jcopy($Delta$, $#tlit($tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $"name"$)$,
      $#jcopy($Delta$, $#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#jcopy($Delta$, $#tshrb($alpha$, $tau$)$, $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jcopy($Delta$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jcopy($Delta$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jcopy($Delta$, $tau$, $v'$)$,
      $#jcopy($Delta$, $#tshrl($alpha^?$, $tau$)$, $v'$)$,
    ) $,
  )
],
  caption: [Copy rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Op-Move],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau$, $π$) quad #vmoveable($D$, $Delta$, $tau$)$, $#jenvwrite($Omega$, $π$, $#tbot($tau$)$, $Omega'$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#omove($p$)$, $tau$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau$, $π$) quad #jcopy($Delta$, $tau$, $tau'$)$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocopy($p$)$, $tau'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#olit($"lv"$)$, $#vtype($"lv"$)$, $Omega$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Op-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(tau s\) = #kw("len")\("ops"\)$, $forall i < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $Omega s_(i)$, $"ops"_(i)$, $tau s_(i)$, $Omega s_((i + 1))$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#otuple($"ops"$)$, $#ttuple($tau s$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Op-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau "args"\)$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau "args", #jallvalid($Gamma$, $tau$) quad forall tau in tau "args", #pwellformed($D$, $Delta$, $tau$)$, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(upsilon s\) = #kw("len")\("ops"\)$, $forall k < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $Omega s_(k)$, $"ops"_(k)$, $upsilon s_(k)$, $Omega s_((k + 1))$) quad #dfieldtypes($T_(d)$, $n$, $alpha s$, $tau "args"$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\) quad forall k < #kw("len")\(upsilon s\), #jcompat($D$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau "args"$, $"ops"$)$, $#tcons($T$, $n$, $alpha s$, $tau "args"$, $upsilon s$)$, $Omega'$)$,
    ) $)
],
  caption: [Operand evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-Op],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $tau$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rop($"op"$)$, $tau$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_(c)$, $π$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$)$, $#jallvalid($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jenvwrite($Omega$, $π$, $#tmutl($alpha$, $tau_(p)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rmutbrw($p$)$, $#tmutb($beta$, $tau_(p)$, $tau_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $tau_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jssubtype($D$, $Delta$, $Gamma$, $tau_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$)$, $#jenvwrite($Omega$, $π$, $#tshrl($alpha$, $tau_(a)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($p$)$, $#tshrb($beta$, $tau_(c)$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tshrb($alpha$, $tau_(l)$)$, $π_(b)$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$) quad #jplacetyg($Gamma$, $tau_(l)$, $P$, $#kderef($beta$)$, $tau_(a)$, $Pi$)$, $#jssubtype($D$, $Delta$, $Gamma$, $tau_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#tshrb($beta$, $tau_(c)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $#tshrl($alpha$, $tau_(l)$)$, $π$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #jplacetyg($Gamma$, $tau_(l)$, $P$, $#kderef($beta$)$, $tau_(a)$, $Pi$)$, $#jssubtype($D$, $Delta$, $Gamma$, $tau_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#tshrb($beta$, $tau_(c)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $#tlit($#tbool$)$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $"op"$)$, $#tlit($#tbool$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"_(1)$, $#tlit($#tu32$)$, $Omega_(1)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $"op"_(2)$, $#tlit($#tu32$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($#badd$, $"op"_(1)$, $"op"_(2)$)$, $#tlit($#tu32$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $tau_("inner")$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rnew($"op"$)$, $#tbox($tau_("inner")$)$, $Omega'$)$,
    ) $,
  )
],
  caption: [Rvalue evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Assign],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $"rv"$, $tau_("rv")$, $Omega_(1)$)$, $#jplaceg($Gamma$, $Omega_(1)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$) quad #jcompat($D$, $tau_("rv")$, $tau_("dest")$)$, $#jenvwrite($Omega_(1)$, $π_("dest")$, $tau_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eassign($p$, $"rv"$)$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega_(2)$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eabort$, $#fsetsingleton($#oabort$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#enop$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ereturn$, $#fsetsingleton($#ostate($#rreturn$, $Gamma$, $Omega$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ebreak($n$)$, $#fsetsingleton($#ostate($#rbreak($n$)$, $Gamma$, $Omega$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#econtinue($n$)$, $#fsetsingleton($#ostate($#rcontinue($n$)$, $Gamma$, $Omega$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tbox($tau$)$, $π$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau$)$, $#jcompat($D$, $tau_(b)$, $#tbox($tau$)$) quad #jenvwrite($Omega$, $π$, $#tbot($tau_(b)$)$, $Omega'$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#efree($p$)$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega'$)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Switch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $tau_("lit")$, $Omega'$) quad #pislit($tau_("lit")$)$, $"fallback"^? = emptyset arrow.r.double forall "lv", #vtype($"lv"$) = tau_("lit") arrow.r.double exists "br", "br" in "branches" and "br"."fst" = "lv"$, $forall i, forall "br", "branches"_(i) = "br" arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega'$, $"br"."snd"$, $"outs" \(i\)$)$, $forall i, forall "br", "branches"_(i) = "br" arrow.r.double "outs" \(i\) <= "Out"$, $forall b_("other"), "fallback"^? = #psome($b_("other")$) arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega'$, $b_("other")$, $"out"_("other")$)$, $forall b_("other"), "fallback"^? = #psome($b_("other")$) arrow.r.double "out"_("other") <= "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eswitch($"op"$, $"branches"$, $"fallback"^?$)$, $"Out"$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Match-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $π$)$, $"branches"_(l) = (n, b_(l)) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b_(l)$, $"Out"_(l)$)$, $"Out"_(l) <= "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ematch($p$, $"branches"$)$, $"Out"$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Match-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tadt($T$, $alpha s$, $tau s$)$, $π$) quad #dlookupeq($D$, $T$, $T_(d)$) quad forall "br" in "branches", "br"."fst" < #kw("len")\(T_(d)."constructors"\)$, $forall n < #kw("len")\(T_(d)."constructors"\), exists "br", "br" in "branches" and "br"."fst" = n$, $forall k, forall "br", "branches"_(k) = "br" arrow.r.double #jenvwrite($Omega$, $π$, $#tcons($T$, $"br"."fst"$, $alpha s$, $tau s$, $(#dfieldtypes($T_(d)$, $"br"."fst"$, $alpha s$, $tau s$))$)$, $Omega s \(k\)$)$, $forall k, forall "br", "branches"_(k) = "br" arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega s \(k\)$, $"br"."snd"$, $"outs" \(k\)$)$, $forall k, forall "br", "branches"_(k) = "br" arrow.r.double "outs" \(k\) <= "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ematch($p$, $"branches"$)$, $"Out"$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Loop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(f)$) quad #jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega_(f)$) quad #jallvalid($Gamma_(f)$, $Omega_(f)$) quad #jevalblock($D$, $Delta$, $Gamma_(f)$, $Omega_(f)$, $b$, $"Out"_(b)$)$, $forall o in "Out"_(b), forall r, forall Gamma', forall Omega', o = #ostate($r$, $Gamma'$, $Omega'$) arrow.r.double r != #runit$, $forall o in "Out"_(b), forall Gamma', forall Omega', o = #ostate($#rcontinue($0$)$, $Gamma'$, $Omega'$) arrow.r.double #jlftctxle($Gamma'$, $Gamma_(f)$) and #jsubenv($D$, $Delta$, $Gamma'$, $Omega'$, $Omega_(f)$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eloop($b$)$, ${o' | exists o, o in "Out"_(b) and #olift($o$) = o'}$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-Call],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau s, #jallvalid($Gamma$, $tau$)$, $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$) quad forall tau in tau s, #pendable($D$, $Delta$, $Gamma$, $emptyset$, $tau$)$, $forall c in f_(d)."lifetimeConstraints", #jlftle($Gamma$, $#lsubstfun($f_(d)$, $alpha s$, $c."shorter"$)$, $#lsubstfun($f_(d)$, $alpha s$, $c."longer"$)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), forall "inside", tau s_(j) = tau_(j) arrow.r.double #dforgetclause($f_(d)$, $j$) = "inside" arrow.r.double #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $"inside"$, $tau_(j)$)$, $Omega s \(0\) = Omega$, $forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $Omega s \(k\)$, $"op"_(k)$, $upsilon s \(k\)$, $Omega s \((k + 1)\)$)$, $& forall k < #kw("len")\("ops"\), forall x, forall tau_(k), f_(d)."inputs"_(k) = (x, tau_(k)) \
  & quad arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $tau_(k)$)$)$, $#jplaceg($Gamma$, $Omega s \(#kw("len")\("ops"\)\)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$)$, $#jcompat($D$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $f_(d)."output"$)$, $tau_("dest")$) quad #jenvwrite($Omega s \(#kw("len")\("ops"\)\)$, $π_("dest")$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $f_(d)."output"$)$, $Omega'$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#fsetinsert($#oabort$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega'$)$)$)$)$,
    ) $))
],
  caption: [Statement evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Block-Empty],
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
      $#jevalblock($D$, $Delta$, $Gamma$, $Omega$, $#nil$, $#fsetsingleton($#ostate($#runit$, $Gamma'$, $Omega'$)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Block-Seq],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$) quad #jevalstmt($D$, $Delta$, $Gamma'$, $Omega'$, $s$, $"Out"_(s)$)$, $forall o in "Out"_(s), forall Gamma_(o), forall Omega_(o), o = #ostate($#runit$, $Gamma_(o)$, $Omega_(o)$) arrow.r.double #jevalblock($D$, $Delta$, $Gamma_(o)$, $Omega_(o)$, $b_("tail")$, $"cont" \(o\)$)$, $forall o in "Out"_(s), forall Gamma_(o), forall Omega_(o), o != #ostate($#runit$, $Gamma_(o)$, $Omega_(o)$) arrow.r.double "cont" \(o\) = #fsetsingleton($o$)$),
      $#jevalblock($D$, $Delta$, $Gamma$, $Omega$, $s :: b_("tail")$, ${o' | exists o, o in "Out"_(s) and o' in "cont" \(o\)}$)$,
    ) $)
],
  caption: [Block evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [End-Literal],
      $$,
      $#jend($D$, $Gamma$, $#tlit($l$)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [End-Var],
      $$,
      $#jend($D$, $Gamma$, $#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [End-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($D$, $Gamma$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [End-Box],
      $#jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tbox($tau_(0)$)$, $#tbox($tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$)$, $#jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jend($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($emptyset$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$)$, $#jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jend($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tshrb($emptyset$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tshrb($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tmutl($alpha^?$, $tau_(0)$)$, $#tmutl($emptyset$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tmutl($alpha^?$, $tau_(0)$)$, $#tmutl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($emptyset$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-Bottom],
      $#jcompat($D$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tbot($tau_(0)$)$, $#tbot($tau'_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-Adt],
      $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$,
      $#jend($D$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $#endlftargs($Gamma$, $alpha s$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$, $#kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\) quad forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $#endlftargs($Gamma$, $alpha s$)$, $tau s'$, $upsilon s'$)$)$,
    ) $)
],
  caption: [BC lifetime-ending rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Literal],
      $$,
      $#jstrongend($D$, $Gamma$, $#tlit($l$)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($D$, $Gamma$, $#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jstrongend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jstrongend($D$, $Gamma$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Gamma$, $#tbox($tau_(0)$)$, $#tbox($tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(b)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jstrongend($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$)$, $#jstrongend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jstrongend($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(b)$, $#tshrb($alpha^?$, $tau_(0)$)$)$,
      $#jstrongend($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tshrb($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Gamma$, $#tmutl($alpha^?$, $tau_(0)$)$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Gamma$, $#tmutl($alpha^?$, $tau_(0)$)$, $#tmutl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Gamma$, $#tshrl($alpha^?$, $tau_(0)$)$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Gamma$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $#jcompat($D$, $tau_(b)$, $tau'_(b)$)$,
      $#jstrongend($D$, $Gamma$, $#tbot($tau_(b)$)$, $#tbot($tau'_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Adt],
      $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jstrongend($D$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$,
      $#jstrongend($D$, $Gamma$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $#endlftargs($Gamma$, $alpha s$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jstrongend($D$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$, $#kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\) quad forall k < #kw("len")\(upsilon s\), #jstrongend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jstrongend($D$, $Gamma$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $#endlftargs($Gamma$, $alpha s$)$, $tau s'$, $upsilon s'$)$)$,
    ) $)
],
  caption: [BC strong lifetime-ending rules],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #ppolarityok($#vcovar$, $p$, $q$) &::= q = p $,
    $ #ppolarityok($#vcontra$, $p$, $q$) &::= q = #polflip($p$) $,
    $ #ppolarityok($#vinv$, $p$, $q$) &::= #lltrue $,
  )
],
  caption: [Polarity of a position inside a variance],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tlit($l$)$) &::= #lltrue $,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tvar($"name"$)$) &::= #lltrue $,
    $ & #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#ttuple($tau s$)$) ::= \
  & quad forall tau in tau s, #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) $,
    $ & #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$) ::= \
  & quad #kw("if") thin #jlftdead($#lkillset($Gamma$, $Alpha$)$, $alpha^?$) \
  & quad #kw("then") p = #polpos \
  & quad arrow.r.double #jforgetbc($D$, $Delta$, $#lkillset($Gamma$, $Alpha$)$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$) \
  & quad #kw("else") #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $#polflip($p$)$, $tau_(p)$) \
  & quad and #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $tau_(c)$) $,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tshrb($alpha^?$, $tau$)$) &::= #lltrue $,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tmutl($alpha^?$, $tau$)$) &::= #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) $,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tshrl($alpha^?$, $tau$)$) &::= #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) $,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tbox($tau$)$) &::= #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) $,
    $ & #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tadt($T$, $alpha s$, $tau s$)$) ::= \
  & quad #padtlftok($D$, $Gamma$, $Alpha$, $T$, $alpha s$, $tau s$) \
  & quad and exists T_(d), #dlookupeq($D$, $T$, $T_(d)$) \
  & quad and forall j < #kw("len")\(tau s\), forall q, #ppolarityok($#dtyvariance($T_(d)$, $j$)$, $p$, $q$) \
  & quad arrow.r.double #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $q$, $tau s_(j)$) $,
    $ & #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tcons($T$, $n$, $alpha s$, $tau s$, $upsilon s$)$) ::= \
  & quad #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tadt($T$, $alpha s$, $tau s$)$) \
  & quad and forall upsilon in upsilon s, #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $upsilon$) $,
    $ #pstrongendable($D$, $Delta$, $Gamma$, $Alpha$, $p$, $#tbot($tau$)$) &::= #lltrue $,
  )
],
  caption: [Strong endability of a BC type],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendablelifetimectx($Gamma$, $Alpha$) quad #pendable($D$, $Delta$, $Gamma$, $Alpha$, $Omega$)$, $#jend($D$, $#lkillset($Gamma$, $Alpha$)$, $Omega$, $Omega'$) quad Gamma' = #lkillset($Gamma$, $Alpha$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega'$) quad #jallvalid($Gamma$, $Omega'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Equiv],
      $#jlftctxle($Gamma$, $Gamma'$) quad #jlftctxle($Gamma'$, $Gamma$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#pfresh($Gamma$, $alpha$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddlive($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CollapseLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma \(alpha\) = beta quad #jlftEq($Gamma$, $alpha$, $beta$) quad alpha in.not Gamma."frozen"$, $forall alpha', alpha' != alpha arrow.r.double sigma \(alpha'\) = alpha'$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#lsubst($sigma$, $Gamma$)$, $#lsubst($sigma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma : #kw("Lifetime") arrow #kw("Lifetime") quad #kw("injective") thin sigma$, $forall alpha in Gamma."frozen", sigma \(alpha\) = alpha quad #lsubst($sigma$, $Gamma$) = Gamma'$, $#lsubst($sigma$, $Omega$) = Omega'$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
  )
],
  caption: [BC reorganization rules (without reflexivity and transitivity)],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-Literal],
      $$,
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Var],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(T_(d)."typeVars"\) quad T_(d)."typeVars"_(i)."name" = a$, $p <= T_(d)."typeVars"_(i)."variance"$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tvar($a$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Tuple],
      $forall i < #kw("len")\(tau s\), #pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau s_(i)$)$,
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#ttuple($tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(T_(d)."lifetimes"\) quad T_(d)."lifetimes"_(i)."name" = alpha quad p <= T_(d)."lifetimes"_(i)."variance"$, $not ("shared") arrow.r.double #pwfvariance($D$, $"shared"$, $#vreverse($p$)$, $T_(d)$, $tau_(p)$) quad #pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(c)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tmutb($alpha$, $tau_(p)$, $tau_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(T_(d)."lifetimes"\) quad T_(d)."lifetimes"_(i)."name" = alpha$, $p <= T_(d)."lifetimes"_(i)."variance"$, $#pwfvariance($D$, $#lltrue$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tshrb($alpha$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(T_(d)."lifetimes"\) quad T_(d)."lifetimes"_(i)."name" = alpha$, $#vreverse($p$) <= T_(d)."lifetimes"_(i)."variance"$, $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tmutl($alpha$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedLoan-Regular],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(T_(d)."lifetimes"\) quad T_(d)."lifetimes"_(i)."name" = alpha$, $#vreverse($p$) <= T_(d)."lifetimes"_(i)."variance"$, $#pwfvariance($D$, $#llfalse$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $#llfalse$, $p$, $T_(d)$, $#tshrl($alpha$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedLoan-Shared],
      $#pwfvariance($D$, $#lltrue$, $p$, $T_(d)$, $tau_(0)$)$,
      $#pwfvariance($D$, $#lltrue$, $p$, $T_(d)$, $#tshrl($alpha$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Box],
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(0)$)$,
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tbox($tau_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $U$, $U_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(U_(d)."lifetimes"\)$, $forall i < #kw("len")\(alpha s\), exists l, exists "hl", alpha s_(i) = T_(d)."lifetimes"_(l)."name" and #vcompose($p$, $#dlftvariance($U_(d)$, $i$)$) <= T_(d)."lifetimes"_(l)."variance"$, $#kw("len")\(tau s\) = #kw("len")\(U_(d)."typeVars"\)$, $forall j < #kw("len")\(tau s\), #pwfvariance($D$, $"shared"$, $#vcompose($p$, $#dtyvariance($U_(d)$, $j$)$)$, $T_(d)$, $tau s_(j)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tadt($U$, $alpha s$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tadt($U$, $alpha s$, $tau s$)$)$, $forall k < #kw("len")\(upsilon s\), #pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $upsilon s_(k)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tcons($U$, $n$, $alpha s$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-Bottom],
      $$,
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tbot($tau_(0)$)$)$,
    ) $,
  )
],
  caption: [Well-formed variance rules],
)

#pagebreak()

= Low-Level Borrow Calculus (LLBC)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Literal],
      $$,
      $#jtollbc($D$, $Delta$, $#avlit($"lv"$)$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Var],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avvar($a$, $v_(0)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("ws"\)$, $forall i < #kw("len")\("vs"\), #jtollbc($D$, $Delta$, $"vs"_(i)$, $"ws"_(i)$)$),
      $#jtollbc($D$, $Delta$, $#ttuple($"vs"$)$, $#ttuple($"ws"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-MutableLoan],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(f)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_(s)$)$, $#vml($ell$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-MutableBorrow],
      $#jtollbc($D$, $Delta$, $v_(c)$, $w_(c)$)$,
      $#jtollbc($D$, $Delta$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $#vmb($ell$, $w_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-DeadMutableBorrow-None],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#pnone$)$, $#vbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadMutableBorrow-Some],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_(0)$)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-CyclicMutableLoan],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(f)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau_(s)$)$, $#vcml($ell$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-CyclicMutableBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $tau$) quad #jtollbc($D$, $Delta$, $v_(c)$, $w_(c)$)$,
      $#jtollbc($D$, $Delta$, $#avcmb($ell$, $alpha^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$, $#vcmb($ell$, $tau$, $w_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-VirtualMutableLoan],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau_(s)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-FakeMutableLoan],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avfml($alpha^?$, $v_(0)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-SharedLoan],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w_(0)$)$,
      $#jtollbc($D$, $Delta$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_(0)$)$, $#vsl($ell$, $w_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-SharedBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau$)$, $tau'$)$,
      $#jtollbc($D$, $Delta$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#vsb($ell$, $P$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-DeadSharedBorrow-None],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tshrb($alpha^?$, $tau$)$)$, $tau'$)$,
      $#jtollbc($D$, $Delta$, $#avdsb($alpha^?$, $tau$, $#pnone$)$, $#vbot($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadSharedBorrow-Some],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avdsb($alpha^?$, $tau$, $#psome($v_(0)$)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Box],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w_(0)$)$,
      $#jtollbc($D$, $Delta$, $#tbox($v_(0)$)$, $#vbox($w_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #kw("len")\("vs"\) = #kw("len")\("ws"\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau s_(j)$)$, $tau s'_(j)$) quad forall k < #kw("len")\("vs"\), #jtollbc($D$, $Delta$, $"vs"_(k)$, $"ws"_(k)$)$),
      $#jtollbc($D$, $Delta$, $#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$, $#vadt($T$, $n^?$, $tau s'$, $"ws"$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Bottom-None],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau$)$, $tau'$)$,
      $#jtollbc($D$, $Delta$, $#avbot($#pnone$, $tau$)$, $#vbot($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Bottom-Some],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avbot($#psome($v_(0)$)$, $tau$)$, $w$)$,
    ) $,
  )
],
  caption: [Conversion from LLBCα values to LLBC],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Env-Empty],
      $$,
      $#jtollbc($D$, $Delta$, $#llbcEnv($#nil$)$, $#bnil$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Env-Frame],
      $#jtollbc($D$, $Delta$, $Omega'_(r)$, $Omega'_(l)$)$,
      $#jtollbc($D$, $Delta$, $#epushframe($Omega'_(r)$)$, $#epushframe($Omega'_(l)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-Env-Binding],
      $#jtollbc($D$, $Delta$, $v$, $w$) quad #jtollbc($D$, $Delta$, $Omega'_(r)$, $Omega'_(l)$)$,
      $#jtollbc($D$, $Delta$, $#llbcEnv($(#ebinding($b$, $v$)) :: #llbcEnv($Omega'_(r)$)$)$, $#llbcCons($b$, $w$, $Omega'_(l)$)$)$,
    ) $)
],
  caption: [Conversion from LLBCα environments to LLBC],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Outcome-Abort],
      $$,
      $#jtollbc($D$, $Delta$, $#oabort$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Outcome-OutOfFuel],
      $$,
      $#jtollbc($D$, $Delta$, $#ooutoffuel$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Outcome-State],
      $#jtollbc($D$, $Delta$, $Omega_(r)$, $Omega_(l)$)$,
      $#jtollbc($D$, $Delta$, $#ostate($r$, $Gamma$, $Omega_(r)$)$, $#llbcState($r$, $Omega_(l)$)$)$,
    ) $,
  )
],
  caption: [Conversion from LLBCα outcomes to LLBC],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $#elookup($Omega$, $π."pos"$) = v_(0) quad #jreadty($v_(0)$, $π."projs"$, $v$)$,
      $#jenvread($Omega$, $π$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($v$, $#nil$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v_(0)$, $Q$, $w$)$,
      $#jreadty($(#vbox($v_(0)$))$, $#pderef :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_(0)$, $Q$, $w$)$,
      $#jreadty($(#vmb($ell$, $v_(0)$))$, $#pderef :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v_(0)$, $Q$, $w$)$,
      $#jreadty($(#vsl($ell$, $v_(0)$))$, $#ploan :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-CyclicMutableBorrow],
      $#jreadty($v_(0)$, $Q$, $w$)$,
      $#jreadty($(#vcmb($ell$, $tau$, $v_(0)$))$, $#pcycle :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $"vs"_(f) = v_(f) quad #jreadty($v_(f)$, $Q$, $w$)$,
      $#jreadty($#ttuple($"vs"$)$, $#pfield($f$) :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $"vs"_(f) = v_(f) quad #jreadty($v_(f)$, $Q$, $w$)$,
      $#jreadty($(#vadt($T$, $n^?$, $tau s$, $"vs"$))$, $#pfield($f$) :: Q$, $w$)$,
    ) $,
  )
],
  caption: [LLBC read rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $#elookup($Omega$, $π."pos"$) = v quad #jwritety($v$, $π."projs"$, $w$, $v'$)$,
      $#jenvwrite($Omega$, $π$, $w$, $#eupdate($Omega$, $π."pos"$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#nil$, $w$, $w$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v_(0)$, $Q$, $w$, $v'_(0)$)$,
      $#jwritety($(#vbox($v_(0)$))$, $#pderef :: Q$, $w$, $#vbox($v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_(0)$, $Q$, $w$, $v'_(0)$)$,
      $#jwritety($(#vmb($ell$, $v_(0)$))$, $#pderef :: Q$, $w$, $#vmb($ell$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v_(0)$, $Q$, $w$, $v'_(0)$)$,
      $#jwritety($(#vsl($ell$, $v_(0)$))$, $#ploan :: Q$, $w$, $#vsl($ell$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v_(0)$, $Q$, $w$, $v'_(0)$)$,
      $#jwritety($(#vcmb($ell$, $tau$, $v_(0)$))$, $#pcycle :: Q$, $w$, $#vcmb($ell$, $tau$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $"vs"_(f) = v_(f) quad #jwritety($v_(f)$, $Q$, $w$, $v'_(f)$)$,
      $#jwritety($#ttuple($"vs"$)$, $#pfield($f$) :: Q$, $w$, $#ttuple($#kw("set")\("vs", f, v'_(f)\)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-FieldAdt],
      $"vs"_(f) = v_(f) quad #jwritety($v_(f)$, $Q$, $w$, $v'_(f)$)$,
      $#jwritety($(#vadt($T$, $n^?$, $tau s$, $"vs"$))$, $#pfield($f$) :: Q$, $w$, $#vadt($T$, $n^?$, $tau s$, $#kw("set")\("vs", f, v'_(f)\)$)$)$,
    ) $)
],
  caption: [LLBC write rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#ecurfindpos($Omega$, $p."var"$) = i quad #elookup($Omega$, $i$) = v_(0)$, $#llbcPlaceVal($Omega$, $#tpath($i$, $#nil$)$, $v_(0)$, $p."elems"$, $k$, $v$, $π$)$),
      $#jplace($Omega$, $p$, $k$, $v$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#llbcPlaceVal($Omega$, $π$, $v$, $#nil$, $k$, $v$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#llbcPlaceVal($Omega$, $π plus.double [#pderef]$, $v_(0)$, $Q$, $k$, $w$, $π'$)$,
      $#llbcPlaceVal($Omega$, $π$, $(#vbox($v_(0)$))$, $#pderef :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#llbcPlaceVal($Omega$, $π plus.double [#pderef]$, $v_(0)$, $Q$, $k$, $w$, $π'$)$,
      $#llbcPlaceVal($Omega$, $π$, $(#vmb($ell$, $v_(0)$))$, $#pderef :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vsl($ell$, $v_(l)$)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P_(b) plus.double Q$, $#kimmut$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $(#vsb($ell$, $P_(b)$, $tau$))$, $#pderef :: Q$, $#kimmut$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != #kmut quad #llbcPlaceVal($Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $w$, $π'$)$,
      $#llbcPlaceVal($Omega$, $π$, $(#vsl($ell$, $v_(0)$))$, $P$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#vcmb($ell$, $tau_(b)$, $v_(c)$)$)$, $#llbcPlaceVal($Omega$, $π_(b) plus.double [#pcycle]$, $v_(c)$, $P$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $(#vcml($ell$, $tau_(l)$))$, $P$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(f) = v_(f)$, $#llbcPlaceVal($Omega$, $π plus.double [#pfield($f$)]$, $v_(f)$, $Q$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $#ttuple($"vs"$)$, $#pfield($f$) :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(f) = v_(f)$, $#llbcPlaceVal($Omega$, $π plus.double [#pfield($f$)]$, $v_(f)$, $Q$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $(#vadt($T$, $n^?$, $tau s$, $"vs"$))$, $#pfield($f$) :: Q$, $k$, $w$, $π'$)$,
    ) $,
  )
],
  caption: [LLBC place evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#llbcCopy($D$, $#avlit($"lv"$)$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#llbcCopy($D$, $#vsb($ell$, $P$, $tau$)$, $#vsb($ell$, $P$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("ws"\)$, $forall i < #kw("len")\("vs"\), #llbcCopy($D$, $"vs"_(i)$, $"ws"_(i)$)$),
      $#llbcCopy($D$, $#ttuple($"vs"$)$, $#ttuple($"ws"$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#llbcCopy($D$, $v_(0)$, $w$)$,
      $#llbcCopy($D$, $#vsl($ell$, $v_(0)$)$, $w$)$,
    ) $,
  )
],
  caption: [LLBC copy rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Literal],
      $$,
      $#llbcMoveable($Omega$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Tuple],
      $forall w in "vs", #llbcMoveable($Omega$, $w$)$,
      $#llbcMoveable($Omega$, $#ttuple($"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Adt],
      $forall w in "vs", #llbcMoveable($Omega$, $w$)$,
      $#llbcMoveable($Omega$, $#vadt($T$, $n^?$, $tau s$, $"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#llbcMoveable($Omega$, $#vmb($ell$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#llbcMoveable($Omega$, $#vcmb($ell$, $tau$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#llbcMoveable($Omega$, $#vsb($ell$, $P$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#llbcMoveable($Omega$, $#vbox($v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $$,
      $#llbcMoveable($Omega$, $#vbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcNoSharedBorrow($Omega$, $ell$)$, $#llbcMoveable($Omega$, $v_(0)$)$),
      $#llbcMoveable($Omega$, $#vsl($ell$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vcml($ell$, $tau$)$) quad #jenvwrite($Omega$, $π_(l)$, $#vbot($tau$)$, $Omega'$)$, $#jenvread($Omega'$, $π_(b)$, $#vcmb($ell$, $tau_(b)$, $v_(c)$)$) quad #llbcMoveable($Omega'$, $v_(c)$)$),
      $#llbcMoveable($Omega$, $#vcml($ell$, $tau$)$)$,
    ) $,
  )
],
  caption: [LLBC moveability rules],
)

#v(2em)

#figure(
[
  #align(center, text(size: 8pt, $ #nrule(
      name: [Ops-Eval],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\("vs"\) = #kw("len")\("ops"\)$, $forall k < #kw("len")\("ops"\), #llbcEval($D$, $#llbcConsAnonList($#kw("reverse")\(#kw("take")\("vs", k\)\)$, $Omega s_(k)$)$, $"ops"_(k)$, $"vs"_(k)$, $#llbcConsAnonList($#kw("reverse")\(#kw("take")\("vs", k\)\)$, $Omega s_((k + 1))$)$)$),
      $#llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega'$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Op-Move],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kmut$, $v$, $π$) quad #llbcMoveable($Omega$, $v$)$, $#llbcCompatible($D$, $v$, $tau_("bot")$) quad #jenvwrite($Omega$, $π$, $#vbot($tau_("bot")$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#omove($p$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplace($Omega$, $p$, $#kimmut$, $v$, $π$) quad #llbcCopy($D$, $v$, $w$)$,
      $#llbcEval($D$, $Omega$, $#ocopy($p$)$, $w$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#llbcEval($D$, $Omega$, $#olit($"lv"$)$, $#avlit($"lv"$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Tuple],
      $#llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega'$)$,
      $#llbcEval($D$, $Omega$, $#otuple($"ops"$)$, $#ttuple($"vs"$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Op-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $#llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega'$) quad #dfieldtypes($T_(d)$, $n$, $alpha s$, $tau s$) = tau_(f) quad #kw("len")\("vs"\) = #kw("len")\(tau_(f)\)$, $forall k < #kw("len")\("vs"\), #llbcCompatible($D$, $"vs"_(k)$, $tau_(f)_(k)$)$),
      $#llbcEval($D$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau s$, $"ops"$)$, $#vadt($T$, $#psome($n$)$, $tau s$, $"vs"$)$, $Omega'$)$,
    ) $)
],
  caption: [LLBC operand evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-Op],
      $#llbcEval($D$, $Omega$, $"op"$, $v$, $Omega'$)$,
      $#llbcEval($D$, $Omega$, $#rop($"op"$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #efresh($Omega$, $ell$)$, $#llbcCompatible($D$, $v_(c)$, $tau$) quad #jenvwrite($Omega$, $π$, $#vml($ell$, $tau$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rmutbrw($p$)$, $#vmb($ell$, $v_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#knoshrderef$, $v_(c)$, $π$) quad #efresh($Omega$, $ell$)$, $#llbcCompatible($D$, $v_(c)$, $tau$) quad #jenvwrite($Omega$, $π$, $#vsl($ell$, $v_(c)$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rshrbrw($p$)$, $#vsb($ell$, $#nil$, $tau$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kimmut$, $#vsb($ell$, $P_(b)$, $tau_(b)$)$, $π_(b)$) quad #jenvread($Omega$, $π_(l)$, $#vsl($ell$, $v_(l)$)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P_(b) plus.double P$, $#kimmut$, $v_(c)$, $π$) quad #llbcCompatible($D$, $v_(c)$, $tau$)$),
      $#llbcEval($D$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#vsb($ell$, $(P_(b) plus.double P)$, $tau$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#knoshrderef$, $#vsl($ell$, $v_(l)$)$, $π_(l)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P$, $#kimmut$, $v_(c)$, $π$)$, $#llbcCompatible($D$, $v_(c)$, $tau$)$),
      $#llbcEval($D$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#vsb($ell$, $P$, $tau$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#llbcEval($D$, $Omega$, $"op"$, $#avlit($#lvbool($b$)$)$, $Omega'$)$,
      $#llbcEval($D$, $Omega$, $#runop($#uneg$, $"op"$)$, $#avlit($#lvbool($not b$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"_(0)$, $#avlit($#lvu32($n$)$)$, $Omega_(1)$)$, $#llbcEval($D$, $Omega_(1)$, $"op"_(1)$, $#avlit($#lvu32($m$)$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rbinop($#badd$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvu32($n + m$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#llbcEval($D$, $Omega$, $"op"$, $v_(c)$, $Omega'$)$,
      $#llbcEval($D$, $Omega$, $#rnew($"op"$)$, $#vbox($v_(c)$)$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBC rvalue evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#llbcReorg($D$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#llbcReorg($D$, $Omega$, $Omega_(1)$) quad #llbcReorg($D$, $Omega_(1)$, $Omega'$)$,
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SharedBorrow],
      $#jenvread($Omega$, $π$, $#vsb($ell$, $P$, $tau$)$) quad #jenvwrite($Omega$, $π$, $#vbot($#tshrb($#lerased$, $tau$)$)$, $Omega'$)$,
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SharedLoan],
      $#jenvread($Omega$, $π$, $#vsl($ell$, $v$)$) quad #jenvwrite($Omega$, $π$, $v$, $Omega'$)$,
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SharedLoan-Fresh],
      $#jenvread($Omega$, $π$, $v$) quad #efresh($Omega$, $ell$) quad #jenvwrite($Omega$, $π$, $#vsl($ell$, $v$)$, $Omega'$)$,
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#vmb($ell$, $v$)$) quad #jenvread($Omega$, $π_(l)$, $#vml($ell$, $tau_(l)$)$)$, $#llbcDisjoint($π_(b)$, $π_(l)$) quad #llbcHasLayout($D$, $#vmb($ell$, $v$)$, $tau_(b)$)$, $#jenvwrite($Omega$, $π_(b)$, $#vbot($tau_(b)$)$, $Omega_(1)$) quad #jenvwrite($Omega_(1)$, $π_(l)$, $v$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-MutableBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#vmb($ell$, $v$)$) quad #jreadty($v$, $Pi_(l)$, $#vml($ell$, $tau_(l)$)$)$, $#jwritety($v$, $Pi_(l)$, $#vcml($ell$, $tau_(l)$)$, $v'$)$, $#llbcHasLayout($D$, $#vmb($ell$, $v$)$, $tau_(b)$)$, $#jenvwrite($Omega$, $π_(b)$, $#vcmb($ell$, $tau_(b)$, $v'$)$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#vcmb($ell$, $tau_(b)$, $v$)$) quad #jenvread($Omega$, $π_(l)$, $#vcml($ell$, $tau_(l)$)$)$, $#llbcDisjoint($π_(b)$, $π_(l)$) quad #jenvwrite($Omega$, $π_(b)$, $#vbot($tau_(b)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $v$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBC reorganization rules],
)

#v(2em)

#figure(
[
  #align(center, $ #nrule(
      name: [Call-Init],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\) quad #llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega_(m)$)$, $#kw("len")\("vs"\) = #kw("len")\(f_(d)."inputs"\) quad forall k < #kw("len")\("vs"\), #llbcCompatible($D$, $"vs"_(k)$, $#tsubst($#llbcCallSubst($f_(d)$, $alpha s$, $tau s$)$, $f_(d)."inputs"_(k)."snd"$)$)$),
      $#llbcCallInit($D$, $Omega$, $f$, $alpha s$, $tau s$, $"ops"$, $#tsubst($#llbcCallSubst($f_(d)$, $alpha s$, $tau s$)$, $f_(d)."body"$)$, $#epushcallframe($#denvcall($f_(d)$, $#llbcCallSubst($f_(d)$, $alpha s$, $tau s$)$, $"vs"$)$, $Omega_(m)$)$)$,
    ) $)
],
  caption: [LLBC call initialization],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eabort$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#enop$, $#llbcState($#runit$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#ereturn$, $#llbcState($#rreturn$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#ebreak($m$)$, $#llbcState($#rbreak($m$)$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#econtinue($m$)$, $#llbcState($#rcontinue($m$)$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Assign],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$) quad #jplace($Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π$)$, $#llbcMoveable($#econsanon($v_("rv")$, $Omega_(1)$)$, $v_("dest")$)$, $#llbcValuesCompatible($D$, $v_("rv")$, $v_("dest")$)$, $#jenvwrite($Omega_(1)$, $π$, $v_("rv")$, $Omega_(2)$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#llbcState($#runit$, $#epushanon($Omega_(2)$, $v_("dest")$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kmut$, $#vbox($v$)$, $π$) quad #llbcMoveable($Omega$, $v$)$, $#llbcCompatible($D$, $#vbox($v$)$, $tau_("bot")$) quad #jenvwrite($Omega$, $π$, $#vbot($tau_("bot")$)$, $Omega_(1)$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#efree($p$)$, $#llbcState($#runit$, $#epushanon($Omega_(1)$, $v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"$, $#avlit($"lv"$)$, $Omega'$) quad "branches"_(i) = ("lv", b_(i))$, $#llbcEvalStmt($D$, $Omega'$, $n$, $b_(i)$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eswitch($"op"$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"$, $#avlit($"lv"$)$, $Omega'$) quad forall "br" in "branches", "br"."fst" != "lv"$, $#llbcEvalStmt($D$, $Omega'$, $n$, $b_("other")$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eswitch($"op"$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Match],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcReorg($D$, $Omega$, $Omega_(1)$)$, $#jplace($Omega_(1)$, $p$, $#kimmut$, $#vadt($T$, $#psome($c$)$, $tau s$, $"vs"$)$, $π$)$, $"branches"_(l) = (c, b_(l)) quad #llbcEvalStmt($D$, $Omega_(1)$, $n$, $b_(l)$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#ematch($p$, $"branches"$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $0$, $#eloop($b$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEvalStmt($D$, $Omega$, $n'$, $b$, $#llbcState($#rcontinue($0$)$, $Omega'$)$)$, $#llbcEvalStmt($D$, $Omega'$, $n'$, $#eloop($b$)$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n' + 1$, $#eloop($b$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Exit],
      $#llbcEvalStmt($D$, $Omega$, $n'$, $b$, $o$) quad #olift($o$) = o'$,
      $#llbcEvalStmt($D$, $Omega$, $n' + 1$, $#eloop($b$)$, $o'$)$,
    ) $,
    $ #nrule(
      name: [Eval-Call-OutOfFuel],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $0$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#ooutoffuel$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Call-Body-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcCallInit($D$, $Omega$, $f$, $alpha s$, $tau s$, $"ops"$, $b$, $Omega_(e)$) quad #llbcEvalStmt($D$, $Omega_(e)$, $n'$, $b$, $#llbcState($#rreturn$, $Omega_(1)$)$) quad #llbcEval($D$, $Omega_(1)$, $#omove($#xout$)$, $v_("out")$, $Omega_(2)$)$, $#jplace($#epopframe($Omega_(2)$)$, $p$, $#kmut$, $v_("dest")$, $π$) quad #llbcMoveable($#econsanon($v_("out")$, $#epopframe($Omega_(2)$)$)$, $v_("dest")$)$, $#llbcValuesCompatible($D$, $v_("out")$, $v_("dest")$) quad #jenvwrite($#epopframe($Omega_(2)$)$, $π$, $v_("out")$, $Omega_(4)$)$),
      $#llbcEvalStmt($D$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#llbcState($#runit$, $#epushanon($Omega_(4)$, $v_("dest")$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Call-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcCallInit($D$, $Omega$, $f$, $alpha s$, $tau s$, $"ops"$, $b$, $Omega_(e)$)$, $#llbcEvalStmt($D$, $Omega_(e)$, $n'$, $b$, $o$) quad o = #oabort or o = #ooutoffuel$),
      $#llbcEvalStmt($D$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $o$)$,
    ) $,
  )
],
  caption: [LLBC statement evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Block-Empty],
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#nil$, $#llbcState($#runit$, $Omega'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcReorg($D$, $Omega$, $Omega_(1)$) quad #llbcEvalStmt($D$, $Omega_(1)$, $n$, $s$, $#llbcState($#runit$, $Omega_(2)$)$)$, $#llbcEvalStmt($D$, $Omega_(2)$, $n$, $b'$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $s :: b'$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Exit],
      $#llbcReorg($D$, $Omega$, $Omega_(1)$) quad #llbcEvalStmt($D$, $Omega_(1)$, $n$, $s$, $o$) quad not (#oisunit($o$))$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $s :: b'$, $o$)$,
    ) $,
  )
],
  caption: [LLBC block evaluation rules],
)

#pagebreak()

= LLBC#super[$alpha$]

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $#elookup($Omega$, $π."pos"$) = v_(0) quad #jreadty($v_(0)$, $π."projs"$, $v$)$,
      $#jenvread($Omega$, $π$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($v$, $#nil$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-Var],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avvar($"name"$, $v_("inner")$))$, $#pvar :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v_(0)$, $Pi$, $v'$)$,
      $#jreadty($(#tbox($v_(0)$))$, $#pderef :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_(c)$, $Pi$, $v'$)$,
      $#jreadty($(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $#pderef :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DeadMutableBorrow],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_("inner")$)$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DeadSharedBorrow],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avdsb($alpha^?$, $tau$, $#psome($v_("inner")$)$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-CyclicMutableBorrow],
      $#jreadty($v_(c)$, $Pi$, $v'$)$,
      $#jreadty($(#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$))$, $#pcycle :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualMutableLoan],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FakeMutableLoan],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avfml($alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualBottom],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($#avbot($#psome($v_("inner")$)$, $tau$)$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $"vs"_(i) = v_(i) quad #jreadty($v_(i)$, $Pi$, $v'$)$,
      $#jreadty($#ttuple($"vs"$)$, $#pfield($i$) :: Pi$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Read-FieldAdt],
      $upsilon s_(f) = upsilon_(f) quad #jreadty($upsilon_(f)$, $Pi$, $v'$)$,
      $#jreadty($(#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $v'$)$,
    ) $)
],
  caption: [Path read rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $#elookup($Omega$, $π."pos"$) = v quad #jwritety($v$, $π."projs"$, $v_(n)$, $v'$)$,
      $#jenvwrite($Omega$, $π$, $v_(n)$, $#eupdate($Omega$, $π."pos"$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#nil$, $v_(n)$, $v_(n)$)$,
    ) $,
    $ #nrule(
      name: [Write-Var],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avvar($"name"$, $v_("inner")$))$, $#pvar :: Pi$, $v_(n)$, $#avvar($"name"$, $"out"'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v_(0)$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#tbox($v_(0)$))$, $#pderef :: Pi$, $v_(n)$, $#tbox($"out"'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_("cur")$, $Pi$, $v_(n)$, $v'_("cur")$)$,
      $#jwritety($(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_("cur")$))$, $#pderef :: Pi$, $v_(n)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v'_("cur")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-DeadMutableBorrow],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_("inner")$)$))$, $#pbot :: Pi$, $v_(n)$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($"out"'$)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-DeadSharedBorrow],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avdsb($alpha^?$, $tau$, $#psome($v_("inner")$)$))$, $#pbot :: Pi$, $v_(n)$, $#avdsb($alpha^?$, $tau$, $#psome($"out"'$)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v_(c)$, $Pi$, $v_(n)$, $v'_(c)$)$,
      $#jwritety($(#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$))$, $#pcycle :: Pi$, $v_(n)$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $#ploan :: Pi$, $v_(n)$, $#avvml($alpha_(0)$, $alpha$, $"out"'$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-FakeMutableLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avfml($alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v_(n)$, $#avfml($alpha^?$, $"out"'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($#avbot($#psome($v_("inner")$)$, $tau$)$, $#pbot :: Pi$, $v_(n)$, $#avbot($#psome($"out"'$)$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v_(n)$, $#avsl($"vis"$, $ell$, $alpha^?$, $"out"'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-FieldTuple],
      $"vs"_(i) = v_(i) quad #jwritety($v_(i)$, $Pi$, $v_(n)$, $v_(i')$)$,
      $#jwritety($#ttuple($"vs"$)$, $#pfield($i$) :: Pi$, $v_(n)$, $#ttuple($#kw("set")\("vs", i, v_(i')\)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-FieldAdt],
      $upsilon s_(f) = upsilon_(f) quad #jwritety($upsilon_(f)$, $Pi$, $v_(n)$, $upsilon'$)$,
      $#jwritety($(#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $v_(n)$, $#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $#kw("set")\(upsilon s, f, upsilon'\)$)$)$,
    ) $)
],
  caption: [Path write rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#ecurfindpos($Omega$, $"place"."var"$) = i quad #elookup($Omega$, $i$) = v$, $#jplaceval($Gamma$, $Omega$, $#tpath($i$, $#nil$)$, $v$, $"place"."elems"$, $k$, $v'$, $π$)$),
      $#jplaceg($Gamma$, $Omega$, $"place"$, $k$, $v'$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplaceval($Gamma$, $Omega$, $π$, $v$, $#nil$, $k$, $v$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(0)$, $Q$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#tbox($v_(0)$))$, $#pderef :: Q$, $k$, $v'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $k = #kmut or k = #kimmut or k = #knoshrderef quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jlftle($Gamma$, $gamma$, $alpha_(0)$) quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $#kderef($gamma$)$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $#kderef($gamma$)$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π'$, $#avsl($"vis"$, $ell$, $beta^?$, $"vl"$)$) quad k = #kimmut or (exists gamma, k = #kderef($gamma$) and #jlftle($Gamma$, $gamma$, $alpha_(0)$))$, $#jplaceval($Gamma$, $Omega$, $π' plus.double [#ploan]$, $"vl"$, $P_(b) plus.double P'$, $k$, $v'$, $π''$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$))$, $#pderef :: P'$, $k$, $v'$, $π''$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PlaceProj-Enter-DeadMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or (exists beta, k = #kderef($beta$))$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_(0)$)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or (exists beta, k = #kderef($beta$))$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avdsb($alpha^?$, $tau$, $#psome($v_(0)$)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k != #kmut$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsl($"vis"$, $ell$, $alpha^?$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or (exists beta, k = #kderef($beta$))$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau_("seq")$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-FakeMutableLoan],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avfml($alpha^?$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_("bc")$, $v_(c)$)$)$, $#jplaceval($Gamma$, $Omega$, $π_(b) plus.double [#pcycle]$, $v_(c)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau_("seq")$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $#avbot($#psome($v_(0)$)$, $tau$)$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(i) = v_(i)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $k$, $v'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Field-Adt],
      $upsilon s_(f) = upsilon_(f) quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pfield($f$)]$, $upsilon_(f)$, $Q$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Q$, $k$, $v'$, $π'$)$,
    ) $)
],
  caption: [Place evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [OuterLoans-Base],
      $$,
      $#jouterloans($Omega$, $Α$, $π$, $v$, $#nil$, $Α$, $π$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Deref-Box],
      $#jouterloans($Omega$, $Α$, $π plus.double [#pderef]$, $v_(0)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#tbox($v_(0)$))$, $#pderef :: Q$, $Α'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Enter-SharedLoan],
      $#jouterloans($Omega$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($alpha^?$, $Α$) thin #kw("else") thin Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#avsl($"vis"$, $ell$, $alpha^?$, $v_(0)$))$, $P$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [OuterLoans-Enter-VirtualMutableLoan],
      $#jouterloans($Omega$, $Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau_("seq")$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-FakeMutableLoan],
      $#jouterloans($Omega$, $Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#avfml($alpha^?$, $v_(0)$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-DeadMutableBorrow],
      $#jouterloans($Omega$, $Α$, $π plus.double [#pbot]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_(0)$)$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-DeadSharedBorrow],
      $#jouterloans($Omega$, $Α$, $π plus.double [#pbot]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#avdsb($alpha^?$, $tau$, $#psome($v_(0)$)$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_("bc")$, $v_(c)$)$)$, $#jouterloans($Omega$, $Α$, $π_(b) plus.double [#pcycle]$, $v_(c)$, $P$, $Α'$, $π'$)$),
      $#jouterloans($Omega$, $Α$, $π$, $(#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau_("seq")$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-VirtualBottom],
      $#jouterloans($Omega$, $Α$, $π plus.double [#pbot]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $#avbot($#psome($v_(0)$)$, $tau$)$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Field-Tuple],
      $"vs"_(i) = v_(i) quad #jouterloans($Omega$, $Α$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $Α'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Field-Adt],
      $upsilon s_(f) = upsilon_(f) quad #jouterloans($Omega$, $Α$, $π plus.double [#pfield($f$)]$, $upsilon_(f)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Omega$, $Α$, $π$, $(#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Q$, $Α'$, $π'$)$,
    ) $)
],
  caption: [LLBCα rules for the shared loans enclosing a value],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToBc-Literal],
      $$,
      $#jtobc($#avlit($"lv"$)$, $#vtype($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Var],
      $$,
      $#jtobc($#avvar($"name"$, $v_("inner")$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\("vs"\), #jtobc($"vs"_(i)$, $tau s_(i)$)$),
      $#jtobc($#ttuple($"vs"$)$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan-Visible],
      $$,
      $#jtobc($#avml($#lltrue$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $#tmutl($alpha$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan-Hidden],
      $$,
      $#jtobc($#avml($#llfalse$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $#platest($tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_(c)$, $tau_(c)$)$,
      $#jtobc($#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadMutBorrow],
      $$,
      $#jtobc($#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-VirtualMutLoan],
      $$,
      $#jtobc($#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $#tmutl($alpha$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-CyclicMutLoan-Visible],
      $$,
      $#jtobc($#avcml($#lltrue$, $ell$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $#tmutl($alpha^?$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-CyclicMutLoan-Hidden],
      $$,
      $#jtobc($#avcml($#llfalse$, $ell$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $#platest($tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-CyclicMutBorrow],
      $$,
      $#jtobc($#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-FakeMutableLoan],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($alpha^?$, $tau_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan-Visible],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($#avsl($#lltrue$, $ell$, $alpha^?$, $v_("inner")$)$, $#tshrl($alpha^?$, $tau_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan-Hidden],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($#avsl($#llfalse$, $ell$, $alpha^?$, $v_("inner")$)$, $tau_("inner")$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc($#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$)$, $#tshrb($alpha^?$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadSharedBorrow],
      $$,
      $#jtobc($#avdsb($alpha^?$, $tau_(b)$, $v_("inner")^?$)$, $#tshrb($alpha^?$, $tau_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToBc-Adt],
      $$,
      $#jtobc($#avadt($T$, $n^?$, $#llfalse$, $alpha s$, $tau s$, $"vs"$)$, $#tadt($T$, $alpha s$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToBc-Cons],
      $#kw("len")\("vs"\) = #kw("len")\(mu s\) quad forall k < #kw("len")\("vs"\), #jtobc($"vs"_(k)$, $mu s_(k)$)$,
      $#jtobc($#avadt($T$, $n$, $#lltrue$, $alpha s$, $tau s$, $"vs"$)$, $#tcons($T$, $n$, $alpha s$, $tau s$, $mu s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToBc-Box],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($#tbox($v_("inner")$)$, $#tbox($tau_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Bottom],
      $$,
      $#jtobc($#avbot($v_("inner")^?$, $tau_("inner")$)$, $#tbot($tau_("inner")$)$)$,
    ) $,
  )
],
  caption: [Conversion to BC],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Literal],
      $$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avlit($"lv"$)$, $#vtype($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $#tyvarcontains($Delta$, $"name"$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#tvar($"name"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jshared_type($D$, $Delta$, $Gamma$, $v_(c)$, $tau'_(c)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avcmb($ell$, $alpha^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type($D$, $Delta$, $Gamma$, $#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Skip],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_("inner")$)$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau_(0)$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau_(b)$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avdsb($alpha^?$, $tau_(b)$, $v_("inner")^?$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow-Skip],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avdsb($alpha^?$, $tau_(b)$, $#psome($v_("inner")$)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type($D$, $Delta$, $Gamma$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type($D$, $Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#tbox($v_("inner")$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\("vs"\), #jshared_type($D$, $Delta$, $Gamma$, $"vs"_(i)$, $tau s_(i)$)$),
      $#jshared_type($D$, $Delta$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($D$, $tau_(0)$, $tau_(b)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avbot($v_("inner")^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avbot($#psome($v_("inner")$)$, $tau_(0)$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #jcompat($D$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad m < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $m$, $alpha s'$, $tau s'$) = tau f quad #kw("len")\("vs"\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\("vs"\), forall "hk"', #jshared_type($D$, $Delta$, $Gamma$, $"vs"_(k)$, $tau f_(k)$)$),
      $#jshared_type($D$, $Delta$, $Gamma$, $#avadt($T$, $m$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$, $#tadt($T$, $alpha s'$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($D$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad #kw("len")\("vs"\) = #kw("len")\(mu s\)$, $forall k < #kw("len")\("vs"\), #jshared_type($D$, $Delta$, $Gamma$, $"vs"_(k)$, $mu s_(k)$)$),
      $#jshared_type($D$, $Delta$, $Gamma$, $#avadt($T$, $n$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$, $#tcons($T$, $n$, $alpha s'$, $tau s'$, $mu s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($D$, $v$, $tau_(b)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $v$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $v$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#jshared_type($D$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $v$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $v$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $v$, $#tshrb($alpha^?$, $tau_(b)$)$)$,
      $#jshared_type($D$, $Delta$, $Gamma$, $v$, $#tshrb($alpha^?$, $tau_(b)$)$)$,
    ) $,
  )
],
  caption: [Shared subtyping from LLBCα values to BC types],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v'$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(0)$, $v_(1)$)$, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetunion($Λ$, $#loansOf($v_(0)$)$)$, $v_(1)$, $v_(2)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(0)$, $v_(2)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubv($D$, $Delta$, $Gamma$, $emptyset$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $(#avmb($ell$, $alpha_(0)$, $beta^?$, $tau'_(p)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$, $(#avdmb($beta^?$, $tau'_(p)$, $tau'_(c)$, $v_("inner")^?$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau$, $tau'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $(#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $beta^?$, $tau'$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau$, $tau'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avdsb($alpha^?$, $tau$, $v_("inner")^?$)$, $(#avdsb($beta^?$, $tau'$, $v_("inner")^?$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $(#avml($"vis"'$, $ell$, $alpha_(0)$, $beta$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad #jtobc($v'_("inner")$, $tau_(v)$)$, $#jsubtype($D$, $#tyvartobc($Delta$)$, $#lkill($Gamma$, $alpha_(0)$)$, $Α$, $tau_(v)$, $tau_(f)$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $(#avvml($alpha_(0)$, $beta$, $v'_("inner")$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avfml($alpha^?$, $v_("inner")$)$, $(#avfml($beta^?$, $v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $tau_(f) :: tau_("seq")$, $v'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avfml($alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta^?$) or (exists gamma, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$))$, $#jsubv($D$, $Delta$, $Gamma$, $#kw("if") thin "vis"' thin #kw("then") thin #fsetinsert($beta^?$, $Α$) thin #kw("else") thin Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $(#avsl($"vis"'$, $ell$, $beta^?$, $v'_("inner")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#tbox($v_("inner")$)$, $(#tbox($v'_("inner")$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", i\) plus.double #kw("drop")\("vs", (i + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', i\)$)$)$)$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $#tadt($T$, $alpha s$, $tau s$)$, $#tadt($T$, $alpha s'$, $tau s'$)$) quad #kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall k < #kw("len")\("vs"\), #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", k\) plus.double #kw("drop")\("vs", (k + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', k\)$)$)$)$, $"vs"_(k)$, $"vs"'_(k)$)$, $& forall n, not ("cons"') \
  & quad arrow.r.double n^? = #psome($n$) \
  & quad arrow.r.double exists T_(d), #dlookupeq($D$, $T$, $T_(d)$) \
  & quad and n < #kw("len")\(T_(d)."constructors"\) \
  & quad and forall tau f, #dfieldtypes($T_(d)$, $n$, $alpha s'$, $tau s'$) = tau f \
  & quad arrow.r.double forall k < #kw("len")\("vs"'\), forall "hk"', exists mu, #jtobc($"vs"'_(k)$, $mu$) \
  & quad and #jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $mu$, $tau f_(k)$)$, $"cons"' arrow.r.double #oissome($n^?$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$, $(#avadt($T$, $n^?$, $"cons"'$, $alpha s'$, $tau s'$, $"vs"'$))$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $v'_("inner")$)$, $#jcompat($D$, $v'_("inner")$, $tau_(b)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $#avbot($#psome($v'_("inner")$)$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($D$, $tau$, $tau_(b)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avbot($#pnone$, $tau$)$, $#avbot($#pnone$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($D$, $tau$, $tau'$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $w_("inner")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $w_("inner")$) quad #jcompat($D$, $w_("inner")$, $tau'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avbot($#psome($v_("inner")$)$, $tau$)$, $#avbot($#psome($w_("inner")$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $v$)$, $#jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $v$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v$)$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcmb($ell$, $alpha^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$, $(#avcmb($ell$, $beta^?$, $tau'_(p)$, $tau'_(c)$, $v_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta^?$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $(#avcml($"vis"'$, $ell$, $beta^?$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $v$)$, $#jcompat($D$, $v$, $#tshrb($alpha^?$, $tau$)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $(#avdsb($alpha^?$, $tau$, $#psome($v$)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $v'_("inner")$) quad #jtobc($v'_("inner")$, $tau_(v)$)$, $#jsubtype($D$, $#tyvartobc($Delta$)$, $#lkill($Gamma$, $alpha$)$, $Α$, $tau_(v)$, $tau_(f)$)$, $#psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau_("seq")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $(#avvml($alpha$, $alpha$, $v'_("inner")$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Right],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $(#avfml($alpha^?$, $v'_("inner")$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $ell in.not Λ quad ell in.not #loansOf($v_("inner")$) quad not ("vis") arrow.r.double exists beta, beta^? in Α and #jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jsubv($D$, $Delta$, $Gamma$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($alpha^?$, $Α$) thin #kw("else") thin Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $(#avsl($"vis"$, $ell$, $alpha^?$, $v'_("inner")$))$)$,
    ) $)
],
  caption: [LLBCα subtyping rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $"name"$, $"inside"'$) quad "inside"' arrow.r.double "inside"$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avvar($"name"$, $v_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i < #kw("len")\("vs"\), #jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $"vs"_(i)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#ttuple($"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jtobc($v_(c)$, $tau_(c)$)$, $#jsubtype($D$, $#tyvartobc($Delta$)$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $tau_(c)$, $tau_(p)$)$, $#jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#lltrue$, $v_(c)$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avmb($ell$, $beta_(0)$, $beta^?$, $tau_(p)$, $v_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $tau_(c)$, $tau_(p)$)$, $#jforgetbc($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $#lltrue$, $tau_(c)$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#jforgetbc($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $"inside"$, $#tmutl($beta^?$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avcml($"vis"$, $ell$, $beta^?$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetbc($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avdmb($beta^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avml($"vis"$, $ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetbc($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$, $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $v_("inner")$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avvml($beta_(0)$, $beta$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $"inside" or #jlftdead($Gamma$, $beta^?$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avfml($beta^?$, $v_("inner")$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-SharedLoan],
      $"vis" arrow.r.double "inside" or #jlftdead($Gamma$, $beta^?$) or (exists gamma, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$)) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avsl($"vis"$, $ell$, $beta^?$, $v_("inner")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avsb($ell$, $P$, $beta_(0)$, $tau_(0)$, $beta^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avdsb($beta^?$, $tau$, $v_("inner")^?$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#tbox($v_("inner")$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad m < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\("vs"\) = #kw("len")\(#dcons($T_(d)$, $m$)."fields"\) quad not ("cons") arrow.r.double #jforgetbc($D$, $#tyvartobc($Delta$)$, $Gamma$, $Α$, $"inside"$, $#tadt($T$, $alpha s$, $tau s$)$)$, $forall k < #kw("len")\("vs"\), #jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $"vs"_(k)$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $(#avadt($T$, $m$, $"cons"$, $alpha s$, $tau s$, $"vs"$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#avbot($v_("inner")^?$, $tau$)$)$,
    ) $,
  )
],
  caption: [LLBCα forgettability rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avlit($"lv"$)$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $"name"$) quad #jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'_("inner")$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#avvar($"name"$, $v'_("inner")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-SharedBorrow],
      $#jssubtype($D$, $#tyvartobc($Delta$)$, $Gamma$, $tau_(0)$, $tau'$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jacopy($D$, $Delta$, $Gamma$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jacopy($D$, $Delta$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FakeMutableLoan-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadMutableBorrow-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_("inner")$)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadSharedBorrow-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v_("inner")$)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avbot($#psome($v_("inner")$)$, $tau$)$, $v'$)$,
    ) $,
  )
],
  caption: [Copy rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Literal],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Var],
      $#pamoveable($D$, $Delta$, $Omega$, $v_("inner")$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avvar($"name"$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Tuple],
      $forall w in "vs", #pamoveable($D$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#ttuple($"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Adt],
      $forall w in "vs", #pamoveable($D$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadMutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadSharedBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avdsb($alpha^?$, $tau$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#tbox($v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avbot($v^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-FakeMutableLoan],
      $#pamoveable($D$, $Delta$, $Omega$, $v_("inner")$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avfml($emptyset$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedLoan],
      $#pamoveable($D$, $Delta$, $Omega$, $v_("inner")$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avsl($"vis"$, $ell$, $emptyset$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcml($"vis"$, $ell$, $emptyset$, $tau_(f)$, $tau s$)$)$, $#jenvwrite($Omega$, $π_(l)$, $#avbot($#pnone$, $tau_(f)$)$, $Omega'$)$, $#jenvread($Omega'$, $π_(b)$, $#avcmb($ell$, $beta_(b)^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$)$, $#pamoveable($D$, $Delta$, $Omega'$, $v_(c)$)$),
      $#pamoveable($D$, $Delta$, $Omega$, $#avcml($"vis"$, $ell$, $emptyset$, $tau_(f)$, $tau s$)$)$,
    ) $,
  )
],
  caption: [LLBCα moveability rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Refine-Physical],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#elookup($Omega$, $i$) = v quad #jsubv($D$, $Delta$, $Gamma$, $emptyset$, $#loansOf($Omega$)$, $v$, $v'$)$, $#jenvwrite($Omega$, $#tpath($i$, $#nil$)$, $v'$, $Omega'$)$),
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Refine-Initial],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#elookup($Omega$, $i$) = v$, $#jreadty($v$, $Pi$, $#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$, $#jcompat($D$, $tau_(0)$, $tau'_(0)$)$, $#jwritety($v$, $Pi$, $#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau'_(0)$, $alpha^?$, $tau$)$, $v'$)$, $#jenvwrite($Omega$, $#tpath($i$, $#nil$)$, $v'$, $Omega'$)$),
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Refine-Current],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#elookup($Omega$, $i$) = v$, $#jreadty($v$, $Pi$, $#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$, $#jcompat($D$, $tau$, $tau'$)$, $#jwritety($v$, $Pi$, $#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau'$)$, $v'$)$, $#jenvwrite($Omega$, $#tpath($i$, $#nil$)$, $v'$, $Omega'$)$),
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Refine-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#elookup($Omega$, $i$) = v quad #prawcyclicrepr($D$, $v$, $v'$)$, $#jenvwrite($Omega$, $#tpath($i$, $#nil$)$, $v'$, $Omega'$)$),
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Refine-Refl],
      $$,
      $#jrefinestar($D$, $Delta$, $Gamma$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Refine-Step],
      $#jrefine($D$, $Delta$, $Gamma$, $Omega_(0)$, $Omega_(1)$) quad #jrefinestar($D$, $Delta$, $Gamma$, $Omega_(1)$, $Omega_(2)$)$,
      $#jrefinestar($D$, $Delta$, $Gamma$, $Omega_(0)$, $Omega_(2)$)$,
    ) $,
  )
],
  caption: [LLBCα environment refinement],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [UpdateView-Place],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#ecurfindpos($Omega$, $"place"."var"$) = i quad #elookup($Omega$, $i$) = v$, $#jupdateview($D$, $Delta$, $Gamma$, $emptyset$, $#loansOf($Omega$)$, $v$, $"place"."elems"$, $tau_(n)$, $v'$)$, $#jenvwrite($Omega$, $#tpath($i$, $#nil$)$, $v'$, $Omega'$)$),
      $#jupdateviewp($D$, $Delta$, $Gamma$, $Omega$, $"place"$, $tau_(n)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Base],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $v'$) quad #jtobc($v'$, $tau_(n)$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $#nil$, $tau_(n)$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [UpdateView-Deref-SharedBorrow],
      $alpha^? != emptyset quad #jplacetyg($Gamma$, $tau$, $Q$, $#kimmut$, $tau_(p)$, $Pi$) quad #jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $(#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$))$, $#pderef :: Q$, $tau_(n)$, $(#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau'_(0)$, $alpha^?$, $tau'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [UpdateView-Deref-Box],
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $w$, $Q$, $tau_(n)$, $w'$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $(#tbox($w$))$, $#pderef :: Q$, $tau_(n)$, $(#tbox($w'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [UpdateView-Deref-MutableBorrow],
      $#jupdateview($D$, $Delta$, $Gamma$, $emptyset$, $Λ$, $v_(c)$, $Q$, $tau_(n)$, $v'_(c)$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $tau_(n)$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [UpdateView-Enter-SharedLoan],
      $#jupdateview($D$, $Delta$, $Gamma$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($alpha^?$, $Α$) thin #kw("else") thin Α$, $Λ$, $w$, $P$, $tau_(n)$, $w'$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $(#avsl($"vis"$, $ell$, $alpha^?$, $w$))$, $P$, $tau_(n)$, $(#avsl($"vis"$, $ell$, $alpha^?$, $w'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [UpdateView-Enter-FakeMutableLoan],
      $#jlftdead($Gamma$, $alpha^?$) quad #jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $w$, $P$, $tau_(n)$, $w'$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $(#avfml($alpha^?$, $w$))$, $P$, $tau_(n)$, $(#avfml($alpha^?$, $w'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [UpdateView-Field-Tuple],
      $"vs"_(i) = v_(i) quad #jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(i)$, $Q$, $tau_(n)$, $v'_(i)$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $tau_(n)$, $#ttuple($#kw("set")\("vs", i, v'_(i)\)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [UpdateView-Field-Adt],
      $upsilon s_(f) = upsilon_(f) quad #jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $upsilon_(f)$, $Q$, $tau_(n)$, $upsilon'_(f)$)$,
      $#jupdateview($D$, $Delta$, $Gamma$, $Α$, $Λ$, $(#avadt($T$, $n^?$, $#lltrue$, $alpha s$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Q$, $tau_(n)$, $(#avadt($T$, $n^?$, $#lltrue$, $alpha s$, $tau s$, $#kw("set")\(upsilon s, f, upsilon'_(f)\)$))$)$,
    ) $))
],
  caption: [LLBCα view update rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Op-Move],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $π$) quad #pamoveable($D$, $Delta$, $Omega$, $v$)$, $#jtobc($v$, $tau_(v)$) quad #jcompat($D$, $tau_(v)$, $tau_("bot")$)$, $#jenvwrite($Omega$, $π$, $#avbot($#pnone$, $tau_("bot")$)$, $Omega'$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#omove($p$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $π$) quad #jacopy($D$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocopy($p$)$, $v'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#olit($"lv"$)$, $#avlit($"lv"$)$, $Omega$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Op-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\("vs"\) = #kw("len")\("ops"\)$, $forall i < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\("vs", i\)\), Omega s_(i)\)$, $"ops"_(i)$, $"vs"_(i)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\("vs", i\)\), Omega s_((i + 1))\)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#otuple($"ops"$)$, $#ttuple($"vs"$)$, $Omega'$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Op-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau "args"\)$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau "args", #jallvalid($Gamma$, $tau$) quad forall tau in tau "args", #pwellformed($D$, $#tyvartobc($Delta$)$, $tau$)$, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(upsilon s\) = #kw("len")\("ops"\)$, $forall k < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\(upsilon s, k\)\), Omega s_(k)\)$, $"ops"_(k)$, $upsilon s_(k)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\(upsilon s, k\)\), Omega s_((k + 1))\)$)$, $#dfieldtypes($T_(d)$, $n$, $alpha s$, $tau "args"$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau "args"$, $"ops"$)$, $#avadt($T$, $n$, $#lltrue$, $alpha s$, $tau "args"$, $upsilon s$)$, $Omega'$)$,
    ) $))
],
  caption: [Operand evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-Op],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $v$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rop($o$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #jtobc($v_(c)$, $tau_(c)$)$, $#jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $#avml($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rmutbrw($p$)$, $#avmb($ell$, $alpha$, $beta$, $tau_(p)$, $v_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jshared_type($D$, $Delta$, $Gamma$, $v_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $#avsl($#lltrue$, $ell$, $alpha$, $v_(a)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($p$)$, $#avsb($ell$, $#nil$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $π_(b)$) quad #jenvread($Omega$, $π_(l)$, $#avsl($"vis"_(l)$, $ell$, $alpha_(l)^?$, $v_(l)$)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha_(0)$, $beta$) quad #jplaceval($Gamma$, $Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P_(b) plus.double P$, $#kderef($beta$)$, $v_(a)$, $π'$) quad #jshared_type($D$, $Delta$, $Gamma$, $v_(a)$, $tau_(c)$)$, $#jallvalid($Gamma$, $tau_(c)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#avsb($ell$, $(P_(b) plus.double P)$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $#avsl($#lltrue$, $ell$, $alpha$, $v_(l)$)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(l)$, $P$, $#kderef($beta$)$, $v_(a)$, $π'$) quad #jshared_type($D$, $Delta$, $Gamma$, $v_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#avsb($ell$, $P$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $#avlit($#lvbool($b$)$)$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $o$)$, $#avlit($#lvbool($not b$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($#lvu32($n$)$)$, $Omega_(1)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($#lvu32($m$)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($#badd$, $o_(1)$, $o_(2)$)$, $#avlit($#lvu32($n + m$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $v_("inner")$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rnew($o$)$, $#tbox($v_("inner")$)$, $Omega'$)$,
    ) $,
  )
],
  caption: [Rvalue evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eabort$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#enop$, $#ostate($#runit$, $Gamma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#ereturn$, $#ostate($#rreturn$, $Gamma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#ebreak($m$)$, $#ostate($#rbreak($m$)$, $Gamma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#econtinue($m$)$, $#ostate($#rcontinue($m$)$, $Gamma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Assign],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$)$, $#jplaceg($Gamma$, $Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_("dest")$) quad #jtobc($v_("dest")$, $tau_("dest")$)$, $#jcompat($D$, $v_("rv")$, $v_("dest")$) quad #jenvwrite($Omega_(1)$, $π_("dest")$, $v_("rv")$, $Omega_(2)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega_(2)$, $v_("dest")$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tbox($v$)$, $π$) quad #jtobc($v$, $tau$)$, $#jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v$) quad #jcompat($D$, $tau_(b)$, $#tbox($tau$)$)$, $#jenvwrite($Omega$, $π$, $#avbot($#pnone$, $tau_(b)$)$, $Omega_(1)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#efree($p$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega_(1)$, $v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $#avlit($"lv"$)$, $Omega'$) quad "branches"_(i) = ("lv", b_(i))$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega'$, $n$, $b_(i)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($"op"$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $#avlit($"lv"$)$, $Omega'$)$, $forall "br" in "branches", "br"."fst" != "lv"$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega'$, $n$, $b_("other")$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($"op"$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Match-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avadt($T$, $n$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$, $π$)$, $"branches"_(l) = (n, b_(l)) quad #jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $m$, $b_(l)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $m$, $#ematch($p$, $"branches"$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Match-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avadt($T$, $c$, $"cons"$, $alpha s$, $tau s$, $"vs"$)$, $π$)$, $"branches"_(l) = (c, b_(l)) quad #jrefinestar($D$, $Delta$, $Gamma$, $Omega$, $Omega_(l)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega_(l)$, $n$, $b_(l)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#ematch($p$, $"branches"$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $0$, $#eloop($b$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(1)$) quad #jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega_(1)$) quad #jallvalid($Gamma_(1)$, $Omega_(1)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $n'$, $b$, $#ostate($#rcontinue($0$)$, $Gamma'$, $Omega'$)$)$, $#jevalstmtfuel($D$, $Delta$, $Gamma'$, $Omega'$, $n'$, $#eloop($b$)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#eloop($b$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Exit],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(1)$) quad #jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega_(1)$) quad #jallvalid($Gamma_(1)$, $Omega_(1)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $n'$, $b$, $o$) quad #olift($o$) = o'$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#eloop($b$)$, $o'$)$,
    ) $,
    $ #nrule(
      name: [Eval-Call-OutOfFuel],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $0$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#ooutoffuel$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-Call-Body-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall tau in tau s, #pwellformed($D$, $#tyvartobc($Delta$)$, $tau$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double alpha s_(i) = #tsubst($sigma$, $alpha$)$, $forall j, forall a, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = #tsubst($sigma$, $a$) quad Omega s \(0\) = Omega$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \(k\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma$, $alpha s$, $tau s$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#jsubenv($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $#ostate($#rreturn$, $Gamma'$, $Omega'_(1)$)$) quad #jlftctxle($Gamma'$, $#lfreezeall($Gamma$)$)$, $#jplaceg($Gamma'$, $Omega'_(1)$, $#xout$, $#kmut$, $v_(o)$, $π_(o)$) quad #jsubv($D$, $Delta$, $Gamma'$, $emptyset$, $#loansOf($Omega'_(1)$)$, $v_(o)$, $v_("out")$) quad #jenvwrite($Omega'_(1)$, $π_(o)$, $v_("out")$, $Omega'_(2)$)$, $#jevalop($D$, $Delta$, $Gamma'$, $Omega'_(2)$, $#omove($#xout$)$, $v_("out")$, $Omega'_(3)$) quad forall "bv" in #ebindings($#ecurframe($Omega'_(3)$)$), #jforgetv($D$, $Delta$, $Gamma'$, $emptyset$, $#llfalse$, $"bv"."snd"$)$, $#jplaceg($Gamma$, $#epopframe($Omega'_(3)$)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$) quad #jtobc($v_("dest")$, $tau_("dest")$) quad #jcompat($D$, $v_("out")$, $v_("dest")$) quad #jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_("dest")$)$, $#jenvwrite($#epopframe($Omega'_(3)$)$, $π_("dest")$, $v_("out")$, $Omega'_(5)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega'_(5)$, $v_("dest")$)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-Call-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall tau in tau s, #pwellformed($D$, $#tyvartobc($Delta$)$, $tau$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double alpha s_(i) = #tsubst($sigma$, $alpha$)$, $forall j, forall a, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = #tsubst($sigma$, $a$) quad Omega s \(0\) = Omega$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \(k\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma$, $alpha s$, $tau s$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#jsubenv($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $o$) quad #oisabort($o$) or #oisoutoffuel($o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $o$)$,
    ) $))
],
  caption: [LLBCα statement evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Block-Empty],
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
      $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#nil$, $#ostate($#runit$, $Gamma'$, $Omega'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$, $#jevalstmtfuel($D$, $Delta$, $Gamma'$, $Omega'$, $n$, $s$, $#ostate($#runit$, $Gamma''$, $Omega''$)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma''$, $Omega''$, $n$, $b_("tail")$, $o$)$),
      $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $s :: b_("tail")$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Exit],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$) quad #jevalstmtfuel($D$, $Delta$, $Gamma'$, $Omega'$, $n$, $s$, $o$)$, $not (#oisunit($o$))$),
      $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $s :: b_("tail")$, $o$)$,
    ) $,
  )
],
  caption: [LLBCα block evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-Literal],
      $$,
      $#jend($D$, $Gamma$, $#avlit($l$)$, $#avlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Var],
      $#jend($D$, $Gamma$, $v_("inner")$, $v'_("inner")$)$,
      $#jend($D$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#avvar($"name"$, $v'_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jend($D$, $Gamma$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jend($D$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-MutLoan],
      $#jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jend($D$, $Gamma$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau s$)$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$,
      $#jend($D$, $Gamma$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau'_(p)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-DeadMutBorrow-None],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jend($D$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#pnone$)$, $#avdmb($alpha^?$, $tau'_(p)$, $tau'_(c)$, $#pnone$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-DeadMutBorrow-Some],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_(0)$)$)$, $#avdmb($alpha^?$, $tau'_(p)$, $tau'_(c)$, $#psome($v'_(0)$)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicMutLoan],
      $#jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jend($D$, $Gamma$, $#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau s$)$, $#avcml($"vis"$, $ell$, $alpha^?$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicMutBorrow],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$,
      $#jend($D$, $Gamma$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$, $#avcmb($ell$, $beta^?$, $tau'_(p)$, $tau'_(c)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($D$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau s$)$, $#avvml($alpha_(0)$, $alpha$, $v'_(0)$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-FakeMutableLoan],
      $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#avfml($alpha^?$, $v_(0)$)$, $#avfml($alpha^?$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedLoan],
      $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_(0)$)$, $#avsl($"vis"$, $ell$, $alpha^?$, $v'_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-SharedBorrow],
      $#jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$) quad #jend($D$, $Gamma$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $P$, $alpha_(0)$, $tau'_(0)$, $alpha^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-None],
      $#jend($D$, $Gamma$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avdsb($alpha^?$, $tau$, $#pnone$)$, $#avdsb($alpha^?$, $tau'$, $#pnone$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-Some],
      $#jend($D$, $Gamma$, $tau$, $tau'$) quad #jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v_(0)$)$)$, $#avdsb($alpha^?$, $tau'$, $#psome($v'_(0)$)$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Box],
      $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#tbox($v_(0)$)$, $#tbox($v'_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(rho s\) quad forall j < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(j)$, $rho s_(j)$)$, $#kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\) quad forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#avadt($T$, $n^?$, $"cons"$, $alpha s$, $tau s$, $upsilon s$)$, $#avadt($T$, $n^?$, $"cons"$, $#endlftargs($Gamma$, $alpha s$)$, $rho s$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-Bottom-None],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avbot($#pnone$, $tau$)$, $#avbot($#pnone$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-Some],
      $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$) quad #jcompat($D$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avbot($#psome($v_(0)$)$, $tau$)$, $#avbot($#psome($v'_(0)$)$, $tau'$)$)$,
    ) $,
  )
],
  caption: [LLBCα lifetime-ending rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega'$) quad #jallvalid($Gamma$, $Omega'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Equiv],
      $#jlftctxle($Gamma$, $Gamma'$) quad #jlftctxle($Gamma'$, $Gamma$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#pfresh($Gamma$, $alpha$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddlive($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CollapseLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma \(alpha\) = beta quad #jlftEq($Gamma$, $alpha$, $beta$) quad alpha in.not Gamma."frozen"$, $forall alpha', alpha' != alpha arrow.r.double sigma \(alpha'\) = alpha'$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#lsubst($sigma$, $Gamma$)$, $#lsubst($sigma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma : #kw("Lifetime") arrow #kw("Lifetime") quad #kw("injective") thin sigma$, $forall alpha in Gamma."frozen", sigma \(alpha\) = alpha quad #lsubst($sigma$, $Gamma$) = Gamma'$, $#lsubst($sigma$, $Omega$) = Omega'$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendablelifetimectx($Gamma$, $Alpha$) quad #pendable($D$, $Delta$, $Gamma$, $Alpha$, $Omega$)$, $#jreorgend($D$, $Delta$, $#lkillset($Gamma$, $Alpha$)$, $Omega$, $Omega e$) quad #pnolft($#lkillset($Gamma$, $Alpha$)$, $Omega e$)$, $#pclosedcycles($Omega e$) quad #jend($D$, $#lkillset($Gamma$, $Alpha$)$, $Omega e$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#lkillset($Gamma$, $Alpha$)$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBCα reorganization rules (without reflexivity and transitivity)],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-DeadMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$)$, $#jenvwrite($Omega$, $π$, $#avdmb($emptyset$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avdsb($alpha^?$, $tau$, $v_("inner")^?$)$)$, $#jenvwrite($Omega$, $π$, $#avdsb($emptyset$, $tau$, $v_("inner")^?$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$, $#jlftdead($Gamma$, $alpha^?$) quad #jlftlive($Gamma$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $emptyset$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$) quad #jlftdead($Gamma$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avdsb($emptyset$, $tau$, $#pnone$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsl($"vis"$, $ell$, $alpha^?$, $v$)$) quad #jlftdead($Gamma$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avsl($"vis"$, $ell$, $emptyset$, $v$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$) quad #jlftdead($Gamma$, $alpha^?$)$, $#jlftlive($Gamma$, $alpha_(0)$) quad #jenvwrite($Omega$, $π$, $#avmb($ell$, $alpha_(0)$, $emptyset$, $tau_(p)$, $v_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-MutableBorrow-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avml($"vis"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)$, $tau_(f)$, $tau s$)$) quad #pdisjoint($π_(b)$, $π_(l)$)$, $#jlftdead($Gamma$, $alpha_(0)$) quad #jlftlive($Gamma$, $alpha_(l)$) and alpha'_(l)^? = #psome($alpha_(l)$) or #jlftdead($Gamma$, $alpha_(l)$) and alpha'_(l)^? = emptyset quad #jtobc($v_(c)$, $tau_(c)$)$, $#jenvwrite($Omega$, $π_(b)$, $#avdmb($emptyset$, $tau_(p)$, $tau_(c)$, $#pnone$)$, $Omega_(1)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#kw("if") thin "vis"_(l) thin #kw("then") thin (#avfml($alpha'_(l)^?$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-MutableBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b) plus.double (#pderef :: π_(l))$, $#avml($"vis"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)$, $tau_(f)$, $tau s$)$)$, $#jlftdead($Gamma$, $alpha_(0)$) quad #jlftlive($Gamma$, $alpha_(l)$) and alpha'_(l)^? = #psome($alpha_(l)$) or #jlftdead($Gamma$, $alpha_(l)$) and alpha'_(l)^? = emptyset$, $#jwritety($v_(c)$, $π_(l)$, $#avcml($"vis"_(l)$, $ell$, $alpha'_(l)^?$, $tau_(f)$, $tau s$)$, $v'_(c)$) quad #jtobc($v'_(c)$, $tau_(c)$) quad #jenvwrite($Omega$, $π_(b)$, $#avcmb($ell$, $emptyset$, $tau_(p)$, $tau_(c)$, $v'_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avcml($"vis"_(l)$, $ell$, $alpha_(l)^?$, $tau_(f)$, $tau s$)$) quad #pdisjoint($π_(b)$, $π_(l)$)$, $#jenvwrite($Omega$, $π_(b)$, $#avdmb($emptyset$, $tau_(p)$, $tau_(c)$, $#pnone$)$, $Omega_(1)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#kw("if") thin "vis"_(l) thin #kw("then") thin (#avfml($alpha_(l)^?$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcmb($ell$, $beta^?$, $tau_(p)$, $tau_(c)$, $v_(c)$)$)$, $#jenvwrite($Omega$, $π$, $#avcmb($ell$, $emptyset$, $tau_(p)$, $tau_(c)$, $v_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcml($"vis"$, $ell$, $alpha^?$, $tau_(f)$, $tau s$)$) quad #jlftdead($Gamma$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avcml($"vis"$, $ell$, $emptyset$, $tau_(f)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avvml($alpha_(0)$, $alpha$, $v$, $tau_(f)$, $tau s$)$) quad #jlftdead($Gamma$, $alpha_(0)$)$, $#jlftlive($Gamma$, $alpha$) and alpha'^? = #psome($alpha$) or #jlftdead($Gamma$, $alpha$) and alpha'^? = emptyset quad #jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v$, $tau_(f) :: tau s$, $v_(f)$) quad #jenvwrite($Omega$, $π_(l)$, $#avfml($alpha'^?$, $v_(f)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-FakeMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avfml($alpha^?$, $v$)$) quad #jlftdead($Gamma$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avfml($emptyset$, $v$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBCα rules for ending individual loans and borrows (without reflexivity and transitivity)],
)

#pagebreak()

= Pointer Language (PL)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $#plHeapLookup($S."heap"$, $π."bid"$) = #plBlockValue($v$) quad #jreadty($v$, $π."projs"$, $w$)$,
      $#jenvread($S$, $π$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($v$, $#nil$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $"vs"_(i) = v_(i) quad #jreadty($v_(i)$, $Q$, $w$)$,
      $#jreadty($#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $"vs"_(i) = v_(i) quad #jreadty($v_(i)$, $Q$, $w$)$,
      $#jreadty($(#plAdt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($i$) :: Q$, $w$)$,
    ) $,
  )
],
  caption: [PL path read rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $#plHeapLookup($S."heap"$, $π."bid"$) = #plBlockValue($v$) quad #plWrite($D$, $v$, $π."projs"$, $w$, $v'$)$,
      $#plStateWrite($D$, $S$, $π$, $w$, $#plState($#plHeapUpdate($S."heap"$, $π."bid"$, $#plBlockValue($v'$)$)$, $S."env"$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#plWrite($D$, $v$, $#nil$, $w$, $w$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $"vs"_(i) = v_(i) quad #plWrite($D$, $v_(i)$, $Q$, $w$, $v'_(i)$)$,
      $#plWrite($D$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $w$, $#ttuple($#kw("set")\("vs", i, v'_(i)\)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-FieldAdt],
      $"vs"_(i) = v_(i) quad #plWrite($D$, $v_(i)$, $Q$, $w$, $v'_(i)$)$,
      $#plWrite($D$, $(#plAdt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($i$) :: Q$, $w$, $#plAdt($T$, $n$, $tau s$, $#kw("set")\("vs", i, v'_(i)\)$)$)$,
    ) $)
],
  caption: [PL path write rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plLookup($S."env"$, $p."var"$) = "bid" quad #jenvread($S$, $#tpath($"bid"$, $#nil$)$, $v$)$, $#plPlaceVal($S$, $#tpath($"bid"$, $#nil$)$, $v$, $p."elems"$, $w$, $π$)$),
      $#plPlace($S$, $p$, $w$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#plPlaceVal($S$, $π$, $v$, $#nil$, $v$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref],
      $#jenvread($S$, $π_(b)$, $v_(b)$) quad #plPlaceVal($S$, $π_(b)$, $v_(b)$, $Q$, $w$, $π'$)$,
      $#plPlaceVal($S$, $π$, $(#plPtr($π_(b)$, $tau$))$, $#pderef :: Q$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $"vs"_(i) = v_(i) quad #plPlaceVal($S$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $w$, $π'$)$,
      $#plPlaceVal($S$, $π$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Adt],
      $"vs"_(i) = v_(i) quad #plPlaceVal($S$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $w$, $π'$)$,
      $#plPlaceVal($S$, $π$, $(#plAdt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($i$) :: Q$, $w$, $π'$)$,
    ) $,
  )
],
  caption: [PL place evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#plEvalOp($D$, $S$, $#olit($"lv"$)$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Op-Move],
      $#plPlace($S$, $p$, $v$, $π$)$,
      $#plEvalOp($D$, $S$, $#omove($p$)$, $v$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#plPlace($S$, $p$, $v$, $π$)$,
      $#plEvalOp($D$, $S$, $#ocopy($p$)$, $v$)$,
    ) $,
    $ #nrule(
      name: [Op-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("ops"\) = #kw("len")\("vs"\)$, $forall i < #kw("len")\("ops"\), #plEvalOp($D$, $S$, $"ops"_(i)$, $"vs"_(i)$)$),
      $#plEvalOp($D$, $S$, $#otuple($"ops"$)$, $#ttuple($"vs"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Op-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(alpha s\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(T_(d)."typeVars"\)$, $#kw("len")\("ops"\) = #kw("len")\("vs"\) quad #kw("len")\("vs"\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad forall k < #kw("len")\("ops"\), #plEvalOp($D$, $S$, $"ops"_(k)$, $"vs"_(k)$)$, $forall k < #kw("len")\("vs"\), #llbcCompatible($D$, $"vs"_(k)$, $#tsubst($#plCtorSubst($T_(d)$, $alpha s$, $tau s$)$, $#dcons($T_(d)$, $n$)."fields"_(k)$)$)$),
      $#plEvalOp($D$, $S$, $#ocons($T$, $n$, $alpha s$, $tau s$, $"ops"$)$, $#plAdt($T$, $n$, $tau s$, $"vs"$)$)$,
    ) $)
],
  caption: [PL operand evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-Operand],
      $#plEvalOp($D$, $S$, $"op"$, $v$)$,
      $#plEvalRv($D$, $S$, $#rop($"op"$)$, $v$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#plPlace($S$, $p$, $v_(p)$, $π$) quad #llbcHasLayout($D$, $v_(p)$, $tau_(p)$)$,
      $#plEvalRv($D$, $S$, $#rmutbrw($p$)$, $#plPtr($π$, $#tmutb($emptyset$, $tau_(p)$, $tau_(p)$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow],
      $#plPlace($S$, $p$, $v_(p)$, $π$) quad #llbcHasLayout($D$, $v_(p)$, $tau_(p)$)$,
      $#plEvalRv($D$, $S$, $#rshrbrw($p$)$, $#plPtr($π$, $#tshrb($emptyset$, $tau_(p)$)$)$, $S$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-New],
      $#plEvalOp($D$, $S$, $"op"$, $v_("op")$) quad "bid" in.not #plDom($S."heap"$) quad #llbcHasLayout($D$, $v_("op")$, $tau_("op")$)$,
      $#plEvalRv($D$, $S$, $#rnew($"op"$)$, $#plPtr($#tpath($"bid"$, $#nil$)$, $#tbox($tau_("op")$)$)$, $#plState($#plHeapUpdate($S."heap"$, $"bid"$, $#plBlockValue($v_("op")$)$)$, $S."env"$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#plEvalOp($D$, $S$, $"op"$, $#avlit($#lvbool($b$)$)$)$,
      $#plEvalRv($D$, $S$, $#runop($#uneg$, $"op"$)$, $#avlit($#lvbool($not b$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"_(0)$, $#avlit($#lvu32($n$)$)$)$, $#plEvalOp($D$, $S$, $"op"_(1)$, $#avlit($#lvu32($m$)$)$)$),
      $#plEvalRv($D$, $S$, $#rbinop($#badd$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvu32($n + m$)$)$, $S$)$,
    ) $,
  )
],
  caption: [PL rvalue evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#eabort$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#ereturn$, $#llbcState($#rreturn$, $S$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#ebreak($m$)$, $#llbcState($#rbreak($m$)$, $S$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#econtinue($m$)$, $#llbcState($#rcontinue($m$)$, $S$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Assign],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalRv($D$, $S$, $"rv"$, $v_("rv")$, $S_(1)$) quad #plPlace($S_(1)$, $p$, $v_("dest")$, $π$)$, $#llbcValuesCompatible($D$, $v_("rv")$, $v_("dest")$)$, $#plStateWrite($D$, $S_(1)$, $π$, $v_("rv")$, $S_(2)$)$),
      $#plEvalStmt($D$, $S$, $n$, $#eassign($p$, $"rv"$)$, $#llbcState($#runit$, $S_(2)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plPlace($S$, $p$, $#plPtr($#tpath($"bid"$, $#nil$)$, $tau$)$, $π$) quad #plHeapLookup($S."heap"$, $"bid"$) = #plBlockValue($v$)$, $forall x, (#ebinding($x$, $"bid"$)) in.not S."env"$),
      $#plEvalStmt($D$, $S$, $n$, $#efree($p$)$, $#llbcState($#runit$, $#plState($#plHeapUpdate($S."heap"$, $"bid"$, $#plFreed$)$, $S."env"$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#enop$, $#llbcState($#runit$, $S$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"$, $#avlit($"lv"$)$) quad "branches"_(i) = ("lv", b_(i))$, $#plEvalStmt($D$, $S$, $n$, $b_(i)$, $o$)$),
      $#plEvalStmt($D$, $S$, $n$, $#eswitch($"op"$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"$, $#avlit($"lv"$)$) quad forall "br" in "branches", "lv" != "br"."fst"$, $#plEvalStmt($D$, $S$, $n$, $b_("other")$, $o$)$),
      $#plEvalStmt($D$, $S$, $n$, $#eswitch($"op"$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Match],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plPlace($S$, $p$, $#plAdt($T$, $c$, $tau s$, $"vs"$)$, $π$) quad "branches"_(l) = (c, b_(l))$, $#plEvalStmt($D$, $S$, $n$, $b_(l)$, $o$)$),
      $#plEvalStmt($D$, $S$, $n$, $#ematch($p$, $"branches"$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#plEvalStmt($D$, $S$, $0$, $#eloop($b$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Exit],
      $#plEvalStmt($D$, $S$, $n'$, $b$, $o$) quad #olift($o$) = o'$,
      $#plEvalStmt($D$, $S$, $n' + 1$, $#eloop($b$)$, $o'$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalStmt($D$, $S$, $n'$, $b$, $#llbcState($#rcontinue($0$)$, $S'$)$)$, $#plEvalStmt($D$, $S'$, $n'$, $#eloop($b$)$, $o$)$),
      $#plEvalStmt($D$, $S$, $n' + 1$, $#eloop($b$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Call-OutOfFuel],
      $$,
      $#plEvalStmt($D$, $S$, $0$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#ooutoffuel$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Call-Body-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plCallInit($D$, $S$, $f$, $alpha s$, $tau s$, $"ops"$, $S_(e)$, $b$) quad #plEvalStmt($D$, $S_(e)$, $n'$, $b$, $#llbcState($#rreturn$, $S_(1)$)$) quad #plEvalOp($D$, $S_(1)$, $#omove($#xout$)$, $v_("out")$)$, $#plPopFrame($S_(1)$, $S_(2)$) quad #plPlace($S_(2)$, $p$, $v_("dest")$, $π$) quad #llbcValuesCompatible($D$, $v_("out")$, $v_("dest")$) quad #plStateWrite($D$, $S_(2)$, $π$, $v_("out")$, $S_(3)$)$),
      $#plEvalStmt($D$, $S$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#llbcState($#runit$, $S_(3)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Call-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plCallInit($D$, $S$, $f$, $alpha s$, $tau s$, $"ops"$, $S_(e)$, $b$)$, $#plEvalStmt($D$, $S_(e)$, $n'$, $b$, $o$) quad o = #oabort or o = #ooutoffuel$),
      $#plEvalStmt($D$, $S$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $o$)$,
    ) $,
  )
],
  caption: [PL statement evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Block-Empty],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#nil$, $#llbcState($#runit$, $S$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Continue],
      $#plEvalStmt($D$, $S$, $n$, $s$, $#llbcState($#runit$, $S_(1)$)$) quad #plEvalStmt($D$, $S_(1)$, $n$, $b'$, $o$)$,
      $#plEvalStmt($D$, $S$, $n$, $s :: b'$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Exit],
      $#plEvalStmt($D$, $S$, $n$, $s$, $o$) quad not (#oisunit($o$))$,
      $#plEvalStmt($D$, $S$, $n$, $s :: b'$, $o$)$,
    ) $,
  )
],
  caption: [PL block evaluation rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [AllocFrame-Empty],
      $$,
      $#plAllocFrame($#plState($H$, $Omega$)$, $#nil$, $#plState($H$, $#eframe :: Omega$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [AllocFrame-Cons],
      $#plAllocFrame($#plState($H$, $Omega$)$, $"vars"'$, $#plState($H'$, $Omega'$)$) quad "bid" in.not #plDom($H'$)$,
      $#plAllocFrame($#plState($H$, $Omega$)$, $(x, v) :: "vars"'$, $#plState($#plHeapUpdate($H'$, $"bid"$, $#plBlockValue($v$)$)$, $(#ebinding($x$, $"bid"$)) :: Omega'$)$)$,
    ) $)
],
  caption: [PL frame allocation],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PopFrame-Frame],
      $$,
      $#plPopFrame($#plState($H$, $#eframe :: Omega$)$, $#plState($H$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [PopFrame-Binding],
      $#plPopFrame($#plState($H$, $Omega$)$, $#plState($H'$, $Omega'$)$)$,
      $#plPopFrame($#plState($H$, $(#ebinding($x$, $"bid"$)) :: Omega$)$, $#plState($#plHeapUpdate($H'$, $"bid"$, $#plFreed$)$, $Omega'$)$)$,
    ) $,
  )
],
  caption: [PL frame deallocation],
)

#v(2em)

#figure(
[
  #align(center, text(size: 8pt, $ #nrule(
      name: [Call-Init],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad f_(d)."inputs" = "inputs" quad f_(d)."locals" = "locals" quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\)$, $#kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\) quad #kw("len")\("ops"\) = #kw("len")\("vs"\) quad #kw("len")\("vs"\) = #kw("len")\("inputs"\)$, $forall k < #kw("len")\("ops"\), #plEvalOp($D$, $S$, $"ops"_(k)$, $"vs"_(k)$) quad sigma = #signatureSubst($f_(d)."lifetimes"$, $f_(d)."typeVars"$, $alpha s$, $tau s$)$, $forall k < #kw("len")\("vs"\), #llbcCompatible($D$, $"vs"_(k)$, $#tsubst($sigma$, $"inputs"_(k)."snd"$)$)$, $"vars" = ((#xout, #vbot($#tsubst($sigma$, $f_(d)."output"$)$)) :: #kw("map")\((p |-> (p."fst"."fst", p."snd")), #kw("zip")\("inputs", "vs"\)\)) plus.double #kw("map")\((p |-> (p."fst", #vbot($#tsubst($sigma$, $p."snd"$)$))), "locals"\)$, $#plAllocFrame($S$, $#kw("reverse")\("vars"\)$, $S_(e)$) quad b = #tsubst($sigma$, $f_(d)."body"$)$),
      $#plCallInit($D$, $S$, $f$, $alpha s$, $tau s$, $"ops"$, $S_(e)$, $b$)$,
    ) $))
],
  caption: [PL call initialization],
)
