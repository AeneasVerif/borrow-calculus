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
      $#tyvarconstraint($"name"$, $#tycapforget$) in Delta."constraints"$,
      $#jtyforget($Delta$, $"name"$)$,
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
      name: [Valid-Literal],
      $$,
      $#jallvalid($Gamma$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-Var],
      $$,
      $#jallvalid($Gamma$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-Tuple],
      $forall i < #kw("len")\(tau s\), #jallvalid($Gamma$, $tau s_(i)$)$,
      $#jallvalid($Gamma$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$) quad #jallvalid($Gamma$, $tau_(p)$)$, $#jallvalid($Gamma$, $tau_(c)$)$),
      $#jallvalid($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-SharedBorrow],
      $#plftvalid($Gamma$, $alpha^?$) quad #jallvalid($Gamma$, $tau$)$,
      $#jallvalid($Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-MutLoan],
      $#plftvalid($Gamma$, $alpha^?$) quad #jallvalid($Gamma$, $tau$)$,
      $#jallvalid($Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-SharedLoan],
      $#plftvalid($Gamma$, $alpha^?$) quad #jallvalid($Gamma$, $tau$)$,
      $#jallvalid($Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$) quad #plftvalid($Gamma$, $beta^?$)$, $#jallvalid($Gamma$, $tau_(p)$) quad #jallvalid($Gamma$, $tau_(f)$)$),
      $#jallvalid($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$) quad #plftvalid($Gamma$, $beta^?$)$, $#jallvalid($Gamma$, $tau_(p)$) quad #jallvalid($Gamma$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(f)$)$),
      $#jallvalid($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-Box],
      $#jallvalid($Gamma$, $tau$)$,
      $#jallvalid($Gamma$, $#tbox($tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Valid-Adt],
      $forall i < #kw("len")\(#ov($alpha^?$)\), #plftvalid($Gamma$, $#ov($alpha^?$)_(i)$) quad forall j < #kw("len")\(tau s\), #jallvalid($Gamma$, $tau s_(j)$)$,
      $#jallvalid($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Valid-Cons],
      $forall k < #kw("len")\(upsilon s\), #jallvalid($Gamma$, $upsilon s_(k)$)$,
      $#jallvalid($Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-Bottom],
      $$,
      $#jallvalid($Gamma$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-Symbolic],
      $$,
      $#jallvalid($Gamma$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Valid-IfThenElse],
      $#jallvalid($Gamma$, $tau_(0)$) quad #jallvalid($Gamma$, $tau_(1)$)$,
      $#jallvalid($Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Valid-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$) quad #jallvalid($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $C$)$)$, $forall i < #kw("len")\(tau s\), #jallvalid($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(i)$)$) quad #jallvalid($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
      $#jallvalid($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $)
],
  caption: [Types with all-valid lifetimes],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Live-Literal],
      $$,
      $#jalllive($Gamma$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Var],
      $$,
      $#jalllive($Gamma$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Tuple],
      $forall i < #kw("len")\(tau s\), #jalllive($Gamma$, $tau s_(i)$)$,
      $#jalllive($Gamma$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Live-MutBorrow],
      $#jlftlive($Gamma$, $alpha^?$) quad #jalllive($Gamma$, $tau_(p)$) quad #jalllive($Gamma$, $tau_(c)$)$,
      $#jalllive($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Live-SharedBorrow],
      $#jlftlive($Gamma$, $alpha^?$) quad #jalllive($Gamma$, $tau$)$,
      $#jalllive($Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Live-MutLoan],
      $#jlftlive($Gamma$, $alpha^?$) quad #jalllive($Gamma$, $tau$)$,
      $#jalllive($Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Live-SharedLoan],
      $#jlftlive($Gamma$, $alpha^?$) quad #jalllive($Gamma$, $tau$)$,
      $#jalllive($Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Live-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #jlftlive($Gamma$, $beta^?$) quad #jalllive($Gamma$, $tau_(p)$)$, $#jalllive($Gamma$, $tau_(f)$)$),
      $#jalllive($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Live-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #jlftlive($Gamma$, $beta^?$) quad #jalllive($Gamma$, $tau_(p)$)$, $#jalllive($Gamma$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(f)$)$),
      $#jalllive($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Box],
      $#jalllive($Gamma$, $tau$)$,
      $#jalllive($Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $forall i < #kw("len")\(#ov($alpha^?$)\), #jlftlive($Gamma$, $#ov($alpha^?$)_(i)$)$, $forall j < #kw("len")\(tau s\), #jalllive($Gamma$, $tau s_(j)$)$),
      $#jalllive($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Cons],
      $forall k < #kw("len")\(upsilon s\), #jalllive($Gamma$, $upsilon s_(k)$)$,
      $#jalllive($Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Bottom],
      $$,
      $#jalllive($Gamma$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Live-Symbolic],
      $$,
      $#jalllive($Gamma$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Live-IfThenElse],
      $#jalllive($Gamma$, $tau_(0)$) quad #jalllive($Gamma$, $tau_(1)$)$,
      $#jalllive($Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Live-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$) quad #jalllive($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $C$)$)$, $forall i < #kw("len")\(tau s\), #jalllive($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(i)$)$) quad #jalllive($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
      $#jalllive($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $)
],
  caption: [Types with all-live lifetimes],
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
      name: [Compat-Literal-Value],
      $$,
      $#jcompat($D$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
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
      name: [Compat-ReservedBorrow],
      $#jcompat($D$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $tau$)$,
      $#jcompat($D$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$, $#jcompat($D$, $tau_(c)$, $tau$)$),
      $#jcompat($D$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#jcompat($D$, $#tbot($tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jcompat($D$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$)$, $n < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jcompat($D$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Compat-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(gamma s\) = n quad #kw("len")\(gamma s'\) = n' quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #pclosed($#topen($gamma s$, $C$)$)$, $#pclosed($#topen($gamma s'$, $C'$)$) quad forall k < #kw("len")\(tau s\), #jcompat($D$, $#topen($gamma s$, $tau s_(k)$)$, $#topen($gamma s'$, $tau s'_(k)$)$)$, $#jcompat($D$, $#topen($gamma s$, $tau$)$, $#topen($gamma s'$, $tau'$)$)$),
      $#jcompat($D$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n'$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Compat-Symbolic],
      $#jcompat($D$, $#tlit($tau_("lit")$)$, $tau$)$,
      $#jcompat($D$, $#tsymb($s$, $tau_("lit")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-IfThenElse],
      $#jcompat($D$, $tau_(0)$, $tau'$) quad #jcompat($D$, $tau_(1)$, $tau'$)$,
      $#jcompat($D$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $tau'$)$,
    ) $,
  )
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
      name: [Subtype-Refl],
      $$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $v_(0)$, $v_(1)$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $v_(1)$, $v_(2)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $v_(0)$, $v_(2)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Literal-Value],
      $$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jmsubtype($D$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'_(p)$, $tau_(p)$) quad #jmsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $m$, $tau_(c)$, $tau'_(c)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $emptyset$, $#pshare($m$)$, $tau$, $tau'$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $#fsetinsert($beta^?$, $Α$)$, $m$, $tau$, $tau'$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftge($Gamma$, $beta^?$, $beta'^?$) quad #jmsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Α$)$, $m$, $tau_(p)$, $tau'_(p)$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'_(f)$, $tau_(f)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedBorrow-Activate],
      $m != #mfnptr quad #jlftdead($Gamma$, $alpha^?$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedBorrow-Right],
      $$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jmsubtype($D$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'_(p)$, $tau_(p)$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $m$, $tau_(c)$, $tau'_(c)$) quad #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_(f)$, $tau'_(f)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedLoan-Activate],
      $m != #mfnptr quad #jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedLoan-Dead-Right],
      $m != #mfnptr quad #jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutl($beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-SharedLoan-Subsumed],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad beta^? in Α quad #jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Tuple],
      $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#llfalse$, $tau$) quad #jcompat($D$, $tau_(b)$, $tau$)$, $m = #mfnptr arrow.r.double exists tau'', tau = #tbot($tau''$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jlftdead($Gamma$, $alpha^?$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jlftdead($Gamma$, $alpha^?$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jmsubtype($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $Α$, $m$, $tau$, $tau'$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $tau$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Same],
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jmsubtype($D$, $Delta$, $Gamma$, $#fsetinsert($alpha^?$, $Α$)$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $#ov($alpha^?$)_(i)$, $#ov($alpha'^?$)_(i)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #vmsubtype($D$, $Delta$, $Gamma$, $#padtmode($T_(d)$, $j$, $m$)$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #dconsexists($T_(d)$, $n$) = #nil$, $#dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $#nil$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #dconsexists($T_(d)$, $0$) = #nil$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$)$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$, $#nil$) = tau f quad #kw("len")\(tau f\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(tau f\), #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s'$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $gamma in.not #fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($tau_("fn")$)$)$, $#plfts($tau'_("fn")$)$) quad Gamma' = #lfreshbelow($Gamma$, $gamma$) quad #preplacedead($Gamma$, $gamma$, $tau_("fn")$) = #tfnptr($n$, $C$, $tau s$, $tau$)$, $#preplacedead($Gamma$, $gamma$, $tau'_("fn")$) = #tfnptr($n'$, $C'$, $tau s'$, $tau'$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $#pfreshv($n'$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma'$)$, $#plfts($tau_("fn")$)$)$, $#plfts($tau'_("fn")$)$)$) quad #pclosed($#topen($beta s$, $C'$)$) quad Gamma'' = #lextend($Gamma'$, $beta s$, $#topen($beta s$, $C'$)$)$, $delta in.not #fsetunion($#fsetunion($#plfts($Gamma''$)$, $#plfts($tau_("fn")$)$)$, $#plfts($tau'_("fn")$)$) quad Gamma''' = #lfreshbelow($Gamma''$, $delta$) quad #kw("len")\(iota s\) = n quad forall iota in iota s, #jlftlive($Gamma'''$, $iota$)$, $#pclosed($#topen($iota s$, $C$)$) quad #lftsatisfies($Gamma'''$, $#topen($iota s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #jmsubtype($D$, $Delta$, $Gamma'''$, $emptyset$, $#mfnptr$, $#topen($beta s$, $tau s'_(k)$)$, $#topen($iota s$, $tau s_(k)$)$)$, $#jmsubtype($D$, $Delta$, $Gamma'''$, $emptyset$, $#mfnptr$, $#topen($iota s$, $tau$)$, $#topen($beta s$, $tau'$)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_("fn")$, $tau'_("fn")$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $m != #mfnptr$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tsymb($s$, $tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $m != #mfnptr quad #jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tlit($tau_("lit")$)$, $#tlit($tau'_("lit")$)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau'_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_(0)$, $tau'_(0)$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_(1)$, $tau'_(1)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
  )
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
      name: [Subtype-Shared-SharedLoan-Left],
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $tau$, $tau'$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Shared-Bot],
      $#jcompat($D$, $tau$, $tau_(p)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $tau$, $#tbot($tau_(p)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Shared-MutableLoan-Right],
      $#jmsubtype($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $Α$, $#mshared$, $tau$, $tau'$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Shared-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jmsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $#mshared$, $tau_(c)$, $tau'_(c)$)$, $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $tau_(f)$, $tau'_(f)$)$),
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Shared-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jmsubtype($D$, $Delta$, $Gamma$, $Α$, $#mshared$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
],
  caption: [Additional rules for shared subtyping],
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
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $tau$)$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $"name"$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($D$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $tau_(c)$, $tau_(p)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Α$)$, $#lltrue$, $tau_(c)$)$),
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
      $#jforgetbc($D$, $Delta$, $Gamma$, $#fsetinsert($beta^?$, $Α$)$, $"inside"$, $tau$) quad "inside" or (#jlftdead($Gamma$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$)))$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tshrl($beta^?$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tmutl($beta^?$, $tau_(f)$)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $#padtlftforgettable($D$, $Gamma$, $T$, $#ov($alpha^?$)$) quad forall j < #kw("len")\(tau s\), T_(d)."forget"_(j) = #lltrue arrow.r.double #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau s_(j)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\)$, $forall k < #kw("len")\(upsilon s\), #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $upsilon s_(k)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\)$, $#kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad #kw("len")\(T_(d)."constructors"\) = 1$, $#dconsexists($T_(d)$, $0$) = #nil$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$, $#nil$) = tau f$, $forall k < #kw("len")\(tau f\), #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau f_(k)$)$),
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Symbolic],
      $$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau_(0)$) quad #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau_(1)$)$,
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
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
      name: [ExtSubtype-Refl],
      $#pnoforbidden($Gamma$, $tau$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Literal-Value],
      $$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $m$, $v_(0)$, $v_(1)$)$, $#jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $m$, $v_(1)$, $v_(2)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $v_(0)$, $v_(2)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_(p)$, $tau_(p)$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $#pstrict($m$)$, $tau_(c)$, $tau'_(c)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtSubtype-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$)$, $#jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $emptyset$, $#pxshare($m$, $beta^?$)$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$)$, $#jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#pstrict($m$)$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $alpha'^?$) quad #jlftge($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $alpha'^?$) and #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$)$, $#jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta^?$, $Α$)$, $#pstrict($m$)$, $tau_(p)$, $tau'_(p)$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_(f)$, $tau_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-ReservedBorrow-Activate],
      $m != #mfnptr quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #pnotforbidden($Gamma$, $beta^?$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-ReservedBorrow-Right],
      $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $alpha'^?$) and #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_(p)$, $tau_(p)$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $#pstrict($m$)$, $tau_(c)$, $tau'_(c)$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#pstrict($m$)$, $tau_(f)$, $tau'_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-ReservedLoan-Activate],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$) quad #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$, $#jxforget($D$, $Delta$, $Gamma$, $emptyset$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#pstrict($m$)$, $tau_(f)$, $tau'_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-ReservedLoan-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #pnotforbidden($Gamma$, $beta^?$) quad #pnoforbidden($Gamma$, $tau_(p)$) quad #pnoforbidden($Gamma$, $tau_(c)$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$)$, $#jcompat($D$, $tau_(c)$, $tau_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutl($beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtSubtype-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$)$, $#jxsubtype($D$, $Delta$, $#lxrestrict($Gamma$, $alpha^?$)$, $#fsetinsert($beta^?$, $Α$)$, $m$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Subsumed],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad beta^? in Α quad #jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$)$, $#jxsubtype($D$, $Delta$, $#lxrestrict($Gamma$, $alpha^?$)$, $Α$, $m$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Box],
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $tau'$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jxforget($D$, $Delta$, $Gamma$, $emptyset$, $Α$, $#llfalse$, $tau$) quad #jcompat($D$, $tau_(b)$, $tau$)$, $m = #mfnptr arrow.r.double exists tau'', tau = #tbot($tau''$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#pstrict($m$)$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$)$, $#jxsubtype($D$, $Delta$, $#lxrestrict($Gamma$, $alpha^?$)$, $Α$, $m$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $m != #mfnptr quad #pnotforbidden($Gamma$, $alpha^?$)$, $#jxsubtype($D$, $Delta$, $#lkill($#lxseal($Gamma$)$, $alpha^?$)$, $Α$, $#pstrict($m$)$, $tau$, $tau'$)$, $#jxforget($D$, $Delta$, $Gamma$, $emptyset$, $Α$, $#lltrue$, $tau$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Same],
      $#pnotforbidden($Gamma$, $alpha^?$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#pstrict($m$)$, $tau$, $tau'$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pnotforbidden($Gamma$, $alpha^?$)$, $#jxsubtype($D$, $Delta$, $#lxrestrict($Gamma$, $alpha^?$)$, $#fsetinsert($alpha^?$, $Α$)$, $m$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #lxsplit($Gamma$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\(tau s\), #jxsubtype($D$, $Delta$, $Gamma s_(i)$, $Α$, $m$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #vlftcomp($#lxctximplicit($Gamma$)$, $#dlftvariance($T_(d)$, $i$)$, $#ov($alpha^?$)_(i)$, $#ov($alpha'^?$)_(i)$)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #pnotforbidden($Gamma$, $#ov($alpha^?$)_(i)$) and #pnotforbidden($Gamma$, $#ov($alpha'^?$)_(i)$)$, $forall j < #kw("len")\(tau s\), #pnoforbidden($Gamma$, $tau s_(j)$) and #pnoforbidden($Gamma$, $tau s'_(j)$)$, $forall j < #kw("len")\(tau s\), #vxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $#padtmode($T_(d)$, $j$, $#pstrict($m$)$)$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $#lxsplit($Gamma$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(upsilon s\) quad forall k < #kw("len")\(upsilon s\), #jxsubtype($D$, $Delta$, $Gamma s_(k)$, $Α$, $m$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(gamma s\) = #kw("len")\(#dconsexists($T_(d)$, $n$)\)$, ${gamma s} subset.eq Gamma."exists" quad #kw("nodup")\(gamma s\) quad forall i < #kw("len")\(#ov($alpha'^?$)\), #pnotforbidden($Gamma$, $#ov($alpha'^?$)_(i)$)$, $forall j < #kw("len")\(tau s'\), #pnoforbidden($Gamma$, $tau s'_(j)$) quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $gamma s$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad #lxsplit($#lxwithexists($Gamma$, $Gamma."exists" without {gamma s}$)$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(upsilon s\), k < #kw("len")\(tau f\) arrow.r.double #jxsubtype($D$, $Delta$, $Gamma s_(k)$, $Α$, $m$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(gamma s\) = #kw("len")\(#dconsexists($T_(d)$, $0$)\) quad {gamma s} subset.eq Gamma."exists"$, $#kw("nodup")\(gamma s\) quad forall i < #kw("len")\(#ov($alpha^?$)\), #pnotforbidden($Gamma$, $#ov($alpha^?$)_(i)$) quad forall j < #kw("len")\(tau s\), #pnoforbidden($Gamma$, $tau s_(j)$)$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$, $gamma s$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $0$)."fields"\)$, $#lxsplit($#lxwithexists($Gamma$, $Gamma."exists" without {gamma s}$)$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(upsilon s\), k < #kw("len")\(tau f\) arrow.r.double #jxsubtype($D$, $Delta$, $Gamma s_(k)$, $Α$, $m$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s'$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pnoforbidden($Gamma$, $tau_("fn")$) quad #pnoforbidden($Gamma$, $tau'_("fn")$) quad gamma in.not #fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($tau_("fn")$)$)$, $#plfts($tau'_("fn")$)$) quad Gamma' = #lfreshbelow($#lxseal($Gamma$)$, $gamma$)$, $#preplacedead($#lxctximplicit($Gamma$)$, $gamma$, $tau_("fn")$) = #tfnptr($n$, $C$, $tau s$, $tau$) quad #preplacedead($#lxctximplicit($Gamma$)$, $gamma$, $tau'_("fn")$) = #tfnptr($n'$, $C'$, $tau s'$, $tau'$)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #pfreshv($n'$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma'$)$, $#plfts($tau_("fn")$)$)$, $#plfts($tau'_("fn")$)$)$) quad #pclosed($#topen($beta s$, $C'$)$)$, $Gamma'' = #lextend($Gamma'$, $beta s$, $#topen($beta s$, $C'$)$) quad delta in.not #fsetunion($#fsetunion($#plfts($Gamma''$)$, $#plfts($tau_("fn")$)$)$, $#plfts($tau'_("fn")$)$) quad Gamma''' = #lfreshbelow($Gamma''$, $delta$)$, $#kw("len")\(iota s\) = n quad forall iota in iota s, #jlftlive($#lxctximplicit($Gamma'''$)$, $iota$) quad #pclosed($#topen($iota s$, $C$)$) quad #lftsatisfies($#lxctximplicit($Gamma'''$)$, $#topen($iota s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #jxsubtype($D$, $Delta$, $Gamma'''$, $emptyset$, $#mfnptr$, $#topen($beta s$, $tau s'_(k)$)$, $#topen($iota s$, $tau s_(k)$)$)$, $#jxsubtype($D$, $Delta$, $Gamma'''$, $emptyset$, $#mfnptr$, $#topen($iota s$, $tau$)$, $#topen($beta s$, $tau'$)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_("fn")$, $tau'_("fn")$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtSubtype-Symbolic-Elim],
      $m != #mfnptr$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tsymb($s$, $tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SymbolicSubtype],
      $m != #mfnptr quad #jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tlit($tau_("lit")$)$, $#tlit($tau'_("lit")$)$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau'_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_(0)$, $tau'_(0)$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau_(1)$, $tau'_(1)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
  )
],
  caption: [Extended subtyping rules (definition)],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtSubtype-Shared-SharedLoan-Left],
      $#pisshared($m$) quad #jxsubtype($D$, $Delta$, $#lxrestrict($Gamma$, $alpha^?$)$, $Α$, $m$, $tau$, $tau'$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Shared-Bot],
      $#pisshared($m$) quad #jcompat($D$, $tau$, $tau_(p)$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tbot($tau_(p)$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Shared-MutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pisshared($m$) quad #pnotforbidden($Gamma$, $alpha^?$)$, $#jxsubtype($D$, $Delta$, $#lkill($#lxseal($Gamma$)$, $alpha^?$)$, $Α$, $#msharedstrict$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pisshared($m$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $alpha'^?$) and #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $#msharedstrict$, $tau_(c)$, $tau'_(c)$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#msharedstrict$, $tau_(f)$, $tau'_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan-Activate],
      $#pisshared($m$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #pnotforbidden($Gamma$, $beta^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-MutableBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $#pcross($#lxctximplicit($Gamma$)$, $#msharedexists($rho^?$)$, $beta^?$)$, $tau_(c)$, $tau'_(c)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#msharedexists($rho^?$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtSubtype-Shared-MutableLoan-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $rho^?$) and #pnotforbidden($Gamma$, $beta^?$)$, $#jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#msharedstrict$, $tau$, $tau'$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#msharedexists($rho^?$)$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta'^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $alpha'^?$) and #pnotforbidden($Gamma$, $rho^?$) and #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$)$, $#jxsubtype($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $#pcross($#lxctximplicit($Gamma$)$, $#msharedexists($rho^?$)$, $alpha'^?$)$, $tau_(c)$, $tau'_(c)$) quad #jxsubtype($D$, $Delta$, $#lxseal($Gamma$)$, $Α$, $#msharedstrict$, $tau_(f)$, $tau'_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#msharedexists($rho^?$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Shared-ReservedBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $alpha'^?$) quad #jlftge($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $rho^?$) and #pnotforbidden($Gamma$, $alpha'^?$) and #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$)$, $#jcompat($D$, $tau_(f)$, $tau'_(f)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#msharedexists($rho^?$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Shared-Adt-Struct-View],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(T_(d)."typeVars"\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #pnotforbidden($Gamma$, $#ov($alpha^?$)_(i)$) quad forall j < #kw("len")\(tau s\), #pnoforbidden($Gamma$, $tau s_(j)$) quad #pnotforbidden($Gamma$, $rho^?$)$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$, $#dexistsargs($T_(d)$, $0$, $rho^?$)$) = tau f$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#msharedexists($rho^?$)$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s$, $tau f$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtSubtype-Shared-Cons-Adt-View],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad forall i < #kw("len")\(#ov($alpha'^?$)\), #pnotforbidden($Gamma$, $#ov($alpha'^?$)_(i)$)$, $forall j < #kw("len")\(tau s'\), #pnoforbidden($Gamma$, $tau s'_(j)$) quad #pnotforbidden($Gamma$, $rho^?$)$, $#dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $#dexistsargs($T_(d)$, $n$, $rho^?$)$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\)$, $#lxsplit($Gamma$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(upsilon s\), k < #kw("len")\(tau f\) arrow.r.double #jxsubtype($D$, $Delta$, $Gamma s_(k)$, $Α$, $#msharedexists($rho^?$)$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jxsubtype($D$, $Delta$, $Gamma$, $Α$, $#msharedexists($rho^?$)$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
],
  caption: [Additional extended subtyping rules for the shared modes],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtForgettable-Var],
      $#jtyforget($Delta$, $a$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-Box],
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $#lltrue$, $tau$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-Literal],
      $$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-SharedBorrow],
      $#pnoforbidden($Gamma$, $#tshrb($beta^?$, $tau$)$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-Bot],
      $$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-FnPtr],
      $#pnoforbidden($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-Tuple],
      $#lxsplit($Gamma$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(tau s\) quad forall i < #kw("len")\(tau s\), #jxforget($D$, $Delta$, $Gamma s_(i)$, $alpha^?$, $Α$, $"inside"$, $tau s_(i)$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#ttuple($tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtForgettable-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pnotforbidden($Gamma$, $beta^?$) quad #jxforget($D$, $Delta$, $#lxseal($Gamma$)$, $alpha^?$, $Α$, $"inside"$, $tau$)$, $"inside" or #jlftdead($#lxctximplicit($Gamma$)$, $beta^?$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tmutl($beta^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pnotforbidden($Gamma$, $beta^?$) quad #jxforget($D$, $Delta$, $#lxrestrict($Gamma$, $beta^?$)$, $alpha^?$, $#fsetinsert($beta^?$, $Α$)$, $"inside"$, $tau$)$, $"inside" or (#jlftdead($#lxctximplicit($Gamma$)$, $beta^?$) or (exists gamma^?, gamma^? in Α and #pnotforbidden($Gamma$, $gamma^?$) and #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $gamma^?$)))$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tshrl($beta^?$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtForgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pnotforbidden($Gamma$, $beta^?$)$, $#jxsubtype($D$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $#mregular$, $tau_(c)$, $tau_(p)$)$, $#jxforget($D$, $Delta$, $Gamma$, $beta^?$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta^?$, $Α$)$, $#lltrue$, $tau_(c)$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-ReservedBorrow],
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tresb($alpha'^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-ReservedLoan],
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tmutb($alpha'^?$, $tau_(p)$, $tau_(c)$)$) quad #jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tmutl($beta^?$, $tau_(f)$)$)$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tresl($alpha'^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha'^?$)\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\(#ov($alpha'^?$)\), #pnotforbidden($Gamma$, $#ov($alpha'^?$)_(i)$) quad forall j < #kw("len")\(tau s\), #pnoforbidden($Gamma$, $tau s_(j)$) quad #pxadtlftforgettable($D$, $Gamma$, $T$, $#ov($alpha'^?$)$)$, $forall j < #kw("len")\(tau s\), T_(d)."forget"_(j) = #lltrue arrow.r.double #jxforget($D$, $Delta$, $#lxseal($Gamma$)$, $emptyset$, $emptyset$, $#llfalse$, $tau s_(j)$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad #lxsplit($Gamma$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(upsilon s\), #jxforget($D$, $Delta$, $Gamma s_(k)$, $alpha^?$, $Α$, $"inside"$, $upsilon s_(k)$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-Cons-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad #kw("len")\(gamma s\) = #kw("len")\(#dconsexists($T_(d)$, $n$)\) quad {gamma s} subset.eq Gamma."exists"$, $#kw("nodup")\(gamma s\) quad #lxsplit($#lextendc($#lxwithexists($Gamma$, $Gamma."exists" without {gamma s}$)$, $#lconstrsle($alpha^?$, $gamma s$)$)$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\(upsilon s\), #jxforget($D$, $Delta$, $Gamma s_(k)$, $alpha^?$, $Α$, $"inside"$, $upsilon s_(k)$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ExtForgettable-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha'^?$)\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad #kw("len")\(T_(d)."constructors"\) = 1$, $#dconsexists($T_(d)$, $0$) = #nil quad forall i < #kw("len")\(#ov($alpha'^?$)\), #pnotforbidden($Gamma$, $#ov($alpha'^?$)_(i)$) quad forall j < #kw("len")\(tau s\), #pnoforbidden($Gamma$, $tau s_(j)$)$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha'^?$)$, $tau s$, $#nil$) = tau f quad #lxsplit($Gamma$, $Gamma s$) quad #kw("len")\(Gamma s\) = #kw("len")\(#dcons($T_(d)$, $0$)."fields"\)$, $forall k < #kw("len")\(Gamma s\), k < #kw("len")\(tau f\) arrow.r.double #jxforget($D$, $Delta$, $Gamma s_(k)$, $alpha^?$, $Α$, $"inside"$, $tau f_(k)$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtForgettable-Symbolic],
      $$,
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $tau_(0)$)$, $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $tau_(1)$)$),
      $#jxforget($D$, $Delta$, $Gamma$, $alpha^?$, $Α$, $"inside"$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
],
  caption: [Extended forgettable rules (definition)],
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
      name: [Read-ReservedLoan],
      $#jreadty($tau_(c)$, $Pi$, $tau'$)$,
      $#jreadty($#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $tau s_(i) = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#ttuple($tau s$)$, $#pfield($i$) :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $upsilon s_(f) = upsilon_(f) quad #jreadty($upsilon_(f)$, $Pi$, $tau'$)$,
      $#jreadty($(#tcons($T$, $n$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $tau'$)$,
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
      name: [Write-ReservedLoan],
      $#jwritety($tau_(c)$, $Pi$, $tau_(n)$, $tau'_(c)$)$,
      $#jwritety($#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#ploan :: Pi$, $tau_(n)$, $#tresl($alpha^?$, $tau_(p)$, $tau'_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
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
      $#jwritety($(#tcons($T$, $n$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $tau_(n)$, $#tcons($T$, $n$, $tau s$, $#kw("set")\(upsilon s, f, upsilon'\)$)$)$,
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
      $k = #kmut or (k = #kimmut or (k = #knoshrderef or (exists beta, k = #kderef($beta$) and #jlftle($Gamma$, $beta$, $alpha$)))) quad #jplacetyg($Gamma$, $tau_(c)$, $P$, $k$, $tau'$, $Pi$)$,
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad k = #kmut or (k = #kimmut or (k = #knoshrderef or (exists gamma, k = #kderef($gamma$) and #jlftle($Gamma$, $gamma$, $alpha^?$))))$, $#jplacetyg($Gamma$, $tau_(c)$, $P$, $k$, $tau'$, $Pi$)$),
      $#jplacetyg($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      $#jplacetyg($Gamma$, $(#tcons($T$, $n$, $tau s$, $upsilon s$))$, $#pfield($f$) :: P$, $k$, $tau'$, $#pfield($f$) :: Pi$)$,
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
    $ #nrule(
      name: [Copyable-Symbolic],
      $$,
      $#jcopyable($Delta$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-IfThenElse],
      $#jcopyable($Delta$, $tau_(0)$) quad #jcopyable($Delta$, $tau_(1)$)$,
      $#jcopyable($Delta$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-FnPtr],
      $$,
      $#jcopyable($Delta$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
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
    $ #nrule(
      name: [Copy-Symbolic],
      $$,
      $#jcopy($Delta$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-IfThenElse],
      $#jcopy($Delta$, $tau_(0)$, $tau'_(0)$) quad #jcopy($Delta$, $tau_(1)$, $tau'_(1)$)$,
      $#jcopy($Delta$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-FnPtr],
      $$,
      $#jcopy($Delta$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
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
      $#vmoveable($D$, $Delta$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Var],
      $#jtymove($Delta$, $a$)$,
      $#vmoveable($D$, $Delta$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-MutBorrow],
      $$,
      $#vmoveable($D$, $Delta$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#vmoveable($D$, $Delta$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-ReservedBorrow],
      $$,
      $#vmoveable($D$, $Delta$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#vmoveable($D$, $Delta$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $$,
      $#vmoveable($D$, $Delta$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-FnPtr],
      $$,
      $#vmoveable($D$, $Delta$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Tuple],
      $forall i < #kw("len")\(tau s\), #vmoveable($D$, $Delta$, $tau s_(i)$)$,
      $#vmoveable($D$, $Delta$, $#ttuple($tau s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Moveable-Adt],
      $#dlookupeq($D$, $T$, $T_(d)$) quad T_(d)."move" = #psome($C$) quad forall j < #kw("len")\(tau s\), C_(j) = #lltrue arrow.r.double #vmoveable($D$, $Delta$, $tau s_(j)$)$,
      $#vmoveable($D$, $Delta$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Cons],
      $forall k < #kw("len")\(upsilon s\), #vmoveable($D$, $Delta$, $upsilon s_(k)$)$,
      $#vmoveable($D$, $Delta$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-MutLoan],
      $alpha^? = emptyset quad #vmoveable($D$, $Delta$, $tau$)$,
      $#vmoveable($D$, $Delta$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedLoan],
      $alpha^? = emptyset quad #vmoveable($D$, $Delta$, $tau$)$,
      $#vmoveable($D$, $Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-ReservedLoan],
      $alpha^? = emptyset quad beta^? = emptyset quad #vmoveable($D$, $Delta$, $tau_(f)$)$,
      $#vmoveable($D$, $Delta$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Symbolic],
      $$,
      $#vmoveable($D$, $Delta$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-IfThenElse],
      $#vmoveable($D$, $Delta$, $tau_(0)$) quad #vmoveable($D$, $Delta$, $tau_(1)$)$,
      $#vmoveable($D$, $Delta$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
],
  caption: [Moveable types],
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
    $ #nrule(
      name: [Op-Literal-Value],
      $$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#olit($"lit"$)$, $#tlit($#tlit($"lit"$)$)$, $Omega$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau "args"\)$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau "args", #pwellformed($D$, $Delta$, $tau$) quad #kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega$, $Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(upsilon s\) = #kw("len")\("ops"\) quad forall k < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $Omega s_(k)$, $"ops"_(k)$, $upsilon s_(k)$, $Omega s_((k + 1))$)$, $#dfieldtypes($T_(d)$, $n$, $alpha s$, $tau "args"$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau "args"$, $"ops"$)$, $#tcons($T$, $n$, $tau "args"$, $upsilon s$)$, $Omega'$)$,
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
      name: [Rv-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_(c)$, $π$) quad #jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$)$, $#jlftle($Gamma$, $alpha$, $beta$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(p)$, $tau_(f)$)$, $#jallvalid($Gamma$, $tau_(p)$) quad #jallvalid($Gamma$, $tau_(f)$)$, $#jenvwrite($Omega$, $π$, $#tresl($alpha$, $tau_(p)$, $tau_(c)$, $beta$, $tau_(f)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#erbrw($p$)$, $#tresb($alpha$, $tau_(p)$, $beta$, $tau_(f)$)$, $Omega'$)$,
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
      name: [Rv-BoolNot],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $#tlit($#tbool$)$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $"op"$)$, $#tlit($#tbool$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Arith],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"_(1)$, $#tlit($#tlit($tau_("int")$)$)$, $Omega_(1)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $"op"_(2)$, $#tlit($#tlit($tau_("int")$)$)$, $Omega_(2)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("arith")$, $"op"_(1)$, $"op"_(2)$)$, $#tlit($#tlit($tau_("int")$)$)$, $Omega_(2)$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Cmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"_(1)$, $#tlit($#tlit($tau_("int")$)$)$, $Omega_(1)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $"op"_(2)$, $#tlit($#tlit($tau_("int")$)$)$, $Omega_(2)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("cmp")$, $"op"_(1)$, $"op"_(2)$)$, $#tlit($#tbool$)$, $Omega_(2)$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-BoolCmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"_(1)$, $#tlit($#tbool$)$, $Omega_(1)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $"op"_(2)$, $#tlit($#tbool$)$, $Omega_(2)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("cmp")$, $"op"_(1)$, $"op"_(2)$)$, $#tlit($#tbool$)$, $Omega_(2)$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $"op"$, $tau_("inner")$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rnew($"op"$)$, $#tbox($tau_("inner")$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($alpha s$)$)$, $#plfts($tau s$)$)$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $alpha s$)$, $tau s$) = #tfnptr($n$, $C$, $tau s'$, $tau'$)$, $forall alpha in alpha s, #jlftlive($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $alpha$)$) quad forall tau_(j) in tau s, #jalllive($Gamma$, $tau_(j)$)$, $forall tau_(j) in tau s, #pwellformed($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dforgetclause($f_(d)$, $j$) arrow.r.double #jforgetbc($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C$)$)$, $emptyset$, $#llfalse$, $tau_(j)$)$, $forall tau_(j) in tau s, #symbof($tau_(j)$) = emptyset$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#efnptr($f$, $n$, $alpha s$, $tau s$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $alpha s$)$, $tau s$)$, $Omega$)$,
    ) $)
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
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eabort$, $emptyset$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau_("lit")$, $π$) quad #pislit($tau_("lit")$) quad "fallback"^? = emptyset arrow.r.double forall "lv", #vty($"lv"$, $tau_("lit")$) arrow.r.double "lv" in "branches"$, $forall "lv", forall b, "branches"_("lv") = b arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b$, $"outs" \("lv"\)$)$, $forall "lv", forall b, "branches"_("lv") = b arrow.r.double "outs" \("lv"\) subset.eq "Out"$, $forall b_("other"), "fallback"^? = #psome($b_("other")$) arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b_("other")$, $"out"_("other")$)$, $forall b_("other"), "fallback"^? = #psome($b_("other")$) arrow.r.double "out"_("other") subset.eq "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eswitch($p$, $"branches"$, $"fallback"^?$)$, $"Out"$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Match-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $π$)$, $"branches"_(n) = b_(l) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b_(l)$, $"Out"_(l)$)$, $"Out"_(l) subset.eq "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ematch($p$, $"branches"$)$, $"Out"$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Match-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $π$) quad #dlookupeq($D$, $T$, $T_(d)$) quad forall k in "branches", k < #kw("len")\(T_(d)."constructors"\)$, $forall n < #kw("len")\(T_(d)."constructors"\), n in "branches"$, $forall k, forall b, "branches"_(k) = b arrow.r.double #jinstexists($Gamma$, $Omega$, $π$, $#kw("len")\(#dconsexists($T_(d)$, $k$)\)$, $gamma s? \(k\)$, $Gamma s \(k\)$)$, $forall k, forall b, "branches"_(k) = b arrow.r.double #jenvwrite($Omega$, $π$, $#tcons($T$, $k$, $tau s$, $(#dfieldtypes($T_(d)$, $k$, $#ov($alpha^?$)$, $tau s$, $gamma s? \(k\)$))$)$, $Omega s \(k\)$)$, $forall k, forall b, "branches"_(k) = b arrow.r.double #jevalblock($D$, $Delta$, $Gamma s \(k\)$, $Omega s \(k\)$, $b$, $"outs" \(k\)$)$, $forall k, forall b, "branches"_(k) = b arrow.r.double "outs" \(k\) subset.eq "Out"$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau s, #jalllive($Gamma$, $tau$)$, $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$) quad forall c in f_(d)."lifetimeConstraints", #jlftle($Gamma$, $#lsubstfun($f_(d)$, $alpha s$, $c."shorter"$)$, $#lsubstfun($f_(d)$, $alpha s$, $c."longer"$)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dforgetclause($f_(d)$, $j$) arrow.r.double #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_(j)$) quad Omega s \(0\) = Omega$, $forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $Omega s \(k\)$, $"op"_(k)$, $upsilon s \(k\)$, $Omega s \((k + 1)\)$)$, $& forall k < #kw("len")\("ops"\), forall x, forall tau_(k), f_(d)."inputs"_(k) = (x, tau_(k)) \
  & quad arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $tau_(k)$)$)$, $#jplaceg($Gamma$, $Omega s \(#kw("len")\("ops"\)\)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$)$, $#jcompat($D$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $f_(d)."output"$)$, $tau_("dest")$) quad #jenvwrite($Omega s \(#kw("len")\("ops"\)\)$, $π_("dest")$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $f_(d)."output"$)$, $Omega'$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega'$)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-CallPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Omega s \(0\) = Omega quad #jevalop($D$, $Delta$, $Gamma$, $Omega s \(0\)$, $"op"$, $#tfnptr($n$, $C$, $tau s$, $tau_("out")$)$, $Omega s \(1\)$) quad #kw("len")\(alpha s\) = n$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad #kw("len")\(tau s'\) = #kw("len")\(tau s\)$, $forall k, forall tau_(k), tau s_(k) = tau_(k) arrow.r.double tau s'_(k) = #topen($alpha s$, $tau_(k)$) quad #pclosed($#topen($alpha s$, $C$)$) quad #lftsatisfies($Gamma$, $#topen($alpha s$, $C$)$)$, $forall tau'_(k) in tau s', #jalllive($Gamma$, $tau'_(k)$) quad #jalllive($Gamma$, $#topen($alpha s$, $tau_("out")$)$) quad #kw("len")\("ops"\) = #kw("len")\(tau s\)$, $forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $Omega s \((k + 1)\)$, $"op"_(k)$, $upsilon s \(k\)$, $Omega s \((k + 2)\)$)$, $forall k < #kw("len")\("ops"\), forall tau'_(k), tau s'_(k) = tau'_(k) arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $tau'_(k)$)$, $#jplaceg($Gamma$, $Omega s \((#kw("len")\("ops"\) + 1)\)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$) quad #jcompat($D$, $#topen($alpha s$, $tau_("out")$)$, $tau_("dest")$)$, $#jenvwrite($Omega s \((#kw("len")\("ops"\) + 1)\)$, $π_("dest")$, $#topen($alpha s$, $tau_("out")$)$, $Omega'$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega'$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Switch-Symbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"branches"."dom" = #fsetinsert($#lvbool($#lltrue$)$, $#fsetsingleton($#lvbool($#llfalse$)$)$) quad "branches"_(#lvbool($#lltrue$)) = b_("true")$, $"branches"_(#lvbool($#llfalse$)) = b_("false") quad #jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tsymb($s$, $#tbool$)$, $π$)$, $#jexpand($s$, $#lltrue$, $Omega$, $Omega_("true")$) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega_("true")$, $b_("true")$, $"Out"_("true")$)$, $#jexpand($s$, $#llfalse$, $Omega$, $Omega_("false")$) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega_("false")$, $b_("false")$, $"Out"_("false")$)$, $#fsetunion($"Out"_("true")$, $"Out"_("false")$) subset.eq "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eswitch($p$, $"branches"$, $emptyset$)$, $"Out"$)$,
    ) $,
  )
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
      name: [SharedLoans-Base],
      $#elookup($Omega$, $π."pos"$) = tau quad #jinsharedloansty($tau$, $π."projs"$, $rho^?$)$,
      $#jinsharedloans($Omega$, $π$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-Box],
      $#jinsharedloansty($tau$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tbox($tau$)$, $#pderef :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-MutableBorrow],
      $#jinsharedloansty($tau_(c)$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#pderef :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-SharedBorrow],
      $#jinsharedloansty($tau$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tshrb($alpha^?$, $tau$)$, $#pderef :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-SharedLoan-Here],
      $$,
      $#jinsharedloansty($#tshrl($alpha^?$, $tau$)$, $#ploan :: Pi$, $alpha^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-SharedLoan],
      $#jinsharedloansty($tau$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tshrl($alpha^?$, $tau$)$, $#ploan :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-MutableLoan],
      $#jinsharedloansty($tau$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tmutl($alpha^?$, $tau$)$, $#ploan :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-ReservedLoan],
      $#jinsharedloansty($tau_(c)$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#ploan :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-FieldTuple],
      $tau s_(i) = tau_(i) quad #jinsharedloansty($tau_(i)$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#ttuple($tau s$)$, $#pfield($i$) :: Pi$, $rho^?$)$,
    ) $,
    $ #nrule(
      name: [SharedLoans-FieldCons],
      $upsilon s_(f) = upsilon_(f) quad #jinsharedloansty($upsilon_(f)$, $Pi$, $rho^?$)$,
      $#jinsharedloansty($#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#pfield($f$) :: Pi$, $rho^?$)$,
    ) $,
  )
],
  caption: [Shared loans entered along a path],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PathMode-Base],
      $#elookup($Omega$, $π."pos"$) = tau quad #jpathmodety($Gamma$, $#mregular$, $tau$, $π."projs"$, $m'$)$,
      $#jpathmode($Gamma$, $Omega$, $π$, $m'$)$,
    ) $,
    $ #nrule(
      name: [PathMode-Empty],
      $$,
      $#jpathmodety($Gamma$, $m$, $tau$, $#nil$, $m$)$,
    ) $,
    $ #nrule(
      name: [PathMode-Box],
      $#jpathmodety($Gamma$, $m$, $tau$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tbox($tau$)$, $#pderef :: Pi$, $m'$)$,
    ) $,
    $ #nrule(
      name: [PathMode-MutableBorrow],
      $#jpathmodety($Gamma$, $#pcross($Gamma$, $m$, $alpha^?$)$, $tau_(c)$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#pderef :: Pi$, $m'$)$,
    ) $,
    $ #nrule(
      name: [PathMode-SharedBorrow],
      $#jpathmodety($Gamma$, $#pxshare($m$, $alpha^?$)$, $tau$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tshrb($alpha^?$, $tau$)$, $#pderef :: Pi$, $m'$)$,
    ) $,
    $ #nrule(
      name: [PathMode-SharedLoan],
      $#jpathmodety($Gamma$, $m$, $tau$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tshrl($alpha^?$, $tau$)$, $#ploan :: Pi$, $m'$)$,
    ) $,
    $ #nrule(
      name: [PathMode-MutableLoan],
      $#jpathmodety($Gamma$, $#pstrict($m$)$, $tau$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tmutl($alpha^?$, $tau$)$, $#ploan :: Pi$, $m'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PathMode-ReservedLoan],
      $#jpathmodety($Gamma$, $#pcross($Gamma$, $m$, $alpha^?$)$, $tau_(c)$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#ploan :: Pi$, $m'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PathMode-FieldTuple],
      $tau s_(i) = tau_(i) quad #jpathmodety($Gamma$, $m$, $tau_(i)$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#ttuple($tau s$)$, $#pfield($i$) :: Pi$, $m'$)$,
    ) $,
    $ #nrule(
      name: [PathMode-FieldCons],
      $upsilon s_(f) = upsilon_(f) quad #jpathmodety($Gamma$, $m$, $upsilon_(f)$, $Pi$, $m'$)$,
      $#jpathmodety($Gamma$, $m$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#pfield($f$) :: Pi$, $m'$)$,
    ) $,
  )
],
  caption: [Mode reached along a path],
)

#v(2em)

#figure(
[
  #align(center, $ #nrule(
      name: [InstExists-Reveal],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jpathmode($Gamma$, $Omega$, $π$, $#mregular$) quad #pfreshv($n$, $gamma s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($Omega$)$)$) quad #ov($gamma^?$) = gamma s$, ${c | c in C} subset.eq {c | exists lambda, lambda in Gamma."live" and (exists l < n, c = #lconstr($lambda$, $gamma s_(l)$))} quad Gamma' = #lextend($Gamma$, $gamma s$, $C$)$, $forall rho^?, #jinsharedloans($Omega$, $π$, $rho^?$) arrow.r.double forall l < n, #jlftle($Gamma'$, $rho^?$, $gamma s_(l)$)$),
      $#jinstexists($Gamma$, $Omega$, $π$, $n$, $#ov($gamma^?$)$, $Gamma'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [InstExists-View],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jpathmode($Gamma$, $Omega$, $π$, $#msharedexists($rho^?$)$) quad #kw("len")\(#ov($gamma^?$)\) = n$, $forall l < #kw("len")\(#ov($gamma^?$)\), #ov($gamma^?$)_(l) = rho^?$),
      $#jinstexists($Gamma$, $Omega$, $π$, $n$, $#ov($gamma^?$)$, $Gamma$)$,
    ) $,
    $ #nrule(
      name: [InstExists-None],
      $$,
      $#jinstexists($Gamma$, $Omega$, $π$, $0$, $#nil$, $Gamma$)$,
    ) $,
  )
],
  caption: [Instantiation of existential lifetimes],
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-ReservedBorrow],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$)$,
      $#jend($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($#pendc($Gamma$, $alpha^?$)$, $tau'_(p)$, $#pendc($Gamma$, $beta^?$)$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-ReservedLoan],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$)$,
      $#jend($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($#pendc($Gamma$, $alpha^?$)$, $tau'_(p)$, $tau'_(c)$, $#pendc($Gamma$, $beta^?$)$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [End-Bottom],
      $#jcompat($D$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($D$, $Gamma$, $#tbot($tau_(0)$)$, $#tbot($tau'_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s''\)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall k < #kw("len")\(tau s\), #jend($D$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$, $tau s''_(k)$)$, $forall k < #kw("len")\(tau s\), tau s'_(k) = #tclose($beta s$, $tau s''_(k)$) quad #jend($D$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau_(0)$)$, $tau''_(0)$)$, $#pclosed($#topen($beta s$, $C$)$)$),
      $#jend($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$, $#tfnptr($n$, $#tclose($beta s$, $#pendc($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $C$)$)$)$, $tau s'$, $#tclose($beta s$, $tau''_(0)$)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\) quad forall i < #kw("len")\(#ov($alpha^?$)\), #ov($alpha'^?$)_(i) = #pendc($Gamma$, $#ov($alpha^?$)_(i)$)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jend($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [End-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [End-Symbolic],
      $$,
      $#jend($D$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [End-IfThenElse],
      $#jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$) quad #jend($D$, $Gamma$, $tau_(1)$, $tau'_(1)$)$,
      $#jend($D$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
  )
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
      name: [Endable-Literal],
      $$,
      $#pendable($D$, $Delta$, $Gamma$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-Var],
      $$,
      $#pendable($D$, $Delta$, $Gamma$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-Tuple],
      $forall i < #kw("len")\(tau s\), #pendable($D$, $Delta$, $Gamma$, $tau s_(i)$)$,
      $#pendable($D$, $Delta$, $Gamma$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau_(c)$, $tau_(p)$)$, $#pendable($D$, $Delta$, $Gamma$, $tau_(c)$)$),
      $#pendable($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-SharedBorrow],
      $$,
      $#pendable($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-MutLoan],
      $#pendable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pendable($D$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-SharedLoan],
      $#pendable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pendable($D$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendable($D$, $Delta$, $Gamma$, $tau_(p)$)$, $#jlftdead($Gamma$, $beta^?$) arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau_(p)$, $tau_(f)$)$),
      $#pendable($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Endable-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendable($D$, $Delta$, $Gamma$, $tau_(c)$) quad #pendable($D$, $Delta$, $Gamma$, $tau_(f)$)$, $#jlftdead($Gamma$, $alpha^?$) arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tbot($#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$)$),
      $#pendable($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Endable-Box],
      $#pendable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pendable($D$, $Delta$, $Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-Bottom],
      $$,
      $#pendable($D$, $Delta$, $Gamma$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-FnPtr],
      $$,
      $#pendable($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-Adt-Pending],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #padtlftpending($Gamma$, $#ov($alpha^?$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$),
      $#pendable($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Endable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad not (#padtlftpending($Gamma$, $#ov($alpha^?$)$))$, $forall j < #kw("len")\(tau s\), T_(d)."forget"_(j) = #lltrue arrow.r.double #pendable($D$, $Delta$, $Gamma$, $tau s_(j)$)$),
      $#pendable($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Endable-Cons],
      $forall k < #kw("len")\(upsilon s\), #pendable($D$, $Delta$, $Gamma$, $upsilon s_(k)$)$,
      $#pendable($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-Symbolic],
      $$,
      $#pendable($D$, $Delta$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Endable-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendable($D$, $Delta$, $Gamma$, $tau_(0)$)$, $#pendable($D$, $Delta$, $Gamma$, $tau_(1)$)$),
      $#pendable($D$, $Delta$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
],
  caption: [Endable types],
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
      $#jstrongend($D$, $Delta$, $Gamma$, $#tlit($l$)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jstrongend($D$, $Delta$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tbox($tau_(0)$)$, $#tbox($tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $#jcompat($D$, $tau_(b)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      $not (#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$)$, $#jcompat($D$, $tau_(b)$, $#tshrb($alpha^?$, $tau_(0)$)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$))$, $#jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tshrb($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau_(0)$)$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau_(0)$)$, $#tmutl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau_(0)$)$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedBorrow-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $tau'$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $tau'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-ReservedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$, $#jcompat($D$, $tau_(b)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tbot($tau_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-ReservedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad not (#phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(p)$, $tau'_(p)$)$, $#jstrongend($D$, $Delta$, $Gamma$, $tau_(f)$, $tau'_(f)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha^?$, $tau'_(p)$, $beta^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $#tmutl($beta^?$, $tau_(f)$)$, $tau'$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $tau'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-ReservedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(f)$, $tau'_(f)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau'_(p)$, $tau'_(c)$, $beta^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $#jcompat($D$, $tau_(b)$, $tau'_(b)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tbot($tau_(b)$)$, $#tbot($tau'_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-FnPtr-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$, $#jcompat($D$, $tau_(b)$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-FnPtr-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$))$, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s''\)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall k < #kw("len")\(tau s\), #jstrongend($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$, $tau s''_(k)$)$, $forall k < #kw("len")\(tau s\), tau s'_(k) = #tclose($beta s$, $tau s''_(k)$) quad #jstrongend($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau_(0)$)$, $tau''_(0)$)$, $#pclosed($#topen($beta s$, $C$)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$, $#tfnptr($n$, $#tclose($beta s$, $#pendc($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $C$)$)$)$, $tau s'$, $#tclose($beta s$, $tau''_(0)$)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Adt-Dead],
      $#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$) quad #jcompat($D$, $tau_(b)$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tbot($tau_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jstrongend($D$, $Delta$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jstrongend($D$, $Delta$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jstrongend($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Symbolic],
      $$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-IfThenElse],
      $#jstrongend($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$) quad #jstrongend($D$, $Delta$, $Gamma$, $tau_(1)$, $tau'_(1)$)$,
      $#jstrongend($D$, $Delta$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
  )
],
  caption: [BC strong lifetime-ending rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasDeadBorrow-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(tau s\)$, $#phasdeadborrow($D$, $Gamma$, $tau s_(i)$)$),
      $#phasdeadborrow($D$, $Gamma$, $#ttuple($tau s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-Adt-Lifetime],
      $i < #kw("len")\(#ov($alpha^?$)\) quad #jlftdead($Gamma$, $#ov($alpha^?$)_(i)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-Adt-Arg],
      $j < #kw("len")\(tau s\) quad #phasdeadborrow($D$, $Gamma$, $tau s_(j)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-Adt-Callable],
      $#dlookupeq($D$, $T$, $T_(d)$) quad j < #kw("len")\(tau s\) quad T_(d)."callable"_(j) = #lltrue quad not (#jalllive($Gamma$, $tau s_(j)$))$,
      $#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-Cons],
      $k < #kw("len")\(upsilon s\) quad #phasdeadborrow($D$, $Gamma$, $upsilon s_(k)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasDeadBorrow-Box],
      $#phasdeadborrow($D$, $Gamma$, $tau$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutBorrow-Promised],
      $#phasdeadborrow($D$, $Gamma$, $tau_(p)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutBorrow-Current],
      $#phasdeadborrow($D$, $Gamma$, $tau_(c)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-SharedBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-SharedBorrow],
      $#phasdeadborrow($D$, $Gamma$, $tau$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutLoan],
      $#phasdeadborrow($D$, $Gamma$, $tau$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-SharedLoan],
      $#phasdeadborrow($D$, $Gamma$, $tau$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-FnPtr],
      $not (#jalllive($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$))$,
      $#phasdeadborrow($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedBorrow-Dead],
      $#jlftdead($Gamma$, $beta^?$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedBorrow-Promised],
      $#phasdeadborrow($D$, $Gamma$, $tau_(p)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedBorrow-Future],
      $#phasdeadborrow($D$, $Gamma$, $tau_(f)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #phasdeadborrow($D$, $Gamma$, $tau_(f)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Promised],
      $not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($D$, $Gamma$, $tau_(p)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Current],
      $not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($D$, $Gamma$, $tau_(c)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Future],
      $not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($D$, $Gamma$, $tau_(f)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasDeadBorrow-IfThenElse-Left],
      $#phasdeadborrow($D$, $Gamma$, $tau_(0)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-IfThenElse-Right],
      $#phasdeadborrow($D$, $Gamma$, $tau_(1)$)$,
      $#phasdeadborrow($D$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
],
  caption: [Types that may use a dead lifetime],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEndable-Literal],
      $$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-Var],
      $$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tvar($a$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-Tuple],
      $forall i < #kw("len")\(tau s\), #pstrongendable($D$, $Delta$, $Gamma$, $tau s_(i)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#ttuple($tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-Adt-Dead],
      $#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$))$, $forall j < #kw("len")\(tau s\), #pstrongendable($D$, $Delta$, $Gamma$, $tau s_(j)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-Cons],
      $forall k < #kw("len")\(upsilon s\), #pstrongendable($D$, $Delta$, $Gamma$, $upsilon s_(k)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEndable-Box],
      $#pstrongendable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-MutBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)) quad #pstrongendable($D$, $Delta$, $Gamma$, $tau_(p)$)$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(c)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEndable-SharedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($D$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tshrb($alpha^?$, $tau$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-SharedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tshrb($alpha^?$, $tau$)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-MutLoan],
      $#pstrongendable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-SharedLoan],
      $#pstrongendable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-Bottom],
      $$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-FnPtr-Dead],
      $#phasdeadborrow($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-FnPtr-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)) quad #pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$)$, $forall k < #kw("len")\(tau s\), #pstrongendable($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#pstrongendable($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-ReservedBorrow-Activate],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jlftdead($Gamma$, $alpha^?$) quad #pstrongendable($D$, $Delta$, $Gamma$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-ReservedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-ReservedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not (#jlftdead($Gamma$, $alpha^?$)) quad not (#phasdeadborrow($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(p)$) quad #pstrongendable($D$, $Delta$, $Gamma$, $tau_(f)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-ReservedLoan-Activate],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $#pstrongendable($D$, $Delta$, $Gamma$, $#tmutl($beta^?$, $tau_(f)$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-ReservedLoan-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not (#jlftdead($Gamma$, $alpha^?$)) quad not (#phasdeadborrow($D$, $Gamma$, $tau_(p)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(p)$) quad #pstrongendable($D$, $Delta$, $Gamma$, $tau_(c)$)$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(f)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEndable-Symbolic],
      $$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(0)$)$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(1)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendablelifetimectx($Gamma$, $Alpha$) quad #pendable($D$, $Delta$, $#lkillset($Gamma$, $Alpha$)$, $Omega$)$, $#jend($D$, $#lkillset($Gamma$, $Alpha$)$, $Omega$, $Omega'$) quad Gamma' = #lkillset($Gamma$, $Alpha$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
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
      name: [Reorg-Subtype],
      $#jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega'$) quad #jallvalid($Gamma$, $Omega'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Reorg-Subtype-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Α subset.eq Gamma."live" quad Α inter Gamma."frozen" = emptyset$, $forall c in Gamma."constraints", c."shorter" != c."longer" arrow.r.double c."shorter" in.not Α and c."longer" in.not Α quad Β inter (#fsetunion($#plfts($Gamma$)$, $#plfts($Omega$)$)) = emptyset$, $C subset.eq {c | exists lambda, lambda in Gamma."live" without Α and (exists beta, beta in Β and c = #lconstr($lambda$, $beta$))}$, $Gamma_(1) = #lxtriple($#lctxrecord($#fsetunion($Gamma."live"$, $Β$)$, $Gamma."frozen"$, $#fsetunion($Gamma."constraints"$, $C$)$)$, $#fsetunion($Α$, $Β$)$, $emptyset$) quad #jxsubenv($D$, $Delta$, $Gamma_(1)$, $Omega$, $Omega'$)$, $Gamma'' = #lctxrecord($#fsetunion($Gamma."live" without Α$, $Β$)$, $Gamma."frozen"$, $#fsetunion(${c in Gamma."constraints" | c."shorter" in.not Α and c."longer" in.not Α}$, $C$)$) quad #jallvalid($Gamma''$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma''$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-FreshSymbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $s in.not #symbof($Omega$)$, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tlit($tau_("lit")$)$, $π$) quad #jenvwrite($Omega$, $π$, $#tsymb($s$, $tau_("lit")$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddIfThenElse-True],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tsymb($s$, $#tlit($#lvbool($#lltrue$)$)$)$, $π$)$, $#jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $tau$, $π'$) quad #jcompat($D$, $tau$, $tau'$) quad #jallvalid($Gamma$, $tau'$)$, $#pwellformed($D$, $Delta$, $tau'$) quad #jenvwrite($Omega$, $π'$, $#tite($s$, $tau$, $tau'$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddIfThenElse-False],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tsymb($s$, $#tlit($#lvbool($#llfalse$)$)$)$, $π$)$, $#jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $tau$, $π'$) quad #jcompat($D$, $tau$, $tau'$) quad #jallvalid($Gamma$, $tau'$)$, $#pwellformed($D$, $Delta$, $tau'$) quad #jenvwrite($Omega$, $π'$, $#tite($s$, $tau'$, $tau$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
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
      name: [WellFormed-Literal],
      $$,
      $#pwellformed($D$, $Delta$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-Var],
      $a in Delta."names"$,
      $#pwellformed($D$, $Delta$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-Tuple],
      $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$)$,
      $#pwellformed($D$, $Delta$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\)$, $#kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$)$),
      $#pwellformed($D$, $Delta$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [WellFormed-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$) quad #dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(#dcons($T_(d)$, $n$)."fields"\) = #kw("len")\(upsilon s\)$, $& forall k < #kw("len")\((#dfieldtypes($T_(d)$, $n$, $#dlftemptyargs($T_(d)$)$, $tau s$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$))\), k < #kw("len")\(upsilon s\) \
  & quad arrow.r.double #jcompat($D$, $(#dfieldtypes($T_(d)$, $n$, $#dlftemptyargs($T_(d)$)$, $tau s$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$))_(k)$, $upsilon s_(k)$)$, $forall upsilon in upsilon s, #pwellformed($D$, $Delta$, $upsilon$)$),
      $#pwellformed($D$, $Delta$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WellFormed-Box],
      $#pwellformed($D$, $Delta$, $tau$)$,
      $#pwellformed($D$, $Delta$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-MutableBorrow],
      $#jcompat($D$, $tau_(p)$, $tau_(c)$) quad #pwellformed($D$, $Delta$, $tau_(p)$) quad #pwellformed($D$, $Delta$, $tau_(c)$)$,
      $#pwellformed($D$, $Delta$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-SharedBorrow],
      $#pwellformed($D$, $Delta$, $tau$)$,
      $#pwellformed($D$, $Delta$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-MutableLoan],
      $#pwellformed($D$, $Delta$, $tau$)$,
      $#pwellformed($D$, $Delta$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-SharedLoan],
      $#pwellformed($D$, $Delta$, $tau$)$,
      $#pwellformed($D$, $Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-ReservedBorrow],
      $#jcompat($D$, $tau_(p)$, $tau_(f)$) quad #pwellformed($D$, $Delta$, $tau_(p)$) quad #pwellformed($D$, $Delta$, $tau_(f)$)$,
      $#pwellformed($D$, $Delta$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(p)$, $tau_(f)$)$, $#pwellformed($D$, $Delta$, $tau_(p)$) quad #pwellformed($D$, $Delta$, $tau_(c)$) quad #pwellformed($D$, $Delta$, $tau_(f)$)$),
      $#pwellformed($D$, $Delta$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-Bot],
      $#pwellformed($D$, $Delta$, $tau$)$,
      $#pwellformed($D$, $Delta$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-Symbolic],
      $$,
      $#pwellformed($D$, $Delta$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-IfThenElse],
      $#jcompat($D$, $tau_(0)$, $tau_(1)$) quad #pwellformed($D$, $Delta$, $tau_(0)$) quad #pwellformed($D$, $Delta$, $tau_(1)$)$,
      $#pwellformed($D$, $Delta$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [WellFormed-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(beta s\) = n quad #pclosed($#topen($beta s$, $C$)$)$, $forall tau_(k) in tau s, #pwellformed($D$, $Delta$, $#topen($beta s$, $tau_(k)$)$)$, $#pwellformed($D$, $Delta$, $#topen($beta s$, $tau$)$)$),
      $#pwellformed($D$, $Delta$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
],
  caption: [Well-formed types],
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
      $#pwfvariance($D$, $p$, $T_(d)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Var],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(T_(d)."typeVars"\) quad T_(d)."typeVars"_(i)."name" = a$, $p <= T_(d)."typeVars"_(i)."variance"$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tvar($a$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Tuple],
      $forall i < #kw("len")\(tau s\), #pwfvariance($D$, $p$, $T_(d)$, $tau s_(i)$)$,
      $#pwfvariance($D$, $p$, $T_(d)$, $#ttuple($tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $p$)$, $#pwfvariance($D$, $#vreverse($p$)$, $T_(d)$, $tau_(p)$)$, $#pwfvariance($D$, $p$, $T_(d)$, $tau_(c)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $p$)$, $#pwfvariance($D$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tshrb($alpha^?$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $#vreverse($p$)$)$, $#pwfvariance($D$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tmutl($alpha^?$, $tau_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $#vreverse($p$)$) quad #pwfvarlft($T_(d)$, $beta^?$, $p$) quad #pwfvariance($D$, $p$, $T_(d)$, $tau_(p)$)$, $#pwfvariance($D$, $#vreverse($p$)$, $T_(d)$, $tau_(f)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $p$) quad #pwfvarlft($T_(d)$, $beta^?$, $#vreverse($p$)$) quad #pwfvariance($D$, $#vreverse($p$)$, $T_(d)$, $tau_(p)$)$, $#pwfvariance($D$, $p$, $T_(d)$, $tau_(c)$) quad #pwfvariance($D$, $p$, $T_(d)$, $tau_(f)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $#vreverse($p$)$)$, $#pwfvariance($D$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tshrl($alpha^?$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Box],
      $#pwfvariance($D$, $p$, $T_(d)$, $tau_(0)$)$,
      $#pwfvariance($D$, $p$, $T_(d)$, $#tbox($tau_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $U$, $U_(d)$) quad #kw("len")\(U_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) quad #kw("len")\(U_(d)."typeVars"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #pwfvarlft($T_(d)$, $#ov($alpha^?$)_(i)$, $#vcompose($p$, $#dlftvariance($U_(d)$, $i$)$)$)$, $forall j < #kw("len")\(tau s\), #pwfvariance($D$, $#vcompose($p$, $#dtyvariance($U_(d)$, $j$)$)$, $T_(d)$, $tau s_(j)$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tadt($U$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Cons],
      $forall k < #kw("len")\(upsilon s\), #pwfvariance($D$, $p$, $T_(d)$, $upsilon s_(k)$)$,
      $#pwfvariance($D$, $p$, $T_(d)$, $#tcons($U$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#dlifetimes($T_(d)$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$)$)$, $forall k < #kw("len")\(tau s\), #pwfvariance($D$, $#vreverse($p$)$, $T_(d)$, $#topen($beta s$, $tau s_(k)$)$)$, $#pwfvariance($D$, $p$, $T_(d)$, $#topen($beta s$, $tau_(0)$)$) quad #pclosed($#topen($beta s$, $C$)$)$, $forall c in #topen($beta s$, $C$), #pwfvarlft($T_(d)$, $c."shorter"$, $#vreverse($p$)$) and #pwfvarlft($T_(d)$, $c."longer"$, $p$)$),
      $#pwfvariance($D$, $p$, $T_(d)$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-Bottom],
      $$,
      $#pwfvariance($D$, $p$, $T_(d)$, $#tbot($tau_(0)$)$)$,
    ) $,
  )
],
  caption: [Well-formed variance rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [FnVars-Tuple],
      $i < #kw("len")\(tau s\) quad #jinfnvars($D$, $tau s_(i)$, $a$)$,
      $#jinfnvars($D$, $#ttuple($tau s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-Box],
      $#jinfnvars($D$, $tau$, $a$)$,
      $#jinfnvars($D$, $#tbox($tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-SharedBorrow],
      $#jinfnvars($D$, $tau$, $a$)$,
      $#jinfnvars($D$, $#tshrb($alpha^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-MutLoan],
      $#jinfnvars($D$, $tau$, $a$)$,
      $#jinfnvars($D$, $#tmutl($alpha^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-SharedLoan],
      $#jinfnvars($D$, $tau$, $a$)$,
      $#jinfnvars($D$, $#tshrl($alpha^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-MutBorrow-Promised],
      $#jinfnvars($D$, $tau_(p)$, $a$)$,
      $#jinfnvars($D$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-MutBorrow-Current],
      $#jinfnvars($D$, $tau_(c)$, $a$)$,
      $#jinfnvars($D$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-ReservedBorrow-Promised],
      $#jinfnvars($D$, $tau_(p)$, $a$)$,
      $#jinfnvars($D$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-ReservedBorrow-Future],
      $#jinfnvars($D$, $tau_(f)$, $a$)$,
      $#jinfnvars($D$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-ReservedLoan-Promised],
      $#jinfnvars($D$, $tau_(p)$, $a$)$,
      $#jinfnvars($D$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-ReservedLoan-Current],
      $#jinfnvars($D$, $tau_(c)$, $a$)$,
      $#jinfnvars($D$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-ReservedLoan-Future],
      $#jinfnvars($D$, $tau_(f)$, $a$)$,
      $#jinfnvars($D$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-IfThenElse-Left],
      $#jinfnvars($D$, $tau_(0)$, $a$)$,
      $#jinfnvars($D$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-IfThenElse-Right],
      $#jinfnvars($D$, $tau_(1)$, $a$)$,
      $#jinfnvars($D$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-Adt-Callable],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad j < #kw("len")\(tau s\)$, $T_(d)."callable"_(j) = #lltrue quad a in #ptyvars($tau s_(j)$)$),
      $#jinfnvars($D$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-Adt-NotCallable],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad j < #kw("len")\(tau s\)$, $T_(d)."callable"_(j) != #lltrue quad #jinfnvars($D$, $tau s_(j)$, $a$)$),
      $#jinfnvars($D$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-Cons],
      $k < #kw("len")\(upsilon s\) quad #jinfnvars($D$, $upsilon s_(k)$, $a$)$,
      $#jinfnvars($D$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [FnVars-FnPtr],
      $a in #ptyvars($#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
      $#jinfnvars($D$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $a$)$,
    ) $,
  )
],
  caption: [Type variables compared in the fnptr mode],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [FnLfts-Tuple],
      $i < #kw("len")\(tau s\) quad #jinfnlfts($D$, $tau s_(i)$, $alpha$)$,
      $#jinfnlfts($D$, $#ttuple($tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-Box],
      $#jinfnlfts($D$, $tau$, $alpha$)$,
      $#jinfnlfts($D$, $#tbox($tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-SharedBorrow],
      $#jinfnlfts($D$, $tau$, $alpha$)$,
      $#jinfnlfts($D$, $#tshrb($beta^?$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-MutLoan],
      $#jinfnlfts($D$, $tau$, $alpha$)$,
      $#jinfnlfts($D$, $#tmutl($beta^?$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-SharedLoan],
      $#jinfnlfts($D$, $tau$, $alpha$)$,
      $#jinfnlfts($D$, $#tshrl($beta^?$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-MutBorrow-Promised],
      $#jinfnlfts($D$, $tau_(p)$, $alpha$)$,
      $#jinfnlfts($D$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-MutBorrow-Current],
      $#jinfnlfts($D$, $tau_(c)$, $alpha$)$,
      $#jinfnlfts($D$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-ReservedBorrow-Promised],
      $#jinfnlfts($D$, $tau_(p)$, $alpha$)$,
      $#jinfnlfts($D$, $#tresb($beta^?$, $tau_(p)$, $gamma^?$, $tau_(f)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-ReservedBorrow-Future],
      $#jinfnlfts($D$, $tau_(f)$, $alpha$)$,
      $#jinfnlfts($D$, $#tresb($beta^?$, $tau_(p)$, $gamma^?$, $tau_(f)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-ReservedLoan-Promised],
      $#jinfnlfts($D$, $tau_(p)$, $alpha$)$,
      $#jinfnlfts($D$, $#tresl($beta^?$, $tau_(p)$, $tau_(c)$, $gamma^?$, $tau_(f)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-ReservedLoan-Current],
      $#jinfnlfts($D$, $tau_(c)$, $alpha$)$,
      $#jinfnlfts($D$, $#tresl($beta^?$, $tau_(p)$, $tau_(c)$, $gamma^?$, $tau_(f)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-ReservedLoan-Future],
      $#jinfnlfts($D$, $tau_(f)$, $alpha$)$,
      $#jinfnlfts($D$, $#tresl($beta^?$, $tau_(p)$, $tau_(c)$, $gamma^?$, $tau_(f)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-IfThenElse-Left],
      $#jinfnlfts($D$, $tau_(0)$, $alpha$)$,
      $#jinfnlfts($D$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-IfThenElse-Right],
      $#jinfnlfts($D$, $tau_(1)$, $alpha$)$,
      $#jinfnlfts($D$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-Adt-Lifetime],
      $#dlookupeq($D$, $T$, $T_(d)$) quad alpha in #ov($alpha^?$)$,
      $#jinfnlfts($D$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-Adt-Callable],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad j < #kw("len")\(tau s\)$, $T_(d)."callable"_(j) = #lltrue quad alpha in #plfts($tau s_(j)$)$),
      $#jinfnlfts($D$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-Adt-NotCallable],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad j < #kw("len")\(tau s\)$, $T_(d)."callable"_(j) != #lltrue quad #jinfnlfts($D$, $tau s_(j)$, $alpha$)$),
      $#jinfnlfts($D$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-Cons],
      $k < #kw("len")\(upsilon s\) quad #jinfnlfts($D$, $upsilon s_(k)$, $alpha$)$,
      $#jinfnlfts($D$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [FnLfts-FnPtr],
      $alpha in #plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
      $#jinfnlfts($D$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $alpha$)$,
    ) $,
  )
],
  caption: [Lifetimes used in function pointers],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedVariance-Free],
      $Α inter #plfts($tau$) = emptyset$,
      $#psv($D$, $Α$, $m$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-Literal],
      $$,
      $#psv($D$, $Α$, $m$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-Var],
      $$,
      $#psv($D$, $Α$, $m$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-Tuple],
      $forall i < #kw("len")\(tau s\), #psv($D$, $Α$, $m$, $tau s_(i)$)$,
      $#psv($D$, $Α$, $m$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-Box],
      $#psv($D$, $Α$, $m$, $tau$)$,
      $#psv($D$, $Α$, $m$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-Bot],
      $$,
      $#psv($D$, $Α$, $m$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-Cons],
      $forall k < #kw("len")\(upsilon s\), #psv($D$, $Α$, $m$, $upsilon s_(k)$)$,
      $#psv($D$, $Α$, $m$, $#tcons($U$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedVariance-SharedBorrow],
      $#psv($D$, $Α$, $#kw("if") thin #plftoptin($alpha^?$, $Α$) thin #kw("then") thin #svexle thin #kw("else") thin #svex$, $tau$)$,
      $#psv($D$, $Α$, $m$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedVariance-MutBorrow-Exists],
      $m in #fsetinsert($#svexle$, $#fsetsingleton($#svex$)$) quad #psv($D$, $Α$, $#kw("if") thin m = #svexle and #plftoptin($alpha^?$, $Α$) thin #kw("then") thin #svexle thin #kw("else") thin #svstrict$, $tau_(c)$)$,
      $#psv($D$, $Α$, $m$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedVariance-MutBorrow-Strict],
      $Α inter #plfts($tau_(p)$) = emptyset quad #psv($D$, $Α$, $#svstrict$, $tau_(c)$)$,
      $#psv($D$, $Α$, $#svstrict$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-SharedLoan],
      $#psv($D$, $Α$, $m$, $tau$)$,
      $#psv($D$, $Α$, $m$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-MutLoan],
      $m = #svexle or #plftoptnotin($alpha^?$, $Α$) quad #psv($D$, $Α$, $#svstrict$, $tau$)$,
      $#psv($D$, $Α$, $m$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-ReservedBorrow],
      $#plftoptnotin($alpha^?$, $Α$) quad #psv($D$, $Α$, $#svstrict$, $tau_(p)$) quad Α inter #plfts($tau_(f)$) = emptyset$,
      $#psv($D$, $Α$, $m$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-ReservedBorrow-Exists],
      $#plftoptin($alpha^?$, $Α$)$,
      $#psv($D$, $Α$, $#svexle$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedVariance-ReservedLoan],
      $#plftoptnotin($beta^?$, $Α$) quad #psv($D$, $Α$, $#svstrict$, $tau_(c)$) quad #psv($D$, $Α$, $#svstrict$, $tau_(f)$)$,
      $#psv($D$, $Α$, $m$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedVariance-ReservedLoan-Exists],
      $#plftoptin($beta^?$, $Α$) quad #psv($D$, $Α$, $#kw("if") thin #plftoptin($alpha^?$, $Α$) thin #kw("then") thin #svexle thin #kw("else") thin #svstrict$, $tau_(c)$) quad #psv($D$, $Α$, $#svstrict$, $tau_(f)$)$,
      $#psv($D$, $Α$, $#svexle$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedVariance-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $U$, $U_(d)$) quad #kw("len")\(U_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) quad #kw("len")\(U_(d)."typeVars"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #plftoptnotin($#ov($alpha^?$)_(i)$, $Α$)$, $forall j < #kw("len")\(tau s\), #dtyvariance($U_(d)$, $j$) = #vcovar and U_(d)."callable"_(j) != #lltrue arrow.r.double #psv($D$, $Α$, $#svstrict$, $tau s_(j)$)$, $forall j < #kw("len")\(tau s\), not (#dtyvariance($U_(d)$, $j$) = #vcovar and U_(d)."callable"_(j) != #lltrue) arrow.r.double Α inter #plfts($tau s_(j)$) = emptyset$),
      $#psv($D$, $Α$, $m$, $#tadt($U$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedVariance-FnPtr],
      $Α inter #plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$) = emptyset$,
      $#psv($D$, $Α$, $m$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
],
  caption: [Shared variance rules],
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
      $#jtollbc($D$, $Delta$, $#avlit($q$, $("transparent", "lit")$)$, $#avlit($"lit"$)$)$,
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
      $#jtollbc($D$, $Delta$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#vmb($ell$, $w_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-DeadMutableBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $#vbot($tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-CyclicMutableLoan],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(f)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_(s)$)$, $#vcml($ell$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-CyclicMutableBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $tau$) quad #jtollbc($D$, $Delta$, $v_(c)$, $w_(c)$)$,
      $#jtollbc($D$, $Delta$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#vcmb($ell$, $tau$, $w_(c)$)$)$,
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
    $ #nrule(
      name: [ToLLBC-SharedBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau$)$, $tau'$)$,
      $#jtollbc($D$, $Delta$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#vsb($ell$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadSharedBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tshrb($alpha^?$, $tau$)$)$, $tau'$)$,
      $#jtollbc($D$, $Delta$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$, $#vbot($tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-ReservedBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(p)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $#vrb($ell$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-ActivatedReservedBorrow],
      $#jtollbc($D$, $Delta$, $v_(b)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $w$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-CyclicReservedBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(p)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#vcrb($ell$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-ReservedLoan],
      $#jtollbc($D$, $Delta$, $v_(c)$, $w_(c)$) quad #jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(f)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $#vrl($ell$, $w_(c)$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-ActivatedReservedLoan],
      $#jtollbc($D$, $Delta$, $v_(l)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $w$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Ghost],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avgh($v_(0)$, $eta s$)$, $w$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-CyclicReservedLoan],
      $#jtollbc($D$, $Delta$, $v_(c)$, $w_(c)$) quad #jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau_(f)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $#vcrl($ell$, $tau$, $w_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Box],
      $#jtollbc($D$, $Delta$, $v_(0)$, $w_(0)$)$,
      $#jtollbc($D$, $Delta$, $#tbox($v_(0)$)$, $#vbox($"id"_("box")$, $w_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #kw("len")\("vs"\) = #kw("len")\("ws"\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $tau s_(j)$)$, $tau s'_(j)$) quad forall k < #kw("len")\("vs"\), #jtollbc($D$, $Delta$, $"vs"_(k)$, $"ws"_(k)$)$),
      $#jtollbc($D$, $Delta$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$, $#vadt($T$, $n$, $tau s'$, $"ws"$)$)$,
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
    $ #nrule(
      name: [ToLLBC-IfThenElse],
      $#jtollbc($D$, $Delta$, $v$, $w$)$,
      $#jtollbc($D$, $Delta$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $w$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ToLLBC-FnPtr],
      $#kw("map")\(#terase, tau s'\) = #kw("map")\((tau |-> #terase($#tsubst($#llbcTyVarSubst($Delta$)$, $tau$)$)), tau s\)$,
      $#jtollbc($D$, $Delta$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#vfnptr($f$, $tau s'$)$)$,
    ) $)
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
      $#jreadty($(#vbox($"id"_("box")$, $v_(0)$))$, $#pderef :: Q$, $w$)$,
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
      name: [Read-ReservedLoan],
      $#jreadty($v_(0)$, $Q$, $w$)$,
      $#jreadty($(#vrl($ell$, $v_(0)$, $tau$))$, $#ploan :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-CyclicReservedLoan],
      $#jreadty($v_(0)$, $Q$, $w$)$,
      $#jreadty($(#vcrl($ell$, $tau$, $v_(0)$))$, $#ploan :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $"vs"_(f) = v_(f) quad #jreadty($v_(f)$, $Q$, $w$)$,
      $#jreadty($#ttuple($"vs"$)$, $#pfield($f$) :: Q$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $"vs"_(f) = v_(f) quad #jreadty($v_(f)$, $Q$, $w$)$,
      $#jreadty($(#vadt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($f$) :: Q$, $w$)$,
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
      $#jwritety($(#vbox($"id"_("box")$, $v_(0)$))$, $#pderef :: Q$, $w$, $#vbox($"id"_("box")$, $v'_(0)$)$)$,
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
      name: [Write-ReservedLoan],
      $#jwritety($v_(0)$, $Q$, $w$, $v'_(0)$)$,
      $#jwritety($(#vrl($ell$, $v_(0)$, $tau$))$, $#ploan :: Q$, $w$, $#vrl($ell$, $v'_(0)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Write-CyclicReservedLoan],
      $#jwritety($v_(0)$, $Q$, $w$, $v'_(0)$)$,
      $#jwritety($(#vcrl($ell$, $tau$, $v_(0)$))$, $#ploan :: Q$, $w$, $#vcrl($ell$, $tau$, $v'_(0)$)$)$,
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
      $#jwritety($(#vadt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($f$) :: Q$, $w$, $#vadt($T$, $n$, $tau s$, $#kw("set")\("vs", f, v'_(f)\)$)$)$,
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
      $#llbcPlaceVal($Omega$, $π$, $(#vbox($"id"_("box")$, $v_(0)$))$, $#pderef :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#llbcPlaceVal($Omega$, $π plus.double [#pderef]$, $v_(0)$, $Q$, $k$, $w$, $π'$)$,
      $#llbcPlaceVal($Omega$, $π$, $(#vmb($ell$, $v_(0)$))$, $#pderef :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or k = #kderefllbc quad #jenvread($Omega$, $π_(l)$, $#vsl($ell$, $v_(l)$)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $Q$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $(#vsb($ell$, $tau$))$, $#pderef :: Q$, $k$, $w$, $π'$)$,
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
      name: [PlaceProj-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vcrl($ell$, $tau_(f)$, $v_(c)$)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(c)$, $Q$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $(#vcrb($ell$, $tau$))$, $#pderef :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      $#llbcPlaceVal($Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $w$, $π'$)$,
      $#llbcPlaceVal($Omega$, $π$, $(#vrl($ell$, $v_(0)$, $tau$))$, $P$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(f) = v_(f)$, $#llbcPlaceVal($Omega$, $π plus.double [#pfield($f$)]$, $v_(f)$, $Q$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $#ttuple($"vs"$)$, $#pfield($f$) :: Q$, $k$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(f) = v_(f)$, $#llbcPlaceVal($Omega$, $π plus.double [#pfield($f$)]$, $v_(f)$, $Q$, $k$, $w$, $π'$)$),
      $#llbcPlaceVal($Omega$, $π$, $(#vadt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($f$) :: Q$, $k$, $w$, $π'$)$,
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
      name: [Overwritable-Literal],
      $$,
      $#poverwritable($Omega$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Bottom],
      $$,
      $#poverwritable($Omega$, $#vbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-FnPtr],
      $$,
      $#poverwritable($Omega$, $#vfnptr($f$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Tuple],
      $forall w in "vs", #poverwritable($Omega$, $w$)$,
      $#poverwritable($Omega$, $#ttuple($"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Adt],
      $forall w in "vs", #poverwritable($Omega$, $w$)$,
      $#poverwritable($Omega$, $#vadt($Τ$, $n$, $tau s$, $"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Box],
      $$,
      $#poverwritable($Omega$, $#vbox($"id"_("box")$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-MutableBorrow],
      $$,
      $#poverwritable($Omega$, $#vmb($ell$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-SharedBorrow],
      $$,
      $#poverwritable($Omega$, $#vsb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-CyclicMutableBorrow],
      $$,
      $#poverwritable($Omega$, $#vcmb($ell$, $tau$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-ReservedBorrow],
      $$,
      $#poverwritable($Omega$, $#vrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-CyclicReservedBorrow],
      $$,
      $#poverwritable($Omega$, $#vcrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcNoSharedBorrow($Omega$, $ell$)$, $#poverwritable($Omega$, $v_(0)$)$),
      $#poverwritable($Omega$, $#vsl($ell$, $v_(0)$)$)$,
    ) $,
  )
],
  caption: [LLBC overwritable-value rules],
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
      $#llbcSubtype($Λ$, $v'$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcSubtype($Λ$, $v_(0)$, $v_(1)$)$, $#llbcSubtype($#fsetunion($Λ$, $#loansOf($v_(0)$)$)$, $v_(1)$, $v_(2)$)$),
      $#llbcSubtype($Λ$, $v_(0)$, $v_(2)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $#llbcSubtype($#fsetinsert($ell$, $Λ$)$, $v_(0)$, $v'_(0)$)$,
      $#llbcSubtype($Λ$, $#vmb($ell$, $v_(0)$)$, $#vmb($ell$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#llbcSubtype($Λ$, $v_(0)$, $v'_(0)$)$,
      $#llbcSubtype($Λ$, $#vbox($"id"_("box")$, $v_(0)$)$, $#vbox($"id"_("box")$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#llbcSubtype($#fsetinsert($ell$, $Λ$)$, $v_(0)$, $v'_(0)$)$,
      $#llbcSubtype($Λ$, $#vsl($ell$, $v_(0)$)$, $#vsl($ell$, $v'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Left],
      $#llbcSubtype($#fsetinsert($ell$, $Λ$)$, $v_(0)$, $v'$)$,
      $#llbcSubtype($Λ$, $#vsl($ell$, $v_(0)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-ReservedLoan],
      $#llbcSubtype($#fsetinsert($ell$, $Λ$)$, $v_(0)$, $v'_(0)$)$,
      $#llbcSubtype($Λ$, $#vrl($ell$, $v_(0)$, $tau$)$, $#vrl($ell$, $v'_(0)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $ell in.not Λ quad ell in.not #loansOf($v$)$, $#llbcSubtype($#fsetinsert($ell$, $Λ$)$, $v$, $v'_(0)$)$),
      $#llbcSubtype($Λ$, $v$, $#vsl($ell$, $v'_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall k < #kw("len")\("vs"\), #llbcSubtype($#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", k\) plus.double #kw("drop")\("vs", (k + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', k\)$)$)$)$, $"vs"_(k)$, $"vs"'_(k)$)$),
      $#llbcSubtype($Λ$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall k < #kw("len")\("vs"\), #llbcSubtype($#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", k\) plus.double #kw("drop")\("vs", (k + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', k\)$)$)$)$, $"vs"_(k)$, $"vs"'_(k)$)$),
      $#llbcSubtype($Λ$, $#vadt($Τ$, $n$, $tau s$, $"vs"$)$, $#vadt($Τ$, $n$, $tau s$, $"vs"'$)$)$,
    ) $))
],
  caption: [LLBC subtyping rules],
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
      $#llbcCopy($D$, $#vsb($ell$, $tau$)$, $#vsb($ell$, $tau'$)$)$,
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
    $ #nrule(
      name: [Copy-FnPtr],
      $$,
      $#llbcCopy($D$, $#vfnptr($f$, $tau s$)$, $#vfnptr($f$, $tau s$)$)$,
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
      $#llbcMoveable($Omega$, $#vadt($T$, $n$, $tau s$, $"vs"$)$)$,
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
      name: [Moveable-ReservedBorrow],
      $$,
      $#llbcMoveable($Omega$, $#vrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicReservedBorrow],
      $$,
      $#llbcMoveable($Omega$, $#vcrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#llbcMoveable($Omega$, $#vsb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#llbcMoveable($Omega$, $#vbox($"id"_("box")$, $v_(0)$)$)$,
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
    $ #nrule(
      name: [Moveable-FnPtr],
      $$,
      $#llbcMoveable($Omega$, $#vfnptr($f$, $tau s$)$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $#llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega'$) quad #dfieldtypes($T_(d)$, $n$, $alpha s$, $tau s$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$) = tau_(f) quad #kw("len")\("vs"\) = #kw("len")\(tau_(f)\)$, $forall k < #kw("len")\("vs"\), #llbcCompatible($D$, $"vs"_(k)$, $tau_(f)_(k)$)$),
      $#llbcEval($D$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau s$, $"ops"$)$, $#vadt($T$, $n$, $tau s$, $"vs"$)$, $Omega'$)$,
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
      name: [Rv-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #efresh($Omega$, $ell$)$, $#llbcCompatible($D$, $v_(c)$, $tau$) quad #jenvwrite($Omega$, $π$, $#vrl($ell$, $v_(c)$, $tau$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#erbrw($p$)$, $#vrb($ell$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#knoshrderef$, $v_(c)$, $π$) quad #efresh($Omega$, $ell$)$, $#llbcCompatible($D$, $v_(c)$, $tau$) quad #jenvwrite($Omega$, $π$, $#vsl($ell$, $v_(c)$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rshrbrw($p$)$, $#vsb($ell$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kimmut$, $#vsb($ell$, $tau_(b)$)$, $π_(b)$) quad #jenvread($Omega$, $π_(l)$, $#vsl($ell$, $v_(l)$)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P$, $#kderefllbc$, $v_(c)$, $π$)$, $#llbcCompatible($D$, $v_(c)$, $tau$) quad #efresh($Omega$, $ell'$)$, $#jenvwrite($Omega$, $π$, $#vsl($ell'$, $v_(c)$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#vsb($ell'$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#knoshrderef$, $#vsl($ell$, $v_(l)$)$, $π_(l)$)$, $#llbcPlaceVal($Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P$, $#kderefllbc$, $v_(c)$, $π$)$, $#llbcCompatible($D$, $v_(c)$, $tau$) quad #efresh($Omega$, $ell'$)$, $#jenvwrite($Omega$, $π$, $#vsl($ell'$, $v_(c)$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#vsb($ell'$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNot],
      $#llbcEval($D$, $Omega$, $"op"$, $#avlit($#lvbool($b$)$)$, $Omega'$)$,
      $#llbcEval($D$, $Omega$, $#runop($#uneg$, $"op"$)$, $#avlit($#lvboolneg($b$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Arith],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"_(0)$, $#avlit($#lvint($tau_("int")$, $n$)$)$, $Omega_(1)$)$, $#llbcEval($D$, $Omega_(1)$, $"op"_(1)$, $#avlit($#lvint($tau_("int")$, $m$)$)$, $Omega_(2)$)$, $not (#lvarithabort($⊙_("arith")$, $tau_("int")$, $n$, $m$))$),
      $#llbcEval($D$, $Omega$, $#rbinop($⊙_("arith")$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvarith($⊙_("arith")$, $tau_("int")$, $n$, $m$)$)$, $Omega_(2)$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Abort],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"_(0)$, $#avlit($#lvint($tau_("int")$, $n$)$)$, $Omega_(1)$)$, $#llbcEval($D$, $Omega_(1)$, $"op"_(1)$, $#avlit($#lvint($tau_("int")$, $m$)$)$, $Omega_(2)$)$, $#lvarithabort($⊙_("arith")$, $tau_("int")$, $n$, $m$)$),
      $#llbcEvalAbort($D$, $Omega$, $#rbinop($⊙_("arith")$, $"op"_(0)$, $"op"_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Cmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"_(0)$, $#avlit($#lvint($tau_("int")$, $n$)$)$, $Omega_(1)$)$, $#llbcEval($D$, $Omega_(1)$, $"op"_(1)$, $#avlit($#lvint($tau_("int")$, $m$)$)$, $Omega_(2)$)$),
      $#llbcEval($D$, $Omega$, $#rbinop($⊙_("cmp")$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvcmp($⊙_("cmp")$, $tau_("int")$, $n$, $m$)$)$, $Omega_(2)$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-BoolCmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"_(0)$, $#avlit($#lvbool($b$)$)$, $Omega_(1)$)$, $#llbcEval($D$, $Omega_(1)$, $"op"_(1)$, $#avlit($#lvbool($b'$)$)$, $Omega_(2)$)$),
      $#llbcEval($D$, $Omega$, $#rbinop($⊙_("cmp")$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvcmpbool($⊙_("cmp")$, $b$, $b'$)$)$, $Omega_(2)$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"$, $v_(c)$, $Omega'$)$, $"id"_("box") in.not #fsetunion($#boxesOf($Omega'$)$, $#boxesOf($v_(c)$)$)$),
      $#llbcEval($D$, $Omega$, $#rnew($"op"$)$, $#vbox($"id"_("box")$, $v_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(kappa s\) = #kw("len")\(f_(d)."lifetimes"\)$, $#kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$),
      $#llbcEval($D$, $Omega$, $#efnptr($f$, $n$, $kappa s$, $tau s$)$, $#vfnptr($f$, $tau s$)$, $Omega$)$,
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
      $#jenvread($Omega$, $π$, $#vsb($ell$, $tau$)$) quad #jenvwrite($Omega$, $π$, $#vbot($#tshrb($#lerased$, $tau$)$)$, $Omega'$)$,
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
      name: [Reorg-CyclicMutableBorrow-End],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#vcmb($ell$, $tau_(b)$, $v$)$) quad #jenvread($Omega$, $π_(l)$, $#vcml($ell$, $tau_(l)$)$)$, $#llbcDisjoint($π_(b)$, $π_(l)$) quad #jenvwrite($Omega$, $π_(b)$, $#vbot($tau_(b)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $v$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vrl($ell$, $v$, $tau_(l)$)$) quad #jenvread($Omega$, $π_(b)$, $#vrb($ell$, $tau_(b)$)$)$, $#llbcDisjoint($π_(l)$, $π_(b)$) quad #jenvwrite($Omega$, $π_(l)$, $#vml($ell$, $tau_(l)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(b)$, $#vmb($ell$, $v$)$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-ReservedBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vrl($ell$, $v_(c)$, $tau_(l)$)$)$, $#jreadty($v_(c)$, $Pi_(b)$, $#vrb($ell$, $tau_(b)$)$)$, $#jwritety($v_(c)$, $Pi_(b)$, $#vcrb($ell$, $tau_(b)$)$, $v'_(c)$)$, $#jenvwrite($Omega$, $π_(l)$, $#vcrl($ell$, $tau_(l)$, $v'_(c)$)$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CyclicReservedBorrow-BreakCycle],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vcrl($ell$, $tau_(l)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b)$, $#vcrb($ell$, $tau_(b)$)$)$, $#llbcDisjoint($π_(l)$, $π_(b)$) quad #jenvwrite($Omega$, $π_(l)$, $#vml($ell$, $tau_(l)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(b)$, $#vmb($ell$, $v_(c)$)$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CyclicReservedBorrow-End],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#vcrl($ell$, $tau_(l)$, $v_(c)$)$)$, $#jreadty($v_(c)$, $Pi_(b)$, $#vcrb($ell$, $tau_(b)$)$)$, $#llbcHasLayout($D$, $#vcrb($ell$, $tau_(b)$)$, $tau_("bot")$)$, $#jwritety($v_(c)$, $Pi_(b)$, $#vbot($tau_("bot")$)$, $v'_(c)$) quad #jenvwrite($Omega$, $π_(l)$, $v'_(c)$, $Omega'$)$),
      $#llbcReorg($D$, $Omega$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBC reorganization rules],
)

#v(2em)

#figure(
[
  #align(center, text(size: 8pt, $ #nrule(
      name: [Call-Init],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\) quad #llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega_(m)$)$, $#llbcSubtype($#loansOf($Omega_(m)$)$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$) quad #kw("len")\("vs"'\) = #kw("len")\(f_(d)."inputs"\)$, $forall k < #kw("len")\("vs"'\), #llbcCompatible($D$, $"vs"'_(k)$, $#tsubst($#llbcCallSubst($f_(d)$, $alpha s$, $tau s$)$, $f_(d)."inputs"_(k)."snd"$)$)$),
      $#llbcCallInit($D$, $Omega$, $f$, $alpha s$, $tau s$, $"ops"$, $#tsubst($#llbcCallSubst($f_(d)$, $alpha s$, $tau s$)$, $f_(d)."body"$)$, $#epushcallframe($#denvcall($f_(d)$, $#llbcCallSubst($f_(d)$, $alpha s$, $tau s$)$, $"vs"'$)$, $Omega_(m)$)$)$,
    ) $))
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$) quad #jplace($Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π$)$, $#poverwritable($#econsanon($v_("rv")$, $Omega_(1)$)$, $v_("dest")$)$, $#llbcValuesCompatible($D$, $v_("rv")$, $v_("dest")$)$, $#jenvwrite($Omega_(1)$, $π$, $v_("rv")$, $Omega_(2)$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#llbcState($#runit$, $#epushanon($Omega_(2)$, $v_("dest")$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Assign-Abort],
      $#llbcEvalAbort($D$, $Omega$, $"rv"$)$,
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kmut$, $#vbox($"id"_("box")$, $v$)$, $π$)$, $#poverwritable($Omega$, $v$)$, $#llbcCompatible($D$, $#vbox($"id"_("box")$, $v$)$, $tau_("bot")$)$, $#jenvwrite($Omega$, $π$, $#vbot($tau_("bot")$)$, $Omega_(1)$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#efree($p$)$, $#llbcState($#runit$, $#epushanon($Omega_(1)$, $v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kimmut$, $#avlit($"lv"$)$, $π$) quad "branches"_("lv") = b_(i)$, $#llbcEvalStmt($D$, $Omega$, $n$, $b_(i)$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Omega$, $p$, $#kimmut$, $#avlit($"lv"$)$, $π$) quad "lv" in.not "branches"$, $#llbcEvalStmt($D$, $Omega$, $n$, $b_("other")$, $o$)$),
      $#llbcEvalStmt($D$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Match],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcReorg($D$, $Omega$, $Omega_(1)$)$, $#jplace($Omega_(1)$, $p$, $#kimmut$, $#vadt($T$, $c$, $tau s$, $"vs"$)$, $π$) quad "branches"_(c) = b_(l)$, $#llbcEvalStmt($D$, $Omega_(1)$, $n$, $b_(l)$, $o$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcCallInit($D$, $Omega$, $f$, $alpha s$, $tau s$, $"ops"$, $b$, $Omega_(e)$) quad #llbcEvalStmt($D$, $Omega_(e)$, $n'$, $b$, $#llbcState($#rreturn$, $Omega_(1)$)$)$, $forall "bv" in #ebindings($#ecurframe($Omega_(1)$)$), #poverwritable($Omega_(1)$, $"bv"."snd"$) quad #llbcEval($D$, $Omega_(1)$, $#omove($#xout$)$, $v_("out")$, $Omega_(2)$)$, $#jplace($#epopframe($Omega_(2)$)$, $p$, $#kmut$, $v_("dest")$, $π$) quad #poverwritable($#econsanon($v_("out")$, $#epopframe($Omega_(2)$)$)$, $v_("dest")$)$, $#llbcValuesCompatible($D$, $v_("out")$, $v_("dest")$) quad #jenvwrite($#epopframe($Omega_(2)$)$, $π$, $v_("out")$, $Omega_(4)$)$),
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
    $ #nrule(
      name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#llbcEvalStmt($D$, $Omega$, $0$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-CallPtr-Body-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcReorg($D$, $Omega$, $Omega'_(0)$) quad #llbcEval($D$, $Omega'_(0)$, $"op"$, $#vfnptr($f$, $tau s$)$, $Omega_(0)$)$, $#dlookupeq($D$, $f$, $f_(d)$)$, $#llbcCallInit($D$, $Omega_(0)$, $f$, $#erased-args($f_(d)$)$, $tau s$, $"ops"$, $b$, $Omega_(e)$)$, $#llbcEvalStmt($D$, $Omega_(e)$, $n'$, $b$, $#llbcState($#rreturn$, $Omega_(1)$)$)$, $forall "bv" in #ebindings($#ecurframe($Omega_(1)$)$), #poverwritable($Omega_(1)$, $"bv"."snd"$)$, $#llbcEval($D$, $Omega_(1)$, $#omove($#xout$)$, $v_("out")$, $Omega_(2)$)$, $#jplace($#epopframe($Omega_(2)$)$, $p$, $#kmut$, $v_("dest")$, $π$)$, $#poverwritable($#econsanon($v_("out")$, $#epopframe($Omega_(2)$)$)$, $v_("dest")$)$, $#llbcValuesCompatible($D$, $v_("out")$, $v_("dest")$)$, $#jenvwrite($#epopframe($Omega_(2)$)$, $π$, $v_("out")$, $Omega_(4)$)$, $#llbcReorg($D$, $#epushanon($Omega_(4)$, $v_("dest")$)$, $Omega'$)$),
      $#llbcEvalStmt($D$, $Omega$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#llbcState($#runit$, $Omega'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcReorg($D$, $Omega$, $Omega'_(0)$) quad #llbcEval($D$, $Omega'_(0)$, $"op"$, $#vfnptr($f$, $tau s$)$, $Omega_(0)$)$, $#dlookupeq($D$, $f$, $f_(d)$)$, $#llbcCallInit($D$, $Omega_(0)$, $f$, $#erased-args($f_(d)$)$, $tau s$, $"ops"$, $b$, $Omega_(e)$)$, $#llbcEvalStmt($D$, $Omega_(e)$, $n'$, $b$, $o$) quad o = #oabort or o = #ooutoffuel$),
      $#llbcEvalStmt($D$, $Omega$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $o$)$,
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
      $#jreadty($(#avvar($a$, $v_("inner")$))$, $#pvar :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v_(0)$, $Pi$, $v'$)$,
      $#jreadty($(#tbox($v_(0)$))$, $#pderef :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_(c)$, $Pi$, $v'$)$,
      $#jreadty($(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$))$, $#pderef :: Pi$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Read-CyclicMutableBorrow],
      $#jreadty($v_(c)$, $Pi$, $v'$)$,
      $#jreadty($(#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$))$, $#pcycle :: Pi$, $v'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      name: [Read-ActivatedReservedBorrow],
      $#jreadty($v_(b)$, $Pi$, $v'$)$,
      $#jreadty($(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Read-ReservedLoan],
      $#jreadty($v_(c)$, $Pi$, $v'$)$,
      $#jreadty($(#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$))$, $#ploan :: Pi$, $v'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Read-ActivatedReservedLoan],
      $#jreadty($v_(l)$, $Pi$, $v'$)$,
      $#jreadty($(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$))$, $#ploan :: Pi$, $v'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Ghost],
      $#jreadty($v_(0)$, $Pi$, $v'$)$,
      $#jreadty($(#avgh($v_(0)$, $eta s$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Read-CyclicReservedLoan],
      $#jreadty($v_(c)$, $Pi$, $v'$)$,
      $#jreadty($(#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$))$, $#ploan :: Pi$, $v'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      $#jreadty($(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$))$, $#pfield($f$) :: Pi$, $v'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-IfThenElse],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#pif :: Pi$, $v'$)$,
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
      $#jwritety($(#avvar($a$, $v_("inner")$))$, $#pvar :: Pi$, $v_(n)$, $#avvar($a$, $"out"'$)$)$,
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
      $#jwritety($(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_("cur")$))$, $#pderef :: Pi$, $v_(n)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v'_("cur")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v_(c)$, $Pi$, $v_(n)$, $v'_(c)$)$,
      $#jwritety($(#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$))$, $#pcycle :: Pi$, $v_(n)$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v'_(c)$)$)$,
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
  #align(center, $ #nrule(
      name: [Write-ActivatedReservedBorrow],
      $#jwritety($v_(b)$, $Pi$, $v_(n)$, $v'_(b)$)$,
      $#jwritety($(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$))$, $#ploan :: Pi$, $v_(n)$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v'_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($v_(c)$, $Pi$, $v_(n)$, $v'_(c)$)$,
      $#jwritety($(#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$))$, $#ploan :: Pi$, $v_(n)$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v'_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-ActivatedReservedLoan],
      $#jwritety($v_(l)$, $Pi$, $v_(n)$, $v'_(l)$)$,
      $#jwritety($(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$))$, $#ploan :: Pi$, $v_(n)$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v'_(l)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Ghost],
      $#jwritety($v_(0)$, $Pi$, $v_(n)$, $v'_(0)$)$,
      $#jwritety($(#avgh($v_(0)$, $eta s$))$, $#ploan :: Pi$, $v_(n)$, $#avgh($v'_(0)$, $eta s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-CyclicReservedLoan],
      $#jwritety($v_(c)$, $Pi$, $v_(n)$, $v'_(c)$)$,
      $#jwritety($(#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$))$, $#ploan :: Pi$, $v_(n)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v'_(c)$)$)$,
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
  #align(center, text(size: 8pt, $ #nrule(
      name: [Write-FieldAdt],
      $upsilon s_(f) = upsilon_(f) quad #jwritety($upsilon_(f)$, $Pi$, $v_(n)$, $upsilon'$)$,
      $#jwritety($(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$))$, $#pfield($f$) :: Pi$, $v_(n)$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $#kw("set")\(upsilon s, f, upsilon'\)$, $eta s$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-IfThenElse],
      $#jwritety($v$, $Pi$, $v_(n)$, $v'$)$,
      $#jwritety($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#pif :: Pi$, $v_(n)$, $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau$)$)$,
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
      name: [PlaceProj-IfThenElse],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#pif]$, $v$, $P$, $k$, $w$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $P$, $k$, $w$, $π'$)$,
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
      $k = #kmut or (k = #kimmut or k = #knoshrderef) quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jlftle($#lxctximplicit($Gamma$)$, $gamma$, $alpha_(0)$) quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $#kderef($gamma$)$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $#kderef($gamma$)$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avsl($"vis"$, $ell$, $beta^?$, $v_(l)$)$) quad k = #kimmut or (exists gamma, k = #kderef($gamma$) and #jlftle($#lxctximplicit($Gamma$)$, $gamma$, $alpha_(0)$))$, $#jplaceval($Gamma$, $Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P'$, $k$, $v'$, $π''$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$))$, $#pderef :: P'$, $k$, $v'$, $π''$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$, $#jplaceval($Gamma$, $Omega$, $π_(b) plus.double [#pcycle]$, $v_(c)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_("seq")$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $#avbot($#psome($v_(0)$)$, $tau$)$, $P$, $k$, $v'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Enter-ActivatedReservedBorrow],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(b)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kmut or (k = #kimmut or (k = #knoshrderef or (exists gamma, k = #kderef($gamma$) and #jlftle($#lxctximplicit($Gamma$)$, $gamma$, $beta_(0)$))))$, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$) quad #jplaceval($Gamma$, $Omega$, $π_(l) plus.double [#ploan]$, $v_(c)$, $Q$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$))$, $#pderef :: Q$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kmut or (k = #kimmut or (k = #knoshrderef or (exists gamma, k = #kderef($gamma$) and #jlftle($#lxctximplicit($Gamma$)$, $gamma$, $alpha_(0)$))))$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(c)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$))$, $P$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Enter-ActivatedReservedLoan],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(l)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$))$, $P$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PlaceProj-Enter-Ghost],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avgh($v_(0)$, $eta s$))$, $P$, $k$, $v'$, $π'$)$,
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
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$))$, $#pfield($f$) :: Q$, $k$, $v'$, $π'$)$,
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
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $v$, $#nil$, $Α$, $π$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-IfThenElse],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#pif]$, $v$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Deref-Box],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#pderef]$, $v_(0)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#tbox($v_(0)$))$, $#pderef :: Q$, $Α'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Deref-MutableBorrow],
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha_(0)$, $Α$)$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Enter-SharedLoan],
      $#jouterloans($Gamma$, $Omega$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($alpha^?$, $Α$) thin #kw("else") thin Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avsl($"vis"$, $ell$, $alpha^?$, $v_(0)$))$, $P$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [OuterLoans-Enter-VirtualMutableLoan],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau_("seq")$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-FakeMutableLoan],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avfml($alpha^?$, $v_(0)$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$, $#jouterloans($Gamma$, $Omega$, $Α_(c)$, $π_(b) plus.double [#pcycle]$, $v_(c)$, $P$, $Α'$, $π'$)$),
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_("seq")$))$, $P$, $Α'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-CyclicReservedBorrow],
      $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$) quad #jouterloans($Gamma$, $Omega$, $Α_(c)$, $π_(l) plus.double [#ploan]$, $v_(c)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$))$, $#pderef :: Q$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [OuterLoans-Enter-VirtualBottom],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#pbot]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $#avbot($#psome($v_(0)$)$, $tau$)$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-ActivatedReservedBorrow],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#ploan]$, $v_(b)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$))$, $P$, $Α'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Enter-ReservedLoan],
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha_(0)$, $Α$)$, $π plus.double [#ploan]$, $v_(c)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$))$, $P$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Enter-ActivatedReservedLoan],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#ploan]$, $v_(l)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$))$, $P$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [OuterLoans-Enter-Ghost],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#ploan]$, $v_(0)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avgh($v_(0)$, $eta s$))$, $P$, $Α'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Field-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(i) = v_(i)$, $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $Α'$, $π'$)$),
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $Α'$, $π'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Field-Adt],
      $upsilon s_(f) = upsilon_(f) quad #jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#pfield($f$)]$, $upsilon_(f)$, $Q$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$))$, $#pfield($f$) :: Q$, $Α'$, $π'$)$,
    ) $)
],
  caption: [LLBCα rules for the shared loans enclosing a value],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #tobc($(#lltrue, "lit")$) &::= #tlit($"lit"$) $,
    $ #tobc($(#llfalse, "lit")$) &::= #vtype($"lit"$) $,
  )
],
  caption: [Conversion from LLBCα literals to BC literal types],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #tobc($(#avlit($#pnone$, $"lv"$))$) &::= #tlit($#tobc($"lv"$)$) $,
    $ #tobc($(#avlit($#psome($("fst", #llfalse)$)$, $"lv"$))$) &::= #tlit($#tobc($"lv"$)$) $,
    $ #tobc($(#avlit($#psome($(s, #lltrue)$)$, $"lv"$))$) &::= #tsymb($s$, $#tobc($"lv"$)$) $,
    $ #tobc($(#avvar($"name"$, $a$))$) &::= #tvar($"name"$) $,
    $ #tobc($#ttuple($"vs"$)$) &::= #ttuple($#kw("map")\(#kw("toBC"), "vs"\)$) $,
    $ #tobc($(#avml($#lltrue$, $a$, $a_(1)$, $alpha$, $tau_(f)$, $tau s$))$) &::= #tmutl($alpha$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avml($#llfalse$, $a$, $a_(1)$, $a_(2)$, $tau_(f)$, $tau s$))$) &::= #platest($tau_(f)$, $tau s$) $,
    $ #tobc($(#avmb($a$, $a_(1)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$))$) &::= #tmutb($alpha^?$, $tau_(p)$, $#tobc($v_(c)$)$) $,
    $ #tobc($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$))$) &::= #tmutb($alpha^?$, $tau_(p)$, $tau_(c)$) $,
    $ #tobc($(#avcml($#lltrue$, $a$, $a_(1)$, $alpha^?$, $tau_(f)$, $tau s$))$) &::= #tmutl($alpha^?$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avcml($#llfalse$, $a$, $a_(1)$, $a_(2)^?$, $tau_(f)$, $tau s$))$) &::= #platest($tau_(f)$, $tau s$) $,
    $ #tobc($(#avcmb($a$, $a_(1)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $a_(2)$))$) &::= #tmutb($beta^?$, $tau_(p)$, $tau_(c)$) $,
    $ #tobc($(#avvml($a$, $alpha$, $a_(1)$, $tau_(f)$, $tau s$))$) &::= #tmutl($alpha$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avfml($alpha^?$, $v$))$) &::= #tmutl($alpha^?$, $#tobc($v$)$) $,
    $ #tobc($(#avsl($#lltrue$, $a$, $alpha^?$, $v$))$) &::= #tshrl($alpha^?$, $#tobc($v$)$) $,
    $ #tobc($(#avsl($#llfalse$, $a$, $a_(1)^?$, $v$))$) &::= #tobc($v$) $,
    $ #tobc($(#avsb($a$, $a_(1)$, $a_(2)$, $alpha^?$, $tau$))$) &::= #tshrb($alpha^?$, $tau$) $,
    $ #tobc($(#avdsb($alpha^?$, $tau_(0)$, $tau$))$) &::= #tshrb($alpha^?$, $tau$) $,
    $ #tobc($(#avrb($#lltrue$, $a$, $a_(1)$, $alpha$, $tau_(p)$, $tau s$, $a_(2)$, $beta^?$, $tau_(f,0)$, $tau_(f)$))$) &::= #tresb($alpha$, $#platest($tau_(p)$, $tau s$)$, $beta^?$, $tau_(f)$) $,
    $ #tobc($(#avrb($#llfalse$, $a$, $a_(1)$, $a_(2)$, $tau_(p)$, $tau s$, $a_(3)$, $beta^?$, $tau_(f,0)$, $tau_(f)$))$) &::= #tmutb($beta^?$, $tau_(f)$, $#platest($tau_(p)$, $tau s$)$) $,
    $ #tobc($(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $a$))$) &::= #tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$) $,
    $ #tobc($(#avcrb($a$, $a_(1)$, $a_(2)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$))$) &::= #tmutb($beta^?$, $tau_(f)$, $#platest($tau_(p)$, $tau s$)$) $,
    $ & #tobc($(#avrl($#lltrue$, $a$, $a_(1)$, $alpha^?$, $tau_(p)$, $v_(c)$, $a_(2)$, $a_(3)$, $beta^?$, $tau_(f)$, $tau s$))$) ::= \
  & quad #tresl($alpha^?$, $tau_(p)$, $#tobc($v_(c)$)$, $beta^?$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avrl($#llfalse$, $a$, $a_(1)$, $a_(2)^?$, $a_(3)$, $a_(4)$, $#lltrue$, $a_(5)$, $beta^?$, $tau_(f)$, $tau s$))$) &::= #tmutl($beta^?$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avrl($#llfalse$, $a$, $a_(1)$, $a_(2)^?$, $a_(3)$, $a_(4)$, $#llfalse$, $a_(5)$, $a_(6)^?$, $tau_(f)$, $tau s$))$) &::= #platest($tau_(f)$, $tau s$) $,
    $ #tobc($(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$))$) &::= #tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$) $,
    $ #tobc($(#avgh($v$, $eta s$))$) &::= #tobc($v$) $,
    $ #tobc($(#avcrl($#lltrue$, $a$, $a_(1)$, $a_(2)$, $beta$, $tau_(f)$, $tau s$, $a_(3)$))$) &::= #tmutl($beta$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avcrl($#llfalse$, $a$, $a_(1)$, $a_(2)$, $a_(3)$, $tau_(f)$, $tau s$, $a_(4)$))$) &::= #platest($tau_(f)$, $tau s$) $,
    $ #tobc($(#tbox($v$))$) &::= #tbox($#tobc($v$)$) $,
    $ #tobc($(#avadt($Τ$, $n$, $#lltrue$, $#ov($a^?$)^?$, $tau s$, $"vs"$, $a_(1)$))$) &::= #tcons($Τ$, $n$, $tau s$, $#kw("map")\(#kw("toBC"), "vs"\)$) $,
    $ #tobc($(#avadt($Τ$, $a$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$, $tau s$, $a_(1)$, $a_(2)$))$) &::= #tadt($Τ$, $#ov($alpha^?$)$, $tau s$) $,
    $ #tobc($(#avadt($Τ$, $a$, $#llfalse$, $#pnone$, $tau s$, $a_(1)$, $a_(2)$))$) &::= #tadt($Τ$, $#nil$, $tau s$) $,
    $ #tobc($#avbot($a^?$, $tau$)$) &::= #tbot($tau$) $,
    $ #tobc($#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$) &::= tau_("fn") $,
    $ #tobc($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$) &::= #kw("if") thin b thin #kw("then") thin #tite($s$, $#tobc($v$)$, $tau$) thin #kw("else") thin #tite($s$, $tau$, $#tobc($v$)$) $,
  )
],
  caption: [Conversion from LLBCα values to BC types],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #psharedcore($D$, $#avlit($#pnone$, $"lv"$)$) &::= #tlit($#tlit($"lv"."lit"$)$) $,
    $ #psharedcore($D$, $#avlit($#psome($(s, "vis")$)$, $"lv"$)$) &::= #tsymb($s$, $#tlit($"lv"."lit"$)$) $,
    $ #psharedcore($D$, $#avvar($a$, $v$)$) &::= #tvar($a$) $,
    $ #psharedcore($D$, $#ttuple($"vs"$)$) &::= #ttuple($#kw("map")\(#psharedcore($D$), "vs"\)$) $,
    $ #psharedcore($D$, $#tbox($v$)$) &::= #tbox($#psharedcore($D$, $v$)$) $,
    $ #psharedcore($D$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$) &::= #tmutb($alpha_(0)$, $tau_(p,0)$, $#psharedcore($D$, $v_(c)$)$) $,
    $ #psharedcore($D$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$) &::= #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) $,
    $ #psharedcore($D$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$) &::= #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) $,
    $ #psharedcore($D$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$) &::= #tshrb($alpha_(0)$, $tau_(0)$) $,
    $ #psharedcore($D$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$) &::= #tshrb($alpha^?$, $tau_(0)$) $,
    $ #psharedcore($D$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau s$)$) &::= #tmutl($alpha_(0)$, $tau_(f)$) $,
    $ #psharedcore($D$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau s$)$) &::= tau_(f) $,
    $ #psharedcore($D$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$) &::= #tresb($alpha_(0)$, $tau_(p)$, $beta_(0)$, $tau_(f,0)$) $,
    $ #psharedcore($D$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$) &::= #tmutb($beta_(0)$, $tau_(f,0)$, $tau_(p)$) $,
    $ & #psharedcore($D$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$) ::= \
  & quad #tresl($alpha_(0)$, $tau_(p)$, $#psharedcore($D$, $v_(c)$)$, $beta_(0)$, $tau_(f)$) $,
    $ #psharedcore($D$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$) &::= #tmutl($beta_(0)$, $tau_(f)$) $,
    $ #psharedcore($D$, $#avvml($alpha_(0)$, $alpha$, $v$, $tau_(f)$, $tau s$)$) &::= #psharedcore($D$, $v$) $,
    $ #psharedcore($D$, $#avfml($alpha^?$, $v$)$) &::= #psharedcore($D$, $v$) $,
    $ #psharedcore($D$, $#avsl($"vis"$, $ell$, $alpha^?$, $v$)$) &::= #psharedcore($D$, $v$) $,
    $ #psharedcore($D$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v$)$) &::= #psharedcore($D$, $v$) $,
    $ #psharedcore($D$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v$, $eta s$)$) &::= #psharedcore($D$, $v$) $,
    $ #psharedcore($D$, $#avgh($v$, $eta s$)$) &::= #psharedcore($D$, $v$) $,
    $ & #psharedcore($D$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$) ::= \
  & quad #tcons($T$, $n$, $tau s$, $#kw("map")\(#psharedcore($D$), upsilon s\)$) $,
    $ #psharedcore($D$, $#avbot($#pnone$, $tau$)$) &::= #tbot($tau$) $,
    $ #psharedcore($D$, $#avbot($#psome($v$)$, $tau$)$) &::= #psharedcore($D$, $v$) $,
    $ #psharedcore($D$, $#avfnptr($a$, $a_(1)$, $tau_("fn")$, $tau_("fn",0)$)$) &::= tau_("fn",0) $,
    $ & #psharedcore($D$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$) ::= \
  & quad #kw("if") thin b \
  & quad #kw("then") #tite($s$, $#psharedcore($D$, $v$)$, $tau_(i,0)$) \
  & quad #kw("else") #tite($s$, $tau_(i,0)$, $#psharedcore($D$, $v$)$) $,
  )
],
  caption: [Shared core view of LLBCα values],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Bindable-DeadMutableBorrow],
      $$,
      $#pbindableeq($#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $eta s$)$,
    ) $,
    $ #nrule(
      name: [Bindable-ActivatedReservedLoan],
      $$,
      $#pbindableeq($#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $eta s$)$,
    ) $,
  )
],
  caption: [Lists that HasType-Tail may bind],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasType-Exact],
      $#phiddenof($v$) without #pown($v$) subset.eq Y quad #pnoforbidden($Gamma$, $#tobc($v$)$)$,
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $v$, $#tobc($v$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasType-Tail],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y_(1)$, $U_(1)$, $v$, $tau$) quad #pxchain($D$, $Delta$, $Gamma$, $Y_(2)$, $Α$, $#mregular$, $tau$, $tau'$) quad (Y_(1) union.plus Y_(2)) subset.eq Y$, $(U_(1) union.plus Y_(2)) subset.eq U quad U_(1) subset.eq Y_(1)$, $Y_(2) != emptyset arrow.r.double exists eta s, #pbindableeq($v$, $eta s$) and (U_(1) union.plus Y_(2)) subset.eq eta s quad Y_(2) inter Gamma."consumed" = emptyset$, $#pnoforbidden($Gamma$, $tau'$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $v$, $tau'$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [HasType-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\("vs"\) quad #kw("len")\("Ys"\) = #kw("len")\("vs"\) quad #pmsum($"Ys"$) subset.eq Y$, $forall i < #kw("len")\("vs"\), i < #kw("len")\("Ys"\) arrow.r.double #phiddenof($"vs"_(i)$) subset.eq "Ys"_(i) quad #kw("len")\("Us"\) = #kw("len")\("vs"\) quad #pmsum($"Us"$) subset.eq U$, $forall i < #kw("len")\("Us"\), i < #kw("len")\("Ys"\) arrow.r.double "Us"_(i) subset.eq "Ys"_(i)$, $& forall i < #kw("len")\("vs"\), i < #kw("len")\(tau s\) \
  & quad arrow.r.double i < #kw("len")\("Ys"\) \
  & quad arrow.r.double i < #kw("len")\("Us"\) \
  & quad arrow.r.double #jhastypey($D$, $Delta$, $#lxwithconsumed($Gamma$, $#fsetunion($Gamma."consumed"$, $#pmsumexcept($"Us"$, $i$)$)$)$, $Α$, $"Ys"_(i)$, $"Us"_(i)$, $"vs"_(i)$, $tau s_(i)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#ttuple($"vs"$)$, $#ttuple($tau s$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [HasType-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s'\) = #kw("len")\(upsilon s\) quad #kw("len")\("Ys"\) = #kw("len")\(upsilon s\) quad #pmsum($"Ys"$) subset.eq Y$, $forall k < #kw("len")\(upsilon s\), k < #kw("len")\("Ys"\) arrow.r.double #phiddenof($upsilon s_(k)$) subset.eq "Ys"_(k) quad #kw("len")\("Us"\) = #kw("len")\(upsilon s\)$, $#pmsum($"Us"$) subset.eq U quad forall k < #kw("len")\("Us"\), k < #kw("len")\("Ys"\) arrow.r.double "Us"_(k) subset.eq "Ys"_(k)$, $& forall k < #kw("len")\(upsilon s\), k < #kw("len")\(tau s'\) \
  & quad arrow.r.double k < #kw("len")\("Ys"\) \
  & quad arrow.r.double k < #kw("len")\("Us"\) \
  & quad arrow.r.double #jhastypey($D$, $Delta$, $#lxwithconsumed($Gamma$, $#fsetunion($#fsetunion($Gamma."consumed"$, ${eta s}$)$, $#pmsumexcept($"Us"$, $k$)$)$)$, $Α$, $"Ys"_(k)$, $"Us"_(k)$, $upsilon s_(k)$, $tau s'_(k)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avadt($T$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$, $#tcons($T$, $n$, $tau s$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [HasType-Fold],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(eta s\) = #kw("len")\(#dconsexists($T_(d)$, $n$)\) quad #kw("nodup")\(eta s\)$, ${eta s} inter Gamma."consumed" = emptyset quad forall i < #kw("len")\(#ov($alpha'^?$)\), #pnotforbidden($Gamma$, $#ov($alpha'^?$)_(i)$) quad forall j < #kw("len")\(tau s'\), #pnoforbidden($Gamma$, $tau s'_(j)$)$, ${eta s} inter (#fsetunion(${#ov($alpha'^?$)}$, $#plftsnlunion($tau s'$)$)) = emptyset quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $eta s$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad #kw("len")\("Ys"\) = #kw("len")\(upsilon s\) quad (eta s union.plus #pmsum($"Ys"$)) subset.eq Y$, $forall k < #kw("len")\(upsilon s\), k < #kw("len")\("Ys"\) arrow.r.double #phiddenof($upsilon s_(k)$) subset.eq "Ys"_(k) quad #kw("len")\("Us"\) = #kw("len")\(upsilon s\)$, $(eta s union.plus #pmsum($"Us"$)) subset.eq U quad forall k < #kw("len")\("Us"\), k < #kw("len")\("Ys"\) arrow.r.double "Us"_(k) subset.eq "Ys"_(k)$, ${eta s} inter #pmunion($"Us"$) = emptyset$, $& forall k < #kw("len")\(upsilon s\), k < #kw("len")\(tau f\) \
  & quad arrow.r.double k < #kw("len")\("Ys"\) \
  & quad arrow.r.double k < #kw("len")\("Us"\) \
  & quad arrow.r.double #jhastypey($D$, $Delta$, $#lxwithconsumed($Gamma$, $#fsetunion($Gamma."consumed"$, $#pmsumexcept($"Us"$, $k$)$)$)$, $Α$, $"Ys"_(k)$, $"Us"_(k)$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avadt($T$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasType-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$)$, $#pnoforbidden($Gamma$, $tau_(p)$) quad #pnoforbidden($Gamma$, $tau'_(p)$) quad Y_(c) subset.eq Y quad U_(c) subset.eq U quad U_(c) subset.eq Y_(c)$, $U_(c) inter (#fsetunion($#fsetunion(${alpha^?, beta^?}$, $#plftsnl($tau_(p)$)$)$, $#plftsnl($tau'_(p)$)$)) = emptyset quad #jhastypey($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $Y_(c)$, $U_(c)$, $v_(c)$, $tau'_(c)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasType-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$)$, $#pnoforbidden($Gamma$, $tau_(p)$) quad #pnoforbidden($Gamma$, $tau'_(p)$) quad Y_(2) subset.eq #phiddenof($v_(c)$) quad Y_(2) subset.eq U quad Y_(2) inter Gamma."consumed" = emptyset$, $Y_(2) inter (#fsetunion($#fsetunion(${alpha^?, beta^?}$, $#plftsnl($tau_(p)$)$)$, $#plftsnl($tau'_(p)$)$)) = emptyset quad #pxchain($D$, $Delta$, $Gamma$, $Y_(2)$, $emptyset$, $#mregular$, $tau_(c)$, $tau'_(c)$) quad #pnoforbidden($Gamma$, $tau_(c)$)$, $#pnoforbidden($Gamma$, $tau'_(c)$) quad #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $emptyset$, $v_(c)$, $tau'_(c)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasType-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$)$, $#pnotforbidden($Gamma$, $alpha^?$) and #pnotforbidden($Gamma$, $alpha'^?$) and #pnotforbidden($Gamma$, $beta^?$) and #pnotforbidden($Gamma$, $beta'^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $Α$, $#mregular$, $#platest($tau_(f)$, $tau_(s)$)$, $tau'_(f)$) quad #pnoforbidden($Gamma$, $tau_(p)$) quad #pnoforbidden($Gamma$, $tau'_(p)$) quad #pnoforbidden($Gamma$, $#platest($tau_(f)$, $tau_(s)$)$)$, $#pnoforbidden($Gamma$, $tau'_(f)$) quad Y_(c) subset.eq Y quad U_(c) subset.eq U quad U_(c) subset.eq Y_(c)$, $U_(c) inter (#fsetunion($#fsetunion($#fsetunion($#fsetunion(${alpha^?, alpha'^?, beta^?, beta'^?}$, $#plftsnl($tau_(p)$)$)$, $#plftsnl($tau'_(p)$)$)$, $#plftsnl($#platest($tau_(f)$, $tau_(s)$)$)$)$, $#plftsnl($tau'_(f)$)$)) = emptyset$, $#jhastypey($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha^?$, $Α$)$, $Y_(c)$, $U_(c)$, $v_(c)$, $tau'_(c)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avrl($#lltrue$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau_(s)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasType-SharedLoan-Hidden],
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $v$, $tau$)$,
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avsl($#llfalse$, $ell$, $alpha^?$, $v$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [HasType-Ghost],
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $v$, $tau$)$,
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avgh($v$, $eta s$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [HasType-Box],
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $v$, $tau$)$,
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#tbox($v$)$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasType-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $(Y_(1) union.plus X) subset.eq U$, $(Y_(1) union.plus X) subset.eq #phiddenof($v$)$, $(Y_(1) union.plus X) inter Gamma."consumed" = emptyset$, $#pxchain($D$, $Delta$, $Gamma$, $Y_(1)$, $Α$, $#mregular$, $#tobc($v$)$, $tau'$)$, $#jxforget($D$, $#tobc($Delta$)$, $#lxwithexists($Gamma$, $#fsetunion($Gamma."exists"$, $X$)$)$, $emptyset$, $Α$, $#llfalse$, $tau'$)$, $#jcompat($D$, $tau'$, $tau_(b)$) quad #jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Α$, $#llfalse$, $v$)$, $#jcompat($D$, $v$, $tau_(b)$) quad #pnoforbidden($Gamma$, $#tobc($v$)$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $v$, $#tbot($tau_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasType-IfThenElse-True],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Y_(v) subset.eq Y quad U_(v) subset.eq U quad U_(v) subset.eq Y_(v) quad U_(v) inter #plftsnl($tau$) = emptyset quad #pnoforbidden($Gamma$, $tau$)$, $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y_(v)$, $U_(v)$, $v$, $tau'$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasType-IfThenElse-False],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Y_(v) subset.eq Y quad U_(v) subset.eq U quad U_(v) subset.eq Y_(v) quad U_(v) inter #plftsnl($tau$) = emptyset quad #pnoforbidden($Gamma$, $tau$)$, $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y_(v)$, $U_(v)$, $v$, $tau'$)$),
      $#jhastypey($D$, $Delta$, $Gamma$, $Α$, $Y$, $U$, $#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau$, $tau'$)$)$,
    ) $)
],
  caption: [Positional typing of LLBCα values],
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
      $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tlit($#tlit($"lit"$)$)$, $#tlit($tau_("lit")$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avlit($#pnone$, $("transparent", "lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $#tyvarcontains($Delta$, $"name"$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avvar($"name"$, $v_("inner")$)$, $#tvar($"name"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $#jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau'_(p)$, $tau_(p,0)$) quad #jsharedtypem($D$, $Delta$, $Gamma$, $#pstrict($m$)$, $v_(c)$, $tau'_(c)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $gamma^?$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta^?$) quad #jcompat($D$, $tau_(p,0)$, $tau''_(p)$)$, $#jsharedtypem($D$, $Delta$, $Gamma$, $#pcross($#lxctximplicit($Gamma$)$, $#msharedexists($rho^?$)$, $gamma^?$)$, $v_(c)$, $tau''_(c)$)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutb($gamma^?$, $tau''_(p)$, $tau''_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau'_(p)$, $tau_(p,0)$)$, $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau_(c,0)$, $tau'_(c)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jcompat($D$, $tau_(p,0)$, $tau'_(p)$)$, $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau'_(p)$, $tau_(p,0)$)$, $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau_(c,0)$, $tau'_(c)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jcompat($D$, $tau_(p,0)$, $tau'_(p)$)$, $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tshrb($alpha_(0)$, $tau_(0)$)$, $#tshrb($beta^?$, $tau'$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tshrb($beta^?$, $tau'$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avdsb($alpha^?$, $tau_(0)$, $tau_(b)$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableLoan-Exists],
      $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq")) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Exists],
      $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq")) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $tau_("view") in (tau_(f) :: tau_("seq"))$, $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#jsharedtypem($D$, $Delta$, $Gamma$, $#pstrict($m$)$, $v_("inner")$, $tau'$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Exists],
      $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta^?$) quad #jsharedtypem($D$, $Delta$, $Gamma$, $#msharedstrict$, $v_("inner")$, $tau'$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_("inner")$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_("inner")$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avfml($alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_("inner")$, $tau'$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha_(0)$, $alpha'^?$) quad #jlftge($#lxctximplicit($Gamma$)$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(p) :: tau s)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau'_(f)$, $tau_(f,0)$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tresb($alpha'^?$, $tau_("view")$, $beta'^?$, $tau'_(f)$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $alpha'^?$) quad #jlftge($#lxctximplicit($Gamma$)$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(p) :: tau s) quad #jcompat($D$, $tau_(f,0)$, $tau'_(f)$)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tresb($alpha'^?$, $tau_("view")$, $beta'^?$, $tau'_(f)$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(p) :: tau s) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau'_(f)$, $tau_(f,0)$)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau_("view")$, $tau'_(c)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(p) :: tau s) quad #jcompat($D$, $tau_(f,0)$, $tau'_(f)$)$, $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutb($beta_(0)$, $tau_(f,0)$, $tau_("view")$)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(c)$)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_(b)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(p)$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow-Skip],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_(b)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $beta_(0)$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jsharedtypem($D$, $Delta$, $Gamma$, $#pstrict($m$)$, $v_(c)$, $tau'_(c)$)$, $tau_("view") in (tau_(f) :: tau s) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau_("view")$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $mu^?$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$)$, $#jsharedtypem($D$, $Delta$, $Gamma$, $#pcross($#lxctximplicit($Gamma$)$, $#msharedexists($mu^?$)$, $alpha'^?$)$, $v_(c)$, $tau'_(c)$) quad tau_("view") in (tau_(f) :: tau s)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau_("view")$)$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan],
      $#jlftle($#lxctximplicit($Gamma$)$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(f) :: tau s) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tmutl($beta'^?$, $tau_("view")$)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan-Exists],
      $#jlftle($#lxctximplicit($Gamma$)$, $rho^?$, $beta'^?$) quad tau_("view") in (tau_(f) :: tau s) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $#tmutl($beta'^?$, $tau_("view")$)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#pstrict($m$)$, $tau_(c)$, $tau'_(c)$)$, $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_(l)$, $#tmutl($beta'^?$, $tau'_(f)$)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan-Skip],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_(l)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Ghost],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_(0)$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avgh($v_(0)$, $eta s$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$)$, $#jcompat($D$, $tau_(c)$, $tau_(f)$)$, $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tmutl($beta^?$, $tau_(f)$)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_("inner")$, $tau'$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#tbox($v_("inner")$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\("vs"\), #jsharedtypem($D$, $Delta$, $Gamma$, $m$, $"vs"_(i)$, $tau s_(i)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#ttuple($"vs"$)$, $#ttuple($tau s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-FnPtr],
      $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $tau_("fn",0)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'_("out")$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'_("out")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($D$, $tau_(0)$, $tau_(b)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avbot($v_("inner")^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_("inner")$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avbot($#psome($v_("inner")$)$, $tau_(0)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($D$, $v$, $tau_(b)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v_("inner")$, $tau$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jsharedtypem($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $#msharedstrict$, $v$, $tau'$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $tau'$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableLoan-Right-Exists],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $v$, $tau_(1)$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $tau_(1)$, $#tmutl($alpha^?$, $tau'$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right-Exists],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $v$, $tau_(1)$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedexists($rho^?$)$, $tau_(1)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $v$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Lower],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $rho'^?$, $rho^?$)$, $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $v$, $tau$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho'^?$)$, $v$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(eta s\) = #kw("len")\(#dconsexists($T_(d)$, $n$)\)$, $forall rho^?, m = #msharedexists($rho^?$) arrow.r.double forall l < #kw("len")\(eta s\), #jlftge($#lxctximplicit($Gamma$)$, $eta s_(l)$, $rho^?$)$, $#dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $eta s$) = tau f quad #kw("len")\("vs"\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\("vs"\), k < #kw("len")\(tau f\) arrow.r.double #jsharedtypem($D$, $Delta$, $Gamma$, $m$, $"vs"_(k)$, $tau f_(k)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt-View],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $#dexistsargs($T_(d)$, $n$, $rho^?$)$) = tau f quad #kw("len")\("vs"\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\("vs"\), k < #kw("len")\(tau f\) arrow.r.double #jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $"vs"_(k)$, $tau f_(k)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $#msharedexists($rho^?$)$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\("vs"\) = #kw("len")\(mu s\)$, $forall k < #kw("len")\("vs"\), #jsharedtypem($D$, $Delta$, $Gamma$, $m$, $"vs"_(k)$, $mu s_(k)$)$),
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$, $#tcons($T$, $n$, $tau s'$, $mu s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avlit($#pnone$, $v_("lit")$)$, $#tlit($tau_("lit")$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avlit($#psome($(s, "vis")$)$, $v_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avlit($#pnone$, $v_("lit")$)$, $#tlit($tau_("lit")$)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avlit($#psome($(s, "vis")$)$, $v_("lit")$)$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-IfThenElse-True],
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $tau'_(0)$) quad #ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $tau_(i,0)$, $tau'_(1)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-IfThenElse-False],
      $#ppin($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $tau_(i,0)$, $tau'_(0)$) quad #jsharedtypem($D$, $Delta$, $Gamma$, $m$, $v$, $tau'_(1)$)$,
      $#jsharedtypem($D$, $Delta$, $Gamma$, $m$, $#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $)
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
      name: [Subtype-Literal-Value],
      $$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avlit($#pnone$, $(#lltrue, "lit")$)$, $(#avlit($#pnone$, $(#llfalse, "lit")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$)$, $#jsubv($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha_(0)$, $Α$)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $(#avmb($ell$, $alpha_(0)$, $beta^?$, $tau_(p,0)$, $tau'_(p)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$) quad #pxchain($D$, $Delta$, $Gamma$, $eta s$, $emptyset$, $#mregular$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $(#avdmb($beta^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$, $eta s$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$) quad #pxchain($D$, $Delta$, $Gamma$, $Y$, $emptyset$, $#mregular$, $tau_(c)$, $tau'_(c)$)$, $Y subset.eq #phiddenof($v_(c)$) quad Y inter (#fsetunion($#fsetunion(${alpha^?, beta^?}$, $#plftsnl($tau_(p)$)$)$, $#plftsnl($tau'_(p)$)$)) = emptyset quad #jsubv($D$, $Delta$, $Gamma$, $Α_(c)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$)$, $#phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $emptyset$, $v'_(c)$, $tau'_(c)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $(#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#msharedexists($beta^?$)$, $tau$, $tau'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $(#avsb($ell$, $alpha_(0)$, $tau_(0)$, $beta^?$, $tau'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#msharedexists($beta^?$)$, $tau$, $tau'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$, $(#avdsb($beta^?$, $tau_(0)$, $tau'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($#lxctximplicit($Gamma$)$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad not ("vis"') arrow.r.double #jlftdead($#lxctximplicit($Gamma$)$, $beta$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $(#avml($"vis"'$, $ell$, $alpha_(0)$, $beta$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicMutableLoan],
      $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad not ("vis"') arrow.r.double #jlftdead($#lxctximplicit($Gamma$)$, $beta^?$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $(#avcml($"vis"'$, $ell$, $Α_(c)$, $beta^?$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$)$, $#phas_type($D$, $Delta$, $#lxctximplicit($#lkill($Gamma$, $alpha_(0)$)$)$, $Α$, $v'_("inner")$, $tau_(f)$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $(#avvml($alpha_(0)$, $beta$, $v'_("inner")$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avfml($alpha^?$, $v_("inner")$)$, $(#avfml($beta^?$, $v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $tau_(f) :: tau_(s)$, $v'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_(s)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avfml($alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$) quad "vis"' arrow.r.double beta^? = alpha^? or #pnothidden($v'_("inner")$, $beta^?$)$, $& not ("vis"') \
  & quad arrow.r.double not ("vis") \
  & quad and beta^? = alpha^? \
  & quad or (#jlftdead($#lxctximplicit($Gamma$)$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $gamma^?$) and #pnothidden($v'_("inner")$, $gamma^?$)))$, $#jsubv($D$, $Delta$, $Gamma$, $#kw("if") thin "vis"' thin #kw("then") thin #fsetinsert($beta^?$, $Α$) thin #kw("else") thin Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $(#avsl($"vis"'$, $ell$, $beta^?$, $v'_("inner")$))$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $alpha$, $alpha'$) quad #jlftge($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$) quad #pprefix($tau s$, $tau s'$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta_(0)$, $Α$)$, $tau_(p)$, $tau s'$)$, $#jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(f)$, $tau_(f)$) quad not ("res"') arrow.r.double #jlftdead($#lxctximplicit($Gamma$)$, $alpha'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $(#avrb($"res"'$, $ell$, $alpha_(0)$, $alpha'$, $tau_(p)$, $tau s'$, $beta_(0)$, $beta'^?$, $tau_(f,0)$, $tau'_(f)$))$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$) quad #pprefix($tau s$, $tau s'$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(f)$, $tau_(f)$)$, $#psubtype_sequence($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta_(0)$, $Α$)$, $tau_(p)$, $tau s'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $(#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta'^?$, $tau_(f,0)$, $tau'_(f)$, $tau_(p)$, $tau s'$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jxsubtype($D$, $#tobc($Delta$)$, $Gamma$, $Α$, $#mregular$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(b)$, $v'_(b)$)$, $#phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $Α$, $v'_(b)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(p)$)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $(#avarb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$, $v'_(b)$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(b)$, $v'$)$, $#tobc($v'$) = #tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow-Right],
      $#phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $Α$, $v$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($#lxctximplicit($Gamma$)$, $alpha^?$, $alpha'^?$) quad #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $beta'^?$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_(p)$, $tau_(p)$)$, $#jsubv($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha_(0)$, $Α$)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$) quad #pprefix($tau s$, $tau s'$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau s'$)$, $not ("res"') arrow.r.double #jlftdead($#lxctximplicit($Gamma$)$, $alpha'^?$) quad not ("res"') arrow.r.double #jforgetv($D$, $Delta$, $Gamma$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha_(0)$, $Α$)$, $#lltrue$, $v'_(c)$)$, $not ("res"') arrow.r.double #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $emptyset$, $v'_(c)$, $tau'_(p)$) quad not ("vis"') arrow.r.double #jlftdead($#lxctximplicit($Gamma$)$, $beta'^?$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $(#avrl($"res"'$, $ell$, $alpha_(0)$, $alpha'^?$, $tau'_(p)$, $v'_(c)$, $"vis"'$, $beta_(0)$, $beta'^?$, $tau_(f)$, $tau s'$))$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($#lxctximplicit($Gamma$)$, $beta$, $beta'$) quad #pprefix($tau s$, $tau s'$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau s'$) quad not ("vis"') arrow.r.double #jlftdead($#lxctximplicit($Gamma$)$, $beta'$)$, $#jsubv($D$, $Delta$, $Gamma$, $Α_(c)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$) quad #jforgetv($D$, $Delta$, $Gamma$, $Α_(c)$, $#lltrue$, $v'_(c)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $(#avcrl($"vis"'$, $ell$, $Α_(c)$, $beta_(0)$, $beta'$, $tau_(f)$, $tau s'$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pxchain($D$, $Delta$, $Gamma$, $eta s$, $Α$, $#mregular$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha'^?$)$, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(l)$, $v'_(l)$) quad #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $Α$, $v'_(l)$, $#tmutl($beta'^?$, $tau'_(f)$)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $(#avarl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$, $v'_(l)$, $eta s$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $X subset.eq eta s quad #jxforget($D$, $#tobc($Delta$)$, $#lxwithexists($Gamma$, $#fsetunion($Gamma."exists"$, $X$)$)$, $emptyset$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$)$, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(l)$, $v_(0)$) quad #tobc($v_(0)$) = #tmutl($beta^?$, $tau_(f)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $(#avgh($v_(0)$, $eta s$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Right],
      $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$) quad #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $Α$, $v$, $#tmutl($beta^?$, $tau_(f)$)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v$, $eta s$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Ghost],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(0)$, $v'_(0)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avgh($v_(0)$, $eta s$)$, $(#avgh($v'_(0)$, $eta s$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#tbox($v_("inner")$)$, $(#tbox($v'_("inner")$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-FnPtr],
      $#jxsubtype($D$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $#mregular$, $tau_("fn")$, $#tfnptr($n'$, $C'$, $tau s'$, $tau'$)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#avfnptr($f$, $tau s$, $#tfnptr($n'$, $C'$, $tau s'$, $tau'$)$, $tau_("fn",0)$)$)$,
    ) $)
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
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($#lxctximplicit($Gamma$)$, $alpha$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $Α$, $#lltrue$, $v'_("inner")$)$, $#phas_type($D$, $Delta$, $#lxctximplicit($#lkill($Gamma$, $alpha$)$)$, $Α$, $v'_("inner")$, $tau_(f)$)$, $#psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau_("seq")$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $ell in.not Λ quad ell in.not #loansOf($v_("inner")$)$, $not ("vis") arrow.r.double exists beta^?, beta^? in Α and #jlftle($#lxctximplicit($Gamma$)$, $alpha^?$, $beta^?$)$, $#jsubv($D$, $Delta$, $Gamma$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($alpha^?$, $Α$) thin #kw("else") thin Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $(#avsl($"vis"$, $ell$, $alpha^?$, $v'_("inner")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", i\) plus.double #kw("drop")\("vs", (i + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', i\)$)$)$)$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#iffprop($"cons"$, $#ov($alpha^?$)^? = #pnone$) quad #iffprop($"cons"'$, $#ov($alpha'^?$)^? = #pnone$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$)$, $& forall #ov($alpha^?$), forall #ov($alpha'^?$), #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) \
  & quad arrow.r.double #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$) \
  & quad arrow.r.double #jxsubtype($D$, $#tobc($Delta$)$, $Gamma$, $Α$, $#mregular$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall k < #kw("len")\("vs"\), #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", k\) plus.double #kw("drop")\("vs", (k + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', k\)$)$)$)$, $"vs"_(k)$, $"vs"'_(k)$)$, $& not ("cons"') \
  & quad arrow.r.double exists T_(d), exists #ov($alpha'^?$), #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$) \
  & quad and #dlookupeq($D$, $T$, $T_(d)$) \
  & quad and #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) \
  & quad and n < #kw("len")\(T_(d)."constructors"\) \
  & quad and #kw("len")\(eta s\) = #kw("len")\(#dconsexists($T_(d)$, $n$)\) \
  & quad and ("cons" arrow.r.double {eta s} inter (#fsetunion(${#ov($alpha'^?$)}$, $#plftsnlunion($tau s'$)$)) = emptyset) \
  & quad and (forall tau f, #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$, $eta s$) = tau f arrow.r.double forall k < #kw("len")\("vs"'\), k < #kw("len")\(tau f\) arrow.r.double #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $Α$, $"vs"'_(k)$, $tau f_(k)$))$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$, $(#avadt($T$, $n$, $"cons"'$, $#ov($alpha'^?$)^?$, $tau s'$, $"vs"'$, $eta s$))$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avlit($#psome($(s, #lltrue)$)$, $v_("lit")$)$, $(#avlit($#psome($(s, #llfalse)$)$, $v_("lit")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avlit($#pnone$, $v_("lit")$)$, $(#avlit($#pnone$, $v'_("lit")$))$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avlit($#psome($(s, "vis")$)$, $v_("lit")$)$, $(#avlit($#psome($(s, "vis")$)$, $v'_("lit")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-IfThenElse],
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $v'$) quad #jxsubtype($D$, $#tobc($Delta$)$, $Gamma$, $Α$, $#mregular$, $tau$, $tau'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau'$)$)$,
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
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $"name"$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avvar($"name"$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avlit($q$, $"lv"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#pnotforbidden($Gamma$, $beta^?$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avdmb($beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-MutableLoan],
      $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avml($"vis"$, $ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutl($beta^?$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avcml($"vis"$, $ell$, $Α_(c)$, $beta^?$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Y_(1) subset.eq U quad Y_(1) inter Gamma."consumed" = emptyset quad #pxchain($D$, $Delta$, $Gamma$, $Y_(1)$, $emptyset$, $#mregular$, $tau_(c)$, $tau_(p)$)$, $#jforgetvyu($D$, $Delta$, $Gamma$, $alpha^?$, $Α_(c)$, $#phiddenof($v_(c)$) union.plus Y$, $#phiddenof($v_(c)$) union.plus U$, $#lltrue$, $v_(c)$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$) quad #jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $v_("inner")$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avvml($beta_(0)$, $beta$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"inside" or #jlftdead($#lxctximplicit($Gamma$)$, $beta^?$)$, $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $v_("inner")$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avfml($beta^?$, $v_("inner")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vis" arrow.r.double "inside" or (#jlftdead($#lxctximplicit($Gamma$)$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($#lxctximplicit($Gamma$)$, $beta^?$, $gamma^?$)))$, $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($beta^?$, $Α$) thin #kw("else") thin Α$, $Y$, $U$, $"inside"$, $v_("inner")$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avsl($"vis"$, $ell$, $beta^?$, $v_("inner")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avsb($ell$, $beta_(0)$, $tau_(0)$, $beta^?$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avdsb($beta^?$, $tau_(0)$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"res" arrow.r.double #pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tresb($alpha$, $#platest($tau_(p)$, $tau s$)$, $beta^?$, $tau_(f)$)$)$, $not ("res") arrow.r.double #pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $#platest($tau_(p)$, $tau s$)$)$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ActivatedReservedBorrow],
      $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$) quad #jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $v_(b)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicReservedBorrow],
      $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $#platest($tau_(p)$, $tau s$)$)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Y_(1) subset.eq U quad Y_(1) inter Gamma."consumed" = emptyset quad #pxchain($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $Y_(1)$, $emptyset$, $#mregular$, $#tobc($v_(c)$)$, $tau_(p)$)$, $#pnoforbidden($#lkill($Gamma$, $alpha^?$)$, $#tobc($v_(c)$)$) quad #jforgetvyu($D$, $Delta$, $Gamma$, $alpha^?$, $#plftfilter($#lxctximplicit($Gamma$)$, $alpha_(0)$, $Α$)$, $Y$, $U$, $#lltrue$, $v_(c)$)$, $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutl($beta^?$, $#platest($tau_(f)$, $tau s$)$)$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ActivatedReservedLoan],
      $#pnotforbidden($Gamma$, $alpha^?$) quad #pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutl($beta^?$, $tau_(f)$)$) quad #jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $v_(l)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Ghost],
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $v_(0)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avgh($v_(0)$, $eta s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicReservedLoan],
      $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau s$)$)$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $#lltrue$, $v_("inner")$)$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#tbox($v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avbot($v_("inner")^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("Ys"\) = #kw("len")\("vs"\) quad #pmsum($"Ys"$) subset.eq Y quad forall i < #kw("len")\("vs"\), i < #kw("len")\("Ys"\) arrow.r.double #phiddenof($"vs"_(i)$) subset.eq "Ys"_(i)$, $#kw("len")\("Us"\) = #kw("len")\("vs"\) quad #pmsum($"Us"$) subset.eq U quad forall i < #kw("len")\("Us"\), i < #kw("len")\("Ys"\) arrow.r.double "Us"_(i) subset.eq "Ys"_(i)$, $forall i < #kw("len")\("vs"\), i < #kw("len")\("Ys"\) arrow.r.double i < #kw("len")\("Us"\) arrow.r.double #jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $"Ys"_(i)$, $"Us"_(i)$, $"inside"$, $"vs"_(i)$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#ttuple($"vs"$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Y_(1) subset.eq U quad Y_(1) inter Gamma."consumed" = emptyset quad #pxchain($D$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $Y_(1)$, $emptyset$, $#mregular$, $#tobc($v_(c)$)$, $tau_(p)$)$, $#pnoforbidden($#lkill($Gamma$, $beta^?$)$, $#tobc($v_(c)$)$) quad #jforgetvyu($D$, $Delta$, $Gamma$, $beta^?$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta_(0)$, $Α$)$, $Y$, $U$, $#lltrue$, $v_(c)$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avmb($ell$, $beta_(0)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Forgettable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #iffprop($"cons"$, $#ov($alpha^?$)^? = #pnone$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\("vs"\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\)$, $& not ("cons") \
  & quad arrow.r.double exists #ov($alpha^?$), #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) \
  & quad and #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) \
  & quad and #pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$, $not ("cons") arrow.r.double gamma s = #nil quad gamma s != #nil arrow.r.double #kw("len")\(gamma s\) = #kw("len")\(#dconsexists($T_(d)$, $n$)\) and #kw("nodup")\(gamma s\)$, ${gamma s} inter Gamma."consumed" = emptyset quad #kw("len")\("Ys"\) = #kw("len")\("vs"\) quad #kw("len")\("Us"\) = #kw("len")\("vs"\)$, $& "cons" \
  & quad arrow.r.double #pmsum($"Ys"$) subset.eq Y \
  & quad and (gamma s union.plus #pmsum($"Us"$)) subset.eq U \
  & quad and (forall k < #kw("len")\("vs"\), k < #kw("len")\("Ys"\) arrow.r.double #phiddenof($"vs"_(k)$) subset.eq "Ys"_(k))$, $not ("cons") arrow.r.double forall k < #kw("len")\("vs"\), k < #kw("len")\("Ys"\) arrow.r.double "Ys"_(k) = #phiddenof($"vs"_(k)$)$, $forall k < #kw("len")\("Us"\), k < #kw("len")\("Ys"\) arrow.r.double "Us"_(k) subset.eq "Ys"_(k)$, $& forall k < #kw("len")\("vs"\), k < #kw("len")\("Ys"\) \
  & quad arrow.r.double k < #kw("len")\("Us"\) \
  & quad arrow.r.double #jforgetvyu($D$, $Delta$, $#lxwithconsumed($#lextendc($Gamma$, $#fsetunion($#lconstrsle($mu^?$, $eta s$)$, $#lconstrsle($mu^?$, $gamma s$)$)$)$, $#kw("if") thin "cons" thin #kw("then") thin #lextendc($Gamma$, $#fsetunion($#lconstrsle($mu^?$, $eta s$)$, $#lconstrsle($mu^?$, $gamma s$)$)$)."consumed" thin #kw("else") thin emptyset$)$, $mu^?$, $Α$, $"Ys"_(k)$, $"Us"_(k)$, $"inside"$, $"vs"_(k)$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $v$)$, $#pchainforget($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $U$, $"inside"$, $tau$)$),
      $#jforgetvyu($D$, $Delta$, $Gamma$, $mu^?$, $Α$, $Y$, $U$, $"inside"$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$,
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
      name: [Overwritable-Literal],
      $$,
      $#poverwritable($Omega$, $#avlit($q$, $"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Var],
      $#poverwritable($Omega$, $v_(0)$)$,
      $#poverwritable($Omega$, $#avvar($a$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Tuple],
      $forall w in "vs", #poverwritable($Omega$, $w$)$,
      $#poverwritable($Omega$, $#ttuple($"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Box],
      $$,
      $#poverwritable($Omega$, $#tbox($v_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-Adt],
      $forall upsilon in upsilon s, #poverwritable($Omega$, $upsilon$)$,
      $#poverwritable($Omega$, $#avadt($Τ$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-MutableBorrow],
      $$,
      $#poverwritable($Omega$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(0)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Overwritable-SharedBorrow],
      $$,
      $#poverwritable($Omega$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-CyclicMutableBorrow],
      $$,
      $#poverwritable($Omega$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(0)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-ReservedBorrow],
      $$,
      $#poverwritable($Omega$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-ActivatedReservedBorrow],
      $#poverwritable($Omega$, $v_(b)$)$,
      $#poverwritable($Omega$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-CyclicReservedBorrow],
      $$,
      $#poverwritable($Omega$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-ActivatedReservedLoan],
      $#poverwritable($Omega$, $v_(l)$)$,
      $#poverwritable($Omega$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Overwritable-Ghost],
      $#poverwritable($Omega$, $v_(0)$)$,
      $#poverwritable($Omega$, $#avgh($v_(0)$, $eta s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Overwritable-DeadMutableBorrow],
      $$,
      $#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Overwritable-DeadSharedBorrow],
      $$,
      $#poverwritable($Omega$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Bottom-None],
      $$,
      $#poverwritable($Omega$, $#avbot($#pnone$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-FnPtr],
      $$,
      $#poverwritable($Omega$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-Bottom-Some],
      $#poverwritable($Omega$, $v_(0)$)$,
      $#poverwritable($Omega$, $#avbot($#psome($v_(0)$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-VirtualMutableLoan],
      $#poverwritable($Omega$, $v_(0)$)$,
      $#poverwritable($Omega$, $#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau_(s)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-FakeMutableLoan],
      $#poverwritable($Omega$, $v_(0)$)$,
      $#poverwritable($Omega$, $#avfml($alpha^?$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcNoSharedBorrow($Omega$, $ell$)$, $#poverwritable($Omega$, $v_(0)$)$),
      $#poverwritable($Omega$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [Overwritable-IfThenElse],
      $#poverwritable($Omega$, $v$)$,
      $#poverwritable($Omega$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$,
    ) $,
  )
],
  caption: [LLBCα overwritable-value rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $"name"$) quad #jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'_("inner")$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#avvar($"name"$, $v'_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avlit($q$, $"lv"$)$, $#avlit($q$, $"lv"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-Literal-Value],
      $q = #pnone and q' = #pnone or q = #psome($(s, "vis")$) and q' = #psome($(s, "vis"')$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avlit($q$, $("transparent", "lit")$)$, $#avlit($q'$, $("transparent"', "lit")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-SharedBorrow],
      $#pisshared($m$) quad #jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $m$, $#tshrb($alpha_(0)$, $tau_(0)$)$, $#tshrb($beta$, $tau'$)$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $beta$, $tau'$, $beta$, $tau'$)$)$,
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
      name: [Copy-ActivatedReservedBorrow-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_(b)$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-ActivatedReservedLoan-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_(l)$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $v'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Ghost],
      $#jacopy($D$, $Delta$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avgh($v_(0)$, $eta s$)$, $#avgh($v'_(0)$, $eta s$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avbot($#psome($v_("inner")$)$, $tau$)$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-Symbolic-Elim],
      $#jacopy($D$, $Delta$, $Gamma$, $#avlit($#pnone$, $v_("lit")$)$, $#avlit($#pnone$, $v'_("lit")$)$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avlit($#psome($(s, "vis")$)$, $v_("lit")$)$, $#avlit($#pnone$, $v'_("lit")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-IfThenElse-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-IfThenElse],
      $#jacopy($D$, $Delta$, $Gamma$, $v$, $v'$) quad #jcompat($D$, $tau$, $tau'$) quad #jallvalid($#lxctximplicit($Gamma$)$, $tau'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-FnPtr],
      $#jxsubtype($D$, $#tobc($Delta$)$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#msharedstrict$, $tau_("fn",0)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$) quad #jallvalid($#lxctximplicit($Gamma$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#avfnptr($f$, $tau s$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$, $tau_("fn",0)$)$)$,
    ) $)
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
      $#pamoveable($D$, $Delta$, $Omega$, $#avlit($q$, $"lv"$)$)$,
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Moveable-Adt],
      $forall w in "vs", #pamoveable($D$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadMutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadSharedBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Moveable-ReservedBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-ActivatedReservedBorrow],
      $#pamoveable($D$, $Delta$, $Omega$, $v_(b)$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Moveable-CyclicReservedBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Moveable-ActivatedReservedLoan],
      $#pamoveable($D$, $Delta$, $Omega$, $v_(l)$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Ghost],
      $#pamoveable($D$, $Delta$, $Omega$, $v_(0)$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avgh($v_(0)$, $eta s$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#tbox($v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $forall w, v^? = #psome($w$) arrow.r.double #pamoveable($D$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avbot($v^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-FakeMutableLoan],
      $#pamoveable($D$, $Delta$, $Omega$, $v_("inner")$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avfml($emptyset$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcml($"vis"$, $ell$, $Α_(c)$, $emptyset$, $tau_(f)$, $tau s$)$)$, $#jenvwrite($Omega$, $π_(l)$, $#avbot($#pnone$, $tau_(f)$)$, $Omega'$)$, $#jenvread($Omega'$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta_(b)^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$, $#pamoveable($D$, $Delta$, $Omega'$, $v_(c)$)$),
      $#pamoveable($D$, $Delta$, $Omega$, $#avcml($"vis"$, $ell$, $Α_(c)$, $emptyset$, $tau_(f)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcNoSharedBorrow($Omega$, $ell$)$, $#pamoveable($D$, $Delta$, $Omega$, $v_("inner")$)$),
      $#pamoveable($D$, $Delta$, $Omega$, $#avsl($"vis"$, $ell$, $emptyset$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-IfThenElse],
      $#pamoveable($D$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-FnPtr],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$)$,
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
      name: [EqModComp-Literal],
      $$,
      $#prawcyclicrepr($D$, $#avlit($q$, $("transparent", "lit")$)$, $#avlit($q$, $("transparent"', "lit")$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Var],
      $#prawcyclicrepr($D$, $w$, $w'$)$,
      $#prawcyclicrepr($D$, $#avvar($a$, $w$)$, $#avvar($a$, $w'$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Tuple],
      $#prawcyclicrepr($D$, $"vs"$, $"vs"'$)$,
      $#prawcyclicrepr($D$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Box],
      $#prawcyclicrepr($D$, $w$, $w'$)$,
      $#prawcyclicrepr($D$, $#tbox($w$)$, $#tbox($w'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-MutableLoan],
      $#jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau'_(s), #jcompat($D$, $tau'_(f)$, $tau$)$,
      $#prawcyclicrepr($D$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_(s)$)$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(f)$, $tau'_(s)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-MutableBorrow],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #prawcyclicrepr($D$, $v_(c)$, $v'_(c)$)$,
      $#prawcyclicrepr($D$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau'_(p)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-DeadMutableBorrow],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(c)$, $tau'_(c)$)$,
      $#prawcyclicrepr($D$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-CyclicMutableLoan],
      $#jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau'_(s), #jcompat($D$, $tau'_(f)$, $tau$)$,
      $#prawcyclicrepr($D$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_(s)$)$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau'_(f)$, $tau'_(s)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-CyclicMutableBorrow],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(c)$, $tau'_(c)$) quad #prawcyclicrepr($D$, $v_(c)$, $v'_(c)$)$,
      $#prawcyclicrepr($D$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-VirtualMutableLoan],
      $#prawcyclicrepr($D$, $w$, $w'$) quad #jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau'_(s), #jcompat($D$, $tau'_(f)$, $tau$)$,
      $#prawcyclicrepr($D$, $#avvml($alpha_(0)$, $alpha$, $w$, $tau_(f)$, $tau_(s)$)$, $#avvml($alpha_(0)$, $alpha$, $w'$, $tau'_(f)$, $tau'_(s)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EqModComp-FakeMutableLoan],
      $#prawcyclicrepr($D$, $w$, $w'$)$,
      $#prawcyclicrepr($D$, $#avfml($alpha^?$, $w$)$, $#avfml($alpha^?$, $w'$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-SharedLoan],
      $#prawcyclicrepr($D$, $w$, $w'$)$,
      $#prawcyclicrepr($D$, $#avsl($"vis"$, $ell$, $alpha^?$, $w$)$, $#avsl($"vis"'$, $ell$, $alpha^?$, $w'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-SharedBorrow],
      $#jcompat($D$, $tau_(0)$, $tau'_(0)$) quad #jcompat($D$, $tau$, $tau'$)$,
      $#prawcyclicrepr($D$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $alpha_(0)$, $tau'_(0)$, $alpha^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EqModComp-DeadSharedBorrow],
      $#jcompat($D$, $tau$, $tau'$)$,
      $#prawcyclicrepr($D$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$, $#avdsb($alpha^?$, $tau_(0)$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-ReservedBorrow],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau s', #jcompat($D$, $tau'_(p)$, $tau$)$,
      $#prawcyclicrepr($D$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(p)$, $tau s'$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-ActivatedReservedBorrow],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(f)$, $tau'_(f)$) quad #prawcyclicrepr($D$, $v_(b)$, $v'_(b)$)$,
      $#prawcyclicrepr($D$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $#avarb($alpha^?$, $tau'_(p)$, $beta^?$, $tau'_(f)$, $v'_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-CyclicReservedBorrow],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau s', #jcompat($D$, $tau'_(p)$, $tau$)$,
      $#prawcyclicrepr($D$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau'_(f)$, $tau'_(p)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [EqModComp-ReservedLoan],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau s', #jcompat($D$, $tau'_(f)$, $tau$) quad #prawcyclicrepr($D$, $v_(c)$, $v'_(c)$)$,
      $#prawcyclicrepr($D$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau'_(p)$, $v'_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau'_(f)$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-ActivatedReservedLoan],
      $#jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jcompat($D$, $tau_(c)$, $tau'_(c)$) quad #jcompat($D$, $tau_(f)$, $tau'_(f)$) quad #prawcyclicrepr($D$, $v_(l)$, $v'_(l)$)$,
      $#prawcyclicrepr($D$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $#avarl($alpha^?$, $tau'_(p)$, $tau'_(c)$, $beta^?$, $tau'_(f)$, $v'_(l)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EqModComp-Ghost],
      $#prawcyclicrepr($D$, $v_(0)$, $v'_(0)$)$,
      $#prawcyclicrepr($D$, $#avgh($v_(0)$, $eta s$)$, $#avgh($v'_(0)$, $eta s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-CyclicReservedLoan],
      $#jcompat($D$, $tau_(f)$, $tau'_(f)$) quad forall tau in tau s', #jcompat($D$, $tau'_(f)$, $tau$) quad #prawcyclicrepr($D$, $v_(c)$, $v'_(c)$)$,
      $#prawcyclicrepr($D$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau'_(f)$, $tau s'$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [EqModComp-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#iffprop($"cons"$, $#ov($alpha^?$)^? = #pnone$) quad #iffprop($"cons"'$, $#ov($alpha'^?$)^? = #pnone$)$, $& forall #ov($beta^?$)^? in [#ov($alpha^?$)^?, #ov($alpha'^?$)^?], forall #ov($gamma^?$), #ov($beta^?$)^? = #psome($#ov($gamma^?$)$) \
  & quad arrow.r.double exists T_(d), #dlookupeq($D$, $Τ$, $T_(d)$) \
  & quad and #kw("len")\(#ov($gamma^?$)\) = #kw("len")\(T_(d)."lifetimes"\)$, $& forall #ov($alpha^?$), forall #ov($alpha'^?$), #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) \
  & quad arrow.r.double #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$) \
  & quad arrow.r.double #ov($alpha^?$) = #ov($alpha'^?$)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #prawcyclicrepr($D$, $upsilon s$, $upsilon s'$)$),
      $#prawcyclicrepr($D$, $#avadt($Τ$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$, $#avadt($Τ$, $n$, $"cons"'$, $#ov($alpha'^?$)^?$, $tau s'$, $upsilon s'$, $eta s$)$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EqModComp-FnPtr],
      $#jcompat($D$, $tau_("fn")$, $tau'_("fn")$)$,
      $#prawcyclicrepr($D$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#avfnptr($f$, $tau s$, $tau'_("fn")$, $tau_("fn",0)$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Bottom],
      $#jcompat($D$, $tau$, $tau'$) quad #prawcyclicrepr($D$, $w^?$, $w'^?$)$,
      $#prawcyclicrepr($D$, $#avbot($w^?$, $tau$)$, $#avbot($w'^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-List-Nil],
      $$,
      $#prawcyclicrepr($D$, $#nil$, $#nil$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-List-Cons],
      $#prawcyclicrepr($D$, $v$, $v'$) quad #prawcyclicrepr($D$, $v_(s)$, $v'_(s)$)$,
      $#prawcyclicrepr($D$, $v :: v_(s)$, $v' :: v'_(s)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-None],
      $$,
      $#prawcyclicrepr($D$, $#pnone$, $#pnone$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Some],
      $#prawcyclicrepr($D$, $w$, $w'$)$,
      $#prawcyclicrepr($D$, $#psome($w$)$, $#psome($w'$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Env-Empty],
      $$,
      $#prawcyclicrepr($D$, $#llbcEnv($#nil$)$, $#llbcEnv($#nil$)$)$,
    ) $,
    $ #nrule(
      name: [EqModComp-Env-Frame],
      $#prawcyclicrepr($D$, $Omega_(0)$, $Omega'_(0)$)$,
      $#prawcyclicrepr($D$, $#epushframe($Omega_(0)$)$, $#epushframe($Omega'_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EqModComp-Env-Binding],
      $#prawcyclicrepr($D$, $v$, $v'$) quad #prawcyclicrepr($D$, $Omega_(0)$, $Omega'_(0)$)$,
      $#prawcyclicrepr($D$, $#llbcEnv($(#ebinding($b$, $v$)) :: #llbcEnv($Omega_(0)$)$)$, $#llbcEnv($(#ebinding($b$, $v'$)) :: #llbcEnv($Omega'_(0)$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EqModComp-IfThenElse],
      $#prawcyclicrepr($D$, $v$, $v'$) quad #jcompat($D$, $tau$, $tau'$)$,
      $#prawcyclicrepr($D$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau'$)$)$,
    ) $,
  )
],
  caption: [Compatible annotation changes],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Refine-Subtype],
      $#jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Omega$, $Omega'$)$,
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Refine-EqModComp],
      $#prawcyclicrepr($D$, $Omega$, $Omega'$)$,
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Refine-Refl],
      $$,
      $#jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Refine-Trans],
      $#jrefine($D$, $Delta$, $Gamma$, $Omega_(0)$, $Omega_(1)$) quad #jrefine($D$, $Delta$, $Gamma$, $Omega_(1)$, $Omega_(2)$)$,
      $#jrefine($D$, $Delta$, $Gamma$, $Omega_(0)$, $Omega_(2)$)$,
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
      name: [Op-Move],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $π$) quad #pamoveable($D$, $Delta$, $Omega$, $v$)$, $#jcompat($D$, $#tobc($v$)$, $tau_("bot")$) quad #jenvwrite($Omega$, $π$, $#avbot($#pnone$, $tau_("bot")$)$, $Omega'$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#omove($p$)$, $#punghost($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $π$) quad #jacopy($D$, $Delta$, $Gamma$, $#punghost($v$)$, $v'$)$, $#pshcclosed($Gamma$, $#econsanon($v'$, $Omega$)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocopy($p$)$, $v'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#olit($"lv"$)$, $#avlit($#pnone$, $(#llfalse, "lv")$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal-Value],
      $$,
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#olit($"lit"$)$, $#avlit($#pnone$, $(#lltrue, "lit")$)$, $Omega$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau "args"\)$, $forall alpha in alpha s, #jlftlive($#lxctximplicit($Gamma$)$, $alpha$) quad forall tau in tau "args", #pwellformed($D$, $#tobc($Delta$)$, $tau$) quad #kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1$, $Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(upsilon s\) = #kw("len")\("ops"\)$, $forall k < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\(upsilon s, k\)\), Omega s_(k)\)$, $"ops"_(k)$, $upsilon s_(k)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\(upsilon s, k\)\), Omega s_((k + 1))\)$)$, $#dfieldtypes($T_(d)$, $n$, $alpha s$, $tau "args"$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau "args"$, $"ops"$)$, $#avadt($T$, $n$, $#lltrue$, $#pnone$, $tau "args"$, $upsilon s$, $#nil$)$, $Omega'$)$,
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
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rop($o$)$, $v$, $Gamma$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #jcompat($D$, $tau_(p)$, $#tobc($v_(c)$)$) quad #jallvalid($#lxctximplicit($Gamma$)$, $tau_(p)$) quad #jlftlive($#lxctximplicit($Gamma$)$, $beta$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha$, $beta$)$, $#efresh($Omega$, $ell$) quad #jenvwrite($Omega$, $π$, $#avml($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$)$, $Omega'$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rmutbrw($p$)$, $#avmb($ell$, $alpha$, $beta$, $tau_(p)$, $tau_(p)$, $v_(c)$)$, $Gamma$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v_(a)$, $π$) quad #jlftlive($#lxctximplicit($Gamma$)$, $beta$)$, $#jlftge($#lxctximplicit($Gamma$)$, $alpha$, $beta$) quad #lisshcclose($Gamma'$, $Gamma$, $Omega'$, $beta$, $v_(a)$)$, $#phcvalid($Gamma'$, $Omega'$) quad #jsharedtypem($D$, $Delta$, $Gamma'$, $#msharedexists($beta$)$, $v_(a)$, $tau_(c)$)$, $#jallvalid($#lxctximplicit($Gamma$)$, $tau_(c)$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $#avsl($#lltrue$, $ell$, $alpha$, $v_(a)$)$, $Omega'$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($p$)$, $#avsb($ell$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Gamma'$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenlargecyc($Gamma$, $Omega$, $Omega_(1)$) quad #jplaceg($Gamma$, $Omega_(1)$, $p$, $#kimmut$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $π_(b)$) quad #jenvread($Omega_(1)$, $π_(l)$, $#avsl($"vis"_(l)$, $ell$, $alpha_(l)^?$, $v_(l)$)$)$, $#jlftlive($#lxctximplicit($Gamma$)$, $beta$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha_(0)$, $beta$) quad #jplaceval($Gamma$, $Omega_(1)$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P$, $#kderef($beta$)$, $v_(a)$, $π'$)$, $#lisshcclose($Gamma'$, $Gamma$, $Omega'$, $beta$, $v_(a)$) quad #phcvalid($Gamma'$, $Omega'$) quad #jsharedtypem($D$, $Delta$, $Gamma'$, $#msharedexists($beta$)$, $v_(a)$, $tau_(c)$) quad #jallvalid($#lxctximplicit($Gamma$)$, $tau_(c)$) quad #efresh($Omega_(1)$, $ell'$)$, $#jenvwrite($Omega_(1)$, $π'$, $#avsl($#llfalse$, $ell'$, $beta$, $v_(a)$)$, $Omega'$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#avsb($ell'$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Gamma'$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenlargecyc($Gamma$, $Omega$, $Omega_(1)$) quad #jplaceg($Gamma$, $Omega_(1)$, $p$, $#knoshrderef$, $#avsl($#lltrue$, $ell$, $alpha$, $v_(l)$)$, $π$) quad #jlftlive($#lxctximplicit($Gamma$)$, $beta$) quad #jlftge($#lxctximplicit($Gamma$)$, $alpha$, $beta$)$, $#jplaceval($Gamma$, $Omega_(1)$, $π plus.double [#ploan]$, $v_(l)$, $P$, $#kderef($beta$)$, $v_(a)$, $π'$) quad #lisshcclose($Gamma'$, $Gamma$, $Omega'$, $beta$, $v_(a)$) quad #phcvalid($Gamma'$, $Omega'$)$, $#jsharedtypem($D$, $Delta$, $Gamma'$, $#msharedexists($beta$)$, $v_(a)$, $tau_(c)$) quad #jallvalid($#lxctximplicit($Gamma$)$, $tau_(c)$) quad #efresh($Omega_(1)$, $ell'$) quad #jenvwrite($Omega_(1)$, $π'$, $#avsl($#llfalse$, $ell'$, $beta$, $v_(a)$)$, $Omega'$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#avsb($ell'$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Gamma'$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #efresh($Omega$, $ell$) quad #jlftlive($#lxctximplicit($Gamma$)$, $alpha$) quad #jlftlive($#lxctximplicit($Gamma$)$, $beta$) quad #jlftle($#lxctximplicit($Gamma$)$, $alpha$, $beta$)$, $#jcompat($D$, $tau_(p)$, $#tobc($v_(c)$)$) quad #jcompat($D$, $tau_(p)$, $tau_(f)$) quad #jallvalid($#lxctximplicit($Gamma$)$, $tau_(p)$) quad #jallvalid($#lxctximplicit($Gamma$)$, $tau_(f)$)$, $#jenvwrite($Omega$, $π$, $#avrl($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $v_(c)$, $#lltrue$, $beta$, $beta$, $tau_(f)$, $#nil$)$, $Omega'$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#erbrw($p$)$, $#avrb($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$, $beta$, $beta$, $tau_(f)$, $tau_(f)$)$, $Gamma$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-BoolNot],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $#avlit($q$, $(#llfalse, #lvbool($b$))$)$, $Omega'$) quad #tobc($(#avlit($q$, $(#llfalse, #lvbool($b$))$))$) = #tlit($#tbool$)$,
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $o$)$, $#avlit($#pnone$, $(#llfalse, #lvboolneg($b$))$)$, $Gamma$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-BinOp-Arith],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($q_(0)$, $(#llfalse, #lvint($tau_("int")$, $n$))$)$, $Omega_(1)$) quad #tobc($(#avlit($q_(0)$, $(#llfalse, #lvint($tau_("int")$, $n$))$))$) = #tlit($#tlit($tau_("int")$)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($q_(1)$, $(#llfalse, #lvint($tau_("int")$, $m$))$)$, $Omega_(2)$)$, $#tobc($(#avlit($q_(1)$, $(#llfalse, #lvint($tau_("int")$, $m$))$))$) = #tlit($#tlit($tau_("int")$)$) quad not (#lvarithabort($⊙_("arith")$, $tau_("int")$, $n$, $m$))$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("arith")$, $o_(1)$, $o_(2)$)$, $#avlit($#pnone$, $(#llfalse, #lvarith($⊙_("arith")$, $tau_("int")$, $n$, $m$))$)$, $Gamma$, $Omega_(2)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-BinOp-Abort],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($q_(0)$, $(#llfalse, #lvint($tau_("int")$, $n$))$)$, $Omega_(1)$) quad #tobc($(#avlit($q_(0)$, $(#llfalse, #lvint($tau_("int")$, $n$))$))$) = #tlit($#tlit($tau_("int")$)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($q_(1)$, $(#llfalse, #lvint($tau_("int")$, $m$))$)$, $Omega_(2)$)$, $#tobc($(#avlit($q_(1)$, $(#llfalse, #lvint($tau_("int")$, $m$))$))$) = #tlit($#tlit($tau_("int")$)$) quad #lvarithabort($⊙_("arith")$, $tau_("int")$, $n$, $m$)$),
      $#jevalabort($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("arith")$, $o_(1)$, $o_(2)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-BinOp-Cmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($q_(0)$, $(#llfalse, #lvint($tau_("int")$, $n$))$)$, $Omega_(1)$) quad #tobc($(#avlit($q_(0)$, $(#llfalse, #lvint($tau_("int")$, $n$))$))$) = #tlit($#tlit($tau_("int")$)$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($q_(1)$, $(#llfalse, #lvint($tau_("int")$, $m$))$)$, $Omega_(2)$)$, $#tobc($(#avlit($q_(1)$, $(#llfalse, #lvint($tau_("int")$, $m$))$))$) = #tlit($#tlit($tau_("int")$)$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("cmp")$, $o_(1)$, $o_(2)$)$, $#avlit($#pnone$, $(#llfalse, #lvcmp($⊙_("cmp")$, $tau_("int")$, $n$, $m$))$)$, $Gamma$, $Omega_(2)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-BinOp-BoolCmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($q_(0)$, $(#llfalse, #lvbool($b$))$)$, $Omega_(1)$) quad #tobc($(#avlit($q_(0)$, $(#llfalse, #lvbool($b$))$))$) = #tlit($#tbool$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($q_(1)$, $(#llfalse, #lvbool($b'$))$)$, $Omega_(2)$) quad #tobc($(#avlit($q_(1)$, $(#llfalse, #lvbool($b'$))$))$) = #tlit($#tbool$)$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($⊙_("cmp")$, $o_(1)$, $o_(2)$)$, $#avlit($#pnone$, $(#llfalse, #lvcmpbool($⊙_("cmp")$, $b$, $b'$))$)$, $Gamma$, $Omega_(2)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $v_("inner")$, $Omega'$)$,
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#rnew($o$)$, $#tbox($v_("inner")$)$, $Gamma$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Rv-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(kappa s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($kappa s$)$)$, $#plfts($tau s$)$)$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$) = #tfnptr($n$, $C$, $tau s'$, $tau'$)$, $forall kappa in kappa s, #jlftlive($#laddlivev($#lxctximplicit($Gamma$)$, $beta s$)$, $#topen($beta s$, $kappa$)$) quad forall tau_(j) in tau s, #jalllive($#lxctximplicit($Gamma$)$, $tau_(j)$)$, $forall tau_(j) in tau s, #pwellformed($D$, $#tobc($Delta$)$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $#tobc($Delta$)$, $tau_(j)$)$, $& forall j, forall tau_(j), tau s_(j) = tau_(j) \
  & quad arrow.r.double #dforgetclause($f_(d)$, $j$) \
  & quad arrow.r.double #jforgetbc($D$, $#tobc($Delta$)$, $#lextend($#lxctximplicit($Gamma$)$, $beta s$, $#topen($beta s$, $C$)$)$, $emptyset$, $#llfalse$, $tau_(j)$)$, $forall tau_(j) in tau s, #symbof($tau_(j)$) = emptyset$),
      $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $#efnptr($f$, $n$, $kappa s$, $tau s$)$, $#avfnptr($f$, $tau s$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$)$)$, $Gamma$, $Omega$)$,
    ) $))
],
  caption: [Rvalue evaluation rules],
)

#v(2em)

#figure(
[
  #align(center, $ #nrule(
      name: [InstExists-Reveal],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$) quad #kw("len")\(gamma s\) = #kw("len")\(eta s\)$, $sigma : #kw("Lifetime") arrow #kw("Lifetime") thin #kw("bijective") quad forall l < #kw("len")\(eta s\), l < #kw("len")\(gamma s\) arrow.r.double sigma \(eta s_(l)\) = gamma s_(l)$, $forall lambda, (lambda in #lhidden($Gamma$) or #pfresh($#lxctximplicit($Gamma$)$, $lambda$)) or sigma \(lambda\) = lambda quad #lsubsteq($sigma$, $Gamma$, $Gamma_(0)$) quad Omega_(0) = #lsubstnl($sigma$, $Omega$) quad #tobc($Omega_(0)$) = #tobc($Omega$)$, $#jenvread($Omega_(0)$, $π$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha'^?$)^?$, $tau s'$, $upsilon s'$, $gamma s$)$)$, $C subset.eq {c | exists lambda, lambda in #tobc($Gamma$)."live" and (exists l < #kw("len")\(gamma s\), c = #lconstr($lambda$, $gamma s_(l)$))}$, $C_(H) subset.eq {c | exists lambda, lambda in #tobc($Gamma$)."live" and (exists eta, eta in #lhidden($Gamma_(0)$) without {gamma s} and c = #lconstr($lambda$, $eta$))}$, $#llctxrecord($Gamma'$, $#lxctximplicit($Gamma_(0)$)."live"$, $#lxctximplicit($Gamma_(0)$)."frozen"$, $#fsetunion($#fsetunion(${c in #lxctximplicit($Gamma_(0)$)."constraints" | c."longer" in.not {gamma s}}$, $C$)$, $C_(H)$)$, $#lhidden($Gamma_(0)$) without {gamma s}$)$, $forall c in #lxctximplicit($Gamma_(0)$)."constraints", c."longer" in gamma s arrow.r.double #jlftle($#lxctximplicit($Gamma'$)$, $c."shorter"$, $c."longer"$)$, $#jenvwrite($Omega_(0)$, $π$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha'^?$)^?$, $tau s'$, $upsilon s'$, $#nil$)$, $Omega_(1)$) quad Omega' = #pstripret($Omega_(1)$, ${gamma s}$) quad #pshcclosed($Gamma'$, $Omega'$) quad #phcvalid($Gamma'$, $Omega'$)$),
      $#jinstexistsv($Gamma$, $Omega$, $π$, $Gamma'$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [InstExists-View],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$, $eta s$)$)$, $C_(H) subset.eq {c | exists lambda, lambda in #tobc($Gamma$)."live" and (exists l < #kw("len")\(eta s\), c = #lconstr($lambda$, $eta s_(l)$))}$, $C'_(H) subset.eq {c | exists lambda, lambda in #tobc($Gamma$)."live" and (exists eta, eta in #lhidden($Gamma$) and c = #lconstr($lambda$, $eta$))} quad #lisextendc($Gamma'$, $Gamma$, $#fsetunion($C_(H)$, $C'_(H)$)$)$, $#pshcclosed($Gamma'$, $Omega$) quad #phcvalid($Gamma'$, $Omega$)$),
      $#jinstexistsv($Gamma$, $Omega$, $π$, $Gamma'$, $Omega$)$,
    ) $)
],
  caption: [LLBCα instantiation of the existential lifetimes],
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Assign],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalg($D$, $Delta$, $Gamma$, $Omega$, $"rv"$, $v_("rv")$, $Gamma_(1)$, $Omega_(1)$) quad #jplaceg($Gamma_(1)$, $Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$) quad #jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma_(1)$)$)$, $emptyset$, $#llfalse$, $v_("dest")$)$, $#poverwritable($#econsanon($v_("rv")$, $Omega_(1)$)$, $v_("dest")$) quad #jcompat($D$, $v_("rv")$, $v_("dest")$) quad #jenvwrite($Omega_(1)$, $π_("dest")$, $v_("rv")$, $Omega_(2)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#ostate($#runit$, $Gamma_(1)$, $#epushanon($Omega_(2)$, $v_("dest")$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Assign-Abort],
      $#jevalabort($D$, $Delta$, $Gamma$, $Omega$, $"rv"$)$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tbox($v$)$, $π$)$, $#jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $emptyset$, $#llfalse$, $v$)$, $#jcompat($D$, $tau_(b)$, $#tbox($#tobc($v$)$)$) quad #poverwritable($Omega$, $v$)$, $#jenvwrite($Omega$, $π$, $#avbot($#pnone$, $tau_(b)$)$, $Omega_(1)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#efree($p$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega_(1)$, $v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $π$)$, $#punghost($w$) = #avlit($q$, $("transparent", "lv")$) quad "branches"_("lv") = b_(i)$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $b_(i)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $π$)$, $#punghost($w$) = #avlit($q$, $("transparent", "lv")$) quad "lv" in.not "branches"$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $b_("other")$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Match],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avadt($T$, $c$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$, $eta s$)$, $π$) quad "branches"_(c) = b_(l) quad #jinstexistsv($Gamma$, $Omega$, $π$, $Gamma_(l)$, $Omega_(1)$)$, $#jrefine($D$, $Delta$, $Gamma_(l)$, $Omega_(1)$, $Omega_(l)$) quad #jevalblockfuel($D$, $Delta$, $Gamma_(l)$, $Omega_(l)$, $n$, $b_(l)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#ematch($p$, $"branches"$)$, $o$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $0$, $#eloop($b$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(1)$) quad #jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Omega$, $Omega_(1)$)$, $#jallvalid($#lxctximplicit($Gamma_(1)$)$, $Omega_(1)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $n'$, $b$, $#ostate($#rcontinue($0$)$, $Gamma'$, $Omega'$)$)$, $#jevalstmtfuel($D$, $Delta$, $Gamma'$, $Omega'$, $n'$, $#eloop($b$)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#eloop($b$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Exit],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(1)$) quad #jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Omega$, $Omega_(1)$)$, $#jallvalid($#lxctximplicit($Gamma_(1)$)$, $Omega_(1)$) quad #jevalblockfuel($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $n'$, $b$, $o$)$, $#olift($o$) = o'$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall tau in tau s, #pwellformed($D$, $#tobc($Delta$)$, $tau$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double alpha s_(i) = #tsubst($sigma$, $alpha$)$, $forall j, forall a, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = #tsubst($sigma$, $a$) quad Omega s \(0\) = Omega$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \(k\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma$, $alpha s$, $tau s$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($#lfreezeall($Gamma$)$)$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $#ostate($#rreturn$, $Gamma'$, $Omega'_(1)$)$) quad #jlftctxle($#tobc($Gamma'$)$, $#tobc($#lfreezeall($Gamma$)$)$)$, $#jplaceg($Gamma'$, $Omega'_(1)$, $#xout$, $#kmut$, $v_(o)$, $π_(o)$) quad #jsubv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma'$)$)$, $emptyset$, $#loansOf($Omega'_(1)$)$, $v_(o)$, $v_("out")$) quad #jenvwrite($Omega'_(1)$, $π_(o)$, $v_("out")$, $Omega'_(2)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(2)$)$), #poverwritable($Omega'_(2)$, $"bv"."snd"$) quad #jevalop($D$, $Delta$, $Gamma'$, $Omega'_(2)$, $#omove($#xout$)$, $v_(m)$, $Omega'_(3)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(3)$)$), #jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma'$)$)$, $emptyset$, $#llfalse$, $"bv"."snd"$) quad #lwithhiddeneq($Gamma_(r)$, $Gamma$, $Gamma'$)$, $#jplaceg($Gamma_(r)$, $#epopframe($Omega'_(3)$)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$) quad #jcompat($D$, $v_(m)$, $v_("dest")$) quad #jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma_(r)$)$)$, $emptyset$, $#llfalse$, $v_("dest")$)$, $#poverwritable($#econsanon($v_(m)$, $#epopframe($Omega'_(3)$)$)$, $v_("dest")$) quad #jenvwrite($#epopframe($Omega'_(3)$)$, $π_("dest")$, $v_(m)$, $Omega'_(5)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#ostate($#runit$, $Gamma_(r)$, $#epushanon($Omega'_(5)$, $v_("dest")$)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-Call-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall tau in tau s, #pwellformed($D$, $#tobc($Delta$)$, $tau$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double alpha s_(i) = #tsubst($sigma$, $alpha$)$, $forall j, forall a, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = #tsubst($sigma$, $a$) quad Omega s \(0\) = Omega$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \(k\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type($D$, $Delta$, $#lxctximplicit($Gamma$)$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma$, $alpha s$, $tau s$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($#lfreezeall($Gamma$)$)$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $o$) quad #oisabort($o$) or #oisoutoffuel($o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $o$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $0$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#ooutoffuel$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-CallPtr-Body-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma_(0)$, $Omega_(r)$) quad #jevalop($D$, $Delta$, $Gamma_(0)$, $Omega_(r)$, $"op"$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $Omega s \(1\)$) quad #jlftlive($#lxctximplicit($Gamma_(0)$)$, $gamma$)$, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double #jlftlive($#lxctximplicit($Gamma_(0)$)$, $#tsubst($sigma$, $alpha$)$)$, $forall j, forall a, forall tau, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = tau arrow.r.double #tsubst($sigma$, $a$) = #preplacedead($#lxctximplicit($Gamma_(0)$)$, $gamma$, $tau$)$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma_(0)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 2)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type($D$, $Delta$, $#lxctximplicit($Gamma_(0)$)$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $forall a in f_(d)."typeVars", #pwellformed($D$, $#tobc($Delta$)$, $#tsubst($sigma$, $a$)$) quad forall c in f_(d)."lifetimeConstraints", #jlftle($#lxctximplicit($Gamma_(0)$)$, $#tsubst($sigma$, $c."shorter"$)$, $#tsubst($sigma$, $c."longer"$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma_(0)$, $#kw("map")\(#tsubst($sigma$), f_(d)."lifetimes"\)$, $#kw("map")\(#tsubst($sigma$), f_(d)."typeVars"\)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($#lfreezeall($Gamma_(0)$)$)$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma_(0)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $#ostate($#rreturn$, $Gamma'$, $Omega'_(1)$)$) quad #jlftctxle($#tobc($Gamma'$)$, $#tobc($#lfreezeall($Gamma_(0)$)$)$)$, $#jplaceg($Gamma'$, $Omega'_(1)$, $#xout$, $#kmut$, $v_(o)$, $π_(o)$) quad #jsubv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma'$)$)$, $emptyset$, $#loansOf($Omega'_(1)$)$, $v_(o)$, $v_("out")$) quad #jenvwrite($Omega'_(1)$, $π_(o)$, $v_("out")$, $Omega'_(2)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(2)$)$), #poverwritable($Omega'_(2)$, $"bv"."snd"$) quad #jevalop($D$, $Delta$, $Gamma'$, $Omega'_(2)$, $#omove($#xout$)$, $v_(m)$, $Omega'_(3)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(3)$)$), #jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma'$)$)$, $emptyset$, $#llfalse$, $"bv"."snd"$) quad #lwithhiddeneq($Gamma_(r)$, $Gamma_(0)$, $Gamma'$)$, $#jplaceg($Gamma_(r)$, $#epopframe($Omega'_(3)$)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$) quad #jcompat($D$, $v_(m)$, $v_("dest")$) quad #jforgetv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma_(r)$)$)$, $emptyset$, $#llfalse$, $v_("dest")$)$, $#poverwritable($#econsanon($v_(m)$, $#epopframe($Omega'_(3)$)$)$, $v_("dest")$) quad #jenvwrite($#epopframe($Omega'_(3)$)$, $π_("dest")$, $v_(m)$, $Omega'_(5)$)$, $#jreorg($D$, $Delta$, $Gamma_(r)$, $#epushanon($Omega'_(5)$, $v_("dest")$)$, $Gamma''$, $Omega''$) quad #tobc($Gamma''$) = #tobc($Gamma$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#ostate($#runit$, $Gamma''$, $Omega''$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma_(0)$, $Omega_(r)$) quad #jevalop($D$, $Delta$, $Gamma_(0)$, $Omega_(r)$, $"op"$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $Omega s \(1\)$) quad #jlftlive($#lxctximplicit($Gamma_(0)$)$, $gamma$)$, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double #jlftlive($#lxctximplicit($Gamma_(0)$)$, $#tsubst($sigma$, $alpha$)$)$, $forall j, forall a, forall tau, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = tau arrow.r.double #tsubst($sigma$, $a$) = #preplacedead($#lxctximplicit($Gamma_(0)$)$, $gamma$, $tau$)$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma_(0)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 2)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type($D$, $Delta$, $#lxctximplicit($Gamma_(0)$)$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $forall a in f_(d)."typeVars", #pwellformed($D$, $#tobc($Delta$)$, $#tsubst($sigma$, $a$)$) quad forall c in f_(d)."lifetimeConstraints", #jlftle($#lxctximplicit($Gamma_(0)$)$, $#tsubst($sigma$, $c."shorter"$)$, $#tsubst($sigma$, $c."longer"$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma_(0)$, $#kw("map")\(#tsubst($sigma$), f_(d)."lifetimes"\)$, $#kw("map")\(#tsubst($sigma$), f_(d)."typeVars"\)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($#lfreezeall($Gamma_(0)$)$)$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma_(0)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $o$) quad #oisabort($o$) or #oisoutoffuel($o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $o$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Switch-Symbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"branches"."dom" = #fsetinsert($#lvbool($#lltrue$)$, $#fsetsingleton($#lvbool($#llfalse$)$)$) quad "branches"_(#lvbool($#lltrue$)) = b_("true") quad "branches"_(#lvbool($#llfalse$)) = b_("false") quad #jplaceg($#lxctximplicit($Gamma$)$, $#tobc($Omega$)$, $p$, $#kimmut$, $#tsymb($s$, $#tbool$)$, $π_("BC")$)$, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $π$) quad #punghost($w$) = #avlit($q$, $("transparent", #lvbool($c$))$) quad #jexpand($s$, $c$, $Omega$, $Omega_(c)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega_(c)$, $n$, $#kw("if") thin c thin #kw("then") thin b_("true") thin #kw("else") thin b_("false")$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $emptyset$)$, $o$)$,
    ) $)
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
      name: [NoLifetimeFor-Literal],
      $$,
      $#pnolft($Gamma$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [NoLifetimeFor-Var],
      $$,
      $#pnolft($Gamma$, $#tvar($a$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [NoLifetimeFor-Tuple],
      $forall i < #kw("len")\(tau s\), #pnolft($Gamma$, $tau s_(i)$)$,
      $#pnolft($Gamma$, $#ttuple($tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [NoLifetimeFor-Box],
      $#pnolft($Gamma$, $tau$)$,
      $#pnolft($Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [NoLifetimeFor-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$)$, $#pnolft($Gamma$, $tau_(p)$)$, $#pnolft($Gamma$, $tau_(c)$)$),
      $#pnolft($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [NoLifetimeFor-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$)$, $#pnolft($Gamma$, $tau$)$),
      $#pnolft($Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [NoLifetimeFor-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$) quad #plftvalid($Gamma$, $beta^?$) quad #pnolft($Gamma$, $tau_(p)$)$, $#pnolft($Gamma$, $tau_(f)$)$),
      $#pnolft($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [NoLifetimeFor-MutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$)$, $#pnolft($Gamma$, $tau$)$),
      $#pnolft($Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [NoLifetimeFor-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$)$, $#pnolft($Gamma$, $tau$)$),
      $#pnolft($Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [NoLifetimeFor-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plftvalid($Gamma$, $alpha^?$) quad #plftvalid($Gamma$, $beta^?$) quad #pnolft($Gamma$, $tau_(p)$)$, $#pnolft($Gamma$, $tau_(c)$) quad #pnolft($Gamma$, $tau_(f)$)$),
      $#pnolft($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [NoLifetimeFor-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $forall i < #kw("len")\(#ov($alpha^?$)\), #plftvalid($Gamma$, $#ov($alpha^?$)_(i)$)$, $forall j < #kw("len")\(tau s\), #pnolft($Gamma$, $tau s_(j)$)$),
      $#pnolft($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [NoLifetimeFor-Cons],
      $forall k < #kw("len")\(upsilon s\), #pnolft($Gamma$, $upsilon s_(k)$)$,
      $#pnolft($Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [NoLifetimeFor-Bottom],
      $$,
      $#pnolft($Gamma$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [NoLifetimeFor-Symbolic],
      $$,
      $#pnolft($Gamma$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [NoLifetimeFor-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pnolft($Gamma$, $tau_(0)$)$, $#pnolft($Gamma$, $tau_(1)$)$),
      $#pnolft($Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [NoLifetimeFor-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$) quad #jallvalid($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #pnolft($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#pnolft($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
      $#pnolft($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $)
],
  caption: [BC types without lifetimes for the ended lifetimes],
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
      $#jend($D$, $Gamma$, $#avlit($q$, $l$)$, $#avlit($q$, $l$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Var],
      $#jend($D$, $Gamma$, $v_("inner")$, $v'_("inner")$)$,
      $#jend($D$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#avvar($"name"$, $v'_("inner")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-MutLoan],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jend($D$, $Gamma$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau s$)$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicMutLoan],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jend($D$, $Gamma$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau s$)$, $#avcml($"vis"$, $ell$, $#plftvalidset($#lxctximplicit($Gamma$)$, $Α_(c)$)$, $alpha^?$, $tau'_(f)$, $tau s'$)$)$,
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
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(0)$, $tau'_(0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $alpha_(0)$, $tau'_(0)$, $alpha^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(0)$, $tau'_(0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$, $#avdsb($alpha^?$, $tau'_(0)$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [EndValue-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f,0)$, $tau'_(f,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$)$),
      $#jend($D$, $Gamma$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(p)$, $tau s'$, $beta_(0)$, $beta^?$, $tau'_(f,0)$, $tau'_(f)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-ActivatedReservedBorrow],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #jend($D$, $Gamma$, $v_(b)$, $v'_(b)$)$,
      $#jend($D$, $Gamma$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $#avarb($alpha^?$, $tau'_(p)$, $beta^?$, $tau'_(f)$, $v'_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f,0)$, $tau'_(f,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$)$),
      $#jend($D$, $Gamma$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#avcrb($ell$, $#plftvalidset($#lxctximplicit($Gamma$)$, $Α_(c)$)$, $beta_(0)$, $beta^?$, $tau'_(f,0)$, $tau'_(f)$, $tau'_(p)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [EndValue-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $v_(c)$, $v'_(c)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($D$, $Gamma$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau'_(p)$, $v'_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau'_(f)$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-ActivatedReservedLoan],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(c)$, $tau'_(c)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #jend($D$, $Gamma$, $v_(l)$, $v'_(l)$)$,
      $#jend($D$, $Gamma$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$, $#avarl($alpha^?$, $tau'_(p)$, $tau'_(c)$, $beta^?$, $tau'_(f)$, $v'_(l)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-Ghost],
      $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#avgh($v_(0)$, $eta s$)$, $#avgh($v'_(0)$, $eta s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$, $#jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$),
      $#jend($D$, $Gamma$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $#avcrl($"vis"$, $ell$, $#plftvalidset($#lxctximplicit($Gamma$)$, $Α_(c)$)$, $beta_(0)$, $beta$, $tau'_(f)$, $tau s'$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-Box],
      $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$)$,
      $#jend($D$, $Gamma$, $#tbox($v_(0)$)$, $#tbox($v'_(0)$)$)$,
    ) $,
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
    $ #nrule(
      name: [EndValue-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jend($D$, $Gamma$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jend($D$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p,0)$, $tau'_(p,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$,
      $#jend($D$, $Gamma$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau'_(p,0)$, $tau'_(p)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-DeadMutBorrow],
      $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p,0)$, $tau'_(p,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(c,0)$, $tau'_(c,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(c)$, $tau'_(c)$)$,
      $#jend($D$, $Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $#avdmb($alpha^?$, $tau'_(p,0)$, $tau'_(p)$, $tau'_(c,0)$, $tau'_(c)$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicMutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p,0)$, $tau'_(p,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(c,0)$, $tau'_(c,0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(c)$, $tau'_(c)$)$, $#jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$),
      $#jend($D$, $Gamma$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#avcmb($ell$, $#plftvalidset($#lxctximplicit($Gamma$)$, $Α_(c)$)$, $alpha^?$, $tau'_(p,0)$, $tau'_(p)$, $tau'_(c,0)$, $tau'_(c)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($D$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau s$)$, $#avvml($alpha_(0)$, $alpha$, $v'_(0)$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\) quad forall i < #kw("len")\(#ov($alpha^?$)\), #ov($alpha'^?$)_(i) = #pendc($#lxctximplicit($Gamma$)$, $#ov($alpha^?$)_(i)$)$, $#kw("len")\(tau s\) = #kw("len")\(rho s\) quad forall j < #kw("len")\(tau s\), #jend($D$, $#lxctximplicit($Gamma$)$, $tau s_(j)$, $rho s_(j)$)$, $#kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\) quad forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#avadt($T$, $n$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$, $tau s$, $upsilon s$, $eta s$)$, $#avadt($T$, $n$, $#llfalse$, $(#psome($#ov($alpha'^?$)$))$, $rho s$, $upsilon s'$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(rho s\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $rho s_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#avadt($T$, $n$, $#lltrue$, $#pnone$, $tau s$, $upsilon s$, $eta s$)$, $#avadt($T$, $n$, $#lltrue$, $#pnone$, $rho s$, $upsilon s'$, $eta s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), tau s'_(j) = #tenddead($#lxctximplicit($Gamma$)$, $tau s_(j)$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_("fn")$, $tau'_("fn")$)$, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau_("fn",0)$, $tau'_("fn",0)$)$),
      $#jend($D$, $Gamma$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#avfnptr($f$, $tau s'$, $tau'_("fn")$, $tau'_("fn",0)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $v$, $v'$) quad #jend($D$, $#lxctximplicit($Gamma$)$, $tau_(i,0)$, $tau'_(i,0)$)$, $#jend($D$, $#lxctximplicit($Gamma$)$, $tau$, $tau'$)$),
      $#jend($D$, $Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'_(i,0)$, $tau'$)$)$,
    ) $,
  )
],
  caption: [LLBCα lifetime-ending rules],
)

#v(2em)

#figure(
[
  #align(center, $ #nrule(
      name: [EnlargeCyclicSets-Mutable],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_(s)$)$) quad Α_(c) <= Α'_(c)$, $forall gamma^? in Α'_(c), #plftvalid($#lxctximplicit($Gamma$)$, $gamma^?$) quad #jenvwrite($Omega$, $π_(b)$, $#avcmb($ell$, $Α'_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#avcml($"vis"$, $ell$, $Α'_(c)$, $alpha^?$, $tau_(f)$, $tau_(s)$)$, $Omega'$)$),
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EnlargeCyclicSets-Reserved],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau_(s)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau'_(s)$)$)$, $Α_(c) <= Α'_(c) quad forall gamma^? in Α'_(c), #plftvalid($#lxctximplicit($Gamma$)$, $gamma^?$)$, $#jenvwrite($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α'_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau_(s)$, $v_(c)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(b)$, $#avcrb($ell$, $Α'_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau'_(s)$)$, $Omega'$)$),
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $)
],
  caption: [LLBCα rules for enlarging cyclic sets (without reflexivity and transitivity)],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Equiv],
      $#jlftctxle($Gamma$, $Gamma'$) quad #jlftctxle($Gamma'$, $Gamma$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#pfresh($#lxctximplicit($Gamma$)$, $alpha$) quad alpha in.not #plftsnl($Omega$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddlive($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($#tobc($Gamma$)$, $alpha$) quad #jlftlive($#tobc($Gamma$)$, $beta$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddHiddenConstraint],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($#tobc($Gamma$)$, $lambda$) quad eta in #lhidden($Gamma$)$, $#phcvalid($#laddconstraint($Gamma$, $#lconstr($lambda$, $eta$)$)$, $Omega$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($lambda$, $eta$)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CollapseLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma \(alpha\) = beta quad #jlftEq($#lxctximplicit($Gamma$)$, $alpha$, $beta$)$, $alpha in.not #lxctximplicit($Gamma$)."frozen"$, $forall alpha', alpha' != alpha arrow.r.double sigma \(alpha'\) = alpha'$, $#lsubsteq($sigma$, $Gamma$, $Gamma'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $#lsubst($sigma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma : #kw("Lifetime") arrow #kw("Lifetime") quad #kw("injective") thin sigma$, $forall alpha in #lxctximplicit($Gamma$)."frozen", sigma \(alpha\) = alpha quad #lsubsteq($sigma$, $Gamma$, $Gamma'$)$, $#lsubst($sigma$, $Omega$) = Omega'$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-RenameHidden],
      grid(columns: 1, align: center, row-gutter: 0.5em, $eta in #lhidden($Gamma$) or #pfresh($#lxctximplicit($Gamma$)$, $eta$)$, $eta' in.not #fsetunion($#plfts($Gamma$)$, $#plfts($Omega$)$) quad sigma = #lswap($eta$, $eta'$)$, $#lsubsteq($sigma$, $Gamma$, $Gamma'$) quad #lsubstnl($sigma$, $Omega$) = Omega'$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-UnwrapGhost],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avgh($v$, $eta s$)$) quad {eta s} inter #plftsnl($#tobc($v$)$) = emptyset$, $#jenvwrite($Omega$, $π$, $v$, $Omega'$) quad #pghostunused($D$, $Delta$, $Omega$, $π$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Omega$, $Omega'$) quad #jallvalid($#lxctximplicit($Gamma$)$, $Omega'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Reorg-Subtype-Exists],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Α subset.eq #tobc($Gamma$)."live" quad Α inter #lxctximplicit($Gamma$)."frozen" = emptyset$, $forall c in #tobc($Gamma$)."constraints", c."shorter" != c."longer" arrow.r.double c."shorter" in.not Α and c."longer" in.not Α quad Β subset.eq #lhidden($Gamma$)$, $C subset.eq {c | exists lambda, lambda in #tobc($Gamma$)."live" without Α and (exists beta, beta in Β and c = #lconstr($lambda$, $beta$))}$, $C_(H) subset.eq {c | exists lambda, lambda in #tobc($Gamma$)."live" without Α and (exists eta, eta in #lhidden($Gamma$) without Β and c = #lconstr($lambda$, $eta$))}$, $#jrehide($#fsetunion($Α$, $Β$)$, $Omega$, $Omega_(1)$) quad Gamma_(1) = #lxtriple($#lextendc($Gamma$, $#fsetunion($C$, $C_(H)$)$)$, $#fsetunion($Α$, $Β$)$, $emptyset$) quad #jsubenv($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $Omega'$)$, $#llctxrecord($Gamma''$, $#lxctximplicit($Gamma$)."live"$, $#lxctximplicit($Gamma$)."frozen"$, $#fsetunion($#fsetunion(${c in #lxctximplicit($Gamma$)."constraints" | c."longer" in.not Β and (c."shorter" = c."longer" arrow.r.double c."shorter" in.not Α)}$, $C$)$, $C_(H)$)$, $#fsetunion($#lhidden($Gamma$) without Β$, $Α$)$)$, $forall c in #lxctximplicit($Gamma$)."constraints", c."longer" in Β arrow.r.double #jlftle($#lxctximplicit($Gamma''$)$, $c."shorter"$, $c."longer"$) quad #jallvalid($#lxctximplicit($Gamma''$)$, $Omega'$) quad #phiddenwf($D$, $Gamma''$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma''$, $Omega'$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-EnlargeCyclicSets],
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendablelifetimectx($#lxctximplicit($Gamma$)$, $Α$) quad Α inter #lhidden($Gamma$) = emptyset$, $#pendabledyingenv($D$, $Delta$, $#lkillset($Gamma$, $Α$)$, $Omega$) quad #jreorgend($D$, $Delta$, $#lkillset($Gamma$, $Α$)$, $Omega$, $Omega_(e)$)$, $#pnolft($#lkillset($Gamma$, $Α$)$, $Omega_(e)$) quad #pclosedcycles($Omega_(e)$)$, $#jend($D$, $#lkillset($Gamma$, $Α$)$, $Omega_(e)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#lkillset($Gamma$, $Α$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshSymbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $s in.not #symbof($Omega$)$, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#avlit($q$, $v_("lit")$)$, $π$)$, $q = #pnone or (exists s_(0), q = #psome($(s_(0), #llfalse)$))$, $#jenvwrite($Omega$, $π$, $#avlit($#psome($(s, #lltrue)$)$, $v_("lit")$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddIfThenElse-True],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $π$)$, $#punghost($w$) = #avlit($#psome($(s, "vis")$)$, $("transparent", #lvbool($#lltrue$))$)$, $#jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $π'$) quad #jcompat($D$, $#tobc($v$)$, $tau'$)$, $#jallvalid($#lxctximplicit($Gamma$)$, $tau'$) quad #pwellformed($D$, $#tobc($Delta$)$, $tau'$)$, $#jenvwrite($Omega$, $π'$, $#avite($s$, $#lltrue$, $v$, $tau'$, $tau'$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddIfThenElse-False],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $π$)$, $#punghost($w$) = #avlit($#psome($(s, "vis")$)$, $("transparent", #lvbool($#llfalse$))$)$, $#jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $π'$) quad #jcompat($D$, $#tobc($v$)$, $tau'$)$, $#jallvalid($#lxctximplicit($Gamma$)$, $tau'$) quad #pwellformed($D$, $#tobc($Delta$)$, $tau'$)$, $#jenvwrite($Omega$, $π'$, $#avite($s$, $#llfalse$, $v$, $tau'$, $tau'$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$)$, $#jenvwrite($Omega$, $π$, $#avdmb($emptyset$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $eta s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$)$, $#jenvwrite($Omega$, $π$, $#avdsb($emptyset$, $tau_(0)$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$)$, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jlftlive($#lxctximplicit($Gamma$)$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $emptyset$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avdsb($emptyset$, $tau_(0)$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsl($"vis"$, $ell$, $alpha^?$, $v$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avsl($"vis"$, $ell$, $emptyset$, $v$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$)$, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jlftlive($#lxctximplicit($Gamma$)$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avmb($ell$, $alpha_(0)$, $emptyset$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-MutableBorrow-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avml($"vis"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)$, $tau_(f)$, $tau s$)$) quad #pdisjoint($π_(b)$, $π_(l)$)$, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha_(0)$) quad #jlftlive($#lxctximplicit($Gamma$)$, $alpha_(l)$) and alpha'_(l)^? = #psome($alpha_(l)$) or #jlftdead($#lxctximplicit($Gamma$)$, $alpha_(l)$) and alpha'_(l)^? = emptyset$, $#jenvwrite($Omega$, $π_(b)$, $#avdmb($emptyset$, $tau_(p,0)$, $tau_(p)$, $#psharedcore($D$, $v_(c)$)$, $#tobc($v_(c)$)$, $#phiddenof($v_(c)$)$)$, $Omega_(1)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Α_(l)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#kw("if") thin "vis"_(l) thin #kw("then") thin (#avfml($alpha'_(l)^?$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avvml($alpha_(0)$, $alpha$, $v$, $tau_(f)$, $tau s$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha_(0)$)$, $#jlftlive($#lxctximplicit($Gamma$)$, $alpha$) and alpha'^? = #psome($alpha$) or #jlftdead($#lxctximplicit($Gamma$)$, $alpha$) and alpha'^? = emptyset quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Α_(l)$, $#loansOf($Omega$)$, $v$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega$, $π_(l)$, $#avfml($alpha'^?$, $v_(f)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-FakeMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avfml($alpha^?$, $v$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avfml($emptyset$, $v$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$, $#jenvwrite($Omega$, $π$, $#avcmb($ell$, $Α_(c)$, $emptyset$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau s$)$)$, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avcml($"vis"$, $ell$, $Α_(c)$, $emptyset$, $tau_(f)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-MutableBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b) plus.double (#pderef :: π_(l))$, $#avml($"vis"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)$, $tau_(f)$, $tau s$)$)$, $#jlftdead($#lxctximplicit($Gamma$)$, $alpha_(0)$) quad #jlftlive($#lxctximplicit($Gamma$)$, $alpha_(l)$) and alpha'_(l)^? = #psome($alpha_(l)$) or #jlftdead($#lxctximplicit($Gamma$)$, $alpha_(l)$) and alpha'_(l)^? = emptyset$, $#jwritety($v_(c)$, $π_(l)$, $#avcml($"vis"_(l)$, $ell$, $Α_(c)$, $alpha'_(l)^?$, $tau_(f)$, $tau s$)$, $v'_(c)$)$, $#jenvwrite($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $emptyset$, $tau_(p,0)$, $tau_(p)$, $#psharedcore($D$, $v_(c)$)$, $#tobc($v'_(c)$)$, $v'_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avcml($"vis"_(l)$, $ell$, $Α_(c)$, $alpha_(l)^?$, $tau_(f)$, $tau s$)$)$, $#pdisjoint($π_(b)$, $π_(l)$) quad #jenvwrite($Omega$, $π_(b)$, $#avdmb($emptyset$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $#phiddenof($v_(c)$)$)$, $Omega_(1)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Α_(l)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#kw("if") thin "vis"_(l) thin #kw("then") thin (#avfml($alpha_(l)^?$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $beta^?$) quad #jlftlive($#lxctximplicit($Gamma$)$, $beta_(0)$)$, $#jenvwrite($Omega$, $π$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $emptyset$, $tau_(f,0)$, $tau_(f)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Activate],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avrl($"res"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)^?$, $tau_(p,l)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta_(l)^?$, $tau_(f,l)$, $tau_(s,l)$)$)$, $#jenvread($Omega$, $π_(b)$, $#avrb($"res"_(b)$, $ell$, $alpha_(0)$, $alpha_(b)$, $tau_(p,b)$, $tau_(s,b)$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha_(0)$) quad #pdisjoint($π_(l)$, $π_(b)$)$, $#jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(b)$, $π_(b)$)$, $#psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta_(0)$, $Α_(b)$)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(p,b) :: tau_(s,b)$, $v_(p)$)$, $v_(b) = #avmb($ell$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$, $v_(p)$)$, $v'_(b) = #kw("if") thin "res"_(b) thin #kw("then") thin (#avarb($alpha_(b)$, $#platest($tau_(p,b)$, $tau_(s,b)$)$, $beta_(b)^?$, $tau_(f,b)$, $v_(b)$)) thin #kw("else") thin v_(b)$, $beta'_(l) = #ogetd($beta_(l)^?$, $beta_(0)$) quad "vis"' = (#bandalso($"vis"$, $#oissome($beta_(l)^?$)$)) quad v_(l) = #avml($"vis"'$, $ell$, $beta_(0)$, $beta'_(l)$, $tau_(f,l)$, $tau_(s,l)$)$, $v'_(l) = #kw("if") thin #bandalso($"vis"$, $#oisnone($beta_(l)^?$)$) thin #kw("then") thin (#avfml($emptyset$, $v_(l)$)) thin #kw("else") thin v_(l)$, $& v''_(l) = #kw("if") thin "res"_(l) \
  & quad #kw("then") (#avarl($alpha_(l)^?$, $tau_(p,l)$, $#tobc($v_(c)$)$, $beta_(l)^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_(l)$, $#phiddenof($v_(c)$)$)) \
  & quad #kw("else") (#avgh($v'_(l)$, $#phiddenof($v_(c)$)$))$, $#jenvwrite($Omega$, $π_(l)$, $v''_(l)$, $Omega_(1)$) quad #jenvwrite($Omega_(1)$, $π_(b)$, $v'_(b)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avrl($"res"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)^?$, $tau_(p,l)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta_(l)^?$, $tau_(f,l)$, $tau_(s,l)$)$)$, $#jreadty($v_(c)$, $Pi_(b)$, $#avrb($"res"_(b)$, $ell$, $alpha_(0)$, $alpha_(b)$, $tau_(p,b)$, $tau_(s,b)$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha_(0)$)$, $v_(b) = #avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$, $tau_(p,b)$, $tau_(s,b)$)$, $v'_(b) = #kw("if") thin "res"_(b) thin #kw("then") thin (#avarb($alpha_(b)$, $#platest($tau_(p,b)$, $tau_(s,b)$)$, $beta_(b)^?$, $tau_(f,b)$, $v_(b)$)) thin #kw("else") thin v_(b)$, $#jwritety($v_(c)$, $Pi_(b)$, $v'_(b)$, $v'_(c)$) quad beta'_(l) = #ogetd($beta_(l)^?$, $beta_(0)$) quad "vis"' = (#bandalso($"vis"$, $#oissome($beta_(l)^?$)$))$, $v_(l) = #avcrl($"vis"'$, $ell$, $Α_(c)$, $beta_(0)$, $beta'_(l)$, $tau_(f,l)$, $tau_(s,l)$, $v'_(c)$)$, $v'_(l) = #kw("if") thin #bandalso($"vis"$, $#oisnone($beta_(l)^?$)$) thin #kw("then") thin (#avfml($emptyset$, $v_(l)$)) thin #kw("else") thin v_(l)$, $& v''_(l) = #kw("if") thin "res"_(l) \
  & quad #kw("then") (#avarl($alpha_(l)^?$, $tau_(p,l)$, $#tobc($v'_(c)$)$, $beta_(l)^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_(l)$, $#phiddenof($v_(c)$)$)) \
  & quad #kw("else") v'_(l)$, $#jenvwrite($Omega$, $π_(l)$, $v''_(l)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$)$)$, $#pdisjoint($π_(l)$, $π_(b)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(b)$, $π_(b)$)$, $#psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta_(0)$, $Α_(b)$)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(p) :: tau s'$, $v_(p)$)$, $#jenvwrite($Omega$, $π_(l)$, $#avgh($#avml($"vis"$, $ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$)$, $#phiddenof($v_(c)$)$)$, $Omega_(1)$) quad #jenvwrite($Omega_(1)$, $π_(b)$, $#avmb($ell$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $v_(p)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow-MutableReturn],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta_(l)$, $tau_(f)$, $tau s$, $v_(c)$)$)$, $#jreadty($v_(c)$, $Pi_(b)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $beta_(0)$)$, $#jwritety($v_(c)$, $Pi_(b)$, $#avdmb($emptyset$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $#platest($tau_(p)$, $tau s'$)$, $#nil$)$, $v'_(c)$)$, $#psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $#plftfilter($#lxctximplicit($Gamma$)$, $beta_(0)$, $Α_(c)$)$, $#loansOf($Omega$)$, $v'_(c)$, $tau_(p) :: tau s'$, $v_(p)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $#lxext($#lxctximplicit($Gamma$)$)$, $Α_(l)$, $#loansOf($Omega$)$, $v_(p)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega$, $π_(l)$, $#kw("if") thin "vis" thin #kw("then") thin (#avfml($#pendc($#lxctximplicit($Gamma$)$, $beta_(l)$)$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$)$, $#jlftdead($#lxctximplicit($Gamma$)$, $beta^?$) quad #jlftlive($#lxctximplicit($Gamma$)$, $beta_(0)$)$, $#jenvwrite($Omega$, $π$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $emptyset$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ActivatedReservedBorrow],
      $#jenvread($Omega$, $π$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$) quad #jenvwrite($Omega$, $π$, $#avarb($#pendc($#lxctximplicit($Gamma$)$, $alpha^?$)$, $tau_(p)$, $#pendc($#lxctximplicit($Gamma$)$, $beta^?$)$, $tau_(f)$, $v_(b)$)$, $Omega'$)$,
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ReservedLoan-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$) quad #jlftdead($#lxctximplicit($Gamma$)$, $alpha^?$) quad #jlftlive($#lxctximplicit($Gamma$)$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avrl($"res"$, $ell$, $alpha_(0)$, $emptyset$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ActivatedReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$, $eta s$)$)$, $#jenvwrite($Omega$, $π$, $#avarl($#pendc($#lxctximplicit($Gamma$)$, $alpha^?$)$, $tau_(p)$, $tau_(c)$, $#pendc($#lxctximplicit($Gamma$)$, $beta^?$)$, $tau_(f)$, $v_(l)$, $eta s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-EnlargeCyclicSets],
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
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
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #jcompat($D$, $v$, $tau$) &::= exists tau', #llbcHasLayout($D$, $v$, $tau'$) and #jcompat($D$, $tau'$, $tau$) $,
  )
],
  caption: [PL value compatibility],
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
      $#plHeapLookup($H$, $"id"_("block")$) = #plBlockValue($v$) quad #jreadty($v$, $Pi$, $w$)$,
      $#jenvread($H$, $#tpath($"id"_("block")$, $Pi$)$, $w$)$,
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
      $#plHeapLookup($H$, $"id"_("block")$) = #plBlockValue($v$) quad #plWrite($D$, $v$, $Pi$, $w$, $v'$)$,
      $#plWrite($D$, $H$, $#tpath($"id"_("block")$, $Pi$)$, $w$, $#plHeapUpdate($H$, $"id"_("block")$, $#plBlockValue($v'$)$)$)$,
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
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #jenvread($S$, $π$, $v$) &::= #jenvread($S."heap"$, $π$, $v$) $,
  )
],
  caption: [PL state reads],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ #plWrite($D$, $S$, $π$, $v$, $S'$) &::= #plWrite($D$, $S."heap"$, $π$, $v$, $S'."heap"$) and S'."env" = S."env" $,
  )
],
  caption: [PL state writes],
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plLookup($S."env"$, $p."var"$) = "id"_("block") quad #jenvread($S$, $#tpath($"id"_("block")$, $#nil$)$, $v$)$, $#plPlaceVal($D$, $S$, $#tpath($"id"_("block")$, $#nil$)$, $v$, $p."elems"$, $w$, $π$)$),
      $#plPlace($D$, $S$, $p$, $w$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#plPlaceVal($D$, $S$, $π$, $v$, $#nil$, $v$, $π$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($S$, $π_(b)$, $v_(b)$) quad #plIsPointerOf($D$, $tau$, $tau'$)$, $#jcompat($D$, $v_(b)$, $tau'$) quad #plPlaceVal($D$, $S$, $π_(b)$, $v_(b)$, $Q$, $w$, $π'$)$),
      $#plPlaceVal($D$, $S$, $π$, $(#plPtr($π_(b)$, $tau$))$, $#pderef :: Q$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(i) = v_(i)$, $#plPlaceVal($D$, $S$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $w$, $π'$)$),
      $#plPlaceVal($D$, $S$, $π$, $#ttuple($"vs"$)$, $#pfield($i$) :: Q$, $w$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vs"_(i) = v_(i)$, $#plPlaceVal($D$, $S$, $π plus.double [#pfield($i$)]$, $v_(i)$, $Q$, $w$, $π'$)$),
      $#plPlaceVal($D$, $S$, $π$, $(#plAdt($T$, $n$, $tau s$, $"vs"$))$, $#pfield($i$) :: Q$, $w$, $π'$)$,
    ) $,
  )
],
  caption: [PL place evaluation rules],
)

#v(2em)

#figure(
[
  #grid(columns: 1, align: left, row-gutter: 0.6em,
    $ & #plIsPointerOf($D$, $tau_("ptr")$, $tau$) ::= \
  & quad (exists alpha^?, exists tau_(p), #jcompat($D$, $tau_("ptr")$, $#tmutb($alpha^?$, $tau_(p)$, $tau$)$)) \
  & quad or (exists alpha^?, #jcompat($D$, $tau_("ptr")$, $#tshrb($alpha^?$, $tau$)$)) \
  & quad or (exists alpha^?, exists beta^?, exists tau_(f), #jcompat($D$, $tau_("ptr")$, $#tresb($alpha^?$, $tau$, $beta^?$, $tau_(f)$)$)) \
  & quad or #jcompat($D$, $tau_("ptr")$, $#tbox($tau$)$) $,
  )
],
  caption: [PL pointer types],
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
      $#plPlace($D$, $S$, $p$, $v$, $π$)$,
      $#plEvalOp($D$, $S$, $#omove($p$)$, $v$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#plPlace($D$, $S$, $p$, $v$, $π$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(alpha s\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(T_(d)."typeVars"\)$, $#kw("len")\("ops"\) = #kw("len")\("vs"\) quad #kw("len")\("vs"\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad forall k < #kw("len")\("ops"\), #plEvalOp($D$, $S$, $"ops"_(k)$, $"vs"_(k)$)$, $#dfieldtypes($T_(d)$, $n$, $alpha s$, $tau s$, $#dexistsargs($T_(d)$, $n$, $emptyset$)$) = tau f$, $forall k < #kw("len")\("vs"\), k < #kw("len")\(tau f\) arrow.r.double #jcompat($D$, $"vs"_(k)$, $tau f_(k)$)$),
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
      $#plPlace($D$, $S$, $p$, $v_(p)$, $π$) quad #llbcHasLayout($D$, $v_(p)$, $tau_(p)$)$,
      $#plEvalRv($D$, $S$, $#rmutbrw($p$)$, $#plPtr($π$, $#tmutb($emptyset$, $tau_(p)$, $tau_(p)$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow],
      $#plPlace($D$, $S$, $p$, $v_(p)$, $π$) quad #llbcHasLayout($D$, $v_(p)$, $tau_(p)$)$,
      $#plEvalRv($D$, $S$, $#rshrbrw($p$)$, $#plPtr($π$, $#tshrb($emptyset$, $tau_(p)$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-ReservedBorrow],
      $#plPlace($D$, $S$, $p$, $v_(p)$, $π$) quad #llbcHasLayout($D$, $v_(p)$, $tau_(p)$)$,
      $#plEvalRv($D$, $S$, $#erbrw($p$)$, $#plPtr($π$, $#tmutb($emptyset$, $tau_(p)$, $tau_(p)$)$)$, $S$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-New],
      $#plEvalOp($D$, $S$, $"op"$, $v_("op")$) quad "id"_("block") in.not #plDom($S."heap"$) quad #llbcHasLayout($D$, $v_("op")$, $tau_("op")$)$,
      $#plEvalRv($D$, $S$, $#rnew($"op"$)$, $#plPtr($#tpath($"id"_("block")$, $#nil$)$, $#tbox($tau_("op")$)$)$, $#plState($#plHeapUpdate($S."heap"$, $"id"_("block")$, $#plBlockValue($v_("op")$)$)$, $S."env"$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-BoolNot],
      $#plEvalOp($D$, $S$, $"op"$, $#avlit($#lvbool($b$)$)$)$,
      $#plEvalRv($D$, $S$, $#runop($#uneg$, $"op"$)$, $#avlit($#lvboolneg($b$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Arith],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"_(0)$, $#avlit($#lvint($tau_("int")$, $n$)$)$)$, $#plEvalOp($D$, $S$, $"op"_(1)$, $#avlit($#lvint($tau_("int")$, $m$)$)$)$, $not (#lvarithabort($⊙_("arith")$, $tau_("int")$, $n$, $m$))$),
      $#plEvalRv($D$, $S$, $#rbinop($⊙_("arith")$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvarith($⊙_("arith")$, $tau_("int")$, $n$, $m$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Abort],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"_(0)$, $#avlit($#lvint($tau_("int")$, $n$)$)$)$, $#plEvalOp($D$, $S$, $"op"_(1)$, $#avlit($#lvint($tau_("int")$, $m$)$)$) quad #lvarithabort($⊙_("arith")$, $tau_("int")$, $n$, $m$)$),
      $#plEvalRvAbort($D$, $S$, $#rbinop($⊙_("arith")$, $"op"_(0)$, $"op"_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Cmp],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"_(0)$, $#avlit($#lvint($tau_("int")$, $n$)$)$)$, $#plEvalOp($D$, $S$, $"op"_(1)$, $#avlit($#lvint($tau_("int")$, $m$)$)$)$),
      $#plEvalRv($D$, $S$, $#rbinop($⊙_("cmp")$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvcmp($⊙_("cmp")$, $tau_("int")$, $n$, $m$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-BoolCmp],
      $#plEvalOp($D$, $S$, $"op"_(0)$, $#avlit($#lvbool($b$)$)$) quad #plEvalOp($D$, $S$, $"op"_(1)$, $#avlit($#lvbool($b'$)$)$)$,
      $#plEvalRv($D$, $S$, $#rbinop($⊙_("cmp")$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvcmpbool($⊙_("cmp")$, $b$, $b'$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(kappa s\) = #kw("len")\(f_(d)."lifetimes"\)$, $#kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$),
      $#plEvalRv($D$, $S$, $#efnptr($f$, $n$, $kappa s$, $tau s$)$, $#vfnptr($f$, $tau s$)$, $S$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalRv($D$, $S$, $"rv"$, $v_("rv")$, $S_(1)$) quad #plPlace($D$, $S_(1)$, $p$, $v_("dest")$, $π$)$, $#llbcValuesCompatible($D$, $v_("rv")$, $v_("dest")$)$, $#plWrite($D$, $S_(1)$, $π$, $v_("rv")$, $S_(2)$)$),
      $#plEvalStmt($D$, $S$, $n$, $#eassign($p$, $"rv"$)$, $#llbcState($#runit$, $S_(2)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Assign-Abort],
      $#plEvalRvAbort($D$, $S$, $"rv"$)$,
      $#plEvalStmt($D$, $S$, $n$, $#eassign($p$, $"rv"$)$, $#oabort$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Free],
      $#plPlace($D$, $S$, $p$, $#plPtr($#tpath($"id"_("block")$, $#nil$)$, $tau$)$, $π$) quad #plHeapLookup($S."heap"$, $"id"_("block")$) = #plBlockValue($v$) quad forall x, (#ebinding($x$, $"id"_("block")$)) in.not S."env"$,
      $#plEvalStmt($D$, $S$, $n$, $#efree($p$)$, $#llbcState($#runit$, $#plState($#plHeapUpdate($S."heap"$, $"id"_("block")$, $#plFreed$)$, $S."env"$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#plEvalStmt($D$, $S$, $n$, $#enop$, $#llbcState($#runit$, $S$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plPlace($D$, $S$, $p$, $#avlit($"lv"$)$, $π$) quad "branches"_("lv") = b_(i)$, $#plEvalStmt($D$, $S$, $n$, $b_(i)$, $o$)$),
      $#plEvalStmt($D$, $S$, $n$, $#eswitch($p$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plPlace($D$, $S$, $p$, $#avlit($"lv"$)$, $π$) quad "lv" in.not "branches"$, $#plEvalStmt($D$, $S$, $n$, $b_("other")$, $o$)$),
      $#plEvalStmt($D$, $S$, $n$, $#eswitch($p$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Match],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plPlace($D$, $S$, $p$, $#plAdt($T$, $c$, $tau s$, $"vs"$)$, $π$) quad "branches"_(c) = b_(l)$, $#plEvalStmt($D$, $S$, $n$, $b_(l)$, $o$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plCallInit($D$, $S$, $f$, $alpha s$, $tau s$, $"ops"$, $S_(e)$, $b$) quad #plEvalStmt($D$, $S_(e)$, $n'$, $b$, $#llbcState($#rreturn$, $S_(1)$)$) quad #plEvalOp($D$, $S_(1)$, $#omove($#xout$)$, $v_("out")$)$, $#plPopFrame($S_(1)$, $S_(2)$) quad #plPlace($D$, $S_(2)$, $p$, $v_("dest")$, $π$) quad #llbcValuesCompatible($D$, $v_("out")$, $v_("dest")$) quad #plWrite($D$, $S_(2)$, $π$, $v_("out")$, $S_(3)$)$),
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
    $ #nrule(
      name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#plEvalStmt($D$, $S$, $0$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-CallPtr-Body-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"$, $#vfnptr($f$, $tau s$)$) quad #dlookupeq($D$, $f$, $f_(d)$)$, $#plCallInit($D$, $S$, $f$, $#erased-args($f_(d)$)$, $tau s$, $"ops"$, $S_(e)$, $b$)$, $#plEvalStmt($D$, $S_(e)$, $n'$, $b$, $#llbcState($#rreturn$, $S_(1)$)$)$, $#plEvalOp($D$, $S_(1)$, $#omove($#xout$)$, $v_("out")$) quad #plPopFrame($S_(1)$, $S_(2)$)$, $#plPlace($D$, $S_(2)$, $p$, $v_("dest")$, $π$)$, $#llbcValuesCompatible($D$, $v_("out")$, $v_("dest")$)$, $#plWrite($D$, $S_(2)$, $π$, $v_("out")$, $S_(3)$)$),
      $#plEvalStmt($D$, $S$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#llbcState($#runit$, $S_(3)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"$, $#vfnptr($f$, $tau s$)$) quad #dlookupeq($D$, $f$, $f_(d)$)$, $#plCallInit($D$, $S$, $f$, $#erased-args($f_(d)$)$, $tau s$, $"ops"$, $S_(e)$, $b$)$, $#plEvalStmt($D$, $S_(e)$, $n'$, $b$, $o$) quad o = #oabort or o = #ooutoffuel$),
      $#plEvalStmt($D$, $S$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $o$)$,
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
      $#plAllocFrame($#plState($H$, $Omega$)$, $"vars"'$, $#plState($H'$, $Omega'$)$) quad "id"_("block") in.not #plDom($H'$)$,
      $#plAllocFrame($#plState($H$, $Omega$)$, $(x, v) :: "vars"'$, $#plState($#plHeapUpdate($H'$, $"id"_("block")$, $#plBlockValue($v$)$)$, $(#ebinding($x$, $"id"_("block")$)) :: Omega'$)$)$,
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
      $#plPopFrame($#plState($H$, $(#ebinding($x$, $"id"_("block")$)) :: Omega$)$, $#plState($#plHeapUpdate($H'$, $"id"_("block")$, $#plFreed$)$, $Omega'$)$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad f_(d)."inputs" = "inputs" quad f_(d)."locals" = "locals" quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\)$, $#kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\) quad #kw("len")\("ops"\) = #kw("len")\("vs"\) quad #kw("len")\("vs"\) = #kw("len")\("inputs"\)$, $forall k < #kw("len")\("ops"\), #plEvalOp($D$, $S$, $"ops"_(k)$, $"vs"_(k)$) quad sigma = #signatureSubst($f_(d)."lifetimes"$, $f_(d)."typeVars"$, $alpha s$, $tau s$)$, $forall k < #kw("len")\("vs"\), #jcompat($D$, $"vs"_(k)$, $#tsubst($sigma$, $"inputs"_(k)."snd"$)$)$, $"vars" = ((#xout, #vbot($#tsubst($sigma$, $f_(d)."output"$)$)) :: #kw("map")\((p |-> (p."fst"."fst", p."snd")), #kw("zip")\("inputs", "vs"\)\)) plus.double #kw("map")\((p |-> (p."fst", #vbot($#tsubst($sigma$, $p."snd"$)$))), "locals"\)$, $#plAllocFrame($S$, $#kw("reverse")\("vars"\)$, $S_(e)$) quad b = #tsubst($sigma$, $f_(d)."body"$)$),
      $#plCallInit($D$, $S$, $f$, $alpha s$, $tau s$, $"ops"$, $S_(e)$, $b$)$,
    ) $))
],
  caption: [PL call initialization],
)

#v(2em)

#figure(
[
  #align(center, $ #nrule(
      name: [Program-Init],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad f_(d)."lifetimes" = #nil quad f_(d)."typeVars" = #nil quad f_(d)."inputs" = [(x_("input"), #tlit($#tlit($#tu32$)$))] quad f_(d)."output" = #tlit($#tlit($#tu32$)$)$, $f_(d)."locals" = "locals" quad "vars" = (#xout, #vbot($#tlit($#tlit($#tu32$)$)$)) :: ((x_("input"), #avlit($#lvint($#tu32$, $v$)$)) :: #kw("map")\((p |-> (p."fst", #vbot($p."snd"$))), "locals"\))$, $#plAllocFrame($#plState($emptyset$, $#nil$)$, $#kw("reverse")\("vars"\)$, $S_(e)$) quad b = f_(d)."body"$),
      $#plProgramInit($D$, $f$, $v$, $S_(e)$, $b$)$,
    ) $)
],
  caption: [PL program initialization],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Program-Return],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plProgramInit($D$, $f$, $v$, $S_(e)$, $b$)$, $#plEvalStmt($D$, $S_(e)$, $n$, $b$, $#llbcState($#rreturn$, $S_(1)$)$)$, $#plEvalOp($D$, $S_(1)$, $#omove($#xout$)$, $#avlit($#lvint($#tu32$, $v'$)$)$)$),
      $#plEvalProgram($D$, $n$, $f$, $v$, $#plProgramValue($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Program-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plProgramInit($D$, $f$, $v$, $S_(e)$, $b$) quad #plEvalStmt($D$, $S_(e)$, $n$, $b$, $o$)$, $o = #oabort or o = #ooutoffuel$),
      $#plEvalProgram($D$, $n$, $f$, $v$, $#plProgramOutcome($o$)$)$,
    ) $,
  )
],
  caption: [PL program evaluation rules],
)
