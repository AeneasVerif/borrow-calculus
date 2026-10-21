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
    $ #nrule(
      name: [TyVar-Callable],
      $#tyvarconstraint($"name"$, $#tycapcallable$) in Delta."constraints"$,
      $#jtycallable($Delta$, $"name"$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\)$, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$)$, $n < #kw("len")\(T_(d)."constructors"\)$, $#dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $upsilon s_(k)$, $tau f_(k)$)$),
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
      name: [SharedSubtype-Refl],
      $$,
      $#jssubtype($D$, $Delta$, $Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Trans],
      $#jssubtype($D$, $Delta$, $Gamma$, $tau_(0)$, $tau_(1)$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau_(1)$, $tau_(2)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $tau_(0)$, $tau_(2)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Literal-Value],
      $$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau'_(p)$, $tau_(p)$)$, $#jssubtype($D$, $Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      $#jlftle($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftge($Gamma$, $beta^?$, $beta'^?$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau'_(f)$, $tau_(f)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Activate],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right],
      $$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$)$, $#jssubtype($D$, $Delta$, $Gamma$, $tau_(f)$, $tau'_(f)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tmutl($beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $#ov($alpha^?$)_(i)$, $#ov($alpha'^?$)_(i)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #vssubtype($D$, $Delta$, $Gamma$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jssubtype($D$, $Delta$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\) quad forall k < #kw("len")\(upsilon s\), #jssubtype($D$, $Delta$, $Gamma$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$) = tau f$, $#kw("len")\(tau f\) = #kw("len")\(upsilon s\) quad forall k < #kw("len")\(tau f\), #jssubtype($D$, $Delta$, $Gamma$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s'$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$, $#plfts($#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$)$)$, $#pclosed($#topen($beta s$, $C'$)$) quad #pclosed($#topen($beta s$, $C$)$) quad #lftsatisfies($#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $#topen($beta s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #jssubtype($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $#topen($beta s$, $tau s'_(k)$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#jssubtype($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $#topen($beta s$, $tau$)$, $#topen($beta s$, $tau'$)$)$),
      $#jssubtype($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#jssubtype($D$, $Delta$, $Gamma$, $#tlit($tau_("lit")$)$, $#tlit($tau'_("lit")$)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau'_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-IfThenElse],
      $#jssubtype($D$, $Delta$, $Gamma$, $tau_(0)$, $tau'_(0)$) quad #jssubtype($D$, $Delta$, $Gamma$, $tau_(1)$, $tau'_(1)$)$,
      $#jssubtype($D$, $Delta$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
  )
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
    $ #nrule(
      name: [Subtype-Literal-Value],
      $$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $tau_(c)$, $tau'_(c)$)$,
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftge($Gamma$, $beta^?$, $beta'^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Α$)$, $tau_(p)$, $tau'_(p)$)$, $#jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau'_(f)$, $tau_(f)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedBorrow-Activate],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedBorrow-Right],
      $$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$)$, $#jsubtype($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $tau_(c)$, $tau'_(c)$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_(f)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ReservedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tmutl($beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $#ov($alpha^?$)_(i)$, $#ov($alpha'^?$)_(i)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #vsubtype($D$, $Delta$, $Gamma$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\) quad forall k < #kw("len")\(upsilon s\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$) = tau f$, $#kw("len")\(tau f\) = #kw("len")\(upsilon s\) quad forall k < #kw("len")\(tau f\), #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s'$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad #pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$, $#plfts($#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$)$)$, $#pclosed($#topen($beta s$, $C'$)$) quad #pclosed($#topen($beta s$, $C$)$) quad #lftsatisfies($#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $#topen($beta s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #jsubtype($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $emptyset$, $#topen($beta s$, $tau s'_(k)$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#jsubtype($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $emptyset$, $#topen($beta s$, $tau$)$, $#topen($beta s$, $tau'$)$)$),
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tsymb($s$, $tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tlit($tau_("lit")$)$, $#tlit($tau'_("lit")$)$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau'_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-IfThenElse],
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau_(0)$, $tau'_(0)$) quad #jsubtype($D$, $Delta$, $Gamma$, $Α$, $tau_(1)$, $tau'_(1)$)$,
      $#jsubtype($D$, $Delta$, $Gamma$, $Α$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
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
      $#jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau$) quad "inside" or (#jlftdead($Gamma$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$)))$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\)$, $#kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad #kw("len")\(T_(d)."constructors"\) = 1$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$) = tau f$, $forall k < #kw("len")\(tau f\), #jforgetbc($D$, $Delta$, $Gamma$, $Α$, $"inside"$, $tau f_(k)$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau "args"\)$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau "args", #pwellformed($D$, $Delta$, $tau$) quad #kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega$, $Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(upsilon s\) = #kw("len")\("ops"\) quad forall k < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $Omega s_(k)$, $"ops"_(k)$, $upsilon s_(k)$, $Omega s_((k + 1))$)$, $#dfieldtypes($T_(d)$, $n$, $alpha s$, $tau "args"$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $tau f_(k)$, $upsilon s_(k)$)$),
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
      name: [Callable-Literal],
      $$,
      $#pcallable($D$, $Delta$, $Gamma$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-Var],
      $#jtycallable($Delta$, $a$)$,
      $#pcallable($D$, $Delta$, $Gamma$, $#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-Tuple],
      $forall i < #kw("len")\(tau s\), #pcallable($D$, $Delta$, $Gamma$, $tau s_(i)$)$,
      $#pcallable($D$, $Delta$, $Gamma$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #pcallable($D$, $Delta$, $Gamma$, $tau_(p)$)$, $#pcallable($D$, $Delta$, $Gamma$, $tau_(c)$)$),
      $#pcallable($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-SharedBorrow],
      $#jlftlive($Gamma$, $alpha^?$) quad #pcallable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pcallable($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-Box],
      $#pcallable($D$, $Delta$, $Gamma$, $tau$)$,
      $#pcallable($D$, $Delta$, $Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad T_(d)."hasCallable"$, $forall i < #kw("len")\(#ov($alpha^?$)\), #jlftlive($Gamma$, $#ov($alpha^?$)_(i)$)$, $forall j < #kw("len")\(tau s\), #pcallable($D$, $Delta$, $Gamma$, $tau s_(j)$)$),
      $#pcallable($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Callable-Cons],
      $forall k < #kw("len")\(upsilon s\), #pcallable($D$, $Delta$, $Gamma$, $upsilon s_(k)$)$,
      $#pcallable($D$, $Delta$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Callable-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$)$, $forall k < #kw("len")\(tau s\), #pcallable($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#pcallable($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
      $#pcallable($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $)
],
  caption: [Callable types],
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
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($alpha s$)$)$, $#plfts($tau s$)$)$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $alpha s$)$, $tau s$) = #tfnptr($n$, $C$, $tau s'$, $tau'$)$, $forall alpha in alpha s, #jlftlive($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $alpha$)$) quad forall tau_(j) in tau s, #jalllive($Gamma$, $tau_(j)$)$, $forall tau_(j) in tau s, #pwellformed($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dforgetclause($f_(d)$, $j$) arrow.r.double #jforgetbc($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C$)$)$, $emptyset$, $#llfalse$, $tau_(j)$)$, $forall tau_(j) in tau s, #pcallable($D$, $Delta$, $Gamma$, $tau_(j)$)$, $#pcallable($D$, $Delta$, $Gamma$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $alpha s$)$, $tau s$)$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau_("lit")$, $π$) quad #pislit($tau_("lit")$) quad "fallback"^? = emptyset arrow.r.double forall "lv", #vty($"lv"$, $tau_("lit")$) arrow.r.double "lv" in "branches"$, $forall "lv", forall b, "branches"_("lv") = b arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b$, $"outs" \("lv"\)$) quad forall "lv", forall b, "branches"_("lv") = b arrow.r.double "outs" \("lv"\) <= "Out"$, $forall b_("other"), "fallback"^? = #psome($b_("other")$) arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b_("other")$, $"out"_("other")$)$, $forall b_("other"), "fallback"^? = #psome($b_("other")$) arrow.r.double "out"_("other") <= "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eswitch($p$, $"branches"$, $"fallback"^?$)$, $"Out"$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Match-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $π$)$, $"branches"_(n) = b_(l) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega$, $b_(l)$, $"Out"_(l)$)$, $"Out"_(l) <= "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ematch($p$, $"branches"$)$, $"Out"$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Match-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $π$) quad #dlookupeq($D$, $T$, $T_(d)$) quad forall k in "branches", k < #kw("len")\(T_(d)."constructors"\)$, $forall n < #kw("len")\(T_(d)."constructors"\), n in "branches"$, $forall k, forall b, "branches"_(k) = b arrow.r.double #jenvwrite($Omega$, $π$, $#tcons($T$, $k$, $tau s$, $(#dfieldtypes($T_(d)$, $k$, $#ov($alpha^?$)$, $tau s$))$)$, $Omega s \(k\)$)$, $forall k, forall b, "branches"_(k) = b arrow.r.double #jevalblock($D$, $Delta$, $Gamma$, $Omega s \(k\)$, $b$, $"outs" \(k\)$)$, $forall k, forall b, "branches"_(k) = b arrow.r.double "outs" \(k\) <= "Out"$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ematch($p$, $"branches"$)$, $"Out"$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Loop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(f)$) quad #jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega_(f)$)$, $forall gamma in Gamma."frozen", forall gamma' in Gamma."frozen", #jlftle($Gamma_(f)$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$) quad #jallvalid($Gamma_(f)$, $Omega_(f)$)$, $#jevalblock($D$, $Delta$, $Gamma_(f)$, $Omega_(f)$, $b$, $"Out"_(b)$) quad forall o in "Out"_(b), forall r, forall Gamma', forall Omega', o = #ostate($r$, $Gamma'$, $Omega'$) arrow.r.double r != #runit$, $forall o in "Out"_(b), forall Gamma', forall Omega', o = #ostate($#rcontinue($0$)$, $Gamma'$, $Omega'$) arrow.r.double #jlftctxle($Gamma'$, $Gamma_(f)$) and #jsubenv($D$, $Delta$, $Gamma'$, $Omega'$, $Omega_(f)$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#eloop($b$)$, ${o' | exists o, o in "Out"_(b) and #olift($o$) = o'}$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-Call],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau s, #jalllive($Gamma$, $tau$)$, $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$) quad forall c in f_(d)."lifetimeConstraints", #jlftle($Gamma$, $#lsubstfun($f_(d)$, $alpha s$, $c."shorter"$)$, $#lsubstfun($f_(d)$, $alpha s$, $c."longer"$)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $Delta$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dforgetclause($f_(d)$, $j$) arrow.r.double #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dcallableclause($f_(d)$, $j$) arrow.r.double #pcallable($D$, $Delta$, $Gamma$, $tau_(j)$) quad Omega s \(0\) = Omega$, $forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $Omega s \(k\)$, $"op"_(k)$, $upsilon s \(k\)$, $Omega s \((k + 1)\)$)$, $& forall k < #kw("len")\("ops"\), forall x, forall tau_(k), f_(d)."inputs"_(k) = (x, tau_(k)) \
  & quad arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $tau_(k)$)$)$, $#jplaceg($Gamma$, $Omega s \(#kw("len")\("ops"\)\)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$)$, $#jcompat($D$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $f_(d)."output"$)$, $tau_("dest")$) quad #jenvwrite($Omega s \(#kw("len")\("ops"\)\)$, $π_("dest")$, $#tsubstfun($f_(d)$, $alpha s$, $tau s$, $f_(d)."output"$)$, $Omega'$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#fsetinsert($#oabort$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega'$)$)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-CallPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $Omega s \(0\) = Omega quad #jevalop($D$, $Delta$, $Gamma$, $Omega s \(0\)$, $"op"$, $#tfnptr($n$, $C$, $tau s$, $tau_("out")$)$, $Omega s \(1\)$) quad #kw("len")\(alpha s\) = n$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad #kw("len")\(tau s'\) = #kw("len")\(tau s\)$, $forall k, forall tau_(k), tau s_(k) = tau_(k) arrow.r.double tau s'_(k) = #topen($alpha s$, $tau_(k)$) quad #pclosed($#topen($alpha s$, $C$)$) quad #lftsatisfies($Gamma$, $#topen($alpha s$, $C$)$)$, $forall tau'_(k) in tau s', #pcallable($D$, $Delta$, $Gamma$, $tau'_(k)$) quad #pcallable($D$, $Delta$, $Gamma$, $#topen($alpha s$, $tau_("out")$)$)$, $#kw("len")\("ops"\) = #kw("len")\(tau s\)$, $forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $Omega s \((k + 1)\)$, $"op"_(k)$, $upsilon s \(k\)$, $Omega s \((k + 2)\)$)$, $forall k < #kw("len")\("ops"\), forall tau'_(k), tau s'_(k) = tau'_(k) arrow.r.double #jsubtype($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $tau'_(k)$)$, $#jplaceg($Gamma$, $Omega s \((#kw("len")\("ops"\) + 1)\)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$) quad #jcompat($D$, $#topen($alpha s$, $tau_("out")$)$, $tau_("dest")$)$, $#jenvwrite($Omega s \((#kw("len")\("ops"\) + 1)\)$, $π_("dest")$, $#topen($alpha s$, $tau_("out")$)$, $Omega'$)$),
      $#jevalstmt($D$, $Delta$, $Gamma$, $Omega$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#fsetinsert($#oabort$, $#fsetsingleton($#ostate($#runit$, $Gamma$, $Omega'$)$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Switch-Symbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"branches"."dom" = #fsetinsert($#lvbool($#lltrue$)$, $#fsetsingleton($#lvbool($#llfalse$)$)$) quad "branches"_(#lvbool($#lltrue$)) = b_("true")$, $"branches"_(#lvbool($#llfalse$)) = b_("false") quad #jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tsymb($s$, $#tbool$)$, $π$)$, $#jexpand($s$, $#lltrue$, $Omega$, $Omega_("true")$) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega_("true")$, $b_("true")$, $"Out"_("true")$)$, $#jexpand($s$, $#llfalse$, $Omega$, $Omega_("false")$) quad #jevalblock($D$, $Delta$, $Gamma$, $Omega_("false")$, $b_("false")$, $"Out"_("false")$)$, $#fsetunion($"Out"_("true")$, $"Out"_("false")$) <= "Out"$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $#jcompat($D$, $tau_(b)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jstrongend($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$))$, $#jstrongend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jstrongend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jstrongend($D$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$)$, $#jcompat($D$, $tau_(b)$, $#tshrb($alpha^?$, $tau_(0)$)$)$),
      $#jstrongend($D$, $Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tshrb($alpha^?$, $tau_(0)$)$))$, $#jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$)$),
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
      name: [StrongEnd-ReservedBorrow-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $tau'$)$,
      $#jstrongend($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $tau'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-ReservedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad #phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$, $#jcompat($D$, $tau_(b)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$),
      $#jstrongend($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tbot($tau_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-ReservedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha^?$) quad not (#phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)) quad #jstrongend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$)$, $#jstrongend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$)$),
      $#jstrongend($D$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha^?$, $tau'_(p)$, $beta^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $#tmutl($beta^?$, $tau_(f)$)$, $tau'$)$,
      $#jstrongend($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $tau'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-ReservedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$) quad #jstrongend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jstrongend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jstrongend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$)$,
      $#jstrongend($D$, $Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau'_(p)$, $tau'_(c)$, $beta^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $#jcompat($D$, $tau_(b)$, $tau'_(b)$)$,
      $#jstrongend($D$, $Gamma$, $#tbot($tau_(b)$)$, $#tbot($tau'_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-FnPtr-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$, $#jcompat($D$, $tau_(b)$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$),
      $#jstrongend($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-FnPtr-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)) quad #pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$)$)$, $#kw("len")\(tau s\) = #kw("len")\(tau s''\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall k < #kw("len")\(tau s\), #jstrongend($D$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$, $tau s''_(k)$)$, $forall k < #kw("len")\(tau s\), tau s'_(k) = #tclose($beta s$, $tau s''_(k)$) quad #jstrongend($D$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau_(0)$)$, $tau''_(0)$)$, $#pclosed($#topen($beta s$, $C$)$)$),
      $#jstrongend($D$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$, $#tfnptr($n$, $#tclose($beta s$, $#pendc($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $C$)$)$)$, $tau s'$, $#tclose($beta s$, $tau''_(0)$)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Adt-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$, $#jcompat($D$, $tau_(b)$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$),
      $#jstrongend($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tbot($tau_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jstrongend($D$, $Gamma$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jstrongend($D$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEnd-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jstrongend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jstrongend($D$, $Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Symbolic],
      $$,
      $#jstrongend($D$, $Gamma$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-IfThenElse],
      $#jstrongend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$) quad #jstrongend($D$, $Gamma$, $tau_(1)$, $tau'_(1)$)$,
      $#jstrongend($D$, $Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(tau s\)$, $#phasdeadborrow($Gamma$, $tau s_(i)$)$),
      $#phasdeadborrow($Gamma$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-Adt-Lifetime],
      $i < #kw("len")\(#ov($alpha^?$)\) quad #jlftdead($Gamma$, $#ov($alpha^?$)_(i)$)$,
      $#phasdeadborrow($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-Adt-Arg],
      grid(columns: 1, align: center, row-gutter: 0.5em, $j < #kw("len")\(tau s\)$, $#phasdeadborrow($Gamma$, $tau s_(j)$)$),
      $#phasdeadborrow($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k < #kw("len")\(upsilon s\)$, $#phasdeadborrow($Gamma$, $upsilon s_(k)$)$),
      $#phasdeadborrow($Gamma$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-Box],
      $#phasdeadborrow($Gamma$, $tau$)$,
      $#phasdeadborrow($Gamma$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutBorrow-Promised],
      $#phasdeadborrow($Gamma$, $tau_(p)$)$,
      $#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutBorrow-Current],
      $#phasdeadborrow($Gamma$, $tau_(c)$)$,
      $#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-SharedBorrow-Dead],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#phasdeadborrow($Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-SharedBorrow],
      $#phasdeadborrow($Gamma$, $tau$)$,
      $#phasdeadborrow($Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-MutLoan],
      $#phasdeadborrow($Gamma$, $tau$)$,
      $#phasdeadborrow($Gamma$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-SharedLoan],
      $#phasdeadborrow($Gamma$, $tau$)$,
      $#phasdeadborrow($Gamma$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-FnPtr-Input],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$) quad k < #kw("len")\(tau s\)$, $#phasdeadborrow($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$)$),
      $#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasDeadBorrow-FnPtr-Output],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$)$, $#phasdeadborrow($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
      $#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-FnPtr-Constraint],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$)$, $(#lconstr($gamma^?$, $gamma'^?$)) in #topen($beta s$, $C$)$, $#jlftdead($#laddlivev($Gamma$, $beta s$)$, $gamma'^?$)$),
      $#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedBorrow-Dead],
      $#jlftdead($Gamma$, $beta^?$)$,
      $#phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedBorrow-Promised],
      $#phasdeadborrow($Gamma$, $tau_(p)$)$,
      $#phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedBorrow-Future],
      $#phasdeadborrow($Gamma$, $tau_(f)$)$,
      $#phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #phasdeadborrow($Gamma$, $tau_(f)$)$,
      $#phasdeadborrow($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Promised],
      $not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($Gamma$, $tau_(p)$)$,
      $#phasdeadborrow($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Current],
      $not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($Gamma$, $tau_(c)$)$,
      $#phasdeadborrow($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [HasDeadBorrow-ReservedLoan-Future],
      $not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($Gamma$, $tau_(f)$)$,
      $#phasdeadborrow($Gamma$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasDeadBorrow-IfThenElse-Left],
      $#phasdeadborrow($Gamma$, $tau_(0)$)$,
      $#phasdeadborrow($Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
    $ #nrule(
      name: [HasDeadBorrow-IfThenElse-Right],
      $#phasdeadborrow($Gamma$, $tau_(1)$)$,
      $#phasdeadborrow($Gamma$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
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
      $#phasdeadborrow($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$) quad #jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$))$, $forall j < #kw("len")\(tau s\), #pstrongendable($D$, $Delta$, $Gamma$, $tau s_(j)$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(p)$)$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(c)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-SharedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phasdeadborrow($Gamma$, $#tshrb($alpha^?$, $tau$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tshrb($alpha^?$, $tau$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEndable-SharedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tshrb($alpha^?$, $tau$)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau$)$),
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
      $#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-FnPtr-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#phasdeadborrow($Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)) quad #pfreshv($n$, $beta s$, $#fsetunion($#plfts($Gamma$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$)$, $forall k < #kw("len")\(tau s\), #pstrongendable($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#pstrongendable($D$, $Delta$, $#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $tau$)$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not (#jlftdead($Gamma$, $alpha^?$)) quad #phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$, $#jforgetbc($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$),
      $#pstrongendable($D$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [StrongEndable-ReservedBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not (#jlftdead($Gamma$, $alpha^?$)) quad not (#phasdeadborrow($Gamma$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(p)$) quad #pstrongendable($D$, $Delta$, $Gamma$, $tau_(f)$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not (#jlftdead($Gamma$, $alpha^?$)) quad not (#phasdeadborrow($Gamma$, $tau_(p)$))$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(p)$) quad #pstrongendable($D$, $Delta$, $Gamma$, $tau_(c)$)$, $#pstrongendable($D$, $Delta$, $Gamma$, $tau_(f)$)$),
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$) quad forall gamma in Gamma."frozen", forall gamma' in Gamma."frozen", #jlftle($#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
  #align(center, $ #nrule(
      name: [WellFormed-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $forall tau in tau s, #pwellformed($D$, $Delta$, $tau$) quad #dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(#dcons($T_(d)$, $n$)."fields"\) = #kw("len")\(upsilon s\)$, $forall k < #kw("len")\((#dfieldtypes($T_(d)$, $n$, $#dlftemptyargs($T_(d)$)$, $tau s$))\), forall "hk"', #jcompat($D$, $(#dfieldtypes($T_(d)$, $n$, $#dlftemptyargs($T_(d)$)$, $tau s$))_(k)$, $upsilon s_(k)$)$, $forall upsilon in upsilon s, #pwellformed($D$, $Delta$, $upsilon$)$),
      $#pwellformed($D$, $Delta$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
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
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-MutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $p$)$, $#pwfvariance($D$, $"shared"$, $#vreverse($p$)$, $T_(d)$, $tau_(p)$)$, $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(c)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $p$)$, $#pwfvariance($D$, $#lltrue$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tshrb($alpha^?$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $#vreverse($p$)$)$, $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tmutl($alpha^?$, $tau_(0)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $#vreverse($p$)$) quad #pwfvarlft($T_(d)$, $beta^?$, $p$) quad #pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(p)$)$, $#pwfvariance($D$, $"shared"$, $#vreverse($p$)$, $T_(d)$, $tau_(f)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $p$) quad #pwfvarlft($T_(d)$, $beta^?$, $#vreverse($p$)$)$, $not ("shared") arrow.r.double #pwfvariance($D$, $"shared"$, $#vreverse($p$)$, $T_(d)$, $tau_(p)$) quad #pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(c)$)$, $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $tau_(f)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-SharedLoan-Regular],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pwfvarlft($T_(d)$, $alpha^?$, $#vreverse($p$)$)$, $#pwfvariance($D$, $#llfalse$, $p$, $T_(d)$, $tau_(0)$)$),
      $#pwfvariance($D$, $#llfalse$, $p$, $T_(d)$, $#tshrl($alpha^?$, $tau_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedLoan-Shared],
      $#pwfvariance($D$, $#lltrue$, $p$, $T_(d)$, $tau_(0)$)$,
      $#pwfvariance($D$, $#lltrue$, $p$, $T_(d)$, $#tshrl($alpha^?$, $tau_(0)$)$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $U$, $U_(d)$) quad #kw("len")\(U_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) quad #kw("len")\(U_(d)."typeVars"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #pwfvarlft($T_(d)$, $#ov($alpha^?$)_(i)$, $#vcompose($p$, $#dlftvariance($U_(d)$, $i$)$)$)$, $forall j < #kw("len")\(tau s\), #pwfvariance($D$, $"shared"$, $#vcompose($p$, $#dtyvariance($U_(d)$, $j$)$)$, $T_(d)$, $tau s_(j)$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tadt($U$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-Cons],
      $forall k < #kw("len")\(upsilon s\), #pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $upsilon s_(k)$)$,
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tcons($U$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [WfVariance-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#dlifetimes($T_(d)$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$)$)$, $forall k < #kw("len")\(tau s\), #pwfvariance($D$, $"shared"$, $#vreverse($p$)$, $T_(d)$, $#topen($beta s$, $tau s_(k)$)$)$, $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#topen($beta s$, $tau_(0)$)$) quad #pclosed($#topen($beta s$, $C$)$)$, $forall c in #topen($beta s$, $C$), #pwfvarlft($T_(d)$, $c."shorter"$, $#vreverse($p$)$) and #pwfvarlft($T_(d)$, $c."longer"$, $p$)$),
      $#pwfvariance($D$, $"shared"$, $p$, $T_(d)$, $#tfnptr($n$, $C$, $tau s$, $tau_(0)$)$)$,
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
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-DeadMutableBorrow],
      $#jcompat($D$, $#tsubst($#llbcTyVarSubst($Delta$)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$, $tau$)$,
      $#jtollbc($D$, $Delta$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $#vbot($tau$)$)$,
    ) $,
  )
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
      $#jtollbc($D$, $Delta$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $w$)$,
    ) $)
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
      $#jtollbc($D$, $Delta$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$, $#vadt($T$, $n$, $tau s'$, $"ws"$)$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $#llbcEvalOps($D$, $Omega$, $"ops"$, $"vs"$, $Omega'$) quad #dfieldtypes($T_(d)$, $n$, $alpha s$, $tau s$) = tau_(f) quad #kw("len")\("vs"\) = #kw("len")\(tau_(f)\)$, $forall k < #kw("len")\("vs"\), #llbcCompatible($D$, $"vs"_(k)$, $tau_(f)_(k)$)$),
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
      name: [Rv-BoolNeg],
      $#llbcEval($D$, $Omega$, $"op"$, $#avlit($#lvbool($b$)$)$, $Omega'$)$,
      $#llbcEval($D$, $Omega$, $#runop($#uneg$, $"op"$)$, $#avlit($#lvbool($(not b)$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#llbcEval($D$, $Omega$, $"op"_(0)$, $#avlit($#lvu32($n$)$)$, $Omega_(1)$)$, $#llbcEval($D$, $Omega_(1)$, $"op"_(1)$, $#avlit($#lvu32($m$)$)$, $Omega'$)$),
      $#llbcEval($D$, $Omega$, $#rbinop($#badd$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvu32($(n + m)$)$)$, $Omega'$)$,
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
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-ActivatedReservedLoan],
      $#jreadty($v_(l)$, $Pi$, $v'$)$,
      $#jreadty($(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$))$, $#ploan :: Pi$, $v'$)$,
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
      $#jreadty($(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $v'$)$,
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
      $#jwritety($(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$))$, $#ploan :: Pi$, $v_(n)$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v'_(l)$)$)$,
    ) $)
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
      $#jwritety($(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Pi$, $v_(n)$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $#kw("set")\(upsilon s, f, upsilon'\)$)$)$,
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
      $#jlftle($Gamma$, $gamma$, $alpha_(0)$) quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $#kderef($gamma$)$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $#kderef($gamma$)$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avsl($"vis"$, $ell$, $beta^?$, $v_(l)$)$) quad k = #kimmut or (exists gamma, k = #kderef($gamma$) and #jlftle($Gamma$, $gamma$, $alpha_(0)$))$, $#jplaceval($Gamma$, $Omega$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P'$, $k$, $v'$, $π''$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kmut or (k = #kimmut or (k = #knoshrderef or (exists gamma, k = #kderef($gamma$) and #jlftle($Gamma$, $gamma$, $beta_(0)$))))$, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$) quad #jplaceval($Gamma$, $Omega$, $π_(l) plus.double [#ploan]$, $v_(c)$, $Q$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$))$, $#pderef :: Q$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kmut or (k = #kimmut or (k = #knoshrderef or (exists gamma, k = #kderef($gamma$) and #jlftle($Gamma$, $gamma$, $alpha_(0)$))))$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(c)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$))$, $P$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Enter-ActivatedReservedLoan],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(l)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Q$, $k$, $v'$, $π'$)$,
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
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($Gamma$, $alpha_(0)$, $Α$)$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $Α'$, $π'$)$,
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
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($Gamma$, $alpha_(0)$, $Α$)$, $π plus.double [#ploan]$, $v_(c)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$))$, $P$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [OuterLoans-Enter-ActivatedReservedLoan],
      $#jouterloans($Gamma$, $Omega$, $Α$, $π plus.double [#ploan]$, $v_(l)$, $P$, $Α'$, $π'$)$,
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$))$, $P$, $Α'$, $π'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      $#jouterloans($Gamma$, $Omega$, $Α$, $π$, $(#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$))$, $#pfield($f$) :: Q$, $Α'$, $π'$)$,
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
    $ #tobc($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$))$) &::= #tmutb($alpha^?$, $tau_(p)$, $tau_(c)$) $,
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
    $ #tobc($(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $a$))$) &::= #tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$) $,
    $ #tobc($(#avcrl($#lltrue$, $a$, $a_(1)$, $a_(2)$, $beta$, $tau_(f)$, $tau s$, $a_(3)$))$) &::= #tmutl($beta$, $#platest($tau_(f)$, $tau s$)$) $,
    $ #tobc($(#avcrl($#llfalse$, $a$, $a_(1)$, $a_(2)$, $a_(3)$, $tau_(f)$, $tau s$, $a_(4)$))$) &::= #platest($tau_(f)$, $tau s$) $,
    $ #tobc($(#tbox($v$))$) &::= #tbox($#tobc($v$)$) $,
    $ #tobc($(#avadt($Τ$, $n$, $#lltrue$, $#ov($a^?$)^?$, $tau s$, $"vs"$))$) &::= #tcons($Τ$, $n$, $tau s$, $#kw("map")\(#kw("toBC"), "vs"\)$) $,
    $ #tobc($(#avadt($Τ$, $a$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$, $tau s$, $a_(1)$))$) &::= #tadt($Τ$, $#ov($alpha^?$)$, $tau s$) $,
    $ #tobc($(#avadt($Τ$, $a$, $#llfalse$, $#pnone$, $tau s$, $a_(1)$))$) &::= #tadt($Τ$, $#nil$, $tau s$) $,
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
    $ #psharedcore($D$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$) &::= #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) $,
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
    $ #psharedcore($D$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v$)$) &::= #psharedcore($D$, $v$) $,
    $ & #psharedcore($D$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$)$) ::= \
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
      name: [SharedSubtype-Literal],
      $#jssubmixed($D$, $Delta$, $Gamma$, $#tlit($#tlit($"lit"$)$)$, $#tlit($tau_("lit")$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avlit($#pnone$, $("transparent", "lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $#tyvarcontains($Delta$, $"name"$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#tvar($"name"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $tau'_(p)$, $tau_(p,0)$) quad #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_(c)$, $tau'_(c)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $tau'_(p)$, $tau_(p,0)$) quad #jssubcore($D$, $Delta$, $Gamma$, $tau_(c,0)$, $tau'_(c)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $tau'_(p)$, $tau_(p,0)$) quad #jssubcore($D$, $Delta$, $Gamma$, $tau_(c,0)$, $tau'_(c)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $tau_(0)$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $tau_(0)$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avdsb($alpha^?$, $tau_(0)$, $tau_(b)$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      $tau_("view") in (tau_(f) :: tau_("seq")) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $alpha'^?$) quad #jlftge($Gamma$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(p) :: tau s) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $tau'_(f)$, $tau_(f,0)$)$, $#jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $#tresb($alpha'^?$, $tau_("view")$, $beta'^?$, $tau'_(f)$)$, $tau$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(p) :: tau s) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $tau'_(f)$, $tau_(f,0)$)$, $#jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $tau_("view")$, $tau'_(c)$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_(b)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(p)$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow-Skip],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_(b)$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha_(0)$, $alpha'^?$) quad #jlftle($Gamma$, $beta_(0)$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_(c)$, $tau'_(c)$)$, $tau_("view") in (tau_(f) :: tau s) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan],
      $#jlftle($Gamma$, $beta_(0)$, $beta'^?$) quad tau_("view") in (tau_(f) :: tau s) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma_(b)$)$, $#tmutl($beta'^?$, $tau_("view")$)$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan],
      $#jlftdead($Gamma$, $alpha'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jssubmixed($D$, $Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_(l)$, $#tmutl($beta'^?$, $tau'_(f)$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan-Skip],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_(l)$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $tau$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$) quad #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tmutl($beta^?$, $tau_(f)$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#tbox($v_("inner")$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\("vs"\), #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $"vs"_(i)$, $tau s_(i)$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($tau s$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-FnPtr],
      $#ppin_prot($D$, $Delta$, $Gamma$, $Gamma_(b)$, $f$, $tau s$, $#tfnptr($n$, $C'$, $tau s'$, $tau'_("out")$)$, $#lltrue$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'_("out")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($D$, $tau_(0)$, $tau_(b)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avbot($v_("inner")^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avbot($#psome($v_("inner")$)$, $tau_(0)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($D$, $v$, $tau_(b)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $v$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f$, $#kw("len")\("vs"\) = #kw("len")\(tau f\) quad forall k < #kw("len")\("vs"\), forall "hk"', #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $"vs"_(k)$, $tau f_(k)$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\("vs"\) = #kw("len")\(mu s\)$, $forall k < #kw("len")\("vs"\), #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $"vs"_(k)$, $mu s_(k)$)$),
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$, $#tcons($T$, $n$, $tau s'$, $mu s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avlit($#pnone$, $v_("lit")$)$, $#tlit($tau_("lit")$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avlit($#psome($(s, "vis")$)$, $v_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avlit($#pnone$, $v_("lit")$)$, $#tlit($tau_("lit")$)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avlit($#psome($(s, "vis")$)$, $v_("lit")$)$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-IfThenElse-True],
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $tau'_(0)$) quad #jssubmixed($D$, $Delta$, $Gamma$, $tau_(i,0)$, $tau'_(1)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-IfThenElse-False],
      $#jssubmixed($D$, $Delta$, $Gamma$, $tau_(i,0)$, $tau'_(0)$) quad #jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $v$, $tau'_(1)$)$,
      $#jshared_type_prot($Gamma_(b)$, $D$, $Delta$, $Gamma$, $#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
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
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubv($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_(0)$, $Α$)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $(#avmb($ell$, $alpha_(0)$, $beta^?$, $tau_(p,0)$, $tau'_(p)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubmixed($D$, $Delta$, $Gamma$, $emptyset$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $(#avdmb($beta^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubmixed($D$, $Delta$, $Gamma$, $emptyset$, $tau_(c)$, $tau'_(c)$)$, $#jsubv($D$, $Delta$, $Gamma$, $Α_(c)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$) quad #phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $v'_(c)$, $tau'_(c)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $(#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $tau$, $tau'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $(#avsb($ell$, $alpha_(0)$, $tau_(0)$, $beta^?$, $tau'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $tau$, $tau'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$, $(#avdsb($beta^?$, $tau_(0)$, $tau'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $(#avml($"vis"'$, $ell$, $alpha_(0)$, $beta$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta^?$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_("seq")$)$, $(#avcml($"vis"'$, $ell$, $Α_(c)$, $beta^?$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau'_("seq")$)$, $#jsubmixed($D$, $Delta$, $#lkill($Gamma$, $alpha_(0)$)$, $#polpm($Gamma$)$, $Α$, $#tobc($v'_("inner")$)$, $tau_(f)$) quad #jforgetv($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $#lltrue$, $v'_("inner")$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $tau_(f) :: tau_(s)$, $v'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_(s)$)$, $v'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$))$, $#jsubv($D$, $Delta$, $Gamma$, $#kw("if") thin "vis"' thin #kw("then") thin #fsetinsert($beta^?$, $Α$) thin #kw("else") thin Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $(#avsl($"vis"'$, $ell$, $beta^?$, $v'_("inner")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha$, $alpha'$) quad #jlftge($Gamma$, $beta^?$, $beta'^?$) quad #pprefix($tau s$, $tau s'$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_(0)$, $Α$)$, $tau_(p)$, $tau s'$)$, $#jsubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $tau'_(f)$, $tau_(f)$) quad not ("res"') arrow.r.double #jlftdead($Gamma$, $alpha'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $(#avrb($"res"'$, $ell$, $alpha_(0)$, $alpha'$, $tau_(p)$, $tau s'$, $beta_(0)$, $beta'^?$, $tau_(f,0)$, $tau'_(f)$))$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $beta^?$, $beta'^?$) quad #pprefix($tau s$, $tau s'$) quad #jsubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $tau'_(f)$, $tau_(f)$)$, $#psubtype_sequence($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_(0)$, $Α$)$, $tau_(p)$, $tau s'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $(#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta'^?$, $tau_(f,0)$, $tau'_(f)$, $tau_(p)$, $tau s'$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubmixed($D$, $Delta$, $Gamma$, $Α$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(b)$, $v'_(b)$)$, $#phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $v'_(b)$, $#tmutb($beta'^?$, $tau'_(f)$, $tau'_(p)$)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $(#avarb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$, $v'_(b)$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(b)$, $v'$)$, $#tobc($v'$) = #tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow-Right],
      $#phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $v$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $(#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Subtype-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $tau'_(p)$, $tau_(p)$)$, $#jsubv($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_(0)$, $Α$)$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$) quad #pprefix($tau s$, $tau s'$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau s'$)$, $not ("res"') arrow.r.double #jlftdead($Gamma$, $alpha'^?$) quad not ("res"') arrow.r.double #jforgetv($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $#lltrue$, $v'_(c)$)$, $not ("res"') arrow.r.double #phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $emptyset$, $v'_(c)$, $tau'_(p)$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta'^?$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $(#avrl($"res"'$, $ell$, $alpha_(0)$, $alpha'^?$, $tau'_(p)$, $v'_(c)$, $"vis"'$, $beta_(0)$, $beta'^?$, $tau_(f)$, $tau s'$))$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-CyclicReservedLoan],
      $#jlftle($Gamma$, $beta$, $beta'$) quad #pprefix($tau s$, $tau s'$) quad #psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau s'$) quad not ("vis"') arrow.r.double #jlftdead($Gamma$, $beta'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $(#avcrl($"vis"'$, $ell$, $Α_(c)$, $beta_(0)$, $beta'$, $tau_(f)$, $tau s'$, $v_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubmixed($D$, $Delta$, $Gamma$, $Α$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$) quad #jlftdead($Gamma$, $alpha'^?$)$, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(l)$, $v'_(l)$) quad #phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $v'_(l)$, $#tmutl($beta'^?$, $tau'_(f)$)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $(#avarl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$, $v'_(l)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetmixed($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$) quad #jlftdead($Gamma$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_(l)$, $v'$)$, $#tobc($v'$) = #tmutl($beta^?$, $tau_(f)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $v'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$) quad #phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $v$, $#tmutl($beta^?$, $tau_(f)$)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $(#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v$))$)$,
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
  #align(center, $ #nrule(
      name: [Subtype-FnPtr],
      $#ppin($D$, $Delta$, $Gamma$, $f$, $tau s$, $#tfnptr($n'$, $C'$, $tau s'$, $tau'$)$, $#lltrue$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#avfnptr($f$, $tau s$, $#tfnptr($n'$, $C'$, $tau s'$, $tau'$)$, $tau_("fn",0)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $#llfalse$, $v'_("inner")$) quad #jcompat($D$, $v'_("inner")$, $tau_(b)$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $#avbot($#psome($v'_("inner")$)$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($D$, $tau$, $tau_(b)$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avbot($#pnone$, $tau$)$, $#avbot($#pnone$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($D$, $tau$, $tau'$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $w_("inner")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $#llfalse$, $w_("inner")$) quad #jcompat($D$, $w_("inner")$, $tau'$)$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avbot($#psome($v_("inner")$)$, $tau$)$, $#avbot($#psome($w_("inner")$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'$)$,
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avsl($"vis"$, $ell$, $alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha$) quad #jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v_("inner")$, $v'_("inner")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $#lltrue$, $v'_("inner")$)$, $#jsubmixed($D$, $Delta$, $#lkill($Gamma$, $alpha$)$, $#polpm($Gamma$)$, $Α$, $#tobc($v'_("inner")$)$, $tau_(f)$)$, $#psubtype_sequence($D$, $Delta$, $Gamma$, $Α$, $tau_(f)$, $tau_("seq")$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $ell in.not Λ quad ell in.not #loansOf($v_("inner")$) quad not ("vis") arrow.r.double exists beta^?, beta^? in Α and #jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jsubv($D$, $Delta$, $Gamma$, $#kw("if") thin "vis" thin #kw("then") thin #fsetinsert($alpha^?$, $Α$) thin #kw("else") thin Α$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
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
  & quad arrow.r.double #jsubmixed($D$, $Delta$, $Gamma$, $Α$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall k < #kw("len")\("vs"\), #jsubv($D$, $Delta$, $Gamma$, $Α$, $#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", k\) plus.double #kw("drop")\("vs", (k + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', k\)$)$)$)$, $"vs"_(k)$, $"vs"'_(k)$)$, $& not ("cons"') \
  & quad arrow.r.double exists T_(d), exists #ov($alpha'^?$), #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$) \
  & quad and #dlookupeq($D$, $T$, $T_(d)$) \
  & quad and #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) \
  & quad and n < #kw("len")\(T_(d)."constructors"\) \
  & quad and (forall tau f, #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f arrow.r.double forall k < #kw("len")\("vs"'\), forall "hk"', #phas_type_mixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $Α$, $"vs"'_(k)$, $tau f_(k)$))$),
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$, $(#avadt($T$, $n$, $"cons"'$, $#ov($alpha'^?$)^?$, $tau s'$, $"vs"'$))$)$,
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
      $#jsubv($D$, $Delta$, $Gamma$, $Α$, $Λ$, $v$, $v'$) quad #jsubmixed($D$, $Delta$, $Gamma$, $Α$, $tau$, $tau'$)$,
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
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avvar($"name"$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avlit($q$, $"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avdmb($beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avml($"vis"$, $ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta^?$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avcml($"vis"$, $ell$, $Α_(c)$, $beta^?$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      $#jsubmixed($D$, $Delta$, $Gamma$, $epsilon$, $emptyset$, $tau_(c)$, $tau_(p)$) quad #jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $#lltrue$, $tau_(c)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$, $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $v_("inner")$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avvml($beta_(0)$, $beta$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $"inside" or #jlftdead($Gamma$, $beta^?$) quad #jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avfml($beta^?$, $v_("inner")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"vis" arrow.r.double "inside" or (#jlftdead($Gamma$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$)))$, $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $v_("inner")$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avsl($"vis"$, $ell$, $beta^?$, $v_("inner")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avsb($ell$, $beta_(0)$, $tau_(0)$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avdsb($beta^?$, $tau_(0)$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $#platest($tau_(p)$, $tau s$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-ActivatedReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$, $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $v_(b)$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicReservedBorrow],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $#platest($tau_(p)$, $tau s$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#phas_type_mixed($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $#lghosts($Gamma$)$, $epsilon$, $emptyset$, $v_(c)$, $tau_(p)$) quad #jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $emptyset$, $#lltrue$, $v_(c)$)$, $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta^?$, $#platest($tau_(f)$, $tau s$)$)$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-ActivatedReservedLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$) quad #jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $v_(l)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-CyclicReservedLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau s$)$)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $#lltrue$, $v_("inner")$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tbox($v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avbot($v_("inner")^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i < #kw("len")\("vs"\), #jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $"vs"_(i)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#ttuple($"vs"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jsubmixed($D$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $#lghosts($Gamma$)$, $epsilon$, $emptyset$, $#tobc($v_(c)$)$, $tau_(p)$) quad #jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $emptyset$, $#lltrue$, $v_(c)$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avmb($ell$, $beta_(0)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Forgettable-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #iffprop($"cons"$, $#ov($alpha^?$)^? = #pnone$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\("vs"\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\)$, $& not ("cons") \
  & quad arrow.r.double exists #ov($alpha^?$), #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) \
  & quad and #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) \
  & quad and #jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$, $forall k < #kw("len")\("vs"\), #jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $"vs"_(k)$)$),
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$)$,
    ) $))
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $v$) quad #jforgetmixed($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $tau$)$,
      $#jforgetv($D$, $Delta$, $Gamma$, $epsilon$, $Α$, $"inside"$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$,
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
      $#poverwritable($Omega$, $#avadt($Τ$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$)$)$,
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
      $#poverwritable($Omega$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Overwritable-DeadMutableBorrow],
      $$,
      $#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$)$,
    ) $,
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
      $#jssubmixed($D$, $Delta$, $Gamma$, $#polpm($Gamma$)$, $tau_(0)$, $tau'$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$)$,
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
    $ #nrule(
      name: [Copy-ActivatedReservedLoan-Skip],
      $#jacopy($D$, $Delta$, $Gamma$, $v_(l)$, $v'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $v'$)$,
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
      $#jacopy($D$, $Delta$, $Gamma$, $v$, $v'$) quad #jcompat($D$, $tau$, $tau'$) quad #jallvalid($Gamma$, $tau'$)$,
      $#jacopy($D$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-FnPtr],
      $#ppin($D$, $Delta$, $Gamma$, $f$, $tau s$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$, $#lltrue$) quad #jallvalid($Gamma$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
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
    $ #nrule(
      name: [Moveable-Adt],
      $forall w in "vs", #pamoveable($D$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avadt($T$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadMutableBorrow],
      $$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$)$,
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
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-ActivatedReservedLoan],
      $#pamoveable($D$, $Delta$, $Omega$, $v_(l)$)$,
      $#pamoveable($D$, $Delta$, $Omega$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$)$,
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
      $#prawcyclicrepr($D$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau'_(p)$, $tau_(c,0)$, $tau'_(c)$)$)$,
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
      $#prawcyclicrepr($D$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $#avarl($alpha^?$, $tau'_(p)$, $tau'_(c)$, $beta^?$, $tau'_(f)$, $v'_(l)$)$)$,
    ) $)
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
      $#prawcyclicrepr($D$, $#avadt($Τ$, $n$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $upsilon s$)$, $#avadt($Τ$, $n$, $"cons"'$, $#ov($alpha'^?$)^?$, $tau s'$, $upsilon s'$)$)$,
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
      name: [EqModComp-IfThenElse],
      $#prawcyclicrepr($D$, $v$, $v'$) quad #jcompat($D$, $tau$, $tau'$)$,
      $#prawcyclicrepr($D$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau'$)$)$,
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
      $#jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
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
      name: [PureType-Literal],
      $$,
      $#ppuretype($#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-Var],
      $$,
      $#ppuretype($#tvar($a$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-Tuple],
      $forall i < #kw("len")\(tau s\), #ppuretype($tau s_(i)$)$,
      $#ppuretype($#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-MutBorrow],
      $#ppuretype($tau_(p)$) quad #ppuretype($tau_(c)$)$,
      $#ppuretype($#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-SharedBorrow],
      $#ppuretype($tau$)$,
      $#ppuretype($#tshrb($kappa^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-Box],
      $#ppuretype($tau$)$,
      $#ppuretype($#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-Adt],
      $forall j < #kw("len")\(tau s\), #ppuretype($tau s_(j)$)$,
      $#ppuretype($#tadt($T$, $#ov($kappa^?$)$, $tau s$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-Cons],
      $forall k < #kw("len")\(upsilon s\), #ppuretype($upsilon s_(k)$)$,
      $#ppuretype($#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $,
    $ #nrule(
      name: [PureType-FnPtr],
      $forall k < #kw("len")\(tau s\), #ppuretype($tau s_(k)$) quad #ppuretype($tau$)$,
      $#ppuretype($#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
],
  caption: [Pure types],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [GuardedTyVar-Var],
      $$,
      $#ptyguarded($D$, $#lltrue$, $#tvar($a$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Box],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tbox($tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Tuple],
      $i < #kw("len")\(tau s\) quad #ptyguarded($D$, $b$, $tau s_(i)$, $a$)$,
      $#ptyguarded($D$, $b$, $#ttuple($tau s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableBorrow-Promise],
      $tau_(p) != tau_(c) quad #ptyguarded($D$, $#lltrue$, $tau_(p)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableBorrow-Current],
      $tau_(p) != tau_(c) quad #ptyguarded($D$, $#lltrue$, $tau_(c)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableBorrow-Refl],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tmutb($kappa^?$, $tau$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-SharedBorrow],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tshrb($kappa^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableLoan],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tmutl($kappa^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-SharedLoan],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tshrl($kappa^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedBorrow-Promise],
      $tau_(p) != tau_(f) quad #ptyguarded($D$, $#lltrue$, $tau_(p)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresb($kappa^?$, $tau_(p)$, $kappa'^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedBorrow-Future],
      $tau_(p) != tau_(f) quad #ptyguarded($D$, $#lltrue$, $tau_(f)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresb($kappa^?$, $tau_(p)$, $kappa'^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedBorrow-Refl],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresb($kappa^?$, $tau$, $kappa'^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Promise],
      $tau_(p) != tau_(c) quad #ptyguarded($D$, $#lltrue$, $tau_(p)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresl($kappa^?$, $tau_(p)$, $tau_(c)$, $kappa'^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Current],
      $tau_(p) != tau_(c) quad #ptyguarded($D$, $#lltrue$, $tau_(c)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresl($kappa^?$, $tau_(p)$, $tau_(c)$, $kappa'^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Refl],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresl($kappa^?$, $tau$, $tau$, $kappa'^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Future],
      $#ptyguarded($D$, $b$, $tau_(f)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tresl($kappa^?$, $tau_(p)$, $tau_(c)$, $kappa'^?$, $tau_(f)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Adt-Arg],
      $j < #kw("len")\(tau s\) quad #ptyguarded($D$, $b$, $tau s_(j)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tadt($T$, $#ov($kappa^?$)$, $tau s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Adt-Guarded],
      grid(columns: 1, align: center, row-gutter: 0.5em, $j < #kw("len")\(tau s\) quad #dlookupeq($D$, $T$, $T_(d)$)$, $C in T_(d)."constructors" quad φ in C."fields" quad j < #kw("len")\(T_(d)."typeVars"\)$, $#ptyguarded($D$, $#llfalse$, $φ$, $T_(d)."typeVars"_(j)."name"$) quad #ptyguarded($D$, $#lltrue$, $tau s_(j)$, $a$)$),
      $#ptyguarded($D$, $b$, $#tadt($T$, $#ov($kappa^?$)$, $tau s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Cons-Arg],
      $j < #kw("len")\(tau s\) quad #ptyguarded($D$, $b$, $tau s_(j)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Cons],
      $k < #kw("len")\(upsilon s\) quad #ptyguarded($D$, $b$, $upsilon s_(k)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Bottom],
      $#ptyguarded($D$, $b$, $tau$, $a$)$,
      $#ptyguarded($D$, $b$, $#tbot($tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-IfThenElse-Then],
      $#ptyguarded($D$, $b$, $tau_(0)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-IfThenElse-Else],
      $#ptyguarded($D$, $b$, $tau_(1)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-FnPtr-Param],
      $k < #kw("len")\(tau s\) quad #ptyguarded($D$, $#lltrue$, $tau s_(k)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-FnPtr-Out],
      $#ptyguarded($D$, $#lltrue$, $tau_(o)$, $a$)$,
      $#ptyguarded($D$, $b$, $#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$, $a$)$,
    ) $,
  )
],
  caption: [Type variables of a declared type below a function-pointer type or a give-back],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PosLifetime-SharedBorrow-Lft],
      $"variance" != #vcontra$,
      $#pposlft($D$, $"variance"$, $#tshrb($alpha$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-SharedBorrow],
      $#pposlft($D$, $"variance"$, $tau$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tshrb($kappa^?$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-MutableBorrow-Lft],
      $"variance" != #vcontra$,
      $#pposlft($D$, $"variance"$, $#tmutb($alpha$, $tau_(p)$, $tau_(c)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-MutableBorrow-Promise],
      $#pposlft($D$, $#vinv$, $tau_(p)$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-MutableBorrow-Current],
      $#pposlft($D$, $#vinv$, $tau_(c)$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-Box],
      $#pposlft($D$, $"variance"$, $tau$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tbox($tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-Tuple],
      $i < #kw("len")\(tau s\) quad #pposlft($D$, $"variance"$, $tau s_(i)$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#ttuple($tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-Adt-Lft],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(#ov($kappa^?$)\) quad #dlookupeq($D$, $T$, $T_(d)$)$, $#ov($kappa^?$)_(i) = alpha quad #vcompose($"variance"$, $#dlftvariance($T_(d)$, $i$)$) != #vcontra$),
      $#pposlft($D$, $"variance"$, $#tadt($T$, $#ov($kappa^?$)$, $tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-Adt-Arg],
      grid(columns: 1, align: center, row-gutter: 0.5em, $j < #kw("len")\(tau s\) quad #dlookupeq($D$, $T$, $T_(d)$)$, $#pposlft($D$, $#vcompose($"variance"$, $#dtyvariance($T_(d)$, $j$)$)$, $tau s_(j)$, $alpha$)$),
      $#pposlft($D$, $"variance"$, $#tadt($T$, $#ov($kappa^?$)$, $tau s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-Cons],
      $k < #kw("len")\(upsilon s\) quad #pposlft($D$, $"variance"$, $upsilon s_(k)$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-FnPtr-Param],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k < #kw("len")\(tau s\)$, $#pposlft($D$, $#vreverse($"variance"$)$, $tau s_(k)$, $alpha$)$),
      $#pposlft($D$, $"variance"$, $#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-FnPtr-Out],
      $#pposlft($D$, $"variance"$, $tau_(o)$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-IfThenElse],
      $tau = tau_(0) or tau = tau_(1) quad #pposlft($D$, $"variance"$, $tau$, $alpha$)$,
      $#pposlft($D$, $"variance"$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $alpha$)$,
    ) $,
  )
],
  caption: [Lifetimes of a BC type at a non-contravariant position],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PosOccurrence-SharedBorrow-Lft],
      $"variance" != #vcontra$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tshrb($alpha$, $tau$)$, $Gamma$, $K$, $B$, $alpha$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-SharedBorrow],
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tshrb($kappa^?$, $tau$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-MutableBorrow-Lft],
      $"variance" != #vcontra$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tmutb($alpha$, $tau_(p)$, $tau_(c)$)$, $Gamma$, $K$, $B$, $alpha$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-MutableBorrow-Promise],
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $#vinv$, $tau_(p)$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-MutableBorrow-Current],
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $#vinv$, $tau_(c)$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tmutb($kappa^?$, $tau_(p)$, $tau_(c)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PosOccurrence-Box],
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tbox($tau$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $,
    $ #nrule(
      name: [PosOccurrence-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $i < #kw("len")\(tau s\)$, $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $tau s_(i)$, $Gamma'$, $K'$, $B'$, $o$)$),
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#ttuple($tau s$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-Adt-Lft],
      $i < #kw("len")\(#ov($kappa^?$)\) quad #dlookupeq($D$, $T$, $T_(d)$) quad #ov($kappa^?$)_(i) = alpha quad #vcompose($"variance"$, $#dlftvariance($T_(d)$, $i$)$) != #vcontra$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tadt($T$, $#ov($kappa^?$)$, $tau s$)$, $Gamma$, $K$, $B$, $alpha$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-Adt-Arg],
      grid(columns: 1, align: center, row-gutter: 0.5em, $j < #kw("len")\(tau s\) quad #dlookupeq($D$, $T$, $T_(d)$)$, $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $#vcompose($"variance"$, $#dtyvariance($T_(d)$, $j$)$)$, $tau s_(j)$, $Gamma'$, $K'$, $B'$, $o$)$),
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tadt($T$, $#ov($kappa^?$)$, $tau s$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-Cons],
      $k < #kw("len")\(upsilon s\) quad #pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $upsilon s_(k)$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [PosOccurrence-FnPtr-Param],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k < #kw("len")\(tau s\) quad #pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($K$)$)$, $#plfts($Gamma_(b)$)$)$, $G$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$)$)$)$, $#pposocc($Gamma_(b)$, $G$, $D$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C$)$)$, $#fsetunion($K$, $#pstored($#topen($beta s$, $C$)$)$)$, $#kw("if") thin "variance" = #vcontra thin #kw("then") thin B thin #kw("else") thin (B plus.double beta s)$, $#vreverse($"variance"$)$, $#topen($beta s$, $tau s_(k)$)$, $Gamma'$, $K'$, $B'$, $o$)$),
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [PosOccurrence-FnPtr-Out],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($K$)$)$, $#plfts($Gamma_(b)$)$)$, $G$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$)$)$)$, $#pposocc($Gamma_(b)$, $G$, $D$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C$)$)$, $#fsetunion($K$, $#pstored($#topen($beta s$, $C$)$)$)$, $#kw("if") thin "variance" = #vcontra thin #kw("then") thin B thin #kw("else") thin (B plus.double beta s)$, $"variance"$, $#topen($beta s$, $tau_(o)$)$, $Gamma'$, $K'$, $B'$, $o$)$),
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tfnptr($n$, $C$, $tau s$, $tau_(o)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PosOccurrence-IfThenElse],
      $tau = tau_(0) or tau = tau_(1) quad #pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_(b)$, $G$, $D$, $Gamma$, $K$, $B$, $"variance"$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $)
],
  caption: [Output occurrences of a BC type, with the binders opened],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Safe-Anchor],
      grid(columns: 1, align: center, row-gutter: 0.5em, $r in Gamma_(b)."frozen" quad forall g in G, (g, r) in #lanchors($Gamma_(b)$)$, $#jlftlive($#lkillset($Gamma_(b)$, $G$)$, $r$) quad #ppath($K$, $r$, $o$)$),
      $#psafe($Gamma_(b)$, $G$, $Gamma$, $K$, $B$, $o$)$,
    ) $,
    $ #nrule(
      name: [Safe-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $r in Gamma_(b)."frozen" quad forall g in G, (g, r) in #lanchors($Gamma_(b)$)$, $#jlftlive($#lkillset($Gamma_(b)$, $G$)$, $r$) quad #ppath($K$, $r$, $d$) quad #jlftdead($Gamma$, $d$)$),
      $#psafe($Gamma_(b)$, $G$, $Gamma$, $K$, $B$, $o$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Safe-Bound],
      $o in B quad forall gamma, (#lconstr($o$, $gamma$)) in K arrow.r.double #psafe($Gamma_(b)$, $G$, $Gamma$, $K$, $B$, $gamma$)$,
      $#psafe($Gamma_(b)$, $G$, $Gamma$, $K$, $B$, $o$)$,
    ) $)
],
  caption: [Safe output occurrences],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SubtypeMixed-Refl],
      $$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau_(0)$, $tau_(1)$)$, $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau_(1)$, $tau_(2)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau_(0)$, $tau_(2)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-Literal-Value],
      $$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $emptyset$, $tau'_(p)$, $tau_(p)$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SubtypeMixed-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftge($Gamma$, $beta^?$, $beta'^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#plftfilter($Gamma$, $beta^?$, $Α$)$, $tau_(p)$, $tau'_(p)$)$, $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $emptyset$, $tau'_(f)$, $tau_(f)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-ReservedBorrow-Activate],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-ReservedBorrow-Right],
      $$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $emptyset$, $tau'_(p)$, $tau_(p)$)$, $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#plftfilter($Gamma$, $alpha^?$, $Α$)$, $tau_(c)$, $tau'_(c)$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau_(f)$, $tau'_(f)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$) quad #jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $emptyset$, $#llfalse$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-ReservedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tmutl($beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#fsetinsert($beta^?$, $Α$)$, $tau$, $tau'$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan-Subsumed],
      grid(columns: 1, align: center, row-gutter: 0.5em, $beta^? in Α quad #jlftle($Gamma$, $alpha^?$, $beta^?$)$, $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-Box],
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-Bot],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#llfalse$, $tau$) quad #jcompat($D$, $tau_(b)$, $tau$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubmixed($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$, $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#lltrue$, $tau$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan-Same],
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan-Right],
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#fsetinsert($alpha^?$, $Α$)$, $tau$, $tau'$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-Tuple],
      $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [SubtypeMixed-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $#ov($alpha^?$)_(i)$, $#ov($alpha'^?$)_(i)$)$, $forall j < #kw("len")\(tau s\), #vsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$, $& forall j < #kw("len")\(tau s\), epsilon != #polcirc \
  & quad arrow.r.double #ptyparamguarded($D$, $T_(d)$, $j$) \
  & quad arrow.r.double #vsubtype($D$, $#tobc($Delta$)$, $Gamma$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\) quad forall k < #kw("len")\(upsilon s\), #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$) = tau f$, $#kw("len")\(tau f\) = #kw("len")\(upsilon s\) quad forall k < #kw("len")\(tau f\), #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s'$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-FnPtr],
      $#jsubtype($D$, $#tobc($Delta$)$, $#lkillset($Gamma$, $G$)$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $#polcirc$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-FnPtr-Pos],
      grid(columns: 1, align: center, row-gutter: 0.5em, $epsilon in #fsetinsert($#polpos($Gamma_(b)$)$, $#fsetsingleton($#polpm($Gamma_(b)$)$)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($Gamma_(b)$)$)$, $G$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$, $#plfts($#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$)$)$, $#pclosed($#topen($beta s$, $C'$)$) quad #pclosed($#topen($beta s$, $C$)$) quad #lftsatisfies($#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $#topen($beta s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #jsubmixed($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $G$, $#polneg($Gamma_(b)$)$, $emptyset$, $#topen($beta s$, $tau s'_(k)$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#jsubmixed($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $G$, $#polpos($Gamma_(b)$)$, $emptyset$, $#topen($beta s$, $tau$)$, $#topen($beta s$, $tau'$)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-FnPtr-Link],
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $#polneg($Gamma_(b)$)$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $#polpm($Gamma_(b)$)$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-FnPtr-Neg-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $G' <= G quad #jsubtype($D$, $#tobc($Delta$)$, $#lkillset($Gamma$, $G'$)$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$) quad #ppuretype($#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$, $#pprotected($Gamma_(b)$, $G'$, $D$, $Gamma$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$),
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $#polneg($Gamma_(b)$)$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-FnPtr-Neg-Local],
      $#jsubtype($D$, $#tobc($Delta$)$, $Gamma$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $#polneg($Gamma_(b)$)$, $Α$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SubtypeMixed-Symbolic-Elim],
      $$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tsymb($s$, $tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SymbolicSubtype],
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tlit($tau_("lit")$)$, $#tlit($tau'_("lit")$)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau'_("lit")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SubtypeMixed-IfThenElse],
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau_(0)$, $tau'_(0)$) quad #jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $tau_(1)$, $tau'_(1)$)$,
      $#jsubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $)
],
  caption: [Mixed subtyping rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ForgettableMixed-Var],
      $#jtyforget($Delta$, $"name"$)$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Box],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $#lltrue$, $tau$)$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Literal],
      $$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-SharedBorrow],
      $$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Bot],
      $$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-FnPtr],
      $$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tfnptr($n$, $C$, $tau s$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ForgettableMixed-Tuple],
      $forall i < #kw("len")\(tau s\), #jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $tau s_(i)$)$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#ttuple($tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ForgettableMixed-MutableLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$)$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta^?$, $tau$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ForgettableMixed-SharedLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $tau$) quad "inside" or (#jlftdead($Gamma$, $beta^?$) or (exists gamma^?, gamma^? in Α and #jlftle($Gamma$, $beta^?$, $gamma^?$)))$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tshrl($beta^?$, $tau$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ForgettableMixed-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubmixed($D$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $G$, $epsilon$, $emptyset$, $tau_(c)$, $tau_(p)$)$, $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $emptyset$, $#lltrue$, $tau_(c)$)$),
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-ReservedBorrow],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ForgettableMixed-ReservedLoan],
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$) quad #jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tmutl($beta^?$, $tau_(f)$)$)$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [ForgettableMixed-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\)$, $#padtlftforgettable($D$, $Gamma$, $T$, $#ov($alpha^?$)$) quad forall j < #kw("len")\(tau s\), T_(d)."forget"_(j) = #lltrue arrow.r.double #jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $emptyset$, $#llfalse$, $tau s_(j)$)$, $& forall j < #kw("len")\(tau s\), epsilon != #polcirc \
  & quad arrow.r.double T_(d)."forget"_(j) = #lltrue \
  & quad arrow.r.double #ptyparamguarded($D$, $T_(d)$, $j$) \
  & quad arrow.r.double #jforgetbc($D$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $#llfalse$, $tau s_(j)$)$),
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ForgettableMixed-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad n < #kw("len")\(T_(d)."constructors"\)$, $#kw("len")\(upsilon s\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad forall k < #kw("len")\(upsilon s\), #jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $upsilon s_(k)$)$),
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ForgettableMixed-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(#ov($alpha^?$)\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau s\) quad #kw("len")\(T_(d)."constructors"\) = 1$, $#dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$) = tau f quad forall k < #kw("len")\(tau f\), #jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $tau f_(k)$)$),
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ForgettableMixed-Symbolic],
      $$,
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tsymb($s$, $tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $tau_(0)$)$, $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $tau_(1)$)$),
      $#jforgetmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $Α$, $"inside"$, $#tite($s$, $tau_(0)$, $tau_(1)$)$)$,
    ) $,
  )
],
  caption: [Mixed forgettability rules],
)

#v(2em)

#figure(
[
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtypeMixed-Refl],
      $$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(0)$, $tau_(1)$)$, $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(1)$, $tau_(2)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(0)$, $tau_(2)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-Literal-Value],
      $$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tlit($#tlit($"lit"$)$)$, $#vtype($"lit"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau'_(p)$, $tau_(p)$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(c)$, $tau'_(c)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedLoan],
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-ReservedBorrow],
      $#jlftle($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftge($Gamma$, $beta^?$, $beta'^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(p)$, $tau'_(p)$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau'_(f)$, $tau_(f)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tresb($alpha'^?$, $tau'_(p)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-ReservedBorrow-Activate],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-ReservedBorrow-Right],
      $$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tmutb($beta^?$, $tau_(f)$, $tau_(p)$)$, $#tresb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $alpha'^?$) quad #jlftle($Gamma$, $beta^?$, $beta'^?$) quad #jcompat($D$, $tau_(p)$, $tau'_(p)$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(c)$, $tau'_(c)$)$, $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(f)$, $tau'_(f)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tresl($alpha'^?$, $tau'_(p)$, $tau'_(c)$, $beta'^?$, $tau'_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-ReservedLoan-Activate],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$, $#tmutl($beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-ReservedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($D$, $tau_(p)$, $tau_(c)$) quad #jcompat($D$, $tau_(c)$, $tau_(f)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tmutl($beta^?$, $tau_(f)$)$, $#tresl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtypeMixed-Box],
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-Bot],
      $#jcompat($D$, $tau$, $tau_(p)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $#tbot($tau_(p)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedLoan-Left],
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableLoan-Right],
      $#jssubmixed($D$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedLoan-Right],
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $tau'$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-Tuple],
      $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [SharedSubtypeMixed-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(#ov($alpha^?$)\), #vlftcomp($Gamma$, $#dlftvariance($T_(d)$, $i$)$, $#ov($alpha^?$)_(i)$, $#ov($alpha'^?$)_(i)$)$, $forall j < #kw("len")\(tau s\), #vssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$, $& forall j < #kw("len")\(tau s\), epsilon != #polcirc \
  & quad arrow.r.double #ptyparamguarded($D$, $T_(d)$, $j$) \
  & quad arrow.r.double #vssubtype($D$, $#tobc($Delta$)$, $Gamma$, $#dtyvariance($T_(d)$, $j$)$, $tau s_(j)$, $tau s'_(j)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tcons($T$, $n$, $tau s'$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-Cons-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha'^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #dfieldtypes($T_(d)$, $n$, $#ov($alpha'^?$)$, $tau s'$) = tau f$, $#kw("len")\(upsilon s\) = #kw("len")\(tau f\) quad forall k < #kw("len")\(upsilon s\), #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tcons($T$, $n$, $tau s$, $upsilon s$)$, $#tadt($T$, $#ov($alpha'^?$)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-Adt-Struct],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad #kw("len")\(#ov($alpha^?$)\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(T_(d)."constructors"\) = 1 quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $tau s'_(j)$) quad #dfieldtypes($T_(d)$, $0$, $#ov($alpha^?$)$, $tau s$) = tau f$, $#kw("len")\(tau f\) = #kw("len")\(upsilon s\) quad forall k < #kw("len")\(tau f\), #jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau f_(k)$, $upsilon s_(k)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tadt($T$, $#ov($alpha^?$)$, $tau s$)$, $#tcons($T$, $0$, $tau s'$, $upsilon s$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-FnPtr],
      $#jssubtype($D$, $#tobc($Delta$)$, $#lkillset($Gamma$, $G$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $#polcirc$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Pos],
      grid(columns: 1, align: center, row-gutter: 0.5em, $epsilon in #fsetinsert($#polpos($Gamma_(b)$)$, $#fsetsingleton($#polpm($Gamma_(b)$)$)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($Gamma_(b)$)$)$, $G$)$, $#plfts($#tfnptr($n$, $C$, $tau s$, $tau$)$)$)$, $#plfts($#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$)$)$, $#pclosed($#topen($beta s$, $C'$)$) quad #pclosed($#topen($beta s$, $C$)$) quad #lftsatisfies($#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $#topen($beta s$, $C$)$)$, $forall k < #kw("len")\(tau s\), #jssubmixed($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $G$, $#polneg($Gamma_(b)$)$, $#topen($beta s$, $tau s'_(k)$)$, $#topen($beta s$, $tau s_(k)$)$)$, $#jssubmixed($D$, $Delta$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C'$)$)$, $G$, $#polpos($Gamma_(b)$)$, $#topen($beta s$, $tau$)$, $#topen($beta s$, $tau'$)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Link],
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $#polneg($Gamma_(b)$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $#polpm($Gamma_(b)$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Neg-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $G' <= G quad #jssubtype($D$, $#tobc($Delta$)$, $#lkillset($Gamma$, $G'$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$) quad #ppuretype($#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$, $#pprotected($Gamma_(b)$, $G'$, $D$, $Gamma$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $#polneg($Gamma_(b)$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Neg-Local],
      $#jssubtype($D$, $#tobc($Delta$)$, $Gamma$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $#polneg($Gamma_(b)$)$, $#tfnptr($n$, $C$, $tau s$, $tau$)$, $#tfnptr($n$, $C'$, $tau s'$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtypeMixed-Symbolic-Elim],
      $$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tsymb($s$, $tau_("lit")$)$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SymbolicSubtype],
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tlit($tau_("lit")$)$, $#tlit($tau'_("lit")$)$)$,
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tsymb($s$, $tau_("lit")$)$, $#tsymb($s$, $tau'_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(0)$, $tau'_(0)$)$, $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $tau_(1)$, $tau'_(1)$)$),
      $#jssubmixed($D$, $Delta$, $Gamma$, $G$, $epsilon$, $#tite($s$, $tau_(0)$, $tau_(1)$)$, $#tite($s$, $tau'_(0)$, $tau'_(1)$)$)$,
    ) $,
  )
],
  caption: [Mixed shared subtyping rules],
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(T_(d)."lifetimes"\) = #kw("len")\(alpha s\) quad #kw("len")\(T_(d)."typeVars"\) = #kw("len")\(tau "args"\)$, $forall alpha in alpha s, #jlftlive($Gamma$, $alpha$) quad forall tau in tau "args", #pwellformed($D$, $#tobc($Delta$)$, $tau$) quad #kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1$, $Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(upsilon s\) = #kw("len")\("ops"\)$, $forall k < #kw("len")\("ops"\), #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\(upsilon s, k\)\), Omega s_(k)\)$, $"ops"_(k)$, $upsilon s_(k)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\(upsilon s, k\)\), Omega s_((k + 1))\)$)$, $#dfieldtypes($T_(d)$, $n$, $alpha s$, $tau "args"$) = tau f quad #kw("len")\(upsilon s\) = #kw("len")\(tau f\)$, $forall k < #kw("len")\(upsilon s\), #jcompat($D$, $upsilon s_(k)$, $tau f_(k)$)$),
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $#ocons($T$, $n$, $alpha s$, $tau "args"$, $"ops"$)$, $#avadt($T$, $n$, $#lltrue$, $#pnone$, $tau "args"$, $upsilon s$)$, $Omega'$)$,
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #jcompat($D$, $tau_(p)$, $#tobc($v_(c)$)$) quad #jallvalid($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $#avml($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rmutbrw($p$)$, $#avmb($ell$, $alpha$, $beta$, $tau_(p)$, $tau_(p)$, $v_(c)$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jshared_type($D$, $Delta$, $Gamma$, $v_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $#avsl($#lltrue$, $ell$, $alpha$, $v_(a)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($p$)$, $#avsb($ell$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenlargecyc($Gamma$, $Omega$, $Omega_(1)$) quad #jplaceg($Gamma$, $Omega_(1)$, $p$, $#kimmut$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $π_(b)$) quad #jenvread($Omega_(1)$, $π_(l)$, $#avsl($"vis"_(l)$, $ell$, $alpha_(l)^?$, $v_(l)$)$)$, $#jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$) quad #jplaceval($Gamma$, $Omega_(1)$, $π_(l) plus.double [#ploan]$, $v_(l)$, $P$, $#kderef($beta$)$, $v_(a)$, $π'$) quad #jshared_type($D$, $Delta$, $Gamma$, $v_(a)$, $tau_(c)$)$, $#jallvalid($Gamma$, $tau_(c)$) quad #efresh($Omega_(1)$, $ell'$) quad #jenvwrite($Omega_(1)$, $π'$, $#avsl($#llfalse$, $ell'$, $beta$, $v_(a)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#avsb($ell'$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenlargecyc($Gamma$, $Omega$, $Omega_(1)$) quad #jplaceg($Gamma$, $Omega_(1)$, $p$, $#knoshrderef$, $#avsl($#lltrue$, $ell$, $alpha$, $v_(l)$)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jplaceval($Gamma$, $Omega_(1)$, $π plus.double [#ploan]$, $v_(l)$, $P$, $#kderef($beta$)$, $v_(a)$, $π'$) quad #jshared_type($D$, $Delta$, $Gamma$, $v_(a)$, $tau_(c)$) quad #jallvalid($Gamma$, $tau_(c)$) quad #efresh($Omega_(1)$, $ell'$)$, $#jenvwrite($Omega_(1)$, $π'$, $#avsl($#llfalse$, $ell'$, $beta$, $v_(a)$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#avsb($ell'$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #efresh($Omega$, $ell$) quad #jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$) quad #jlftle($Gamma$, $alpha$, $beta$) quad #jcompat($D$, $tau_(p)$, $#tobc($v_(c)$)$)$, $#jcompat($D$, $tau_(p)$, $tau_(f)$) quad #jallvalid($Gamma$, $tau_(p)$) quad #jallvalid($Gamma$, $tau_(f)$) quad #jenvwrite($Omega$, $π$, $#avrl($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $v_(c)$, $#lltrue$, $beta$, $beta$, $tau_(f)$, $#nil$)$, $Omega'$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#erbrw($p$)$, $#avrb($#lltrue$, $ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$, $beta$, $beta$, $tau_(f)$, $tau_(f)$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $#avlit($q$, $(#llfalse, #lvbool($b$))$)$, $Omega'$) quad #tobc($(#avlit($q$, $(#llfalse, #lvbool($b$))$))$) = #tlit($#tbool$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $o$)$, $#avlit($#pnone$, $(#llfalse, #lvbool($(not b)$))$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($q_(0)$, $(#llfalse, #lvu32($n$))$)$, $Omega_(1)$) quad #tobc($(#avlit($q_(0)$, $(#llfalse, #lvu32($n$))$))$) = #tlit($#tu32$)$, $#jevalop($D$, $Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($q_(1)$, $(#llfalse, #lvu32($m$))$)$, $Omega'$) quad #tobc($(#avlit($q_(1)$, $(#llfalse, #lvu32($m$))$))$) = #tlit($#tu32$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rbinop($#badd$, $o_(1)$, $o_(2)$)$, $#avlit($#pnone$, $(#llfalse, #lvu32($(n + m)$))$)$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($D$, $Delta$, $Gamma$, $Omega$, $o$, $v_("inner")$, $Omega'$)$,
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#rnew($o$)$, $#tbox($v_("inner")$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Rv-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(kappa s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $#pfreshv($n$, $beta s$, $#fsetunion($#fsetunion($#plfts($Gamma$)$, $#plfts($kappa s$)$)$, $#plfts($tau s$)$)$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$) = #tfnptr($n$, $C$, $tau s'$, $tau'$)$, $forall kappa in kappa s, #jlftlive($#laddlivev($Gamma$, $beta s$)$, $#topen($beta s$, $kappa$)$) quad forall tau_(j) in tau s, #jalllive($Gamma$, $tau_(j)$)$, $forall tau_(j) in tau s, #pwellformed($D$, $#tobc($Delta$)$, $tau_(j)$)$, $forall j, forall tau_(j), tau s_(j) = tau_(j) arrow.r.double #dmoveclause($f_(d)$, $j$) arrow.r.double #vmoveable($D$, $#tobc($Delta$)$, $tau_(j)$)$, $& forall j, forall tau_(j), tau s_(j) = tau_(j) \
  & quad arrow.r.double #dforgetclause($f_(d)$, $j$) \
  & quad arrow.r.double #jforgetbc($D$, $#tobc($Delta$)$, $#lextend($Gamma$, $beta s$, $#topen($beta s$, $C$)$)$, $emptyset$, $#llfalse$, $tau_(j)$)$, $forall tau_(j) in tau s, #pcallable($D$, $#tobc($Delta$)$, $Gamma$, $tau_(j)$)$, $#pcallable($D$, $#tobc($Delta$)$, $Gamma$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$)$)$),
      $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $#efnptr($f$, $n$, $kappa s$, $tau s$)$, $#avfnptr($f$, $tau s$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$)$, $#tfnsig($D$, $f$, $beta s$, $#topen($beta s$, $kappa s$)$, $tau s$)$)$, $Omega$)$,
    ) $))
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($D$, $Delta$, $Gamma$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$)$, $#jplaceg($Gamma$, $Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$)$, $#jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_("dest")$)$, $#poverwritable($#econsanon($v_("rv")$, $Omega_(1)$)$, $v_("dest")$)$, $#jcompat($D$, $v_("rv")$, $v_("dest")$) quad #jenvwrite($Omega_(1)$, $π_("dest")$, $v_("rv")$, $Omega_(2)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eassign($p$, $"rv"$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega_(2)$, $v_("dest")$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Free],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tbox($v$)$, $π$) quad #jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v$)$, $#poverwritable($Omega$, $v$) quad #jcompat($D$, $tau_(b)$, $#tbox($#tobc($v$)$)$)$, $#jenvwrite($Omega$, $π$, $#avbot($#pnone$, $tau_(b)$)$, $Omega_(1)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#efree($p$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega_(1)$, $v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Branch],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avlit($q$, $("transparent", "lv")$)$, $π$)$, $"branches"_("lv") = b_(i) quad #jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $b_(i)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $"fallback"^?$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avlit($q$, $("transparent", "lv")$)$, $π$)$, $"lv" in.not "branches" quad #jevalblockfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $b_("other")$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n$, $#eswitch($p$, $"branches"$, $b_("other")$)$, $o$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Match],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avadt($T$, $c$, $"cons"$, $#ov($alpha^?$)^?$, $tau s$, $"vs"$)$, $π$) quad "branches"_(c) = b_(l) quad #jrefine($D$, $Delta$, $Gamma$, $Omega$, $Omega_(l)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega_(l)$, $n$, $b_(l)$, $o$)$),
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
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Loop-Continue],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(1)$) quad #jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega_(1)$)$, $forall gamma in Gamma."frozen", forall gamma' in Gamma."frozen", #jlftle($Gamma_(1)$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$) quad #jallvalid($Gamma_(1)$, $Omega_(1)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $n'$, $b$, $#ostate($#rcontinue($0$)$, $Gamma'$, $Omega'$)$) quad #jevalstmtfuel($D$, $Delta$, $Gamma'$, $Omega'$, $n'$, $#eloop($b$)$, $o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#eloop($b$)$, $o$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Loop-Exit],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftctxle($Gamma$, $Gamma_(1)$) quad #jsubenv($D$, $Delta$, $Gamma$, $Omega$, $Omega_(1)$)$, $forall gamma in Gamma."frozen", forall gamma' in Gamma."frozen", #jlftle($Gamma_(1)$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$) quad #jallvalid($Gamma_(1)$, $Omega_(1)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma_(1)$, $Omega_(1)$, $n'$, $b$, $o$) quad #olift($o$) = o'$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#eloop($b$)$, $o'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \(k\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type_mixed($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma$, $alpha s$, $tau s$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#jsubenv($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $#ostate($#rreturn$, $Gamma'$, $Omega'_(1)$)$) quad #jlftctxle($Gamma'$, $#lfreezeall($Gamma$)$)$, $#jplaceg($Gamma'$, $Omega'_(1)$, $#xout$, $#kmut$, $v_(o)$, $π_(o)$) quad #jsubv($D$, $Delta$, $Gamma'$, $emptyset$, $#loansOf($Omega'_(1)$)$, $v_(o)$, $v_("out")$) quad #jenvwrite($Omega'_(1)$, $π_(o)$, $v_("out")$, $Omega'_(2)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(2)$)$), #poverwritable($Omega'_(2)$, $"bv"."snd"$) quad #jevalop($D$, $Delta$, $Gamma'$, $Omega'_(2)$, $#omove($#xout$)$, $v_("out")$, $Omega'_(3)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(3)$)$), #jforgetv($D$, $Delta$, $Gamma'$, $emptyset$, $#llfalse$, $"bv"."snd"$) quad #jplaceg($Gamma$, $#epopframe($Omega'_(3)$)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$)$, $#jcompat($D$, $v_("out")$, $v_("dest")$) quad #jforgetv($D$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_("dest")$) quad #poverwritable($#econsanon($v_("out")$, $#epopframe($Omega'_(3)$)$)$, $v_("dest")$)$, $#jenvwrite($#epopframe($Omega'_(3)$)$, $π_("dest")$, $v_("out")$, $Omega'_(5)$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecall($p$, $f$, $alpha s$, $tau s$, $"ops"$)$, $#ostate($#runit$, $Gamma$, $#epushanon($Omega'_(5)$, $v_("dest")$)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-Call-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $f$, $f_(d)$) quad #kw("len")\(alpha s\) = #kw("len")\(f_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall tau in tau s, #pwellformed($D$, $#tobc($Delta$)$, $tau$) quad #kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double alpha s_(i) = #tsubst($sigma$, $alpha$)$, $forall j, forall a, f_(d)."typeVars"_(j) = a arrow.r.double tau s_(j) = #tsubst($sigma$, $a$) quad Omega s \(0\) = Omega$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \(k\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type_mixed($D$, $Delta$, $Gamma$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma$, $alpha s$, $tau s$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#jsubenv($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeall($Gamma$)$, $#epushcallframe($Omega_(c)$, $Omega s \(#kw("len")\("ops"\)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $o$) quad #oisabort($o$) or #oisoutoffuel($o$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma_(0)$, $Omega_(r)$) quad #jevalop($D$, $Delta$, $Gamma_(0)$, $Omega_(r)$, $"op"$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $Omega s \(1\)$) quad #jlftlive($Gamma_(0)$, $gamma$)$, $gamma in G quad G <= #lghosts($Gamma_(0)$) quad forall alpha, #jlftlive($#lkillset($Gamma_(0)$, $G$)$, $alpha$) arrow.r.double #jlftle($Gamma_(0)$, $gamma$, $alpha$) quad #dlookupeq($D$, $f$, $f_(d)$)$, $#kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double #jlftlive($Gamma_(0)$, $#tsubst($sigma$, $alpha$)$) quad #kw("len")\(tau s''\) = #kw("len")\(tau s\)$, $forall j, forall tau, forall tau'', tau s_(j) = tau arrow.r.double tau s''_(j) = tau'' arrow.r.double #preinst($Gamma_(0)$, $tau$, $tau''$)$, $forall j, forall a, forall tau'', f_(d)."typeVars"_(j) = a arrow.r.double tau s''_(j) = tau'' arrow.r.double #tsubst($sigma$, $a$) = #pcollapse($#lkillset($Gamma_(0)$, $G$)$, $gamma$, $tau''$)$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma_(0)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 2)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type_mixed($D$, $Delta$, $Gamma_(0)$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $forall a in f_(d)."typeVars", #pwellformed($D$, $#tobc($Delta$)$, $#tsubst($sigma$, $a$)$) quad forall c in f_(d)."lifetimeConstraints", #jlftle($Gamma_(0)$, $#tsubst($sigma$, $c."shorter"$)$, $#tsubst($sigma$, $c."longer"$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma_(0)$, $#kw("map")\(#tsubst($sigma$), f_(d)."lifetimes"\)$, $#kw("map")\(#tsubst($sigma$), f_(d)."typeVars"\)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#jsubenv($D$, $Delta$, $#lfreezeptr($Gamma_(0)$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeptr($Gamma_(0)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $#ostate($#rreturn$, $Gamma'$, $Omega'_(1)$)$) quad #jlftctxle($Gamma'$, $#lfreezeptr($Gamma_(0)$)$)$, $#jplaceg($Gamma'$, $Omega'_(1)$, $#xout$, $#kmut$, $v_(o)$, $π_(o)$) quad #jsubv($D$, $Delta$, $Gamma'$, $emptyset$, $#loansOf($Omega'_(1)$)$, $v_(o)$, $v_("out")$) quad #jenvwrite($Omega'_(1)$, $π_(o)$, $v_("out")$, $Omega'_(2)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(2)$)$), #poverwritable($Omega'_(2)$, $"bv"."snd"$) quad #jevalop($D$, $Delta$, $Gamma'$, $Omega'_(2)$, $#omove($#xout$)$, $v_("out")$, $Omega'_(3)$)$, $forall "bv" in #ebindings($#ecurframe($Omega'_(3)$)$), #jforgetv($D$, $Delta$, $Gamma'$, $emptyset$, $#llfalse$, $"bv"."snd"$) quad #jplaceg($Gamma_(0)$, $#epopframe($Omega'_(3)$)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$)$, $#jcompat($D$, $v_("out")$, $v_("dest")$) quad #jforgetv($D$, $Delta$, $Gamma_(0)$, $emptyset$, $#llfalse$, $v_("dest")$) quad #poverwritable($#econsanon($v_("out")$, $#epopframe($Omega'_(3)$)$)$, $v_("dest")$)$, $#jenvwrite($#epopframe($Omega'_(3)$)$, $π_("dest")$, $v_("out")$, $Omega'_(5)$) quad #jreorg($D$, $Delta$, $Gamma_(0)$, $#epushanon($Omega'_(5)$, $v_("dest")$)$, $Gamma$, $Omega''$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $#ostate($#runit$, $Gamma$, $Omega''$)$)$,
    ) $))
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma_(0)$, $Omega_(r)$) quad #jevalop($D$, $Delta$, $Gamma_(0)$, $Omega_(r)$, $"op"$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $Omega s \(1\)$) quad #jlftlive($Gamma_(0)$, $gamma$)$, $gamma in G quad G <= #lghosts($Gamma_(0)$) quad forall alpha, #jlftlive($#lkillset($Gamma_(0)$, $G$)$, $alpha$) arrow.r.double #jlftle($Gamma_(0)$, $gamma$, $alpha$) quad #dlookupeq($D$, $f$, $f_(d)$)$, $#kw("len")\("ops"\) = #kw("len")\(f_(d)."inputs"\) quad #kw("len")\(tau s\) = #kw("len")\(f_(d)."typeVars"\)$, $forall i, forall alpha, f_(d)."lifetimes"_(i) = alpha arrow.r.double #jlftlive($Gamma_(0)$, $#tsubst($sigma$, $alpha$)$) quad #kw("len")\(tau s''\) = #kw("len")\(tau s\)$, $forall j, forall tau, forall tau'', tau s_(j) = tau arrow.r.double tau s''_(j) = tau'' arrow.r.double #preinst($Gamma_(0)$, $tau$, $tau''$)$, $forall j, forall a, forall tau'', f_(d)."typeVars"_(j) = a arrow.r.double tau s''_(j) = tau'' arrow.r.double #tsubst($sigma$, $a$) = #pcollapse($#lkillset($Gamma_(0)$, $G$)$, $gamma$, $tau''$)$, $& forall k < #kw("len")\("ops"\), forall "op"_(k), "ops"_(k) = "op"_(k) \
  & quad arrow.r.double #jevalop($D$, $Delta$, $Gamma_(0)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 1)\)\)$, $"op"_(k)$, $upsilon s \(k\)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("map")\(upsilon s, #kw("range")\(k\)\)\), Omega s \((k + 2)\)\)$)$, $forall k < #kw("len")\("ops"\), forall x, forall tau, f_(d)."inputs"_(k) = (x, tau) arrow.r.double #phas_type_mixed($D$, $Delta$, $Gamma_(0)$, $emptyset$, $upsilon s \(k\)$, $#tsubst($sigma$, $tau$)$)$, $forall a in f_(d)."typeVars", #pwellformed($D$, $#tobc($Delta$)$, $#tsubst($sigma$, $a$)$) quad forall c in f_(d)."lifetimeConstraints", #jlftle($Gamma_(0)$, $#tsubst($sigma$, $c."shorter"$)$, $#tsubst($sigma$, $c."longer"$)$)$, $#psubstfresh($sigma$, $f_(d)$, $Gamma_(0)$, $#kw("map")\(#tsubst($sigma$), f_(d)."lifetimes"\)$, $#kw("map")\(#tsubst($sigma$), f_(d)."typeVars"\)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#jsubenv($D$, $Delta$, $#lfreezeptr($Gamma_(0)$)$, $#epushcallframe($#denvcall($f_(d)$, $sigma$, $upsilon s$)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$)$, $#jevalblockfuel($D$, $Delta$, $#lfreezeptr($Gamma_(0)$)$, $#epushcallframe($Omega_(c)$, $Omega s \((#kw("len")\("ops"\) + 1)\)$)$, $n'$, $#tsubst($sigma$, $f_(d)."body"$)$, $o$) quad #oisabort($o$) or #oisoutoffuel($o$)$),
      $#jevalstmtfuel($D$, $Delta$, $Gamma$, $Omega$, $n' + 1$, $#ecallptr($p$, $"op"$, $alpha s$, $"ops"$)$, $o$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Eval-Switch-Symbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $"branches"."dom" = #fsetinsert($#lvbool($#lltrue$)$, $#fsetsingleton($#lvbool($#llfalse$)$)$) quad "branches"_(#lvbool($#lltrue$)) = b_("true") quad "branches"_(#lvbool($#llfalse$)) = b_("false") quad #jplaceg($Gamma$, $#tobc($Omega$)$, $p$, $#kimmut$, $#tsymb($s$, $#tbool$)$, $π_("BC")$)$, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avlit($q$, $("transparent", #lvbool($c$))$)$, $π$) quad #jexpand($s$, $c$, $Omega$, $Omega_(c)$)$, $#jevalblockfuel($D$, $Delta$, $Gamma$, $Omega_(c)$, $n$, $#kw("if") thin c thin #kw("then") thin b_("true") thin #kw("else") thin b_("false")$, $o$)$),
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
      $#jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jend($D$, $Gamma$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau s$)$, $#avml($"vis"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicMutLoan],
      $#jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$,
      $#jend($D$, $Gamma$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau s$)$, $#avcml($"vis"$, $ell$, $#plftvalidset($Gamma$, $Α_(c)$)$, $alpha^?$, $tau'_(f)$, $tau s'$)$)$,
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
      $#jend($D$, $Gamma$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $alpha_(0)$, $tau'_(0)$, $alpha^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow],
      $#jend($D$, $Gamma$, $tau_(0)$, $tau'_(0)$) quad #jend($D$, $Gamma$, $tau$, $tau'$)$,
      $#jend($D$, $Gamma$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$, $#avdsb($alpha^?$, $tau'_(0)$, $tau'$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [EndValue-ReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$, $#jend($D$, $Gamma$, $tau_(f,0)$, $tau'_(f,0)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$)$),
      $#jend($D$, $Gamma$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau'_(p)$, $tau s'$, $beta_(0)$, $beta^?$, $tau'_(f,0)$, $tau'_(f)$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-ActivatedReservedBorrow],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #jend($D$, $Gamma$, $v_(b)$, $v'_(b)$)$,
      $#jend($D$, $Gamma$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$, $#avarb($alpha^?$, $tau'_(p)$, $beta^?$, $tau'_(f)$, $v'_(b)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$, $#jend($D$, $Gamma$, $tau_(f,0)$, $tau'_(f,0)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$)$),
      $#jend($D$, $Gamma$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $#avcrb($ell$, $#plftvalidset($Gamma$, $Α_(c)$)$, $beta_(0)$, $beta^?$, $tau'_(f,0)$, $tau'_(f)$, $tau'_(p)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, text(size: 8pt, $ #nrule(
      name: [EndValue-ReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $v_(c)$, $v'_(c)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($D$, $Gamma$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau'_(p)$, $v'_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau'_(f)$, $tau s'$)$)$,
    ) $))
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-ActivatedReservedLoan],
      $#jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #jend($D$, $Gamma$, $v_(l)$, $v'_(l)$)$,
      $#jend($D$, $Gamma$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$, $#avarl($alpha^?$, $tau'_(p)$, $tau'_(c)$, $beta^?$, $tau'_(f)$, $v'_(l)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicReservedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$, $#jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$),
      $#jend($D$, $Gamma$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$, $#avcrl($"vis"$, $ell$, $#plftvalidset($Gamma$, $Α_(c)$)$, $beta_(0)$, $beta$, $tau'_(f)$, $tau s'$, $v'_(c)$)$)$,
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
      $#jend($D$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$) quad #jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$,
      $#jend($D$, $Gamma$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau'_(p,0)$, $tau'_(p)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-DeadMutBorrow],
      $#jend($D$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$) quad #jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jend($D$, $Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $#avdmb($alpha^?$, $tau'_(p,0)$, $tau'_(p)$, $tau'_(c,0)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-CyclicMutBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$) quad #jend($D$, $Gamma$, $tau_(p)$, $tau'_(p)$) quad #jend($D$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$) quad #jend($D$, $Gamma$, $tau_(c)$, $tau'_(c)$)$, $#jend($D$, $Gamma$, $v_(c)$, $v'_(c)$)$),
      $#jend($D$, $Gamma$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $#avcmb($ell$, $#plftvalidset($Gamma$, $Α_(c)$)$, $alpha^?$, $tau'_(p,0)$, $tau'_(p)$, $tau'_(c,0)$, $tau'_(c)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $v_(0)$, $v'_(0)$) quad #jend($D$, $Gamma$, $tau_(f)$, $tau'_(f)$) quad #kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($D$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau s$)$, $#avvml($alpha_(0)$, $alpha$, $v'_(0)$, $tau'_(f)$, $tau s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-Adt],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(#ov($alpha^?$)\) = #kw("len")\(#ov($alpha'^?$)\) quad forall i < #kw("len")\(#ov($alpha^?$)\), #ov($alpha'^?$)_(i) = #pendc($Gamma$, $#ov($alpha^?$)_(i)$)$, $#kw("len")\(tau s\) = #kw("len")\(rho s\) quad forall j < #kw("len")\(tau s\), #jend($D$, $Gamma$, $tau s_(j)$, $rho s_(j)$)$, $#kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\) quad forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#avadt($T$, $n$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$, $tau s$, $upsilon s$)$, $#avadt($T$, $n$, $#llfalse$, $(#psome($#ov($alpha'^?$)$))$, $rho s$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-Cons],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(rho s\) quad forall j < #kw("len")\(tau s\), #jcompat($D$, $tau s_(j)$, $rho s_(j)$) quad #kw("len")\(upsilon s\) = #kw("len")\(upsilon s'\)$, $forall k < #kw("len")\(upsilon s\), #jend($D$, $Gamma$, $upsilon s_(k)$, $upsilon s'_(k)$)$),
      $#jend($D$, $Gamma$, $#avadt($T$, $n$, $#lltrue$, $#pnone$, $tau s$, $upsilon s$)$, $#avadt($T$, $n$, $#lltrue$, $#pnone$, $rho s$, $upsilon s'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EndValue-FnPtr],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\) quad forall j < #kw("len")\(tau s\), tau s'_(j) = #tenddead($Gamma$, $tau s_(j)$) quad #jend($D$, $Gamma$, $tau_("fn")$, $tau'_("fn")$)$, $#jend($D$, $Gamma$, $tau_("fn",0)$, $tau'_("fn",0)$)$),
      $#jend($D$, $Gamma$, $#avfnptr($f$, $tau s$, $tau_("fn")$, $tau_("fn",0)$)$, $#avfnptr($f$, $tau s'$, $tau'_("fn")$, $tau'_("fn",0)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-IfThenElse],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jend($D$, $Gamma$, $v$, $v'$) quad #jend($D$, $Gamma$, $tau_(i,0)$, $tau'_(i,0)$)$, $#jend($D$, $Gamma$, $tau$, $tau'$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau_(s)$)$) quad Α_(c) <= Α'_(c)$, $forall gamma^? in Α'_(c), #plftvalid($Gamma$, $gamma^?$) quad #jenvwrite($Omega$, $π_(b)$, $#avcmb($ell$, $Α'_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#avcml($"vis"$, $ell$, $Α'_(c)$, $alpha^?$, $tau_(f)$, $tau_(s)$)$, $Omega'$)$),
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [EnlargeCyclicSets-Reserved],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau_(s)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau'_(s)$)$)$, $Α_(c) <= Α'_(c) quad forall gamma^? in Α'_(c), #plftvalid($Gamma$, $gamma^?$) quad #jenvwrite($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α'_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau_(s)$, $v_(c)$)$, $Omega_(1)$)$, $#jenvwrite($Omega_(1)$, $π_(b)$, $#avcrb($ell$, $Α'_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau'_(s)$)$, $Omega'$)$),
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
      $#pfresh($Gamma$, $alpha$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddlive($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshGhost],
      $#pfresh($Gamma$, $alpha$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddghost($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$) quad forall gamma in Gamma."frozen", forall gamma' in Gamma."frozen", #jlftle($#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
    $ #nrule(
      name: [Reorg-EnlargeCyclicSets],
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pendablelifetimectx($Gamma$, $Α$) quad #pendabledyingenv($D$, $Delta$, $#lkillset($Gamma$, $Α$)$, $Omega$)$, $#jreorgend($D$, $Delta$, $#lkillset($Gamma$, $Α$)$, $Omega$, $Omega_(e)$)$, $#pnolft($#lkillset($Gamma$, $Α$)$, $Omega_(e)$) quad #pclosedcycles($Omega_(e)$)$, $#jend($D$, $#lkillset($Gamma$, $Α$)$, $Omega_(e)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $#lkillset($Gamma$, $Α$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshSymbolic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $s in.not #symbof($Omega$)$, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#avlit($q$, $v_("lit")$)$, $π$)$, $q = #pnone or (exists s_(0), q = #psome($(s_(0), #llfalse)$))$, $#jenvwrite($Omega$, $π$, $#avlit($#psome($(s, #lltrue)$)$, $v_("lit")$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddIfThenElse-True],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avlit($#psome($(s, "vis")$)$, $("transparent", #lvbool($#lltrue$))$)$, $π$)$, $#jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $π'$) quad #jcompat($D$, $#tobc($v$)$, $tau'$)$, $#jallvalid($Gamma$, $tau'$) quad #pwellformed($D$, $#tobc($Delta$)$, $tau'$)$, $#jenvwrite($Omega$, $π'$, $#avite($s$, $#lltrue$, $v$, $tau'$, $tau'$)$, $Omega'$)$),
      $#jreorg($D$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddIfThenElse-False],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avlit($#psome($(s, "vis")$)$, $("transparent", #lvbool($#llfalse$))$)$, $π$)$, $#jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $π'$) quad #jcompat($D$, $#tobc($v$)$, $tau'$)$, $#jallvalid($Gamma$, $tau'$) quad #pwellformed($D$, $#tobc($Delta$)$, $tau'$)$, $#jenvwrite($Omega$, $π'$, $#avite($s$, $#llfalse$, $v$, $tau'$, $tau'$)$, $Omega'$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$)$, $#jenvwrite($Omega$, $π$, $#avdmb($emptyset$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avdsb($alpha^?$, $tau_(0)$, $tau$)$)$, $#jenvwrite($Omega$, $π$, $#avdsb($emptyset$, $tau_(0)$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$) quad #jlftdead($Gamma$, $alpha^?$)$, $#jlftlive($Gamma$, $alpha_(0)$) quad #jenvwrite($Omega$, $π$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $emptyset$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsb($ell$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$) quad #jlftdead($Gamma$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avdsb($emptyset$, $tau_(0)$, $tau$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avsl($"vis"$, $ell$, $alpha^?$, $v$)$) quad #jlftdead($Gamma$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avsl($"vis"$, $ell$, $emptyset$, $v$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$)$, $#jlftdead($Gamma$, $alpha^?$) quad #jlftlive($Gamma$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avmb($ell$, $alpha_(0)$, $emptyset$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-MutableBorrow-Kill],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avml($"vis"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)$, $tau_(f)$, $tau s$)$) quad #pdisjoint($π_(b)$, $π_(l)$)$, $#jlftdead($Gamma$, $alpha_(0)$) quad #jlftlive($Gamma$, $alpha_(l)$) and alpha'_(l)^? = #psome($alpha_(l)$) or #jlftdead($Gamma$, $alpha_(l)$) and alpha'_(l)^? = emptyset$, $#jenvwrite($Omega$, $π_(b)$, $#avdmb($emptyset$, $tau_(p,0)$, $tau_(p)$, $#psharedcore($D$, $v_(c)$)$, $#tobc($v_(c)$)$)$, $Omega_(1)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#kw("if") thin "vis"_(l) thin #kw("then") thin (#avfml($alpha'_(l)^?$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avvml($alpha_(0)$, $alpha$, $v$, $tau_(f)$, $tau s$)$) quad #jlftdead($Gamma$, $alpha_(0)$)$, $#jlftlive($Gamma$, $alpha$) and alpha'^? = #psome($alpha$) or #jlftdead($Gamma$, $alpha$) and alpha'^? = emptyset quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega$, $π_(l)$, $#avfml($alpha'^?$, $v_(f)$)$, $Omega'$)$),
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
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcmb($ell$, $Α_(c)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$)$, $#jenvwrite($Omega$, $π$, $#avcmb($ell$, $Α_(c)$, $emptyset$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcml($"vis"$, $ell$, $Α_(c)$, $alpha^?$, $tau_(f)$, $tau s$)$)$, $#jlftdead($Gamma$, $alpha^?$)$, $#jenvwrite($Omega$, $π$, $#avcml($"vis"$, $ell$, $Α_(c)$, $emptyset$, $tau_(f)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-MutableBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p,0)$, $tau_(p)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b) plus.double (#pderef :: π_(l))$, $#avml($"vis"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)$, $tau_(f)$, $tau s$)$)$, $#jlftdead($Gamma$, $alpha_(0)$) quad #jlftlive($Gamma$, $alpha_(l)$) and alpha'_(l)^? = #psome($alpha_(l)$) or #jlftdead($Gamma$, $alpha_(l)$) and alpha'_(l)^? = emptyset$, $#jwritety($v_(c)$, $π_(l)$, $#avcml($"vis"_(l)$, $ell$, $Α_(c)$, $alpha'_(l)^?$, $tau_(f)$, $tau s$)$, $v'_(c)$)$, $#jenvwrite($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $emptyset$, $tau_(p,0)$, $tau_(p)$, $#psharedcore($D$, $v_(c)$)$, $#tobc($v'_(c)$)$, $v'_(c)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(b)$, $#avcmb($ell$, $Α_(c)$, $beta^?$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$, $v_(c)$)$) quad #jenvread($Omega$, $π_(l)$, $#avcml($"vis"_(l)$, $ell$, $Α_(c)$, $alpha_(l)^?$, $tau_(f)$, $tau s$)$)$, $#pdisjoint($π_(b)$, $π_(l)$) quad #jenvwrite($Omega$, $π_(b)$, $#avdmb($emptyset$, $tau_(p,0)$, $tau_(p)$, $tau_(c,0)$, $tau_(c)$)$, $Omega_(1)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega_(1)$, $π_(l)$, $#kw("if") thin "vis"_(l) thin #kw("then") thin (#avfml($alpha_(l)^?$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$)$) quad #jlftdead($Gamma$, $beta^?$) quad #jlftlive($Gamma$, $beta_(0)$)$, $#jenvwrite($Omega$, $π$, $#avrb($"res"$, $ell$, $alpha_(0)$, $alpha$, $tau_(p)$, $tau s$, $beta_(0)$, $emptyset$, $tau_(f,0)$, $tau_(f)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Activate],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avrl($"res"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)^?$, $tau_(p,l)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta_(l)^?$, $tau_(f,l)$, $tau_(s,l)$)$)$, $#jenvread($Omega$, $π_(b)$, $#avrb($"res"_(b)$, $ell$, $alpha_(0)$, $alpha_(b)$, $tau_(p,b)$, $tau_(s,b)$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$)$) quad #jlftdead($Gamma$, $alpha_(0)$) quad #pdisjoint($π_(l)$, $π_(b)$)$, $#jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(b)$, $π_(b)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_(0)$, $Α_(b)$)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(p,b) :: tau_(s,b)$, $v_(p)$)$, $v_(b) = #avmb($ell$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$, $v_(p)$)$, $v'_(b) = #kw("if") thin "res"_(b) thin #kw("then") thin (#avarb($alpha_(b)$, $#platest($tau_(p,b)$, $tau_(s,b)$)$, $beta_(b)^?$, $tau_(f,b)$, $v_(b)$)) thin #kw("else") thin v_(b)$, $beta'_(l) = #ogetd($beta_(l)^?$, $beta_(0)$) quad "vis"' = (#bandalso($"vis"$, $#oissome($beta_(l)^?$)$)) quad v_(l) = #avml($"vis"'$, $ell$, $beta_(0)$, $beta'_(l)$, $tau_(f,l)$, $tau_(s,l)$)$, $v'_(l) = #kw("if") thin #bandalso($"vis"$, $#oisnone($beta_(l)^?$)$) thin #kw("then") thin (#avfml($emptyset$, $v_(l)$)) thin #kw("else") thin v_(l)$, $v''_(l) = #kw("if") thin "res"_(l) thin #kw("then") thin (#avarl($alpha_(l)^?$, $tau_(p,l)$, $#tobc($v_(c)$)$, $beta_(l)^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_(l)$)) thin #kw("else") thin v'_(l)$, $#jenvwrite($Omega$, $π_(l)$, $v''_(l)$, $Omega_(1)$) quad #jenvwrite($Omega_(1)$, $π_(b)$, $v'_(b)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Cyclic],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avrl($"res"_(l)$, $ell$, $alpha_(0)$, $alpha_(l)^?$, $tau_(p,l)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta_(l)^?$, $tau_(f,l)$, $tau_(s,l)$)$)$, $#jreadty($v_(c)$, $Pi_(b)$, $#avrb($"res"_(b)$, $ell$, $alpha_(0)$, $alpha_(b)$, $tau_(p,b)$, $tau_(s,b)$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$)$) quad #jlftdead($Gamma$, $alpha_(0)$)$, $v_(b) = #avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(f,b,0)$, $tau_(f,b)$, $tau_(p,b)$, $tau_(s,b)$)$, $v'_(b) = #kw("if") thin "res"_(b) thin #kw("then") thin (#avarb($alpha_(b)$, $#platest($tau_(p,b)$, $tau_(s,b)$)$, $beta_(b)^?$, $tau_(f,b)$, $v_(b)$)) thin #kw("else") thin v_(b)$, $#jwritety($v_(c)$, $Pi_(b)$, $v'_(b)$, $v'_(c)$) quad beta'_(l) = #ogetd($beta_(l)^?$, $beta_(0)$) quad "vis"' = (#bandalso($"vis"$, $#oissome($beta_(l)^?$)$))$, $v_(l) = #avcrl($"vis"'$, $ell$, $Α_(c)$, $beta_(0)$, $beta'_(l)$, $tau_(f,l)$, $tau_(s,l)$, $v'_(c)$)$, $v'_(l) = #kw("if") thin #bandalso($"vis"$, $#oisnone($beta_(l)^?$)$) thin #kw("then") thin (#avfml($emptyset$, $v_(l)$)) thin #kw("else") thin v_(l)$, $v''_(l) = #kw("if") thin "res"_(l) thin #kw("then") thin (#avarl($alpha_(l)^?$, $tau_(p,l)$, $#tobc($v'_(c)$)$, $beta_(l)^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_(l)$)) thin #kw("else") thin v'_(l)$, $#jenvwrite($Omega$, $π_(l)$, $v''_(l)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$, $v_(c)$)$) quad #jenvread($Omega$, $π_(b)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$)$)$, $#pdisjoint($π_(l)$, $π_(b)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$) quad #jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(b)$, $π_(b)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_(0)$, $Α_(b)$)$, $#loansOf($Omega$)$, $v_(c)$, $tau_(p) :: tau s'$, $v_(p)$)$, $#jenvwrite($Omega$, $π_(l)$, $#avml($"vis"$, $ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau s$)$, $Omega_(1)$) quad #jenvwrite($Omega_(1)$, $π_(b)$, $#avmb($ell$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $v_(p)$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow-MutableReturn],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $#avcrl($"vis"$, $ell$, $Α_(c)$, $beta_(0)$, $beta_(l)$, $tau_(f)$, $tau s$, $v_(c)$)$)$, $#jreadty($v_(c)$, $Pi_(b)$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta_(b)^?$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $tau s'$)$) quad #jlftdead($Gamma$, $beta_(0)$)$, $#jwritety($v_(c)$, $Pi_(b)$, $#avdmb($emptyset$, $tau_(b,0)$, $tau_(b)$, $tau_(p)$, $#platest($tau_(p)$, $tau s'$)$)$, $v'_(c)$)$, $#psubtyped_val_sequence($D$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_(0)$, $Α_(c)$)$, $#loansOf($Omega$)$, $v'_(c)$, $tau_(p) :: tau s'$, $v_(p)$) quad #jenvread($Omega$, $π_("src")$, $v_("src")$)$, $#jouterloans($Gamma$, $Omega$, $emptyset$, $π_("src")$, $v_("src")$, $P_("src")$, $Α_(l)$, $π_(l)$) quad #psubtyped_val_sequence($D$, $Delta$, $Gamma$, $Α_(l)$, $#loansOf($Omega$)$, $v_(p)$, $tau_(f) :: tau s$, $v_(f)$)$, $#jenvwrite($Omega$, $π_(l)$, $#kw("if") thin "vis" thin #kw("then") thin (#avfml($#pendc($Gamma$, $beta_(l)$)$, $v_(f)$)) thin #kw("else") thin v_(f)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $beta^?$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$)$, $#jlftdead($Gamma$, $beta^?$) quad #jlftlive($Gamma$, $beta_(0)$)$, $#jenvwrite($Omega$, $π$, $#avcrb($ell$, $Α_(c)$, $beta_(0)$, $emptyset$, $tau_(f,0)$, $tau_(f)$, $tau_(p)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ActivatedReservedBorrow],
      $#jenvread($Omega$, $π$, $#avarb($alpha^?$, $tau_(p)$, $beta^?$, $tau_(f)$, $v_(b)$)$) quad #jenvwrite($Omega$, $π$, $#avarb($#pendc($Gamma$, $alpha^?$)$, $tau_(p)$, $#pendc($Gamma$, $beta^?$)$, $tau_(f)$, $v_(b)$)$, $Omega'$)$,
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ReservedLoan-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $#avrl($"res"$, $ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$) quad #jlftdead($Gamma$, $alpha^?$) quad #jlftlive($Gamma$, $alpha_(0)$)$, $#jenvwrite($Omega$, $π$, $#avrl($"res"$, $ell$, $alpha_(0)$, $emptyset$, $tau_(p)$, $v_(c)$, $"vis"$, $beta_(0)$, $beta^?$, $tau_(f)$, $tau s$)$, $Omega'$)$),
      $#jreorgend($D$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [ReorgEnd-ActivatedReservedLoan],
      $#jenvread($Omega$, $π$, $#avarl($alpha^?$, $tau_(p)$, $tau_(c)$, $beta^?$, $tau_(f)$, $v_(l)$)$) quad #jenvwrite($Omega$, $π$, $#avarl($#pendc($Gamma$, $alpha^?$)$, $tau_(p)$, $tau_(c)$, $#pendc($Gamma$, $beta^?$)$, $tau_(f)$, $v_(l)$)$, $Omega'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#dlookupeq($D$, $T$, $T_(d)$) quad n < #kw("len")\(T_(d)."constructors"\) quad #kw("len")\(alpha s\) = #kw("len")\(T_(d)."lifetimes"\) quad #kw("len")\(tau s\) = #kw("len")\(T_(d)."typeVars"\)$, $#kw("len")\("ops"\) = #kw("len")\("vs"\) quad #kw("len")\("vs"\) = #kw("len")\(#dcons($T_(d)$, $n$)."fields"\) quad forall k < #kw("len")\("ops"\), #plEvalOp($D$, $S$, $"ops"_(k)$, $"vs"_(k)$)$, $forall k < #kw("len")\("vs"\), #jcompat($D$, $"vs"_(k)$, $#tsubst($#plCtorSubst($T_(d)$, $alpha s$, $tau s$)$, $#dcons($T_(d)$, $n$)."fields"_(k)$)$)$),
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
      name: [Rv-BoolNeg],
      $#plEvalOp($D$, $S$, $"op"$, $#avlit($#lvbool($b$)$)$)$,
      $#plEvalRv($D$, $S$, $#runop($#uneg$, $"op"$)$, $#avlit($#lvbool($(not b)$)$)$, $S$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#plEvalOp($D$, $S$, $"op"_(0)$, $#avlit($#lvu32($n$)$)$)$, $#plEvalOp($D$, $S$, $"op"_(1)$, $#avlit($#lvu32($m$)$)$)$),
      $#plEvalRv($D$, $S$, $#rbinop($#badd$, $"op"_(0)$, $"op"_(1)$)$, $#avlit($#lvu32($(n + m)$)$)$, $S$)$,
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
