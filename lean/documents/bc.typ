#import "../../doc/helpers.typ": *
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
      $not (#jlftlive($Gamma$, $alpha$))$,
      $#jlftdead($Gamma$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [Lft-Empty-Dead],
      $$,
      $#jlftdead($Gamma$, $emptyset$)$,
    ) $,
    $ #nrule(
      name: [Lft-Le-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jlftle($Gamma$, $beta^?$, $alpha^?$)$,
      $#jlftdead($Gamma$, $beta^?$)$,
    ) $,
    $ #nrule(
      name: [Lft-Dead-Le],
      $#jlftdead($Gamma$, $alpha^?$)$,
      $#jlftle($Gamma$, $alpha^?$, $beta^?$)$,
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
      $#jcompat($tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-Var],
      $$,
      $#jcompat($#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-Symm],
      $#jcompat($tau'$, $tau$)$,
      $#jcompat($tau$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jcompat($tau s_(i)$, $tau s'_(i)$)$),
      $#jcompat($#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $#jcompat($tau_(1)$, $tau'_(1)$) quad #jcompat($tau_(2)$, $tau'_(2)$)$,
      $#jcompat($#tmutb($alpha^?$, $tau_(1)$, $tau_(2)$)$, $#tmutb($beta^?$, $tau'_(1)$, $tau'_(2)$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($#tbot($tau$)$, $tau'$)$,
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
      $#jssubtype($Delta$, $Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($tau_(p)$, $tau'_(p)$)$, $#jssubtype($Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jssubtype($Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jssubtype($Delta$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jssubtype($Delta$, $Gamma$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($tau$, $tau_(p)$)$,
      $#jssubtype($Delta$, $Gamma$, $tau$, $#tbot($tau_(p)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jssubtype($Delta$, $Gamma$, $v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v_(0)$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jssubtype($Delta$, $Gamma$, $v_(0)$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jssubtype($Delta$, $#lkill($Gamma$, $alpha^?$)$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Delta$, $Gamma$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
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
      $#jsubtype($Delta$, $Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Delta$, $Gamma$, $tau'_(p)$, $tau_(p)$)$, $#jsubtype($Delta$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jsubtype($Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jsubtype($Delta$, $Gamma$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jsubtype($Delta$, $Gamma$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jforgetbc($Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau$) quad #jcompat($tau_(b)$, $tau$)$,
      $#jsubtype($Delta$, $Gamma$, $tau$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_(0)$)$, $#jcompat($tau_(p)$, $tau_(c)$) quad #jcompat($v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jsubtype($Delta$, $Gamma$, $v_(0)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_(0)$)$, $#jcompat($v_(0)$, $#tshrb($alpha^?$, $tau$)$)$),
      $#jsubtype($Delta$, $Gamma$, $v_(0)$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $#jsubtype($Delta$, $#lkill($Gamma$, $alpha^?$)$, $tau$, $tau'$) quad #jforgetbc($Delta$, $Gamma$, $alpha^?$, $#lltrue$, $tau$)$,
      $#jsubtype($Delta$, $Gamma$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Same],
      $#jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jsubtype($Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Delta$, $Gamma$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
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
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $tau$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $"name"$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i < #kw("len")\(tau s\), #jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $tau s_(i)$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tlit($tau_("lit")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubtype($Delta$, $#lkill($Gamma$, $beta^?$)$, $tau_(c)$, $tau_(p)$)$, $#jforgetbc($Delta$, $Gamma$, $beta^?$, $#lltrue$, $tau_(c)$)$),
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow-Endable],
      $#jsubtype($Delta$, $Gamma$, $tau_(c)$, $tau_(p)$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tmutl($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tshrl($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tbot($tau$)$)$,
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
      $k = #kmut or k = #kimmut or k = #knoshrderef or exists beta, k = #kderef($beta$) quad #jlftle($Gamma$, $beta$, $alpha$) quad #jplacetyg($Gamma$, $tau_(c)$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$) quad #jlftle($Gamma$, $beta$, $alpha$)$, $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau$, $π$) quad #vmoveable($Delta$, $tau$)$, $#jenvwrite($Omega$, $π$, $#tbot($tau$)$, $Omega'$)$),
      $#jevalop($Delta$, $Gamma$, $Omega$, $#omove($p$)$, $tau$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau$, $π$) quad #jcopy($Delta$, $tau$, $tau'$)$,
      $#jevalop($Delta$, $Gamma$, $Omega$, $#ocopy($p$)$, $tau'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($Delta$, $Gamma$, $Omega$, $#olit($"lv"$)$, $#vtype($"lv"$)$, $Omega$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Op-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\(tau s\) = #kw("len")\("ops"\)$, $forall i < #kw("len")\("ops"\), #jevalop($Delta$, $Gamma$, $Omega s_(i)$, $"ops"_(i)$, $tau s_(i)$, $Omega s_((i + 1))$)$),
      $#jevalop($Delta$, $Gamma$, $Omega$, $#otuple($"ops"$)$, $#ttuple($tau s$)$, $Omega'$)$,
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
      $#jevalop($Delta$, $Gamma$, $Omega$, $"op"$, $tau$, $Omega'$)$,
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rop($"op"$)$, $tau$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_(c)$, $π$) quad #jcompat($tau_(p)$, $tau_(c)$)$, $#jalllive($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jenvwrite($Omega$, $π$, $#tmutl($alpha$, $tau_(p)$)$, $Omega'$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rmutbrw($p$)$, $#tmutb($beta$, $tau_(p)$, $tau_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $tau_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jsubtype($Delta$, $Gamma$, $tau_(a)$, $tau_(l)$) quad #jssubtype($Delta$, $Gamma$, $tau_(l)$, $tau_(c)$)$, $#jalllive($Gamma$, $tau_(l)$) quad #jalllive($Gamma$, $tau_(c)$) quad #jenvwrite($Omega$, $π$, $#tshrl($alpha$, $tau_(l)$)$, $Omega'$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rshrbrw($p$)$, $#tshrb($beta$, $tau_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tshrb($alpha$, $tau_(l)$)$, $π_(b)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #jplacetyg($Gamma$, $tau_(l)$, $P$, $#kderef($beta$)$, $tau_(a)$, $Pi$)$, $#jssubtype($Delta$, $Gamma$, $tau_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#tshrb($beta$, $tau_(c)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#tshrl($alpha$, $tau_(l)$)$, $π$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #jplacetyg($Gamma$, $tau_(l)$, $P$, $#kderef($beta$)$, $tau_(a)$, $Pi$)$, $#jssubtype($Delta$, $Gamma$, $tau_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#tshrb($beta$, $tau_(c)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($Delta$, $Gamma$, $Omega$, $"op"$, $#tlit($#tbool$)$, $Omega'$)$,
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $"op"$)$, $#tlit($#tbool$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($Delta$, $Gamma$, $Omega$, $"op"_(1)$, $#tlit($#tu32$)$, $Omega_(1)$)$, $#jevalop($Delta$, $Gamma$, $Omega_(1)$, $"op"_(2)$, $#tlit($#tu32$)$, $Omega'$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rbinop($#badd$, $"op"_(1)$, $"op"_(2)$)$, $#tlit($#tu32$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($Delta$, $Gamma$, $Omega$, $"op"$, $tau_("inner")$, $Omega'$)$,
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rnew($"op"$)$, $#tbox($tau_("inner")$)$, $Omega'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($Delta$, $Gamma$, $Omega$, $"rv"$, $tau_("rv")$, $Omega_(1)$)$, $#jplaceg($Gamma$, $Omega_(1)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$) quad #jforgetbc($Delta$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$)$, $#jcompat($tau_("rv")$, $tau_("dest")$) quad #jenvwrite($Omega_(1)$, $π_("dest")$, $tau_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($Delta$, $Gamma$, $Omega$, $#sassign($p$, $"rv"$)$, $Omega_(2)$)$,
    ) $,
  )
],
  caption: [Assignment rule],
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
      $#jend($Alpha$, $#tlit($l$)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [End-Var],
      $$,
      $#jend($Alpha$, $#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [End-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jend($Alpha$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jend($Alpha$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [End-Box],
      $#jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tbox($tau_(0)$)$, $(#tbox($tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau_(p)$, $tau'_(p)$) quad #jend($Alpha$, $tau_(c)$, $tau'_(c)$)$,
      $#jend($Alpha$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $(#tmutb($emptyset$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau_(p)$, $tau'_(p)$)$, $#jend($Alpha$, $tau_(c)$, $tau'_(c)$)$),
      $#jend($Alpha$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $(#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tshrb($alpha^?$, $tau_(0)$)$, $(#tshrb($emptyset$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tshrb($alpha^?$, $tau_(0)$)$, $(#tshrb($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tmutl($alpha^?$, $tau_(0)$)$, $(#tmutl($emptyset$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tmutl($alpha^?$, $tau_(0)$)$, $(#tmutl($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($emptyset$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jend($Alpha$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [End-Bottom],
      $$,
      $#jend($Alpha$, $#tbot($tau_(0)$)$, $#tbot($tau_(0)$)$)$,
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
      name: [StrongEnd-Literal],
      $$,
      $#jstrongend($Alpha$, $#tlit($l$)$, $#tlit($l$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($Alpha$, $#tvar($"name"$)$, $#tvar($"name"$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(tau s\) = #kw("len")\(tau s'\)$, $forall i < #kw("len")\(tau s\), #jstrongend($Alpha$, $tau s_(i)$, $tau s'_(i)$)$),
      $#jstrongend($Alpha$, $#ttuple($tau s$)$, $#ttuple($tau s'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $#tbox($tau_(0)$)$, $#tbox($tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$)$, $#jcompat($tau_(b)$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jstrongend($Alpha$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(p)$, $tau'_(p)$)$, $#jstrongend($Alpha$, $tau_(c)$, $tau'_(c)$)$),
      $#jstrongend($Alpha$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$, $#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$)$, $#jcompat($tau_(b)$, $#tshrb($alpha^?$, $tau_(0)$)$)$),
      $#jstrongend($Alpha$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $#tshrb($alpha^?$, $tau_(0)$)$, $#tshrb($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $#tmutl($alpha^?$, $tau_(0)$)$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $#tmutl($alpha^?$, $tau_(0)$)$, $#tmutl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $#tshrl($alpha^?$, $tau_(0)$)$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $#tshrl($alpha^?$, $tau_(0)$)$, $#tshrl($alpha^?$, $tau'_(0)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $$,
      $#jstrongend($Alpha$, $#tbot($tau_(b)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
  )
],
  caption: [BC strong lifetime-ending rules],
)

#v(2em)

#figure(
[
  #align(center, $ #nrule(
      name: [Reorg-EndLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pisendlftgroup($Gamma$, $Alpha$) quad #pendable($Delta$, $Gamma$, $Alpha$, $Omega$) quad #jend($Alpha$, $Omega$, $Omega'$)$, $Gamma' = #lend($Gamma$, $Alpha$)$),
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($Delta$, $Gamma$, $Omega$, $Omega'$) quad #jalllive($Gamma$, $Omega'$)$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#pfresh($Gamma$, $alpha$)$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $#laddlive($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$)$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $#laddconstraint($Gamma$, $#lconstr($alpha$, $beta$)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $sigma : #kw("Lifetime") arrow #kw("Lifetime") quad #kw("injective") thin sigma$, $forall alpha in Gamma."frozen", sigma \(alpha\) = alpha quad #lsubst($sigma$, $Gamma$) = Gamma'$, $#lsubst($sigma$, $Omega$) = Omega'$),
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
  )
],
  caption: [BC reorganization rules (without reflexivity and transitivity)],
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
      $#jreadty($(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $"vs"_(i) = v_(i) quad #jreadty($v_(i)$, $Pi$, $v'$)$,
      $#jreadty($#ttuple($"vs"$)$, $#pfield($i$) :: Pi$, $v'$)$,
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
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v_(n)$, $#avsl($ell$, $alpha^?$, $"out"'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $"vs"_(i) = v_(i) quad #jwritety($v_(i)$, $Pi$, $v_(n)$, $v_(i')$)$,
      $#jwritety($#ttuple($"vs"$)$, $#pfield($i$) :: Pi$, $v_(n)$, $#ttuple($#kw("set")\("vs", i, v_(i')\)$)$)$,
    ) $,
  )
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#efindpos($Omega$, $"place"."var"$) = i quad #elookup($Omega$, $i$) = v$, $#jplaceval($Gamma$, $Omega$, $#tpath($i$, $#nil$)$, $v$, $"place"."elems"$, $k$, $v'$, $π$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π'$, $#avsl($ell$, $beta^?$, $"vl"$)$) quad k = #kimmut or exists gamma, k = #kderef($gamma$) quad #jlftle($Gamma$, $gamma$, $alpha_(0)$)$, $#jplaceval($Gamma$, $Omega$, $π' plus.double [#ploan]$, $"vl"$, $P_(b) plus.double P'$, $k$, $v'$, $π''$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$))$, $#pderef :: P'$, $k$, $v'$, $π''$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PlaceProj-Enter-DeadMutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_(0)$)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avdsb($alpha^?$, $tau$, $#psome($v_(0)$)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k != #kmut$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsl($ell$, $alpha^?$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avvml($alpha_(0)$, $alpha$, $v_(0)$, $tau_(f)$, $tau_("seq")$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-FakeMutableLoan],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avfml($alpha^?$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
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
      name: [ToBc-MutLoan],
      $$,
      $#jtobc($#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $#tmutl($alpha$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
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
      name: [ToBc-FakeMutableLoan],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($alpha^?$, $tau_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($#avsl($ell$, $alpha^?$, $v_("inner")$)$, $#tshrl($alpha^?$, $tau_("inner")$)$)$,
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
      $#jshared_type($Delta$, $Gamma$, $#avlit($"lv"$)$, $#vtype($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $#tyvarcontains($Delta$, $"name"$)$,
      $#jshared_type($Delta$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#tvar($"name"$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jcompat($tau_(p)$, $tau'_(p)$) quad #jshared_type($Delta$, $Gamma$, $v_(c)$, $tau'_(c)$)$,
      $#jshared_type($Delta$, $Gamma$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($tau_(p)$, $tau'_(p)$) quad #jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jshared_type($Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$, $#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Skip],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_("inner")$)$)$, $tau$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(0)$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(b)$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avdsb($alpha^?$, $tau_(b)$, $v_("inner")^?$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow-Skip],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $#avdsb($alpha^?$, $tau_(b)$, $#psome($v_("inner")$)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubtype($#tyvartobc($Delta$)$, $Gamma$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type($Delta$, $Gamma$, $#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in (tau_(f) :: tau_("seq"))$, $#jssubtype($#tyvartobc($Delta$)$, $Gamma$, $#tmutl($beta^?$, $tau_("view")$)$, $tau$)$),
      $#jshared_type($Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avsl($ell$, $alpha^?$, $v_("inner")$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#tbox($v_("inner")$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\(tau s\)$, $forall i < #kw("len")\("vs"\), #jshared_type($Delta$, $Gamma$, $"vs"_(i)$, $tau s_(i)$)$),
      $#jshared_type($Delta$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($tau s$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($tau_(0)$, $tau_(b)$)$,
      $#jshared_type($Delta$, $Gamma$, $#avbot($v_("inner")^?$, $tau_(0)$)$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $#avbot($#psome($v_("inner")$)$, $tau_(0)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($v$, $tau_(b)$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tbot($tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($Delta$, $Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $#avsl($ell$, $alpha^?$, $v_("inner")$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($Delta$, $#lkill($Gamma$, $alpha^?$)$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v$, $#tshrb($alpha^?$, $tau_(b)$)$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tshrb($alpha^?$, $tau_(b)$)$)$,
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
      $#jsubv($Delta$, $Gamma$, $Λ$, $v'$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubv($Delta$, $Gamma$, $Λ$, $v_(0)$, $v_(1)$)$, $#jsubv($Delta$, $Gamma$, $#fsetunion($Λ$, $#loansOf($v_(0)$)$)$, $v_(1)$, $v_(2)$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_(0)$, $v_(2)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($#tyvartobc($Delta$)$, $Gamma$, $tau'_(p)$, $tau_(p)$) quad #jsubv($Delta$, $Gamma$, $#fsetinsert($ell$, $Λ$)$, $v_(c)$, $v'_(c)$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$)$, $#avmb($ell$, $alpha_(0)$, $beta^?$, $tau'_(p)$, $v'_(c)$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($#tyvartobc($Delta$)$, $Gamma$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$, $#avdmb($beta^?$, $tau'_(p)$, $tau'_(c)$, $v_("inner")^?$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau$, $tau'$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $beta^?$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau$, $tau'$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avdsb($alpha^?$, $tau$, $v_("inner")^?$)$, $#avdsb($beta^?$, $tau'$, $v_("inner")^?$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($Delta$, $Gamma$, $tau_(f)$, $tau'_("seq")$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$)$, $#avml($ell$, $alpha_(0)$, $beta$, $tau_(f)$, $tau'_("seq")$)$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #psubtype_sequence($Delta$, $Gamma$, $tau_(f)$, $tau'_("seq")$) quad #jtobc($v'_("inner")$, $tau_(v)$)$, $#jsubtype($#tyvartobc($Delta$)$, $#lkill($Gamma$, $alpha_(0)$)$, $tau_(v)$, $tau_(f)$) quad #jforgetv($Delta$, $Gamma$, $alpha_(0)$, $#lltrue$, $v'_("inner")$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $#avvml($alpha_(0)$, $beta$, $v'_("inner")$, $tau_(f)$, $tau'_("seq")$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avfml($alpha^?$, $v_("inner")$)$, $#avfml($beta^?$, $v'_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #psubtyped_val_sequence($Delta$, $Gamma$, $Λ$, $v_("inner")$, $tau_(f) :: tau_("seq")$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avfml($alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubv($Delta$, $Gamma$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avsl($ell$, $alpha^?$, $v_("inner")$)$, $#avsl($ell$, $beta^?$, $v'_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#tbox($v_("inner")$)$, $#tbox($v'_("inner")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jsubv($Delta$, $Gamma$, $#fsetunion($#fsetunion($Λ$, $#loansOf($#ttuple($#kw("take")\("vs", i\) plus.double #kw("drop")\("vs", (i + 1)\)$)$)$)$, $#loansOf($#ttuple($#kw("take")\("vs"', i\)$)$)$)$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #jforgetv($Delta$, $Gamma$, $emptyset$, $#llfalse$, $v'_("inner")$)$, $#jcompat($v'_("inner")$, $tau_(b)$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $#avbot($#psome($v'_("inner")$)$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($tau$, $tau_(b)$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avbot($#pnone$, $tau$)$, $#avbot($#pnone$, $tau_(b)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($tau$, $tau'$) quad #jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $w_("inner")$)$, $#jforgetv($Delta$, $Gamma$, $emptyset$, $#llfalse$, $w_("inner")$) quad #jcompat($w_("inner")$, $tau'$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avbot($#psome($v_("inner")$)$, $tau$)$, $#avbot($#psome($w_("inner")$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetv($Delta$, $Gamma$, $emptyset$, $#llfalse$, $v$) quad #jcompat($tau_(p)$, $tau_(c)$)$, $#jcompat($v$, $#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$)$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $v$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetv($Delta$, $Gamma$, $emptyset$, $#llfalse$, $v$)$, $#jcompat($v$, $#tshrb($alpha^?$, $tau$)$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $v$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubv($Delta$, $Gamma$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $#avsl($ell$, $alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha$) quad #jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$, $#jforgetv($Delta$, $Gamma$, $alpha$, $#lltrue$, $v'_("inner")$) quad #jtobc($v'_("inner")$, $tau_(v)$)$, $#jsubtype($#tyvartobc($Delta$)$, $#lkill($Gamma$, $alpha$)$, $tau_(v)$, $tau_(f)$)$, $#psubtype_sequence($Delta$, $Gamma$, $tau_(f)$, $tau_("seq")$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $#avvml($alpha$, $alpha$, $v'_("inner")$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Right],
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $#avfml($alpha^?$, $v'_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $ell in.not Λ quad ell in.not #loansOf($v_("inner")$)$, $#jsubv($Delta$, $Gamma$, $#fsetinsert($ell$, $Λ$)$, $v_("inner")$, $v'_("inner")$)$),
      $#jsubv($Delta$, $Gamma$, $Λ$, $v_("inner")$, $#avsl($ell$, $alpha^?$, $v'_("inner")$)$)$,
    ) $,
  )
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
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $"name"$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avvar($"name"$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i < #kw("len")\("vs"\), #jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $"vs"_(i)$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#ttuple($"vs"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jtobc($v_(c)$, $tau_(c)$) quad #jsubtype($#tyvartobc($Delta$)$, $#lkill($Gamma$, $beta^?$)$, $tau_(c)$, $tau_(p)$)$, $#jforgetv($Delta$, $Gamma$, $beta^?$, $#lltrue$, $v_(c)$)$),
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avmb($ell$, $beta_(0)$, $beta^?$, $tau_(p)$, $v_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow-Endable],
      $#jtobc($v_(c)$, $tau_(c)$) quad #jsubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(c)$, $tau_(p)$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avmb($ell$, $beta_(0)$, $beta^?$, $tau_(p)$, $v_(c)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetbc($#tyvartobc($Delta$)$, $Gamma$, $alpha^?$, $"inside"$, $#tmutb($beta^?$, $tau_(p)$, $tau_(c)$)$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avdmb($beta^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($#tyvartobc($Delta$)$, $Gamma$, $alpha^?$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avml($ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetbc($#tyvartobc($Delta$)$, $Gamma$, $alpha^?$, $"inside"$, $#tmutl($beta$, $#platest($tau_(f)$, $tau_("seq")$)$)$)$, $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$),
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avvml($beta_(0)$, $beta$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $"inside" or #jlftdead($Gamma$, $beta^?$) quad #jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avfml($beta^?$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $"inside" or #jlftdead($Gamma$, $beta^?$) quad #jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avsl($ell$, $beta^?$, $v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avsb($ell$, $P$, $beta_(0)$, $tau_(0)$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avdsb($beta^?$, $tau$, $v_("inner")^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#tbox($v_("inner")$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $"inside"$, $#avbot($v_("inner")^?$, $tau$)$)$,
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
      $#jacopy($Delta$, $Gamma$, $#avlit($"lv"$)$, $#avlit($"lv"$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $"name"$) quad #jacopy($Delta$, $Gamma$, $v_("inner")$, $v'_("inner")$)$,
      $#jacopy($Delta$, $Gamma$, $#avvar($"name"$, $v_("inner")$)$, $#avvar($"name"$, $v'_("inner")$)$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-SharedBorrow],
      $#jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(0)$, $tau'$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$)$,
      $#jacopy($Delta$, $Gamma$, $#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$)$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\("vs"\) = #kw("len")\("vs"'\)$, $forall i < #kw("len")\("vs"\), #jacopy($Delta$, $Gamma$, $"vs"_(i)$, $"vs"'_(i)$)$),
      $#jacopy($Delta$, $Gamma$, $#ttuple($"vs"$)$, $#ttuple($"vs"'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avsl($ell$, $alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FakeMutableLoan-Skip],
      $#jacopy($Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avfml($alpha^?$, $v_("inner")$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadMutableBorrow-Skip],
      $#jacopy($Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $#psome($v_("inner")$)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadSharedBorrow-Skip],
      $#jacopy($Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v_("inner")$)$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($Delta$, $Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avbot($#psome($v_("inner")$)$, $tau$)$, $v'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $π$) quad #vmoveable($Delta$, $v$) quad #jtobc($v$, $tau_(v)$)$, $#jcompat($tau_(v)$, $tau_("bot")$) quad #jenvwrite($Omega$, $π$, $#avbot($#pnone$, $tau_("bot")$)$, $Omega'$)$),
      $#jevalop($Delta$, $Gamma$, $Omega$, $#omove($p$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $π$) quad #jacopy($Delta$, $Gamma$, $v$, $v'$)$, $#jsubv($Delta$, $Gamma$, $#loansOf($Omega$)$, $v'$, $v_(c)$)$),
      $#jevalop($Delta$, $Gamma$, $Omega$, $#ocopy($p$)$, $v_(c)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($Delta$, $Gamma$, $Omega$, $#olit($"lv"$)$, $#avlit($"lv"$)$, $Omega$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Op-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#kw("len")\(Omega s\) = #kw("len")\("ops"\) + 1 quad Omega s_(0) = Omega quad Omega s_(#kw("len")\("ops"\)) = Omega' quad #kw("len")\("vs"\) = #kw("len")\("ops"\)$, $forall i < #kw("len")\("ops"\), #jevalop($Delta$, $Gamma$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\("vs", i\)\), Omega s_(i)\)$, $"ops"_(i)$, $"vs"_(i)$, $#kw("consAnonList")\(#kw("reverse")\(#kw("take")\("vs", i\)\), Omega s_((i + 1))\)$)$),
      $#jevalop($Delta$, $Gamma$, $Omega$, $#otuple($"ops"$)$, $#ttuple($"vs"$)$, $Omega'$)$,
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
      $#jevalop($Delta$, $Gamma$, $Omega$, $o$, $v$, $Omega'$)$,
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rop($o$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #jtobc($v_(c)$, $tau_(c)$)$, $#jcompat($tau_(p)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $#avml($ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$)$, $Omega'$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rmutbrw($p$)$, $#avmb($ell$, $alpha$, $beta$, $tau_(p)$, $v_(c)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jsubv($Delta$, $Gamma$, $#loansOf($Omega$)$, $v_(a)$, $v_(l)$) quad #jshared_type($Delta$, $Gamma$, $v_(l)$, $tau_(c)$)$, $#jalllive($Gamma$, $v_(l)$) quad #jalllive($Gamma$, $tau_(c)$) quad #efresh($Omega$, $ell$)$, $ell in.not #loansOf($v_(l)$) quad #jenvwrite($Omega$, $π$, $#avsl($ell$, $alpha$, $v_(l)$)$, $Omega'$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rshrbrw($p$)$, $#avsb($ell$, $#nil$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$)$, $π_(b)$) quad #jplacetyg($Gamma$, $tau_(0)$, $P$, $#kderef($beta$)$, $tau_(c)$, $Pi$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$)$, $#jssubtype($#tyvartobc($Delta$)$, $Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double (#pderef :: P))$)$, $#avsb($ell$, $(P_(b) plus.double P)$, $beta$, $tau'_(c)$, $beta$, $tau'_(c)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $#avsl($ell$, $alpha$, $v_(l)$)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(l)$, $P$, $#kderef($beta$)$, $v_(a)$, $π'$) quad #jshared_type($Delta$, $Gamma$, $v_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rshrbrw($(p plus.double P)$)$, $#avsb($ell$, $P$, $beta$, $tau_(c)$, $beta$, $tau_(c)$)$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($Delta$, $Gamma$, $Omega$, $o$, $#avlit($#lvbool($b$)$)$, $Omega'$)$,
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#runop($#uneg$, $o$)$, $#avlit($#lvbool($not b$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($Delta$, $Gamma$, $Omega$, $o_(1)$, $#avlit($#lvu32($n$)$)$, $Omega_(1)$)$, $#jevalop($Delta$, $Gamma$, $Omega_(1)$, $o_(2)$, $#avlit($#lvu32($m$)$)$, $Omega'$)$),
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rbinop($#badd$, $o_(1)$, $o_(2)$)$, $#avlit($#lvu32($n + m$)$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($Delta$, $Gamma$, $Omega$, $o$, $v_("inner")$, $Omega'$)$,
      $#jevalrv($Delta$, $Gamma$, $Omega$, $#rnew($o$)$, $#tbox($v_("inner")$)$, $Omega'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($Delta$, $Gamma$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$)$, $#jplaceg($Gamma$, $Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$) quad #jtobc($v_("dest")$, $tau_("dest")$)$, $#jforgetv($Delta$, $Gamma$, $emptyset$, $#llfalse$, $v_("dest")$) quad #jforgetbc($#tyvartobc($Delta$)$, $Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$)$, $#jcompat($v_("rv")$, $v_("dest")$) quad #jenvwrite($Omega_(1)$, $π_("dest")$, $v_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($Delta$, $Gamma$, $Omega$, $#sassign($p$, $"rv"$)$, $#epushanon($Omega_(2)$, $tau_("dest")$, $v_("dest")$)$)$,
    ) $,
  )
],
  caption: [Assignment rule],
)
