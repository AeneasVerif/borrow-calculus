#import "helpers.typ": *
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
      $#lconstr($alpha$, $beta$) in Gamma."constraints"$,
      $#jlftle($Gamma$, $alpha$, $beta$)$,
    ) $,
    $ #nrule(
      name: [Lft-Trans],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jlftle($Gamma$, $beta^?$, $gamma^?$)$,
      $#jlftle($Gamma$, $alpha^?$, $gamma^?$)$,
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
      name: [Lft-Le-Dead],
      $#jlftdead($Gamma$, $alpha^?$) quad #jlftle($Gamma$, $beta^?$, $alpha^?$)$,
      $#jlftdead($Gamma$, $beta^?$)$,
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
      name: [Compat-Symm],
      $#jcompat($tau'$, $tau$)$,
      $#jcompat($tau$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $#jcompat($tau_(1)$, $tau'_(1)$) quad #jcompat($tau_(2)$, $tau'_(2)$)$,
      $#jcompat($(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $#jcompat($tau_(1)$, $tau'_(1)$) quad #jcompat($tau_(2)$, $tau'_(2)$)$,
      $#jcompat($(#tmutb($alpha^?$, $tau_(1)$, $tau_(2)$))$, $(#tmutb($beta^?$, $tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tshrb($alpha^?$, $tau$))$, $(#tshrb($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tbox($tau$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tmutl($alpha^?$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tshrl($alpha^?$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tbot($tau$))$, $tau'$)$,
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
      $#jssubtype($Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($tau_(p)$, $tau'_(p)$)$, $#jssubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jssubtype($Gamma$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tshrb($alpha^?$, $tau$))$, $(#tshrb($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tmutl($alpha^?$, $tau$))$, $(#tmutl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha^?$, $tau$))$, $(#tshrl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tbox($tau$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $#jssubtype($Gamma$, $tau_(1)$, $tau'_(1)$) quad #jssubtype($Gamma$, $tau_(2)$, $tau'_(2)$)$,
      $#jssubtype($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($tau$, $tau_(p)$)$,
      $#jssubtype($Gamma$, $tau$, $(#tbot($tau_(p)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v_(0)$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
      $#jssubtype($Gamma$, $v_(0)$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v_(0)$, $(#tshrb($alpha^?$, $tau$))$)$,
      $#jssubtype($Gamma$, $v_(0)$, $(#tshrb($alpha^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tmutl($alpha^?$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha^?$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jssubtype($(#lkill($Gamma$, $alpha^?$))$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $tau$, $(#tmutl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $tau$, $(#tshrl($alpha^?$, $tau'$))$)$,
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
      $#jsubtype($Gamma$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Gamma$, $tau'_(p)$, $tau_(p)$)$, $#jsubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jsubtype($Gamma$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tshrb($alpha^?$, $tau$))$, $(#tshrb($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tmutl($alpha^?$, $tau$))$, $(#tmutl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tshrl($alpha^?$, $tau$))$, $(#tshrl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tbox($tau$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $#jsubtype($Gamma$, $tau_(1)$, $tau'_(1)$) quad #jsubtype($Gamma$, $tau_(2)$, $tau'_(2)$)$,
      $#jsubtype($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jforgetbc($Gamma$, $emptyset$, $#llfalse$, $tau$) quad #jcompat($tau_(b)$, $tau$)$,
      $#jsubtype($Gamma$, $tau$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($Gamma$, $emptyset$, $#llfalse$, $v_(0)$) quad #jcompat($tau_(p)$, $tau_(c)$)$, $#jcompat($v_(0)$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$),
      $#jsubtype($Gamma$, $v_(0)$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetbc($Gamma$, $emptyset$, $#llfalse$, $v_(0)$)$, $#jcompat($v_(0)$, $(#tshrb($alpha^?$, $tau$))$)$),
      $#jsubtype($Gamma$, $v_(0)$, $(#tshrb($alpha^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tmutl($alpha^?$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tshrl($alpha^?$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $#jsubtype($(#lkill($Gamma$, $alpha^?$))$, $tau$, $tau'$) quad #jforgetbc($Gamma$, $alpha^?$, $#lltrue$, $tau$)$,
      $#jsubtype($Gamma$, $tau$, $(#tmutl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Same],
      $#jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $tau$, $(#tmutl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $tau$, $(#tshrl($alpha^?$, $tau'$))$)$,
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
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $tau$)$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tbox($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $tau_(1)$) quad #jforgetbc($Gamma$, $alpha^?$, $"inside"$, $tau_(2)$)$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tpair($tau_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tlit($tau_("lit")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jsubtype($(#lkill($Gamma$, $beta^?$))$, $tau_(c)$, $tau_(p)$) quad #jforgetbc($Gamma$, $beta^?$, $#lltrue$, $tau_(c)$)$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tmutb($beta^?$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tshrb($beta^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$)$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tmutl($beta^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $tau$) quad "inside" or #jlftdead($Gamma$, $beta^?$)$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tshrl($beta^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tbot($tau$))$)$,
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
      $#jreadty($(#tshrl($alpha^?$, $tau$))$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldFst],
      $#jreadty($tau_(1)$, $Pi$, $tau'$)$,
      $#jreadty($(#tpair($tau_(1)$, $tau_(2)$))$, $#pfst :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldSnd],
      $#jreadty($tau_(2)$, $Pi$, $tau'$)$,
      $#jreadty($(#tpair($tau_(1)$, $tau_(2)$))$, $#psnd :: Pi$, $tau'$)$,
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
      $#jenvwrite($Omega$, $π$, $tau_(n)$, $(#eupdate($Omega$, $π."pos"$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($tau$, $#nil$, $tau_(n)$, $tau_(n)$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tbox($tau$))$, $#pderef :: Pi$, $tau_(n)$, $(#tbox($tau'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($tau_(c)$, $Pi$, $tau_(n)$, $tau'_(c)$)$,
      $#jwritety($(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $#pderef :: Pi$, $tau_(n)$, $(#tmutb($alpha^?$, $tau_(p)$, $tau'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-MutableLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tmutl($alpha^?$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $(#tmutl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tshrb($alpha^?$, $tau$))$, $#pderef :: Pi$, $tau_(n)$, $(#tshrb($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tshrl($alpha^?$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $(#tshrl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldFst],
      $#jwritety($tau_(1)$, $Pi$, $tau_(n)$, $tau'_(1)$)$,
      $#jwritety($(#tpair($tau_(1)$, $tau_(2)$))$, $#pfst :: Pi$, $tau_(n)$, $(#tpair($tau'_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldSnd],
      $#jwritety($tau_(2)$, $Pi$, $tau_(n)$, $tau'_(2)$)$,
      $#jwritety($(#tpair($tau_(1)$, $tau_(2)$))$, $#psnd :: Pi$, $tau_(n)$, $(#tpair($tau_(1)$, $tau'_(2)$))$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#efindpos($Omega$, $p."var"$) = i quad #elookup($Omega$, $i$) = tau$, $#jplacety($Gamma$, $tau$, $p."elems"$, $k$, $tau'$, $Pi$)$),
      $#jplace($Gamma$, $Omega$, $p$, $k$, $tau'$, $(#tpath($i$, $Pi$))$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplacety($Gamma$, $tau$, $#nil$, $k$, $tau$, $#nil$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplacety($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($Gamma$, $(#tbox($tau$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $k = #kmut or k = #kimmut or k = #knoshrderef or exists beta, k = #kderef($beta$) quad #jlftle($Gamma$, $beta$, $alpha$) quad #jplacety($Gamma$, $tau_(c)$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$) quad #jlftle($Gamma$, $beta$, $alpha$)$, $#jplacety($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$),
      $#jplacety($Gamma$, $(#tshrb($alpha$, $tau$))$, $#pderef :: P$, $k$, $tau'$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != #kmut quad #jplacety($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($Gamma$, $(#tshrl($rho^?$, $tau$))$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Fst],
      $#jplacety($Gamma$, $tau_(1)$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $#pfst :: P$, $k$, $tau'$, $#pfst :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Snd],
      $#jplacety($Gamma$, $tau_(2)$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $#psnd :: P$, $k$, $tau'$, $#psnd :: Pi$)$,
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
      $#jcopyable($(#tlit($tau_("lit")$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#jcopyable($(#tshrb($alpha$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $#jcopyable($tau_(1)$) quad #jcopyable($tau_(2)$)$,
      $#jcopyable($(#tpair($tau_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $#jcopyable($tau$)$,
      $#jcopyable($(#tshrl($alpha^?$, $tau$))$)$,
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
      $#jcopy($(#tlit($tau_("lit")$))$, $(#tlit($tau_("lit")$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#jcopy($(#tshrb($alpha$, $tau$))$, $(#tshrb($alpha$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $#jcopy($tau_(1)$, $tau'_(1)$) quad #jcopy($tau_(2)$, $tau'_(2)$)$,
      $#jcopy($(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jcopy($tau$, $v'$)$,
      $#jcopy($(#tshrl($alpha^?$, $tau$))$, $v'$)$,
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
      $#jplace($Gamma$, $Omega$, $p$, $#kmut$, $tau$, $π$) quad #vmoveable($tau$) quad #jenvwrite($Omega$, $π$, $(#tbot($tau$))$, $Omega'$)$,
      $#jevalop($Gamma$, $Omega$, $(#omove($p$))$, $tau$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $tau$, $π$) quad #jcopy($tau$, $tau'$)$,
      $#jevalop($Gamma$, $Omega$, $(#ocopy($p$))$, $tau'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($Gamma$, $Omega$, $(#olit($"lv"$))$, $(#vtype($"lv"$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Tuple],
      $#jevalop($Gamma$, $Omega$, $"op"_(1)$, $tau_(1)$, $Omega_(1)$) quad #jevalop($Gamma$, $Omega_(1)$, $"op"_(2)$, $tau_(2)$, $Omega'$)$,
      $#jevalop($Gamma$, $Omega$, $(#opair($"op"_(1)$, $"op"_(2)$))$, $(#tpair($tau_(1)$, $tau_(2)$))$, $Omega'$)$,
    ) $,
  )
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
      $#jevalop($Gamma$, $Omega$, $"op"$, $tau$, $Omega'$)$,
      $#jevalrv($Gamma$, $Omega$, $(#rop($"op"$))$, $tau$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kmut$, $tau_(c)$, $π$) quad #jcompat($tau_(p)$, $tau_(c)$)$, $#jalllive($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jenvwrite($Omega$, $π$, $(#tmutl($alpha$, $tau_(p)$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rmutbrw($p$))$, $(#tmutb($beta$, $tau_(p)$, $tau_(c)$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#knoshrderef$, $tau_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jsubtype($Gamma$, $tau_(a)$, $tau_(l)$) quad #jssubtype($Gamma$, $tau_(l)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(l)$)$, $#jalllive($Gamma$, $tau_(c)$) quad #jenvwrite($Omega$, $π$, $(#tshrl($alpha$, $tau_(l)$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p$))$, $(#tshrb($beta$, $tau_(c)$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $(#tshrb($alpha$, $tau_(l)$))$, $π_(b)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #jplacety($Gamma$, $tau_(l)$, $P$, $(#kderef($beta$))$, $tau_(a)$, $Pi$)$, $#jssubtype($Gamma$, $tau_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p plus.double P$))$, $(#tshrb($beta$, $tau_(c)$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $(#tshrl($alpha$, $tau_(l)$))$, $π$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #jplacety($Gamma$, $tau_(l)$, $P$, $(#kderef($beta$))$, $tau_(a)$, $Pi$)$, $#jssubtype($Gamma$, $tau_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p plus.double P$))$, $(#tshrb($beta$, $tau_(c)$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($Gamma$, $Omega$, $"op"$, $(#tlit($#tbool$))$, $Omega'$)$,
      $#jevalrv($Gamma$, $Omega$, $(#runop($#uneg$, $"op"$))$, $(#tlit($#tbool$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($Gamma$, $Omega$, $"op"_(1)$, $(#tlit($#tu32$))$, $Omega_(1)$)$, $#jevalop($Gamma$, $Omega_(1)$, $"op"_(2)$, $(#tlit($#tu32$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rbinop($#badd$, $"op"_(1)$, $"op"_(2)$))$, $(#tlit($#tu32$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($Gamma$, $Omega$, $"op"$, $tau_("inner")$, $Omega'$)$,
      $#jevalrv($Gamma$, $Omega$, $(#rnew($"op"$))$, $(#tbox($tau_("inner")$))$, $Omega'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($Gamma$, $Omega$, $"rv"$, $tau_("rv")$, $Omega_(1)$) quad #jplace($Gamma$, $Omega_(1)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$)$, $#vassignable($tau_("dest")$) quad #jforgetbc($Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$) quad #jcompat($tau_("rv")$, $tau_("dest")$)$, $#jenvwrite($Omega_(1)$, $π_("dest")$, $tau_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($Gamma$, $Omega$, $(#sassign($p$, $"rv"$))$, $Gamma$, $Omega_(2)$)$,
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
      $#jend($Alpha$, $(#tlit($l$))$, $(#tlit($l$))$)$,
    ) $,
    $ #nrule(
      name: [End-Pair],
      $#jend($Alpha$, $tau_(0)$, $tau'_(0)$) quad #jend($Alpha$, $tau_(1)$, $tau'_(1)$)$,
      $#jend($Alpha$, $(#tpair($tau_(0)$, $tau_(1)$))$, $(#tpair($tau'_(0)$, $tau'_(1)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau_(p)$, $tau'_(p)$) quad #jend($Alpha$, $tau_(c)$, $tau'_(c)$)$,
      $#jend($Alpha$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($emptyset$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau_(p)$, $tau'_(p)$)$, $#jend($Alpha$, $tau_(c)$, $tau'_(c)$)$),
      $#jend($Alpha$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tshrb($alpha^?$, $tau$))$, $(#tshrb($emptyset$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tshrb($alpha^?$, $tau$))$, $(#tshrb($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tmutl($alpha^?$, $tau$))$, $(#tmutl($emptyset$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tmutl($alpha^?$, $tau$))$, $(#tmutl($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $#jlftmem($alpha^?$, $Alpha$) quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tshrl($alpha^?$, $tau$))$, $(#tshrl($emptyset$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $not (#jlftmem($alpha^?$, $Alpha$)) quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tshrl($alpha^?$, $tau$))$, $(#tshrl($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-Box],
      $#jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tbox($tau$))$, $(#tbox($tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-Bottom],
      $$,
      $#jend($Alpha$, $(#tbot($tau$))$, $(#tbot($tau$))$)$,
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
      $#jstrongend($Alpha$, $(#tlit($l$))$, $(#tlit($l$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Pair],
      $#jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$) quad #jstrongend($Alpha$, $tau_(1)$, $tau'_(1)$)$,
      $#jstrongend($Alpha$, $(#tpair($tau_(0)$, $tau_(1)$))$, $(#tpair($tau'_(0)$, $tau'_(1)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $(#tbox($tau_(0)$))$, $(#tbox($tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$)$, $#jcompat($tau_(b)$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$),
      $#jstrongend($Alpha$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      grid(columns: 1, align: center, row-gutter: 0.5em, $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(p)$, $tau'_(p)$)$, $#jstrongend($Alpha$, $tau_(c)$, $tau'_(c)$)$),
      $#jstrongend($Alpha$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($alpha^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      grid(columns: 1, align: center, row-gutter: 0.5em, $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$)$, $#jcompat($tau_(b)$, $(#tshrb($alpha^?$, $tau_(0)$))$)$),
      $#jstrongend($Alpha$, $(#tshrb($alpha^?$, $tau_(0)$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $(#tshrb($alpha^?$, $tau_(0)$))$, $(#tshrb($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $(#tmutl($alpha^?$, $tau_(0)$))$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $(#tmutl($alpha^?$, $tau_(0)$))$, $(#tmutl($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $alpha^? = emptyset or #jlftmem($alpha^?$, $Alpha$) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $(#tshrl($alpha^?$, $tau_(0)$))$, $tau'_(0)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $alpha^? != emptyset quad not (#jlftmem($alpha^?$, $Alpha$)) quad #jstrongend($Alpha$, $tau_(0)$, $tau'_(0)$)$,
      $#jstrongend($Alpha$, $(#tshrl($alpha^?$, $tau_(0)$))$, $(#tshrl($alpha^?$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $$,
      $#jstrongend($Alpha$, $(#tbot($tau_(b)$))$, $(#tbot($tau_(b)$))$)$,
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
      name: [Reorg-Subtype],
      $#jsubenv($Gamma$, $Omega$, $Omega'$) quad #jalllive($Gamma$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#pfresh($Gamma$, $alpha$)$,
      $#jreorg($Gamma$, $Omega$, $(#laddlive($Gamma$, $alpha$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $#jlftlive($Gamma$, $alpha$) quad #jlftlive($Gamma$, $beta$)$,
      $#jreorg($Gamma$, $Omega$, $(#laddconstraint($Gamma$, $(#lconstr($alpha$, $beta$))$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pisendlftgroup($Gamma$, $Alpha$) quad #pallendable($Gamma$, $Alpha$, $Omega$) quad #jend($Alpha$, $Omega$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $(#lkillset($Gamma$, $Alpha$))$, $Omega'$)$,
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
      $#jreadty($(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DeadSharedBorrow],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avdsb($alpha^?$, $tau$, $v_("inner")$))$, $#pbot :: Pi$, $v'$)$,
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
      $#jreadty($(#avbot($v_("inner")$, $tau$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldFst],
      $#jreadty($v_(1)$, $Pi$, $v'$)$,
      $#jreadty($(#tpair($v_(1)$, $v_(2)$))$, $#pfst :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldSnd],
      $#jreadty($v_(2)$, $Pi$, $v'$)$,
      $#jreadty($(#tpair($v_(1)$, $v_(2)$))$, $#psnd :: Pi$, $v'$)$,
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
      $#jenvwrite($Omega$, $π$, $v_(n)$, $(#eupdate($Omega$, $π."pos"$, $v'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#nil$, $v_(n)$, $v_(n)$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v_(0)$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#tbox($v_(0)$))$, $#pderef :: Pi$, $v_(n)$, $(#tbox($"out"'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_("cur")$, $Pi$, $v_(n)$, $v'_("cur")$)$,
      $#jwritety($(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_("cur")$))$, $#pderef :: Pi$, $v_(n)$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v'_("cur")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-DeadMutableBorrow],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")$))$, $#pbot :: Pi$, $v_(n)$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $"out"'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-DeadSharedBorrow],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avdsb($alpha^?$, $tau$, $v_("inner")$))$, $#pbot :: Pi$, $v_(n)$, $(#avdsb($alpha^?$, $tau$, $"out"'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $#ploan :: Pi$, $v_(n)$, $(#avvml($alpha_(0)$, $alpha$, $"out"'$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-FakeMutableLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avfml($alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v_(n)$, $(#avfml($alpha^?$, $"out"'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avbot($v_("inner")$, $tau$))$, $#pbot :: Pi$, $v_(n)$, $(#avbot($"out"'$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $#ploan :: Pi$, $v_(n)$, $(#avsl($ell$, $alpha^?$, $"out"'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldFst],
      $#jwritety($v_(1)$, $Pi$, $v_(n)$, $v₁'$)$,
      $#jwritety($(#tpair($v_(1)$, $v_(2)$))$, $#pfst :: Pi$, $v_(n)$, $(#tpair($v₁'$, $v_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldSnd],
      $#jwritety($v_(2)$, $Pi$, $v_(n)$, $v₂'$)$,
      $#jwritety($(#tpair($v_(1)$, $v_(2)$))$, $#psnd :: Pi$, $v_(n)$, $(#tpair($v_(1)$, $v₂'$))$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#efindpos($Omega$, $"place"."var"$) = i quad #elookup($Omega$, $i$) = v$, $#jplaceval($Gamma$, $Omega$, $(#tpath($i$, $#nil$))$, $v$, $"place"."elems"$, $k$, $v'$, $π$)$),
      $#jplace($Gamma$, $Omega$, $"place"$, $k$, $v'$, $π$)$,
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
      $#jlftle($Gamma$, $gamma$, $alpha_(0)$) quad #jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $(#kderef($gamma$))$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $(#kderef($gamma$))$, $v'$, $π'$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π'$, $(#avsl($ell$, $beta^?$, $"vl"$))$) quad alpha^? != emptyset quad k = #kimmut or exists gamma, k = #kderef($gamma$) quad #jlftle($Gamma$, $gamma$, $alpha_(0)$)$, $#jplaceval($Gamma$, $Omega$, $π' plus.double [#ploan]$, $"vl"$, $P_(b) plus.double P'$, $k$, $v'$, $π''$)$),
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
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-DeadSharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avdsb($alpha^?$, $tau$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avfml($alpha^?$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#pbot]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avbot($v_(0)$, $tau$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Fst],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#pfst]$, $v_(1)$, $Q$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#tpair($v_(1)$, $v_(2)$))$, $#pfst :: Q$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Snd],
      $#jplaceval($Gamma$, $Omega$, $π plus.double [#psnd]$, $v_(2)$, $Q$, $k$, $v'$, $π'$)$,
      $#jplaceval($Gamma$, $Omega$, $π$, $(#tpair($v_(1)$, $v_(2)$))$, $#psnd :: Q$, $k$, $v'$, $π'$)$,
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
      $#jtobc($(#avlit($"lv"$))$, $(#vtype($"lv"$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Tuple],
      $#jtobc($v_(1)$, $tau_(1)$) quad #jtobc($v_(2)$, $tau_(2)$)$,
      $#jtobc($(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($tau_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan],
      $$,
      $#jtobc($(#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$))$, $(#tmutl($alpha$, $(#platest($tau_(f)$, $tau_("seq")$))$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_(c)$, $tau_(c)$)$,
      $#jtobc($(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadMutBorrow],
      $$,
      $#jtobc($(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$))$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-VirtualMutLoan],
      $$,
      $#jtobc($(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $(#tmutl($alpha$, $(#platest($tau_(f)$, $tau_("seq")$))$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-FakeMutableLoan],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($(#avfml($alpha^?$, $v_("inner")$))$, $(#tmutl($alpha^?$, $tau_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $(#tshrl($alpha^?$, $tau_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc($(#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$))$, $(#tshrb($alpha^?$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadSharedBorrow],
      $$,
      $#jtobc($(#avdsb($alpha^?$, $tau_(b)$, $v_("inner")^?$))$, $(#tshrb($alpha^?$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Box],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($(#tbox($v_("inner")$))$, $(#tbox($tau_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Bottom],
      $$,
      $#jtobc($(#avbot($v_("inner")^?$, $tau_("inner")$))$, $(#tbot($tau_("inner")$))$)$,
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
      $#jshared_type($Gamma$, $(#avlit($"lv"$))$, $(#vtype($"lv"$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jcompat($tau_(p)$, $tau'_(p)$) quad #jshared_type($Gamma$, $v_(c)$, $tau'_(c)$)$,
      $#jshared_type($Gamma$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $(#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jcompat($tau_(p)$, $tau'_(p)$) quad #jssubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jshared_type($Gamma$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$))$, $(#tmutb($beta^?$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Skip],
      $#jshared_type($Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha_(0)$, $beta^?$) quad #jssubtype($Gamma$, $tau_(0)$, $tau'$)$,
      $#jshared_type($Gamma$, $(#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau_(b)$))$, $(#tshrb($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau_(b)$, $tau'$)$,
      $#jshared_type($Gamma$, $(#avdsb($alpha^?$, $tau_(b)$, $v_("inner")^?$))$, $(#tshrb($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow-Skip],
      $#jshared_type($Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $(#avdsb($alpha^?$, $tau_(b)$, $v_("inner")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in tau_(f) :: tau_("seq")$, $#jssubtype($Gamma$, $tau_("view")$, $tau'$)$),
      $#jshared_type($Gamma$, $(#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$))$, $(#tmutl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_(0)$, $beta^?$) quad tau_("view") in tau_(f) :: tau_("seq")$, $#jssubtype($Gamma$, $tau_("view")$, $tau'$)$),
      $#jshared_type($Gamma$, $(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $(#tmutl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jshared_type($Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Gamma$, $(#avfml($alpha^?$, $v_("inner")$))$, $(#tmutl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type($Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $(#avfml($alpha^?$, $v_("inner")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jshared_type($Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Gamma$, $(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $(#tshrl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($Gamma$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Gamma$, $(#tbox($v_("inner")$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $#jshared_type($Gamma$, $v_(1)$, $tau_(1)$) quad #jshared_type($Gamma$, $v_(2)$, $tau_(2)$)$,
      $#jshared_type($Gamma$, $(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($tau_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($tau_(0)$, $tau_(b)$)$,
      $#jshared_type($Gamma$, $(#avbot($v_("inner")^?$, $tau_(0)$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $(#avbot($v_("inner")$, $tau_(0)$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($v$, $tau_(b)$)$,
      $#jshared_type($Gamma$, $v$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
      $#jshared_type($Gamma$, $v$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jcompat($v$, $(#tshrb($alpha^?$, $tau_(b)$))$)$,
      $#jshared_type($Gamma$, $v$, $(#tshrb($alpha^?$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha_(0)$) quad tau_("view") in tau_(f) :: tau_("seq")$, $#jssubtype($Gamma$, $tau_("view")$, $tau$)$),
      $#jshared_type($Gamma$, $(#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($Gamma$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $v$, $(#tmutl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha^?$) quad #jshared_type($Gamma$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $v$, $(#tshrl($alpha^?$, $tau'$))$)$,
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
      name: [EqSharedSubtype-Refl],
      $$,
      $#jeqssubtype($Gamma$, $v_(1)$, $v_(1)$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-MutableBorrow],
      $#jeqssubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jeqssubtype($Gamma$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($alpha^?$, $tau_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-MutableLoan],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $(#tmutl($alpha^?$, $tau$))$, $(#tmutl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $(#tshrl($alpha^?$, $tau$))$, $(#tshrl($beta^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan-Right],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $tau$, $(#tshrl($alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Box],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $(#tbox($tau$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Tuple],
      $#jeqssubtype($Gamma$, $tau_(1)$, $tau'_(1)$) quad #jeqssubtype($Gamma$, $tau_(2)$, $tau'_(2)$)$,
      $#jeqssubtype($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-Bot],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $(#tbot($tau$))$, $(#tbot($tau'$))$)$,
    ) $,
  )
],
  caption: [Almost-equal shared subtyping rules],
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
      $#javsubtype($Gamma$, $Λ$, $v'$, $v'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Gamma$, $tau'_(p)$, $tau_(p)$) quad #javsubtype($Gamma$, $Λ$, $v_(c)$, $v'_(c)$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avmb($ell$, $alpha_(0)$, $alpha^?$, $tau_(p)$, $v_(c)$))$, $(#avmb($ell$, $alpha_(0)$, $beta^?$, $tau'_(p)$, $v'_(c)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jsubtype($Gamma$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$))$, $(#avdmb($beta^?$, $tau'_(p)$, $tau'_(c)$, $v_("inner")^?$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha^?$, $tau$))$, $(#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $beta^?$, $tau'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $#jlftge($Gamma$, $alpha^?$, $beta^?$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avdsb($alpha^?$, $tau$, $v_("inner")^?$))$, $(#avdsb($beta^?$, $tau'$, $v_("inner")^?$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #psubtype_sequence($Gamma$, $tau_(f)$, $tau'_("seq")$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avml($ell$, $alpha_(0)$, $alpha$, $tau_(f)$, $tau_("seq")$))$, $(#avml($ell$, $alpha_(0)$, $beta$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha$, $beta$) quad #pprefix($tau_("seq")$, $tau'_("seq")$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #psubtype_sequence($Gamma$, $tau_(f)$, $tau'_("seq")$) quad #jtobc($v'_("inner")$, $tau_(v)$)$, $#jsubtype($(#lkill($Gamma$, $alpha_(0)$))$, $tau_(v)$, $tau_(f)$) quad #jforgetv($Gamma$, $alpha_(0)$, $#lltrue$, $v'_("inner")$)$),
      $#javsubtype($Gamma$, $Λ$, $(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $(#avvml($alpha_(0)$, $beta$, $v'_("inner")$, $tau_(f)$, $tau'_("seq")$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avfml($alpha^?$, $v_("inner")$))$, $(#avfml($beta^?$, $v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #psubtype_seq($(#javsubtype($Gamma$, $Λ$))$, $Gamma$, $Λ$, $v'$, $v_("inner")$, $tau_(f) :: tau_("seq")$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avfml($alpha^?$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha^?$, $beta^?$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $(#avsl($ell$, $beta^?$, $v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha^?$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Λ$, $(#tbox($v_("inner")$))$, $(#tbox($v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $#javsubtype($Gamma$, $Λ$, $v_(1)$, $v'_(1)$) quad #javsubtype($Gamma$, $(#fsetunion($Λ$, $(#loansOf($v'_(1)$))$))$, $v_(2)$, $v'_(2)$)$,
      $#javsubtype($Gamma$, $Λ$, $(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($v'_(1)$, $v'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #jforgetv($Gamma$, $emptyset$, $#llfalse$, $v'_("inner")$)$, $#jcompat($v'_("inner")$, $tau_(b)$)$),
      $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $(#avbot($v'_("inner")$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($tau$, $tau_(b)$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avbot($emptyset$, $tau$))$, $(#avbot($emptyset$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Same-Value],
      $#jcompat($tau$, $tau_(b)$) quad #jtobc($v_("inner")$, $tau_(v)$) quad #jcompat($tau_(v)$, $tau_(b)$)$,
      $#javsubtype($Gamma$, $Λ$, $(#avbot($v_("inner")$, $tau$))$, $(#avbot($v_("inner")$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($tau$, $tau'$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $w_("inner")$) quad #jforgetv($Gamma$, $emptyset$, $#llfalse$, $w_("inner")$)$, $#jcompat($w_("inner")$, $tau'$)$),
      $#javsubtype($Gamma$, $Λ$, $(#avbot($v_("inner")$, $tau$))$, $(#avbot($w_("inner")$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetv($Gamma$, $emptyset$, $#llfalse$, $v$) quad #jcompat($tau_(p)$, $tau_(c)$)$, $#jcompat($v$, $(#tmutb($alpha^?$, $tau_(p)$, $tau_(c)$))$)$),
      $#javsubtype($Gamma$, $Λ$, $v$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha^?$) quad #jforgetv($Gamma$, $emptyset$, $#llfalse$, $v$)$, $#jcompat($v$, $(#tshrb($alpha^?$, $tau$))$)$),
      $#javsubtype($Gamma$, $Λ$, $v$, $(#avdsb($alpha^?$, $tau$, $v$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftlive($Gamma$, $alpha$) quad #javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #jforgetv($Gamma$, $alpha$, $#lltrue$, $v'_("inner")$)$, $#jtobc($v'_("inner")$, $tau_(v)$) quad #jsubtype($(#lkill($Gamma$, $alpha$))$, $tau_(v)$, $tau_(f)$)$, $#psubtype_sequence($Gamma$, $tau_(f)$, $tau_("seq")$)$),
      $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $(#avvml($alpha$, $alpha$, $v'_("inner")$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Right],
      $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $(#avfml($alpha^?$, $v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Λ quad #javsubtype($Gamma$, $(#fsetinsert($ell$, $Λ$))$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Λ$, $v_("inner")$, $(#avsl($ell$, $alpha^?$, $v'_("inner")$))$)$,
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
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avlit($"lv"$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $v_(0)$) quad #jforgetv($Gamma$, $alpha^?$, $"inside"$, $v_(1)$)$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#tpair($v_(0)$, $v_(1)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jtobc($v_(c)$, $tau_(c)$) quad #jsubtype($(#lkill($Gamma$, $beta^?$))$, $tau_(c)$, $tau_(p)$)$, $#jforgetv($Gamma$, $beta^?$, $#lltrue$, $v_(c)$)$),
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avmb($ell$, $beta_(0)$, $beta^?$, $tau_(p)$, $v_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tmutb($beta^?$, $tau_(p)$, $tau_(c)$))$)$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avdmb($beta^?$, $tau_(p)$, $tau_(c)$, $v_("inner")^?$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tmutl($beta$, $(#platest($tau_(f)$, $tau_("seq")$))$))$)$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avml($ell$, $beta_(0)$, $beta$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jforgetbc($Gamma$, $alpha^?$, $"inside"$, $(#tmutl($beta$, $(#platest($tau_(f)$, $tau_("seq")$))$))$)$, $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$),
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avvml($beta_(0)$, $beta$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $"inside" or #jlftdead($Gamma$, $beta^?$) quad #jforgetv($Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avfml($beta^?$, $v_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $"inside" or #jlftdead($Gamma$, $beta^?$) quad #jforgetv($Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avsl($ell$, $beta^?$, $v_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avsb($ell$, $P$, $beta_(0)$, $tau_(0)$, $beta^?$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avdsb($beta^?$, $tau$, $v_("inner")^?$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $v_("inner")$)$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#tbox($v_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($Gamma$, $alpha^?$, $"inside"$, $(#avbot($v_("inner")^?$, $tau$))$)$,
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
      $#jacopy($Gamma$, $(#avlit($"lv"$))$, $(#avlit($"lv"$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Copy-SharedBorrow],
      $#jssubtype($Gamma$, $tau_(0)$, $tau'$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$)$,
      $#jacopy($Gamma$, $(#avsb($ell$, $P$, $alpha_(0)$, $tau_(0)$, $alpha$, $tau$))$, $(#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Tuple],
      $#jacopy($Gamma$, $v_(1)$, $v₁'$) quad #jacopy($Gamma$, $v_(2)$, $v₂'$)$,
      $#jacopy($Gamma$, $(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($v₁'$, $v₂'$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $(#avsl($ell$, $alpha^?$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $(#avvml($alpha_(0)$, $alpha$, $v_("inner")$, $tau_(f)$, $tau_("seq")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FakeMutableLoan-Skip],
      $#jacopy($Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $(#avfml($alpha^?$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadMutableBorrow-Skip],
      $#jacopy($Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $(#avdmb($alpha^?$, $tau_(p)$, $tau_(c)$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadSharedBorrow-Skip],
      $#jacopy($Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $(#avdsb($alpha^?$, $tau$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($Gamma$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $(#avbot($v_("inner")$, $tau$))$, $v'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kmut$, $v$, $π$) quad #vmoveable($v$) quad #jtobc($v$, $tau_(v)$)$, $#jcompat($tau_(v)$, $tau_("bot")$) quad #jenvwrite($Omega$, $π$, $(#avbot($emptyset$, $tau_("bot")$))$, $Omega'$)$),
      $#jevalop($Gamma$, $Omega$, $(#omove($p$))$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $π$) quad #jacopy($Gamma$, $v$, $v'$)$, $#javsubtype($Gamma$, $(#loansOf($Omega$))$, $v'$, $v_(c)$)$),
      $#jevalop($Gamma$, $Omega$, $(#ocopy($p$))$, $v_(c)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($Gamma$, $Omega$, $(#olit($"lv"$))$, $(#avlit($"lv"$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($Gamma$, $Omega$, $"op"_(1)$, $v_(1)$, $Omega_(1)$)$, $#jevalop($Gamma$, $(#econsanon($v_(1)$, $Omega_(1)$))$, $"op"_(2)$, $v_(2)$, $(#econsanon($v_(1)$, $Omega'$))$)$),
      $#jevalop($Gamma$, $Omega$, $(#opair($"op"_(1)$, $"op"_(2)$))$, $(#tpair($v_(1)$, $v_(2)$))$, $Omega'$)$,
    ) $,
  )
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
      $#jevalop($Gamma$, $Omega$, $o$, $v$, $Omega'$)$,
      $#jevalrv($Gamma$, $Omega$, $(#rop($o$))$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #jtobc($v_(c)$, $tau_(c)$)$, $#jcompat($tau_(p)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $(#avml($ell$, $alpha$, $alpha$, $tau_(p)$, $#nil$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rmutbrw($p$))$, $(#avmb($ell$, $alpha$, $beta$, $tau_(p)$, $v_(c)$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#knoshrderef$, $v_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#javsubtype($Gamma$, $(#loansOf($Omega$))$, $v_(a)$, $v_(l)$) quad #jshared_type($Gamma$, $v_(l)$, $tau_(c)$)$, $#jalllive($Gamma$, $v_(l)$) quad #jalllive($Gamma$, $tau_(c)$) quad #efresh($Omega$, $ell$)$, $ell in.not #loansOf($v_(l)$) quad #jenvwrite($Omega$, $π$, $(#avsl($ell$, $alpha$, $v_(l)$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p$))$, $(#avsb($ell$, $#nil$, $beta$, $tau_(c)$, $beta$, $tau_(c)$))$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $(#avsb($ell$, $P_(b)$, $alpha_(0)$, $tau_(0)$, $alpha$, $tau$))$, $π_(b)$) quad #jplacety($Gamma$, $tau_(0)$, $P$, $(#kderef($beta$))$, $tau_(c)$, $Pi$) quad #jlftge($Gamma$, $alpha_(0)$, $beta$)$, $#jssubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p plus.double #pderef :: P$))$, $(#avsb($ell$, $P_(b) plus.double P$, $beta$, $tau'_(c)$, $beta$, $tau'_(c)$))$, $Omega$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $(#avsl($ell$, $alpha$, $v_(l)$))$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(l)$, $P$, $(#kderef($beta$))$, $v_(a)$, $π'$) quad #jshared_type($Gamma$, $v_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p plus.double P$))$, $(#avsb($ell$, $P$, $beta$, $tau_(c)$, $beta$, $tau_(c)$))$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($Gamma$, $Omega$, $o$, $(#avlit($(#lvbool($b$))$))$, $Omega'$)$,
      $#jevalrv($Gamma$, $Omega$, $(#runop($#uneg$, $o$))$, $(#avlit($(#lvbool($not b$))$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalop($Gamma$, $Omega$, $o_(1)$, $(#avlit($(#lvu32($n$))$))$, $Omega_(1)$)$, $#jevalop($Gamma$, $Omega_(1)$, $o_(2)$, $(#avlit($(#lvu32($m$))$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rbinop($#badd$, $o_(1)$, $o_(2)$))$, $(#avlit($(#lvu32($n + m$))$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($Gamma$, $Omega$, $o$, $v_("inner")$, $Omega'$)$,
      $#jevalrv($Gamma$, $Omega$, $(#rnew($o$))$, $(#tbox($v_("inner")$))$, $Omega'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($Gamma$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$) quad #jplace($Gamma$, $Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$)$, $#vassignable($v_("dest")$) quad #jtobc($v_("dest")$, $tau_("dest")$) quad #jforgetv($Gamma$, $emptyset$, $#llfalse$, $v_("dest")$)$, $#jforgetbc($Gamma$, $emptyset$, $#llfalse$, $tau_("dest")$) quad #jcompat($v_("rv")$, $v_("dest")$)$, $#jenvwrite($Omega_(1)$, $π_("dest")$, $v_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($Gamma$, $Omega$, $(#sassign($p$, $"rv"$))$, $Gamma$, $(#epushanon($Omega_(2)$, $tau_("dest")$, $v_("dest")$))$)$,
    ) $,
  )
],
  caption: [Assignment rule],
)
