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
      $#jlftle($Gamma$, $beta$, $beta$)$,
    ) $,
    $ #nrule(
      name: [Lft-Assum],
      $#lconstr($alpha$, $beta$) in Gamma."constraints"$,
      $#jlftle($Gamma$, $alpha$, $beta$)$,
    ) $,
    $ #nrule(
      name: [Lft-Trans],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jlftle($Gamma$, $beta$, $gamma$)$,
      $#jlftle($Gamma$, $alpha$, $gamma$)$,
    ) $,
    $ #nrule(
      name: [Lft-Dead-Le],
      $not (#jlftlive($Gamma$, $alpha$))$,
      $#jlftle($Gamma$, $alpha$, $beta$)$,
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
      $#jlftdead($Gamma$, $alpha$) quad #jlftle($Gamma$, $beta$, $alpha$)$,
      $#jlftdead($Gamma$, $beta$)$,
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
      $#jcompat($tau_(2)$, $tau'_(2)$)$,
      $#jcompat($(#tmutb($alpha$, $tau_(1)$, $tau_(2)$))$, $(#tmutb($beta$, $tau'_(1)$, $tau'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tshrb($alpha$, $tau$))$, $(#tshrb($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tbox($tau$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tmutl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $#jcompat($tau$, $tau'$)$,
      $#jcompat($(#tshrl($alpha$, $tau$))$, $tau'$)$,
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
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jcompat($tau_(p)$, $tau'_(p)$) quad #jssubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jssubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($beta$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tshrb($alpha$, $tau$))$, $(#tshrb($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jssubtype($(#lkill($Gamma$, $beta$))$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $(#tmutl($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $(#tshrl($beta$, $tau'$))$)$,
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
      $#jlftdead($Gamma$, $alpha$) quad #jcompat($v_(0)$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$,
      $#jssubtype($Gamma$, $v_(0)$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha$) quad #jcompat($v_(0)$, $(#tshrb($alpha$, $tau$))$)$,
      $#jssubtype($Gamma$, $v_(0)$, $(#tshrb($alpha$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jssubtype($(#lkill($Gamma$, $alpha$))$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $tau$, $(#tmutl($alpha$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jssubtype($Gamma$, $tau$, $(#tshrl($alpha$, $tau'$))$)$,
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
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jsubtype($Gamma$, $tau'_(p)$, $tau_(p)$) quad #jsubtype($Gamma$, $tau_(c)$, $tau'_(c)$)$,
      $#jsubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($beta$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tshrb($alpha$, $tau$))$, $(#tshrb($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jsubtype($(#lkill($Gamma$, $beta$))$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $(#tmutl($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $(#tshrl($beta$, $tau'$))$)$,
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
      $#jforget($Gamma$, $emptyset$, $tau$) quad #jcompat($tau_(b)$, $tau$)$,
      $#jsubtype($Gamma$, $tau$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftdead($Gamma$, $alpha$) quad #jforget($Gamma$, $emptyset$, $v_(0)$)$, $#jcompat($v_(0)$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$),
      $#jsubtype($Gamma$, $v_(0)$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $#jlftdead($Gamma$, $alpha$) quad #jforget($Gamma$, $emptyset$, $v_(0)$) quad #jcompat($v_(0)$, $(#tshrb($alpha$, $tau$))$)$,
      $#jsubtype($Gamma$, $v_(0)$, $(#tshrb($alpha$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $#jsubtype($(#lkill($Gamma$, $alpha$))$, $tau$, $tau'$) quad #jforget($Gamma$, $alpha$, $tau$)$,
      $#jsubtype($Gamma$, $tau$, $(#tmutl($alpha$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jsubtype($Gamma$, $tau$, $tau'$)$,
      $#jsubtype($Gamma$, $tau$, $(#tshrl($alpha$, $tau'$))$)$,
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
      $#jforget($Gamma$, $alpha$, $tau$)$,
      $#jforget($Gamma$, $alpha$, $(#tbox($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $#jforget($Gamma$, $alpha$, $tau_(1)$) quad #jforget($Gamma$, $alpha$, $tau_(2)$)$,
      $#jforget($Gamma$, $alpha$, $(#tpair($tau_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforget($Gamma$, $alpha$, $(#tlit($tau_("lit")$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jsubtype($(#lkill($Gamma$, $beta$))$, $tau_(c)$, $tau_(p)$) quad #jforget($Gamma$, $beta$, $tau_(c)$)$,
      $#jforget($Gamma$, $alpha$, $(#tmutb($beta$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforget($Gamma$, $alpha$, $(#tshrb($beta$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan-Outer],
      $#jforget($Gamma$, $emptyset$, $tau$) quad #jlftdead($Gamma$, $beta$)$,
      $#jforget($Gamma$, $emptyset$, $(#tmutl($beta$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan-Inner],
      $#jforget($(#lkill($Gamma$, $beta$))$, $alpha$, $tau$)$,
      $#jforget($Gamma$, $alpha$, $(#tmutl($beta$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan-Outer],
      $#jforget($Gamma$, $emptyset$, $tau$) quad #jlftdead($Gamma$, $beta$)$,
      $#jforget($Gamma$, $emptyset$, $(#tshrl($beta$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan-Inner],
      $#jforget($Gamma$, $alpha$, $tau$)$,
      $#jforget($Gamma$, $alpha$, $(#tshrl($beta$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforget($Gamma$, $alpha$, $(#tbot($tau$))$)$,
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
      $#jreadty($(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $#pderef :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tmutl($alpha$, $tau$))$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tshrb($alpha$, $tau$))$, $#pderef :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tshrl($alpha$, $tau$))$, $#ploan :: Pi$, $tau'$)$,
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
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($tau_(c)$, $Pi$, $tau_(n)$, $tau'_(c)$)$,
      $#jwritety($(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $#pderef :: Pi$, $tau_(n)$, $(#tmutb($alpha$, $tau_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tmutl($alpha$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $(#tmutl($alpha$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tshrb($alpha$, $tau$))$, $#pderef :: Pi$, $tau_(n)$, $(#tshrb($alpha$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau'$)$,
      $#jwritety($(#tshrl($alpha$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $(#tshrl($alpha$, $tau'$))$)$,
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
      $#jplacety($Gamma$, $(#tshrl($rho$, $tau$))$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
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
      $#jcopyable($(#tshrl($alpha$, $tau$))$)$,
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
      $#jcopy($(#tshrl($alpha$, $tau$))$, $v'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($Gamma$, $Omega$, $"rv"$, $tau_("rv")$, $Omega_(1)$) quad #jplace($Gamma$, $Omega_(1)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$)$, $#vassignable($tau_("dest")$) quad #jforget($Gamma$, $emptyset$, $tau_("dest")$) quad #jcompat($tau_("rv")$, $tau_("dest")$)$, $#jenvwrite($Omega_(1)$, $π_("dest")$, $tau_("rv")$, $Omega_(2)$)$),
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
      $alpha in Alpha quad #jcompat($(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $tau_(b)$)$,
      $#jend($Alpha$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      $alpha in.not Alpha quad #jend($Alpha$, $tau_(p)$, $tau'_(p)$) quad #jend($Alpha$, $tau_(c)$, $tau'_(c)$)$,
      $#jend($Alpha$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($alpha$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $alpha in Alpha quad #jcompat($(#tshrb($alpha$, $tau$))$, $tau_(b)$)$,
      $#jend($Alpha$, $(#tshrb($alpha$, $tau$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $alpha in.not Alpha quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tshrb($alpha$, $tau$))$, $(#tshrb($alpha$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $alpha in Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $(#tmutl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $alpha in.not Alpha quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tmutl($alpha$, $tau$))$, $(#tmutl($alpha$, $tau'_(0)$))$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $alpha in Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $(#tshrl($alpha$, $tau$))$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $alpha in.not Alpha quad #jend($Alpha$, $tau$, $tau'_(0)$)$,
      $#jend($Alpha$, $(#tshrl($alpha$, $tau$))$, $(#tshrl($alpha$, $tau'_(0)$))$)$,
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
      name: [Reorg-ClearConstraint],
      $#jlftdead($Gamma$, $alpha$) quad c = #lconstr($alpha$, $beta$) or c = #lconstr($beta$, $alpha$)$,
      $#jreorg($Gamma$, $Omega$, $(#lremoveconstraint($Gamma$, $c$))$, $Omega$)$,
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
      $#jreadty($(#avmb($ell$, $alpha$, $tau_(p)$, $v_(c)$))$, $#pderef :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualMutableLoan],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualBottom],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avbot($v_("inner")$, $tau$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v_("inner")$, $Pi$, $v'$)$,
      $#jreadty($(#avsl($ell$, $alpha$, $v_("inner")$))$, $#ploan :: Pi$, $v'$)$,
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
      $#jwritety($(#avmb($ell$, $alpha$, $tau_(p)$, $v_("cur")$))$, $#pderef :: Pi$, $v_(n)$, $(#avmb($ell$, $alpha$, $tau_(p)$, $v'_("cur")$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $#ploan :: Pi$, $v_(n)$, $(#avvml($alpha_("&")$, $alpha$, $"out"'$, $tau_("&")$, $tau_(f)$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avbot($v_("inner")$, $tau$))$, $#pbot :: Pi$, $v_(n)$, $(#avbot($"out"'$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v_("inner")$, $Pi$, $v_(n)$, $"out"'$)$,
      $#jwritety($(#avsl($ell$, $alpha$, $v_("inner")$))$, $#ploan :: Pi$, $v_(n)$, $(#avsl($ell$, $alpha$, $"out"'$))$)$,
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
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kmut or k = #kimmut or k = #knoshrderef$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $beta$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$) quad #jlftle($Gamma$, $gamma$, $alpha_("&")$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#pderef]$, $v_(c)$, $Q$, $(#kderef($gamma$))$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avmb($ell$, $beta$, $tau_(p)$, $v_(c)$))$, $#pderef :: Q$, $(#kderef($gamma$))$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π'$, $(#avsl($ell$, $beta$, $"vl"$))$)$, $k = #kimmut or exists gamma, k = #kderef($gamma$) quad #jlftle($Gamma$, $gamma$, $beta$)$, $#jplaceval($Gamma$, $Omega$, $π'$, $"vl"$, $P plus.double P'$, $k$, $v'$, $π''$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsb($ell$, $P$, $alpha$, $tau$))$, $#pderef :: P'$, $k$, $v'$, $π''$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k != #kmut$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avsl($ell$, $alpha$, $v_(0)$))$, $P$, $k$, $v'$, $π'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $k = #kimmut or exists beta, k = #kderef($beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(0)$, $P$, $k$, $v'$, $π'$)$),
      $#jplaceval($Gamma$, $Omega$, $π$, $(#avvml($alpha_("&")$, $alpha$, $v_(0)$, $tau_("&")$, $tau_(f)$))$, $P$, $k$, $v'$, $π'$)$,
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
      $#jtobc($(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$, $(#tmutl($alpha$, $tau_(f)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_(c)$, $tau_(c)$)$,
      $#jtobc($(#avmb($ell$, $alpha$, $tau_(p)$, $v_(c)$))$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-VirtualMutLoan],
      $$,
      $#jtobc($(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $(#tmutl($alpha$, $tau_(f)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($(#avsl($ell$, $alpha$, $v_("inner")$))$, $(#tshrl($alpha$, $tau_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc($(#avsb($ell$, $P$, $alpha$, $tau_(b)$))$, $(#tshrb($alpha$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Box],
      $#jtobc($v_("inner")$, $tau_("inner")$)$,
      $#jtobc($(#tbox($v_("inner")$))$, $(#tbox($tau_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Bottom],
      $$,
      $#jtobc($(#avbot($v_("inner")$, $tau_("inner")$))$, $(#tbot($tau_("inner")$))$)$,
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
      $#jshared_type($Gamma$, $Omega$, $(#avlit($"lv"$))$, $(#vtype($"lv"$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$) quad #jlftge($Gamma$, $alpha_("&")$, $gamma$)$, $#jcompat($tau_(p)$, $tau'_(p)$) quad #jshared_type($Gamma$, $Omega$, $v_(c)$, $tau'_(c)$)$),
      $#jshared_type($Gamma$, $Omega$, $(#avmb($ell$, $beta$, $tau_(p)$, $v_(c)$))$, $(#tmutb($gamma$, $tau'_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avsl($ell$, $alpha'$, $v_(l)$))$)$, $#jplaceval($Gamma$, $Omega$, $π$, $v_(l)$, $P$, $(#kderef($beta$))$, $v'$, $π'$) quad #jshared_type($Gamma$, $Omega$, $v'$, $tau'$)$, $#jlftge($Gamma$, $alpha'$, $beta$)$),
      $#jshared_type($Gamma$, $Omega$, $(#avsb($ell$, $P$, $alpha$, $tau_(b)$))$, $(#tshrb($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $#jlftle($Gamma$, $alpha_("&")$, $beta$) quad #jssubtype($(#lkill($Gamma$, $beta$))$, $tau_("&")$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$, $(#tmutl($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $#jlftle($Gamma$, $alpha_("&")$, $beta$) quad #jssubtype($(#lkill($Gamma$, $beta$))$, $tau_("&")$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $(#tmutl($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($Gamma$, $Omega$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha_("&")$) quad #jssubtype($Gamma$, $tau_("&")$, $tau$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jshared_type($Gamma$, $Omega$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avsl($ell$, $alpha$, $v_("inner")$))$, $(#tshrl($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($Gamma$, $Omega$, $v_("inner")$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $(#tbox($v_("inner")$))$, $(#tbox($tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $#jshared_type($Gamma$, $Omega$, $v_(1)$, $tau_(1)$) quad #jshared_type($Gamma$, $Omega$, $v_(2)$, $tau_(2)$)$,
      $#jshared_type($Gamma$, $Omega$, $(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($tau_(1)$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($tau_(0)$, $tau_(b)$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avbot($v_("inner")$, $tau_(0)$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($Gamma$, $Omega$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avbot($v_("inner")$, $tau_(0)$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jshared_type($Gamma$, $Omega$, $v$, $tau_(v)$) quad #jcompat($tau_(v)$, $tau_(b)$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jshared_type($Gamma$, $Omega$, $v$, $tau_(0)$) quad #jlftdead($Gamma$, $alpha$)$, $#jcompat($tau_(0)$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$),
      $#jshared_type($Gamma$, $Omega$, $v$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jshared_type($Gamma$, $Omega$, $v$, $tau_(0)$) quad #jlftdead($Gamma$, $alpha$)$, $#jcompat($tau_(0)$, $(#tshrb($alpha$, $tau_(b)$))$)$),
      $#jshared_type($Gamma$, $Omega$, $v$, $(#tshrb($alpha$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha_("&")$) quad #jssubtype($Gamma$, $tau_("&")$, $tau$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($Gamma$, $Omega$, $v_("inner")$, $tau$)$,
      $#jshared_type($Gamma$, $Omega$, $(#avsl($ell$, $alpha$, $v_("inner")$))$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($(#lkill($Gamma$, $alpha$))$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $(#tmutl($alpha$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha$) quad #jshared_type($Gamma$, $Omega$, $v$, $tau'$)$,
      $#jshared_type($Gamma$, $Omega$, $v$, $(#tshrl($alpha$, $tau'$))$)$,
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
      $#jeqssubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_(c)$))$, $(#tmutb($alpha$, $tau_(p)$, $tau'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-MutableLoan],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $(#tmutl($alpha$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $(#tshrl($beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [EqSharedSubtype-SharedLoan-Right],
      $#jeqssubtype($Gamma$, $tau$, $tau'$)$,
      $#jeqssubtype($Gamma$, $tau$, $(#tshrl($alpha$, $tau'$))$)$,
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
      $#javsubtype($Gamma$, $Omega$, $Λ$, $v'$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avml($ell$, $alpha_("&")$, $alpha_(l)$, $tau_("&")$, $tau_(f)$))$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jsubtype($Gamma$, $tau'_(p)$, $tau_(p)$) quad #javsubtype($Gamma$, $Omega$, $Λ$, $v_(c)$, $v'_(c)$)$),
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avmb($ell$, $alpha$, $tau_(p)$, $v_(c)$))$, $(#avmb($ell$, $beta$, $tau'_(p)$, $v'_(c)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftge($Gamma$, $alpha$, $beta$) quad #jssubtype($Gamma$, $tau$, $tau'$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avsb($ell$, $P$, $alpha$, $tau$))$, $(#avsb($ell$, $P$, $beta$, $tau'$))$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jeqssubtype($(#lkill($Gamma$, $alpha_("&")$))$, $tau_("&")$, $tau'_("&")$) quad #jsubtype($(#lkill($Gamma$, $beta$))$, $tau'_("&")$, $tau'_(f)$) quad #jsubtype($(#lkill($Gamma$, $beta$))$, $tau_(f)$, $tau'_(f)$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$, $(#avml($ell$, $alpha_("&")$, $beta$, $tau'_("&")$, $tau'_(f)$))$)$,
    ) $)
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha$, $beta$) quad #jeqssubtype($(#lkill($Gamma$, $alpha_("&")$))$, $tau_("&")$, $tau'_("&")$) quad #jsubtype($(#lkill($Gamma$, $beta$))$, $tau'_("&")$, $tau'_(f)$) quad #jssubtype($(#lkill($Gamma$, $beta$))$, $tau'_("&")$, $tau'_(f)$)$, $#jsubtype($(#lkill($Gamma$, $beta$))$, $tau_(f)$, $tau'_(f)$) quad #javsubtype($(#lkill($Gamma$, $beta$))$, $Omega$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #phas_type($(#lkill($Gamma$, $beta$))$, $Omega$, $v'_("inner")$, $tau'_(f)$)$),
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $(#avvml($alpha_("&")$, $beta$, $v'_("inner")$, $tau'_("&")$, $tau'_(f)$))$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avsl($ell$, $alpha$, $v_("inner")$))$, $(#avsl($ell$, $beta$, $v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#tbox($v_("inner")$))$, $(#tbox($v'_("inner")$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#javsubtype($Gamma$, $Omega$, $Λ$, $v_(1)$, $v'_(1)$)$, $#javsubtype($Gamma$, $Omega$, $(#fsetunion($Λ$, $(#loansOf($v'_(1)$))$))$, $v_(2)$, $v'_(2)$)$),
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($v'_(1)$, $v'_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $v'_("inner")$) quad #jforgetv($Gamma$, $Omega$, $emptyset$, $v'_("inner")$)$, $#jtobc($v'_("inner")$, $tau'$) quad #jpartialforget($Gamma$, $emptyset$, $tau'$) quad #jcompat($tau'$, $tau$)$),
      $#javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $(#avbot($v'_("inner")$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($tau$, $tau_(b)$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avbot($emptyset$, $tau$))$, $(#avbot($emptyset$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Same-Value],
      $#jcompat($tau$, $tau_(b)$) quad #jtobc($v_("inner")$, $tau_(v)$) quad #jcompat($tau_(v)$, $tau_(b)$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avbot($v_("inner")$, $tau$))$, $(#avbot($v_("inner")$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jcompat($tau$, $tau_(b)$) quad #javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $w_("inner")$)$, $#jforgetv($Gamma$, $Omega$, $emptyset$, $w_("inner")$) quad #jtobc($w_("inner")$, $tau_(w)$) quad #jpartialforget($Gamma$, $emptyset$, $tau_(w)$)$, $#jcompat($tau_(w)$, $tau_(b)$)$),
      $#javsubtype($Gamma$, $Omega$, $Λ$, $(#avbot($v_("inner")$, $tau$))$, $(#avbot($w_("inner")$, $tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jlftle($Gamma$, $alpha_("&")$, $alpha$) quad #jsubtype($(#lkill($Gamma$, $alpha$))$, $tau_("&")$, $tau_(f)$)$, $#jssubtype($(#lkill($Gamma$, $alpha$))$, $tau_("&")$, $tau_(f)$)$, $#javsubtype($(#lkill($Gamma$, $alpha$))$, $Omega$, $Λ$, $v_("inner")$, $v'_("inner")$)$, $#phas_type($(#lkill($Gamma$, $alpha$))$, $Omega$, $v'_("inner")$, $tau_(f)$) quad #jforgetv($Gamma$, $Omega$, $alpha$, $v_("inner")$)$),
      $#javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $(#avvml($alpha_("&")$, $alpha$, $v'_("inner")$, $tau_("&")$, $tau_(f)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Λ quad #javsubtype($Gamma$, $Omega$, $(#fsetinsert($ell$, $Λ$))$, $v_("inner")$, $v'_("inner")$)$,
      $#javsubtype($Gamma$, $Omega$, $Λ$, $v_("inner")$, $(#avsl($ell$, $alpha$, $v'_("inner")$))$)$,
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
      name: [Copyable-Literal],
      $$,
      $#jcopyable($(#avlit($"lv"$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#jcopyable($(#avsb($ell$, $p$, $alpha$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $#jcopyable($v_(1)$) quad #jcopyable($v_(2)$)$,
      $#jcopyable($(#tpair($v_(1)$, $v_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $#jcopyable($v_("inner")$)$,
      $#jcopyable($(#avsl($ell$, $alpha$, $v_("inner")$))$)$,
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
      $#jacopy($Gamma$, $Omega$, $(#avlit($"lv"$))$, $(#avlit($"lv"$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avsl($ell$, $alpha'$, $v_(l)$))$)$, $#jplaceval($Gamma$, $Omega$, $π$, $v_(l)$, $P$, $#kimmut$, $v_(a)$, $π'$) quad #jshared_type($Gamma$, $Omega$, $v_(a)$, $tau'$)$, $#jlftge($Gamma$, $alpha'$, $beta$)$),
      $#jacopy($Gamma$, $Omega$, $(#avsb($ell$, $P$, $alpha$, $tau_(b)$))$, $(#avsb($ell$, $P$, $beta$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $#jacopy($Gamma$, $Omega$, $v_(1)$, $v₁'$) quad #jacopy($Gamma$, $Omega$, $v_(2)$, $v₂'$)$,
      $#jacopy($Gamma$, $Omega$, $(#tpair($v_(1)$, $v_(2)$))$, $(#tpair($v₁'$, $v₂'$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($Gamma$, $Omega$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $Omega$, $(#avsl($ell$, $alpha$, $v_("inner")$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($Gamma$, $Omega$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $Omega$, $(#avvml($alpha_("&")$, $alpha$, $v_("inner")$, $tau_("&")$, $tau_(f)$))$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($Gamma$, $Omega$, $v_("inner")$, $v'$)$,
      $#jacopy($Gamma$, $Omega$, $(#avbot($v_("inner")$, $tau$))$, $v'$)$,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $π$) quad #jacopy($Gamma$, $Omega$, $v$, $v'$)$, $#javsubtype($Gamma$, $Omega$, $(#loansOf($Omega$))$, $v'$, $v_(c)$)$),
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kmut$, $v_(c)$, $π$) quad #jtobc($v_(c)$, $tau_(c)$)$, $#jcompat($tau_(p)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(p)$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #efresh($Omega$, $ell$)$, $#jenvwrite($Omega$, $π$, $(#avml($ell$, $alpha$, $alpha$, $tau_(p)$, $tau_(p)$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rmutbrw($p$))$, $(#avmb($ell$, $beta$, $tau_(p)$, $v_(c)$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#knoshrderef$, $v_(a)$, $π$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#javsubtype($Gamma$, $Omega$, $(#loansOf($Omega$))$, $v_(a)$, $v_(l)$) quad #jshared_type($Gamma$, $Omega$, $v_(l)$, $tau_(c)$)$, $#jalllive($Gamma$, $v_(l)$) quad #jalllive($Gamma$, $tau_(c)$) quad #efresh($Omega$, $ell$)$, $ell in.not #loansOf($v_(l)$) quad #jenvwrite($Omega$, $π$, $(#avsl($ell$, $alpha$, $v_(l)$))$, $Omega'$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p$))$, $(#avsb($ell$, $#nil$, $beta$, $tau_(c)$))$, $Omega'$)$,
    ) $,
  )
  #v(1.4em)
  #align(center, $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $(#avsb($ell$, $P_(b)$, $alpha$, $tau_(b)$))$, $π_(b)$) quad #jenvread($Omega$, $π_(l)$, $(#avsl($ell$, $alpha'$, $v_(l)$))$) quad #jlftlive($Gamma$, $beta$) quad #jlftge($Gamma$, $alpha'$, $beta$)$, $#jplaceval($Gamma$, $Omega$, $π_(l)$, $v_(l)$, $P_(b) plus.double P$, $(#kderef($beta$))$, $v_(a)$, $π$) quad #jshared_type($Gamma$, $Omega$, $v_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p plus.double P$))$, $(#avsb($ell$, $P_(b) plus.double P$, $beta$, $tau_(c)$))$, $Omega$)$,
    ) $)
  #v(1.4em)
  #grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jplace($Gamma$, $Omega$, $p$, $#kimmut$, $(#avsl($ell$, $alpha$, $v_(l)$))$, $π$) quad #jlftlive($Gamma$, $beta$)$, $#jlftge($Gamma$, $alpha$, $beta$)$, $#jplaceval($Gamma$, $Omega$, $π plus.double [#ploan]$, $v_(l)$, $P$, $(#kderef($beta$))$, $v_(a)$, $π'$)$, $#jshared_type($Gamma$, $Omega$, $v_(a)$, $tau_(c)$) quad #jalllive($Gamma$, $tau_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p plus.double P$))$, $(#avsb($ell$, $P$, $beta$, $tau_(c)$))$, $Omega$)$,
    ) $,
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
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jevalrv($Gamma$, $Omega$, $"rv"$, $v_("rv")$, $Omega_(1)$) quad #jplace($Gamma$, $Omega_(1)$, $p$, $#kmut$, $v_("dest")$, $π_("dest")$)$, $#vassignable($v_("dest")$) quad #jtobc($v_("dest")$, $tau_("dest")$) quad #jforgetv($Gamma$, $Omega_(1)$, $emptyset$, $v_("dest")$)$, $#jforget($Gamma$, $emptyset$, $tau_("dest")$) quad #jcompat($v_("rv")$, $v_("dest")$)$, $#jenvwrite($Omega_(1)$, $π_("dest")$, $v_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($Gamma$, $Omega$, $(#sassign($p$, $"rv"$))$, $Gamma$, $(#epushanon($Omega_(2)$, $tau_("dest")$, $v_("dest")$))$)$,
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
      name: [ReorgEnd-SharedBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avsb($ell$, $P$, $alpha$, $tau$))$) quad #jlftdead($Gamma$, $alpha$)$, $#jtobc($(#avsb($ell$, $P$, $alpha$, $tau$))$, $tau_(b)$) quad #jcompat($tau_(b)$, $tau_("bot")$)$, $#jenvwrite($Omega$, $π$, $(#avbot($emptyset$, $tau_("bot")$))$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $(#avsl($ell$, $alpha$, $v$))$) quad #jenvread($Omega$, $π_(b)$, $(#avsb($ell$, $P$, $beta$, $tau$))$)$, $#jlftdead($Gamma$, $beta$) quad #jlftlive($Gamma$, $alpha'$) quad #jlftle($Gamma$, $alpha'$, $alpha$)$, $#jtobc($(#avsb($ell$, $P$, $alpha'$, $tau$))$, $tau_(b)$) quad #jcompat($tau_(b)$, $tau_("bot")$)$, $#jenvwrite($Omega$, $π_(b)$, $(#avbot($#avsb($ell$, $P$, $alpha'$, $tau$)$, $tau_("bot")$))$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      $#jenvread($Omega$, $π$, $(#avsl($ell$, $alpha$, $v$))$) quad #jlftdead($Gamma$, $alpha$) quad #jenvwrite($Omega$, $π$, $v$, $Omega'$)$,
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KeepLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$)$, $#jenvread($Omega$, $π_(b)$, $(#avmb($ell$, $beta$, $tau_(p)$, $v$))$) quad #jlftdead($Gamma$, $beta$)$, $#jlftlive($Gamma$, $alpha$) quad #pretgtfixed($Gamma$, $alpha_("&")$, $alpha$, $gamma$)$, $#jpartialsubv($Gamma$, $Omega$, $(#loansOf($Omega$))$, $v$, $v'$) quad #jpartialforgetv($Gamma$, $Omega$, $alpha$, $v$)$, $#jshared_type($(#lkill($Gamma$, $alpha$))$, $Omega$, $v'$, $tau_("&")$)$, $#pending_has_type($(#lkill($Gamma$, $alpha$))$, $Alpha$, $v'$, $tau_(f)$)$, $#jenvwrite($Omega$, $π_(l)$, $(#avvml($gamma$, $alpha$, $v'$, $tau_("&")$, $tau_(f)$))$, $Omega_(1)$)$, $#jtobc($(#avmb($ell$, $beta$, $tau_(p)$, $v$))$, $tau_(b)$) quad #jcompat($tau_(b)$, $tau_("bot")$)$, $#jenvwrite($Omega_(1)$, $π_(b)$, $(#avbot($emptyset$, $tau_("bot")$))$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KeepBorrow],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$)$, $#jenvread($Omega$, $π_(b)$, $(#avmb($ell$, $beta$, $tau_(p)$, $v$))$) quad #jlftdead($Gamma$, $beta$)$, $#jlftlive($Gamma$, $alpha_("&")$) quad #jtobc($(#avmb($ell$, $beta$, $tau_(p)$, $v$))$, $tau_(b)$)$, $#jcompat($tau_(b)$, $tau_("bot")$)$, $#jenvwrite($Omega$, $π_(b)$, $(#avbot($#avmb($ell$, $alpha_("&")$, $tau_(p)$, $v$)$, $tau_("bot")$))$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutBorrow-KillLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π_(l)$, $(#avml($ell$, $alpha_("&")$, $alpha$, $tau_("&")$, $tau_(f)$))$)$, $#jenvread($Omega$, $π_(b)$, $(#avmb($ell$, $beta$, $tau_(p)$, $v$))$) quad #jlftdead($Gamma$, $beta$)$, $#jlftdead($Gamma$, $alpha$) quad #jpartialsubv($Gamma$, $Omega$, $(#loansOf($Omega$))$, $v$, $v'$)$, $#jshared_type($(#lkill($Gamma$, $alpha$))$, $Omega$, $v'$, $tau_("&")$)$, $#pending_has_type($(#lkill($Gamma$, $alpha$))$, $Alpha$, $v'$, $tau_(f)$) quad #jtobc($v'$, $tau''_(f)$)$, $#jend($Alpha$, $tau''_(f)$, $tau'_(f)$) quad #jend($Alpha$, $tau_(f)$, $tau'_(f)$)$, $#jenvwrite($Omega$, $π_(l)$, $v'$, $Omega_(1)$) quad #jtobc($(#avmb($ell$, $beta$, $tau_(p)$, $v$))$, $tau_(b)$)$, $#jcompat($tau_(b)$, $tau_("bot")$) quad #jenvwrite($Omega_(1)$, $π_(b)$, $(#avbot($emptyset$, $tau_("bot")$))$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan-RetargetFixed],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avvml($alpha_("&")$, $alpha$, $v$, $tau_("&")$, $tau_(f)$))$) quad #jlftdead($Gamma$, $alpha_("&")$)$, $#jlftlive($Gamma$, $alpha$) quad #jenvwrite($Omega$, $π$, $(#avvml($alpha$, $alpha$, $v$, $tau_("&")$, $tau_(f)$))$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#jenvread($Omega$, $π$, $(#avvml($alpha_("&")$, $alpha$, $v$, $tau_("&")$, $tau_(f)$))$) quad #jlftdead($Gamma$, $alpha$)$, $#javsubtype($Gamma$, $Omega$, $(#loansOf($Omega$))$, $v$, $v'$) quad #jtobc($v'$, $tau''_(f)$)$, $#jend($Alpha$, $tau''_(f)$, $tau'_(f)$) quad #jend($Alpha$, $tau_(f)$, $tau'_(f)$)$, $#jenvwrite($Omega$, $π$, $v'$, $Omega'$)$),
      $#jreorgend($Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBCα auxiliary ending rules],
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
      name: [Reorg-ClearConstraint],
      $#jlftdead($Gamma$, $alpha$) quad c = #lconstr($alpha$, $beta$) or c = #lconstr($beta$, $alpha$)$,
      $#jreorg($Gamma$, $Omega$, $(#lremoveconstraint($Gamma$, $c$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      grid(columns: 1, align: center, row-gutter: 0.5em, $#pisendlftgroup($Gamma$, $Alpha$) quad #jreorgend($(#lkillset($Gamma$, $Alpha$))$, $Alpha$, $Omega$, $Omega_(1)$) quad #pnolft($Alpha$, $Omega_(1)$)$, $#jend($Alpha$, $Omega_(1)$, $Omega'$)$),
      $#jreorg($Gamma$, $Omega$, $(#lkillset($Gamma$, $Alpha$))$, $Omega'$)$,
    ) $,
  )
],
  caption: [LLBCα reorganization rules (without reflexivity and transitivity)],
)
