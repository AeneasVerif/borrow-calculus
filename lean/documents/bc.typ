#import "helpers.typ": *
#set page(paper: "a4", margin: 1.2cm)
#set figure(gap: 1.5em)
#show figure: set block(breakable: true)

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
      $#jlftle($Gamma$, $alpha$, $gamma$) quad #jlftle($Gamma$, $gamma$, $beta$)$,
      $#jlftle($Gamma$, $alpha$, $beta$)$,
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
      $#jlftdead($Gamma$, $beta$) quad #jlftle($Gamma$, $alpha$, $beta$)$,
      $#jlftdead($Gamma$, $alpha$)$,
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
      name: [Read-Base],
      $#elookup($Omega$, $"path"."pos"$) = tau quad #jreadty($tau$, $"path"."projs"$, $tau '$)$,
      $#jenvread($Omega$, $"path"$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($tau$, $#nil$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($tau$, $Pi$, $tau '$)$,
      $#jreadty($(#tbox($tau$))$, $#pderef :: Pi$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($tau_("cur")$, $Pi$, $tau '$)$,
      $#jreadty($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $#pderef :: Pi$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableLoan],
      $#jreadty($tau$, $Pi$, $tau '$)$,
      $#jreadty($(#tmutl($alpha$, $tau$))$, $#ploan :: Pi$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($tau$, $Pi$, $tau '$)$,
      $#jreadty($(#tshrb($alpha$, $tau$))$, $#pderef :: Pi$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau '$)$,
      $#jreadty($(#tshrl($alpha$, $tau$))$, $#ploan :: Pi$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldFst],
      $#jreadty($tau_(1)$, $Pi$, $tau '$)$,
      $#jreadty($(#tpair($tau_(1)$, $tau_(2)$))$, $#pfst :: Pi$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldSnd],
      $#jreadty($tau_(2)$, $Pi$, $tau '$)$,
      $#jreadty($(#tpair($tau_(1)$, $tau_(2)$))$, $#psnd :: Pi$, $tau '$)$,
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
      $#elookup($Omega$, $"path"."pos"$) = tau quad #jwritety($tau$, $"path"."projs"$, $tau_(n)$, $tau '$)$,
      $#jenvwrite($Omega$, $"path"$, $tau_(n)$, $(#eupdate($Omega$, $"path"."pos"$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($tau$, $#nil$, $tau_(n)$, $tau_(n)$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau '$)$,
      $#jwritety($(#tbox($tau$))$, $#pderef :: Pi$, $tau_(n)$, $(#tbox($tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($tau_("cur")$, $Pi$, $tau_(n)$, $tau_("cur"')$)$,
      $#jwritety($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $#pderef :: Pi$, $tau_(n)$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur"')$))$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau '$)$,
      $#jwritety($(#tmutl($alpha$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $(#tmutl($alpha$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau '$)$,
      $#jwritety($(#tshrb($alpha$, $tau$))$, $#pderef :: Pi$, $tau_(n)$, $(#tshrb($alpha$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau_(n)$, $tau '$)$,
      $#jwritety($(#tshrl($alpha$, $tau$))$, $#ploan :: Pi$, $tau_(n)$, $(#tshrl($alpha$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldFst],
      $#jwritety($tau_(1)$, $Pi$, $tau_(n)$, $tau ₁'$)$,
      $#jwritety($(#tpair($tau_(1)$, $tau_(2)$))$, $#pfst :: Pi$, $tau_(n)$, $(#tpair($tau ₁'$, $tau_(2)$))$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldSnd],
      $#jwritety($tau_(2)$, $Pi$, $tau_(n)$, $tau ₂'$)$,
      $#jwritety($(#tpair($tau_(1)$, $tau_(2)$))$, $#psnd :: Pi$, $tau_(n)$, $(#tpair($tau_(1)$, $tau ₂'$))$)$,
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
      name: [Compat-Refl],
      $$,
      $#jcompat($tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Compat-Symm],
      $#jcompat($tau '$, $tau$)$,
      $#jcompat($tau$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $#jcompat($tau_(1)$, $tau ₁'$) quad #jcompat($tau_(2)$, $tau ₂'$)$,
      $#jcompat($(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau ₁'$, $tau ₂'$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $#jcompat($tau_("cur")$, $tau_("cur"')$)$,
      $#jcompat($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tmutb($beta$, $tau_(p')$, $tau_("cur"')$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableSharedBorrow],
      $#jcompat($tau_("cur")$, $tau '$)$,
      $#jcompat($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tshrb($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $#jcompat($tau$, $tau '$)$,
      $#jcompat($(#tshrb($alpha$, $tau$))$, $(#tshrb($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $#jcompat($tau$, $tau '$)$,
      $#jcompat($(#tbox($tau$))$, $(#tbox($tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $#jcompat($tau$, $tau '$)$,
      $#jcompat($(#tmutl($alpha$, $tau$))$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $#jcompat($tau$, $tau '$)$,
      $#jcompat($(#tshrl($alpha$, $tau$))$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $#jcompat($tau$, $tau '$)$,
      $#jcompat($(#tbot($tau$))$, $tau '$)$,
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
      $#jlftle($Gamma$, $beta$, $alpha$) quad #jcompat($tau_(p)$, $tau_(p')$) quad #jssubtype($Gamma$, $tau_("cur")$, $tau_("cur"')$)$,
      $#jssubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tmutb($beta$, $tau_(p')$, $tau_("cur"')$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableToSharedBorrow],
      $#jlftle($Gamma$, $beta$, $alpha$) quad #jssubtype($Gamma$, $tau_("cur")$, $tau_("cur"')$)$,
      $#jssubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tshrb($beta$, $tau_("cur"')$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $#jlftle($Gamma$, $beta$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tshrb($alpha$, $tau$))$, $(#tshrb($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jssubtype($(#lkill($Gamma$, $beta$))$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $(#tmutl($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jlftle($Gamma$, $beta$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $(#tshrl($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedToMutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jssubtype($(#lkill($Gamma$, $beta$))$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $(#tmutl($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tbox($tau$))$, $(#tbox($tau '$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $#jssubtype($Gamma$, $tau_(1)$, $tau ₁'$) quad #jssubtype($Gamma$, $tau_(2)$, $tau ₂'$)$,
      $#jssubtype($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau ₁'$, $tau ₂'$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Literal-Bot],
      $#jcompat($(#tlit($l$))$, $tau_(b)$)$,
      $#jssubtype($Gamma$, $(#tlit($l$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Bot],
      $#jcompat($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $tau_(b)$)$,
      $#jssubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Bot],
      $#jcompat($(#tshrb($alpha$, $tau$))$, $tau_(b)$)$,
      $#jssubtype($Gamma$, $(#tshrb($alpha$, $tau$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jssubtype($(#lkill($Gamma$, $alpha$))$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $tau$, $(#tmutl($alpha$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $#jlftdead($Gamma$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jssubtype($Gamma$, $tau$, $(#tshrl($alpha$, $tau '$))$)$,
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
      $#jlftle($Gamma$, $beta$, $alpha$) quad #jsubtype($Gamma$, $tau_(p')$, $tau_(p)$) quad #jsubtype($Gamma$, $tau_("cur")$, $tau_("cur"')$)$,
      $#jsubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tmutb($beta$, $tau_(p')$, $tau_("cur"')$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableToSharedBorrow],
      stack(spacing: 0.5em, $#jlftle($Gamma$, $beta$, $alpha$) quad #jsubtype($Gamma$, $tau_("cur")$, $tau_("cur"')$) quad #jssubtype($Gamma$, $tau_("cur"')$, $tau_("cur"'')$)$, $#jsubtype($Gamma$, $tau_("cur")$, $tau_(p)$) quad #jsubtype($(#lkill($Gamma$, $alpha$))$, $tau_("cur")$, $(#tbot($tau_("cur")$))$)$),
      $#jsubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tshrb($beta$, $tau_("cur"'')$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $#jlftle($Gamma$, $beta$, $alpha$) quad #jssubtype($Gamma$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $(#tshrb($alpha$, $tau$))$, $(#tshrb($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jsubtype($(#lkill($Gamma$, $beta$))$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $(#tmutl($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jlftle($Gamma$, $alpha$, $beta$) quad #jsubtype($Gamma$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $(#tshrl($beta$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubtype($Gamma$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $(#tbox($tau$))$, $(#tbox($tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $#jsubtype($Gamma$, $tau_(1)$, $tau ₁'$) quad #jsubtype($Gamma$, $tau_(2)$, $tau ₂'$)$,
      $#jsubtype($Gamma$, $(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau ₁'$, $tau ₂'$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Literal-Bot],
      $#jcompat($(#tlit($l$))$, $tau_(b)$)$,
      $#jsubtype($Gamma$, $(#tlit($l$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Bot],
      stack(spacing: 0.5em, $#jcompat($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $tau_(b)$) quad #jsubtype($(#lkill($Gamma$, $alpha$))$, $tau_("cur")$, $tau_(p)$)$, $#jsubtype($(#lkill($Gamma$, $alpha$))$, $tau_("cur")$, $(#tbot($tau_("cur")$))$)$),
      $#jsubtype($Gamma$, $(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Bot],
      $#jcompat($(#tshrb($alpha$, $tau$))$, $tau_(b)$)$,
      $#jsubtype($Gamma$, $(#tshrb($alpha$, $tau$))$, $(#tbot($tau_(b)$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #jsubtype($Gamma$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $(#tmutl($alpha$, $tau$))$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $#jlftdead($Gamma$, $alpha$) quad #jsubtype($Gamma$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $(#tshrl($alpha$, $tau$))$, $tau '$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $#jsubtype($(#lkill($Gamma$, $alpha$))$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $tau$, $(#tmutl($alpha$, $tau '$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jsubtype($Gamma$, $tau$, $tau '$)$,
      $#jsubtype($Gamma$, $tau$, $(#tshrl($alpha$, $tau '$))$)$,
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
      name: [Place-Base],
      stack(spacing: 0.5em, $#efindpos($Omega$, $"place"."var"$) = i quad #elookup($Omega$, $i$) = tau$, $#jplacety($tau$, $"place"."elems"$, $k$, $tau '$, $Pi$)$),
      $#jplace($Omega$, $"place"$, $k$, $tau '$, $(#tpath($i$, $Pi$))$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $k = #kmut or k = #kread or k = #kshared($emptyset$)$,
      $#jplacety($tau$, $#nil$, $k$, $tau$, $#nil$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplacety($tau$, $P$, $k$, $tau '$, $Pi$)$,
      $#jplacety($(#tbox($tau$))$, $#pderef :: P$, $k$, $tau '$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplacety($tau_("cur")$, $P$, $k$, $tau '$, $Pi$)$,
      $#jplacety($(#tmutb($alpha$, $tau_(p)$, $tau_("cur")$))$, $#pderef :: P$, $k$, $tau '$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedBorrow],
      $#jplacety($tau$, $P$, $#kread$, $tau '$, $Pi$)$,
      $#jplacety($(#tshrb($alpha$, $tau$))$, $#pderef :: P$, $#kread$, $tau '$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedLoan],
      $k != #kmut quad #jplacety($tau$, $P$, $k$, $tau '$, $Pi$)$,
      $#jplacety($(#tshrl($alpha$, $tau$))$, $P$, $k$, $tau '$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $#jplacety($tau$, $P$, $(#kshared($alpha$))$, $tau '$, $Pi$)$,
      $#jplacety($(#tshrb($beta$, $tau$))$, $#pderef :: P$, $(#kshared($alpha$))$, $tau '$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedBorrow],
      $#jplacety($tau$, $P$, $#kread$, $tau '$, $Pi$)$,
      $#jplacety($(#tshrb($alpha$, $tau$))$, $#pderef :: P$, $(#kshared($alpha$))$, $tau '$, $#pderef :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedLoan],
      $#jplacety($tau$, $P$, $(#kshared($emptyset$))$, $tau '$, $Pi$)$,
      $#jplacety($(#tshrl($alpha$, $tau$))$, $P$, $(#kshared($alpha$))$, $tau '$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Fst],
      $#jplacety($tau_(1)$, $P$, $k$, $tau '$, $Pi$)$,
      $#jplacety($(#tpair($tau_(1)$, $tau_(2)$))$, $#pfst :: P$, $k$, $tau '$, $#pfst :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Snd],
      $#jplacety($tau_(2)$, $P$, $k$, $tau '$, $Pi$)$,
      $#jplacety($(#tpair($tau_(1)$, $tau_(2)$))$, $#psnd :: P$, $k$, $tau '$, $#psnd :: Pi$)$,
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
      $#jcopyable($(#tlit($l$))$)$,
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
      $#jcopy($(#tlit($l$))$, $(#tlit($l$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#jcopy($(#tshrb($alpha$, $tau$))$, $(#tshrb($alpha$, $tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $#jcopy($tau_(1)$, $tau ₁'$) quad #jcopy($tau_(2)$, $tau ₂'$)$,
      $#jcopy($(#tpair($tau_(1)$, $tau_(2)$))$, $(#tpair($tau ₁'$, $tau ₂'$))$)$,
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
      $#jplace($Omega$, $p$, $#kmut$, $tau$, $π$) quad #vmoveable($tau$) quad #jenvwrite($Omega$, $π$, $(#tbot($tau$))$, $Omega '$)$,
      $#jevalop($Gamma$, $Omega$, $(#omove($p$))$, $tau$, $Omega '$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplace($Omega$, $p$, $#kread$, $tau$, $π$) quad #jcopy($tau$, $tau '$)$,
      $#jevalop($Gamma$, $Omega$, $(#ocopy($p$))$, $tau '$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jevalop($Gamma$, $Omega$, $(#olit($"lv"$))$, $(#vtype($"lv"$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Tuple],
      $#jevalop($Gamma$, $Omega$, $"op"_(1)$, $tau_(1)$, $Omega_(1)$) quad #jevalop($Gamma$, $Omega_(1)$, $"op"_(2)$, $tau_(2)$, $Omega '$)$,
      $#jevalop($Gamma$, $Omega$, $(#opair($"op"_(1)$, $"op"_(2)$))$, $(#tpair($tau_(1)$, $tau_(2)$))$, $Omega '$)$,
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
      $#jevalop($Gamma$, $Omega$, $o$, $tau$, $Omega '$)$,
      $#jevalrv($Gamma$, $Omega$, $(#rop($o$))$, $tau$, $Omega '$)$,
    ) $,
    $ #nrule(
      name: [Rv-MutableBorrow],
      stack(spacing: 0.5em, $#jplace($Omega$, $p$, $#kmut$, $tau_(c)$, $π$) quad #jcompat($tau_(p)$, $tau_(c)$) quad #jlftlive($Gamma$, $alpha$)$, $#jlftge($Gamma$, $alpha$, $beta$) quad #jenvwrite($Omega$, $π$, $(#tmutl($alpha$, $tau_(p)$))$, $Omega '$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rmutbrw($p$))$, $(#tmutb($beta$, $tau_(p)$, $tau_(c)$))$, $Omega '$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      stack(spacing: 0.5em, $#jplace($Omega$, $p$, $(#kshared($emptyset$))$, $tau_(a)$, $π$) quad #jlftlive($Gamma$, $alpha$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jssubtype($Gamma$, $tau_(a)$, $tau_(c)$) quad #jenvwrite($Omega$, $π$, $(#tshrl($alpha$, $tau_(a)$))$, $Omega '$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p$))$, $(#tshrb($beta$, $tau_(c)$))$, $Omega '$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned],
      stack(spacing: 0.5em, $#jplace($Omega$, $p$, $(#kshared($alpha$))$, $tau_(a)$, $π$) quad #jlftge($Gamma$, $alpha$, $beta$)$, $#jssubtype($Gamma$, $tau_(a)$, $tau_(c)$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rshrbrw($p$))$, $(#tshrb($beta$, $tau_(c)$))$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jevalop($Gamma$, $Omega$, $o$, $(#tlit($#tbool$))$, $Omega '$)$,
      $#jevalrv($Gamma$, $Omega$, $(#runop($#uneg$, $o$))$, $(#tlit($#tbool$))$, $Omega '$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      stack(spacing: 0.5em, $#jevalop($Gamma$, $Omega$, $o_(1)$, $(#tlit($#tu32$))$, $Omega_(1)$)$, $#jevalop($Gamma$, $Omega_(1)$, $o_(2)$, $(#tlit($#tu32$))$, $Omega '$)$),
      $#jevalrv($Gamma$, $Omega$, $(#rbinop($#badd$, $o_(1)$, $o_(2)$))$, $(#tlit($#tu32$))$, $Omega '$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jevalop($Gamma$, $Omega$, $o$, $tau_("inner")$, $Omega '$)$,
      $#jevalrv($Gamma$, $Omega$, $(#rnew($o$))$, $(#tbox($tau_("inner")$))$, $Omega '$)$,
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
      stack(spacing: 0.5em, $#jevalrv($Gamma$, $Omega$, $"rv"$, $tau_("rv")$, $Omega_(1)$) quad #jplace($Omega_(1)$, $p$, $#kmut$, $tau_("dest")$, $π_("dest")$)$, $#vassignable($tau_("dest")$) quad #jsubtype($Gamma$, $tau_("dest")$, $(#tbot($tau_("dest")$))$)$, $#jenvwrite($Omega_(1)$, $π_("dest")$, $tau_("rv")$, $Omega_(2)$)$),
      $#jevalstmt($Gamma$, $Omega$, $(#sassign($p$, $"rv"$))$, $Gamma$, $Omega_(2)$)$,
    ) $,
  )
],
  caption: [Assignment rule],
)
