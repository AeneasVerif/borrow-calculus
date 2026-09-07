#import "../helpers.typ": *
== Assignment <sec-assignment>

The assignment rule $#eassign($p$, $r v$)$ proceeds in three steps:
+ Evaluate the rvalue $r v$, producing a type $tau_"rv"$ and an updated environment $Omega_1$.
+ Access the destination place $p$ for writing, obtaining its current type $tau_"dest"$ and environment path $pi_"dest"$. The type $tau_"dest"$ must be forgettable (a subtype of $bot$) and compatible with the rvalue type.
+ Write $tau_"rv"$ at path $pi_"dest"$ in $Omega_1$, producing the final environment $Omega_2$.

#figure(
  $ #nrule(
    name: [Eval-Assign],
    $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $tau_"rv"$, $Omega_1$)
      quad #jplaceg($Gamma$, $Omega_1$, $p$, $#kmut$,
        $tau_"dest"$, $pi_"dest"$)$,
    $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau_"dest"$)
      quad #jcompat($cal(D)$, $tau_"rv"$, $tau_"dest"$)$,
    $#jwrite($Omega_1$, $pi_"dest"$, $tau_"rv"$, $Omega_2$)$,
    $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#eassign($p$, $r v$)$,
      ${#ostate($#runit$, $Gamma$, $Omega_2$)}$)$,
  ) $,
  caption: [Assignment rule],
)
