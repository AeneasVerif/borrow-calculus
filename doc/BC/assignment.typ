#import "../helpers.typ": *
== Assignment

// DONE: rule for assignment. Several steps:
// - evaluate the rvalue; gives: $tau$, $Gamma_1$, $Omega_1$
// - read the type at destination place (path: pi_dest, type: tau_dest): must be assignable, and must be forgettable
// - the final environment is $Omega_1$ where we update pi_dest with tau

The assignment rule $#eassign($p$, $r v$)$ proceeds in three steps:
+ Evaluate the rvalue $r v$, producing a type $tau_"rv"$, an updated lifetime context $Gamma_1$, and an updated environment $Omega_1$.
+ Access the destination place $p$ for writing, obtaining its current type $tau_"dest"$ and environment path $pi_"dest"$. The type $tau_"dest"$ must be assignable (no outer loans except behind borrows) and forgettable (the old value can be safely discarded).
+ Write $tau_"rv"$ at path $pi_"dest"$ in $Omega_1$, producing the final environment $Omega_2$.

#figure(
  $ #nrule(
    name: [Eval-Assign],
    $#jeval($Gamma$, $Omega$, $r v$, $tau_"rv"$, $Gamma_1$, $Omega_1$) quad #jaccess($Omega_1$, $p$, $#kmut$, $tau_"dest"$, $pi_"dest"$)$,
    $#passignable($tau_"dest"$) quad #jforget($Gamma_1$, $Lambda$, $tau_"dest"$) quad #jwrite($Omega_1$, $pi_"dest"$, $tau_"rv"$, $Omega_2$)$,
    $Gamma, Omega tack.r #eassign($p$, $r v$) arrow.b.double Gamma_1, Omega_2$,
  ) $,
  caption: [Assignment rule],
)

