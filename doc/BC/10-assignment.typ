#import "../helpers.typ": *
== Assignment

The assignment rule $#eassign($p$, $r v$)$ proceeds in three steps:
+ Evaluate the rvalue $r v$, producing a type $tau_"rv"$ and an updated environment $Omega_1$.
+ Access the destination place $p$ for writing, obtaining its current type $tau_"dest"$ and environment path $pi_"dest"$. The type $tau_"dest"$ must be assignable (no outer loans except behind borrows), forgettable (must be a subtype of $bot$), and compatible with the rvalue type.
+ Write $tau_"rv"$ at path $pi_"dest"$ in $Omega_1$, producing the final environment $Omega_2$.

#figure(
  $ #nrule(
    name: [Eval-Assign],
    $#jeval($Gamma$, $Omega$, $r v$, $tau_"rv"$, $Omega_1$) quad #jplace($Omega_1$, $p$, $#kmut$, $tau_"dest"$, $pi_"dest"$)$,
    $#passignable($tau_"dest"$) quad Gamma tack.r tau_"dest" <= #tbot($tau_"dest"$) quad #jcompat($tau_"rv"$, $tau_"dest"$)$,
    $#jwrite($Omega_1$, $pi_"dest"$, $tau_"rv"$, $Omega_2$)$,
    $Gamma, Omega tack.r #eassign($p$, $r v$) arrow.b.double Gamma, Omega_2$,
  ) $,
  caption: [Assignment rule],
)

#info[
We're actually going to prove a finer rule that just requires $tau_"dest"$ to be assignable, and that will move it to an anonymous. Then we can use subtyping and reorganization to eliminate it. Note that $Gamma tack.r tau_"dest" <= bot$ implies $#passignable($tau_"dest"$)$.]
