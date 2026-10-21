/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta — metatheory of the mixed judgements `⊢_G`.

  `doc/Proofs/llbca.typ`, § Lifetime contexts and ghost lifetimes, *Mixed judgements*: the
  mixed subtyping `𝒟, Δ, Γ, Α ⊢_G τ ≤ τ'` and the mixed shared subtyping
  `𝒟, Δ, Γ ⊢_G τ ≤& τ'` read their lifetime (and forgettability) premises in `Γ`, their
  type comparisons in the family at the same `G`, and compare two function-pointer types by
  BC's judgement in `kill(Γ, G)`. The reference states, as proof obligations of the
  mechanization:

  * a derivation in `Γ` (BC's judgement) gives one at any `G` (`*.of_bc`), which gives one in
    `kill(Γ, G)` (`*.toKill`);
  * on two function-pointer types the mixed judgement at `G` is BC's judgement in
    `kill(Γ, G)` (`*.fnPtr_iff`);
  * the mixed subtyping of a well-formed type implies its mixed shared subtyping
    (`SubtypeMixed.toShared`).

  The three Ctx.Le transports below are the general forms: the lifetime skeleton follows a
  weakening of `Γ`, the function-pointer leaves a weakening of `kill(Γ, G)`.
-/
module

public import BorrowCheck.LLBCA.SubtypeMixed
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.LLBCA.Proofs.Ghost.AdtGuardedBase

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp)

/-! ### Killing and the typing context -/

/-- `kill(kill(Γ, α^?), G) ≤ kill(kill(Γ, G), α^?)`. -/
theorem _root_.BorrowCheck.BC.Ctx.Le.kill_killSet (Γ : BC.LftCtx) (α : Option BC.Lifetime)
    (G : Finset BC.Lifetime) :
    BC.Ctx.Le ((Γ.kill α).killSet G) ((Γ.killSet G).kill α) := by
  rcases α with _ | a
  · exact BC.Ctx.Le.refl _
  · exact BC.Ctx.Le.killSet_comm Γ {a} G

/-- `kill(kill(Γ, G), α^?) ≤ kill(kill(Γ, α^?), G)`. -/
theorem _root_.BorrowCheck.BC.Ctx.Le.killSet_kill (Γ : BC.LftCtx) (α : Option BC.Lifetime)
    (G : Finset BC.Lifetime) :
    BC.Ctx.Le ((Γ.killSet G).kill α) ((Γ.kill α).killSet G) := by
  rcases α with _ | a
  · exact BC.Ctx.Le.refl _
  · exact BC.Ctx.Le.killSet_comm Γ G {a}

/-- A weakening of the typing contexts survives killing the same lifetime on both
    sides (the step of `MutableLoan-Right`). -/
theorem _root_.BorrowCheck.BC.Ctx.Le.killSet_kill_both {Γ Γ' : BC.LftCtx}
    {G G' : Finset BC.Lifetime} (h : BC.Ctx.Le (Γ.killSet G) (Γ'.killSet G'))
    (α : Option BC.Lifetime) :
    BC.Ctx.Le ((Γ.kill α).killSet G) ((Γ'.kill α).killSet G') :=
  ((BC.Ctx.Le.kill_killSet Γ α G).trans (h.kill α)).trans (BC.Ctx.Le.killSet_kill Γ' α G')

/-- Only the live members of `G` matter: `kill(Γ, G) ≤ kill(Γ, G ∩ Γ.live)`. -/
theorem _root_.BorrowCheck.BC.Ctx.Le.killSet_inter_live (Γ : BC.LftCtx) (G : Finset BC.Lifetime) :
    BC.Ctx.Le (Γ.killSet G) (Γ.killSet (G ∩ Γ.live)) := by
  have h := BC.Ctx.Le.killSet_sdiff_dead (Γ := Γ) (G := G) (A := G \ Γ.live)
    (fun _ ha => (Finset.mem_sdiff.mp ha).2)
  have he : G \ (G \ Γ.live) = G ∩ Γ.live := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rwa [he] at h

/-- …and conversely, `kill(Γ, G ∩ Γ.live) ≤ kill(Γ, G)`. -/
theorem _root_.BorrowCheck.BC.Ctx.Le.killSet_of_inter_live (Γ : BC.LftCtx)
    (G : Finset BC.Lifetime) :
    BC.Ctx.Le (Γ.killSet (G ∩ Γ.live)) (Γ.killSet G) :=
  BC.Ctx.Le.killSet_subset Γ Finset.inter_subset_left

/-- **The killed-context ghost-set equivalence** (one direction):
    `kill(Γ, α^?)^ghost ≤ kill(kill(Γ, α^?), Γ.ghosts)`. -/
theorem LftCtx.killGhosts_kill_equiv_le (Γ : LftCtx) (α : Option BC.Lifetime) :
    BC.Ctx.Le (Γ.kill α).killGhosts ((Γ.toLftCtx.kill α).killSet Γ.ghosts) :=
  BC.Ctx.Le.killSet_of_inter_live _ _

/-- **The killed-context ghost-set equivalence** (other direction):
    `kill(kill(Γ, α^?), Γ.ghosts) ≤ kill(Γ, α^?)^ghost`. -/
theorem LftCtx.killGhosts_kill_equiv_ge (Γ : LftCtx) (α : Option BC.Lifetime) :
    BC.Ctx.Le ((Γ.toLftCtx.kill α).killSet Γ.ghosts) (Γ.kill α).killGhosts :=
  BC.Ctx.Le.killSet_inter_live _ _

/-- The ghost-set equivalence for `kill(Γ, A)`. -/
theorem LftCtx.killGhosts_killSet_equiv_le (Γ : LftCtx) (A : Finset BC.Lifetime) :
    BC.Ctx.Le (Γ.killSet A).killGhosts ((Γ.toLftCtx.killSet A).killSet Γ.ghosts) :=
  BC.Ctx.Le.killSet_of_inter_live _ _

/-- The ghost-set equivalence for `kill(Γ, A)` (other direction). -/
theorem LftCtx.killGhosts_killSet_equiv_ge (Γ : LftCtx) (A : Finset BC.Lifetime) :
    BC.Ctx.Le ((Γ.toLftCtx.killSet A).killSet Γ.ghosts) (Γ.killSet A).killGhosts :=
  BC.Ctx.Le.killSet_inter_live _ _

/-! ### Mixed shared subtyping: Ctx.Le transports -/

/-- **`⊢_G ≤&` ⇒ BC `≤&` in any weakening of `kill(Γ, G)`.** -/
theorem SharedSubtypeMixed.toBC_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ τ')
    {K : BC.LftCtx} (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) K) :
    BC.SharedSubtype D Δ.toBC K τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SharedSubtype D Δ.toBC K τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SharedSubtypeV D Δ.toBC K p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl K hK
  case refl => pn_circ_intros; rename_i heq _ _; exact .refl heq
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ K hK; exact .transRule (ih₀ K hK) (ih₁ K hK)
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hle _ _ ihp ihc K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp K hK) (ihc K hK)
  case shrBorrow =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ih K hK)
  case mutLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih K hK)
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .shrLoan he0 he1 (ih K hK)
  case resBorrow =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp K hK) (ihf K hK)
  case resBorrowActivate =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hd K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => pn_circ_intros; rename_i he0 he1 _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ hp _ _ ihc ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc K hK) (ihf K hK)
  case resLoanActivate =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hd hpc hcf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hpc hcf
  case resLoanDeadRight =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hd hpc hcf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case box => pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .box he0 he1 (ih K hK)
  case bot => pn_circ_intros; rename_i he0 he1 hc _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ he0 he1 hd _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih K hK)
  case shrLoanLeft =>
    pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .shrLoanLeft he0 he1 (ih K hK)
  case mutLoanRight =>
    pn_circ_intros; rename_i Γ G _ _ α _ _ he0 he1 _ ih K hK
    exact .mutLoanRight he0 he1 (ih (K.kill α) ((BC.Ctx.Le.kill_killSet _ α G).trans
      (hK.kill α)))
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .shrLoanRight he0 he1 (ih K hK)
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih K hK
    exact .tuple he0 he1 hlen (fun i hi => ih i hi K hK)
  case adt =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hd hlenα hlenτ hlft _ _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .adt he0 he1 hd hlenα (fun i hi => LftComp.mono hΓ (hlft i hi)) hlenτ
      (fun j hj => ih j hj K hK)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih K hK
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk K hK)
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih K hK
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ (fun k hk => ih k hk K hK)
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih K hK
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk K hK)
  case fnPtr => pn_circ_intros; rename_i hfn K hK; exact BC.SharedSubtype.mono hK hfn
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .symbolicSubtype he0 he1 (ih K hK)
  case ifThenElse =>
    pn_circ_intros; rename_i he0 he1 _ _ ih₀ ih₁ K hK
    exact .ifThenElse he0 he1 (ih₀ K hK) (ih₁ K hK)
  case covariant => pn_circ_intros; rename_i _ ih K hK; exact .covariant (ih K hK)
  case contravariant => pn_circ_intros; rename_i _ ih K hK; exact .contravariant (ih K hK)
  case invariant => pn_circ_intros; rename_i _ _ ih ih' K hK; exact .invariant (ih K hK) (ih' K hK)

/-- **Weakening of `⊢_G ≤&`**: the lifetime skeleton follows a weakening of `Γ`, the
    function-pointer leaves a weakening of `kill(Γ, G)`. -/
theorem SharedSubtypeMixed.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ε = .circ → ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SharedSubtypeMixed D Δ Γ' G' .circ τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SharedSubtypeMixedV D Δ Γ' G' .circ p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl Γ' G' hΓ hK
  case refl => pn_circ_intros; rename_i heq _ _ _ _; exact .refl heq
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ Γ' G' hΓ hK
    exact .transRule (ih₀ Γ' G' hΓ hK) (ih₁ Γ' G' hΓ hK)
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' hΓ hK
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' hΓ hK) (ihc Γ' G' hΓ hK)
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' hΓ hK
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ih Γ' G' hΓ hK)
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' hΓ hK
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' hΓ hK)
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .shrLoan he0 he1 (ih Γ' G' hΓ hK)
  case resBorrow =>
    pn_circ_intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' hΓ hK
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp Γ' G' hΓ hK) (ihf Γ' G' hΓ hK)
  case resBorrowActivate =>
    pn_circ_intros; rename_i he0 he1 hd Γ' G' hΓ hK
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => pn_circ_intros; rename_i he0 he1 _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    pn_circ_intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G' hΓ hK
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc Γ' G' hΓ hK)
      (ihf Γ' G' hΓ hK)
  case resLoanActivate =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf Γ' G' hΓ hK
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hpc hcf
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf Γ' G' hΓ hK
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .box he0 he1 (ih Γ' G' hΓ hK)
  case bot => pn_circ_intros; rename_i he0 he1 hc _ _ _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih Γ' G' hΓ hK
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' hΓ hK)
  case shrLoanLeft =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .shrLoanLeft he0 he1 (ih Γ' G' hΓ hK)
  case mutLoanRight =>
    pn_circ_intros; rename_i α _ _ he0 he1 _ ih Γ' G' hΓ hK
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G' (hΓ.kill α) (hK.killSet_kill_both α))
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .shrLoanRight he0 he1 (ih Γ' G' hΓ hK)
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih Γ' G' hΓ hK
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' hΓ hK)
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hg ih Γ' G' hΓ hK
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' hΓ hK) (fun j hj hne hgj => (hg j hj hne hgj).mono hΓ)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' hΓ hK
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' hΓ hK)
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' hΓ hK
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' hΓ hK)
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' hΓ hK
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' hΓ hK)
  case fnPtr =>
    pn_circ_intros; rename_i he0 he1 hfn Γ' G' hΓ hK
    exact .fnPtr rfl he0 he1 (BC.SharedSubtype.mono hK hfn)
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' hΓ hK
    exact .symbolicSubtype he0 he1 (ih Γ' G' hΓ hK)
  case ifThenElse =>
    pn_circ_intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' hΓ hK
    exact .ifThenElse he0 he1 (ih₀ Γ' G' hΓ hK) (ih₁ Γ' G' hΓ hK)
  case covariant => pn_circ_intros; rename_i _ ih Γ' G' hΓ hK; exact .covariant (ih Γ' G' hΓ hK)
  case contravariant =>
    pn_circ_intros; rename_i _ ih Γ' G' hΓ hK; exact .contravariant (ih Γ' G' hΓ hK)
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' Γ' G' hΓ hK
    exact .invariant (ih Γ' G' hΓ hK) (ih' Γ' G' hΓ hK)

/-- **`⊢_G ≤&` ⇒ `kill(Γ, G) ⊢ ≤&`.** -/
theorem SharedSubtypeMixed.toKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ τ') :
    BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G) τ τ' :=
  h.toBC_le (BC.Ctx.Le.refl _)

/-- `⊢_ghost ≤&` ⇒ `Γ^ghost ⊢ ≤&`. -/
theorem SharedSubtypeMixed.toGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : BC.Value} (h : SharedSubtypeGhost D Δ Γ τ τ') :
    BC.SharedSubtype D Δ.toBC Γ.killGhosts τ τ' :=
  h.toKill

/-- On two function-pointer types, `⊢_G ≤&` is BC's `≤&` in `kill(Γ, G)`. -/
theorem SharedSubtypeMixed.fnPtr_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {n : Nat} {C C' : List BC.LftVarConstraint}
    {τs τs' : List BC.Value} {τ τ' : BC.Value} :
    SharedSubtypeMixed D Δ Γ G .circ (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') ↔
      BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G) (.fnPtr n C τs τ)
        (.fnPtr n C' τs' τ') :=
  ⟨fun h => h.toKill, fun h => .fnPtr rfl rfl rfl h⟩

/-! ### Retargeting the enclosing shared-loan set -/

/-- The retargeting condition of an enclosing shared-loan set `Α` into `Α'` in `Γ'`:
    every lifetime of `Α` is dead in `Γ'` or below a lifetime of `Α'`. -/
def AlphaRetargetIn (Γ' : BC.LftCtx) (Α Α' : BC.LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ

theorem AlphaRetargetIn.refl (Γ' : BC.LftCtx) (Α : BC.LftSet) : AlphaRetargetIn Γ' Α Α :=
  fun β hβ => Or.inr ⟨β, hβ, LftLe.refl rfl⟩

theorem AlphaRetargetIn.empty (Γ' : BC.LftCtx) (Α' : BC.LftSet) :
    AlphaRetargetIn Γ' ∅ Α' := fun _ h => absurd h (Finset.notMem_empty _)

theorem AlphaRetargetIn.insert {Γ' : BC.LftCtx} {Α Α' : BC.LftSet}
    (h : AlphaRetargetIn Γ' Α Α') (β : Option BC.Lifetime) :
    AlphaRetargetIn Γ' (Insert.insert β Α) (Insert.insert β Α') := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr ⟨x, Finset.mem_insert_self _ _, LftLe.refl rfl⟩
  · rcases h x hx with hd | ⟨γ, hγ, hle⟩
    · exact Or.inl hd
    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩

theorem AlphaRetargetIn.mono {Γ' Γ'' : BC.LftCtx} {Α Α' : BC.LftSet}
    (h : AlphaRetargetIn Γ' Α Α') (hle : BC.Ctx.Le Γ' Γ'') : AlphaRetargetIn Γ'' Α Α' := by
  intro x hx
  rcases h x hx with hd | ⟨γ, hγ, hxγ⟩
  · exact Or.inl (hle.lftDead hd)
  · exact Or.inr ⟨γ, hγ, hle.lftLe hxγ⟩

theorem AlphaRetargetIn.filterLe {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {Α Α' : BC.LftSet} (h : AlphaRetargetIn Γ' Α Α') (μ : Option BC.Lifetime) :
    AlphaRetargetIn Γ' (BC.LftSet.filterLe Γ μ Α) (BC.LftSet.filterLe Γ' μ Α') := by
  intro β hβ
  obtain ⟨_, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  by_cases hv : BC.LftLiveNonempty Γ' β
  · rcases h γ hγ with hd | ⟨γ', hγ', hle'⟩
    · exact Or.inl (hd.leDead (hΓ.lftLe hβγ))
    · exact Or.inr ⟨β, BC.LftSet.mem_filterLe.mpr
        ⟨hv, hΓ.lftLe hle, γ', hγ', .trans (hΓ.lftLe hβγ) hle'⟩, LftLe.refl rfl⟩
  · exact Or.inl (LftDead.of_not_liveNonempty hv)

theorem AlphaRetargetIn.forget {Γ' : BC.LftCtx} {Α Α' : BC.LftSet}
    (h : AlphaRetargetIn Γ' Α Α') (inside : Bool) :
    ∀ β ∈ Α, inside = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ :=
  fun β hβ => Or.inr (h β hβ)

/-! ### Mixed subtyping: Ctx.Le transports -/

/-- Proven together: mixed subtyping and mixed forgettability are mutually defined. The
    lifetime skeleton (and the forgettability's lifetime premises) follow a weakening of `Γ`,
    the function-pointer leaves a weakening of `kill(Γ, G)`, and the enclosing shared-loan set
    is retargeted. -/
private theorem transportBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' → ε = .circ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        SubtypeMixed D Δ Γ' G' .circ Α' τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ → ε = .circ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        ForgettableMixed D Δ Γ' G' .circ Α' inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ε = .circ → ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      SubtypeMixed D Δ Γ' G' .circ Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SubtypeMixedV D Δ Γ' G' .circ p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      ForgettableMixed D Δ Γ' G' .circ Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ε = .circ → ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      SubtypeMixed D Δ Γ' G' .circ Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SubtypeMixedV D Δ Γ' G' .circ p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      ForgettableMixed D Δ Γ' G' .circ Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => pn_circ_intros; rename_i heq _ _ _ _ _ _; exact .refl heq
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ Γ' G' Α' hΓ hK hΑ
    exact .transRule (ih₀ Γ' G' Α' hΓ hK hΑ) (ih₁ Γ' G' Α' hΓ hK hΑ)
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    pn_circ_intros; rename_i α _ _ _ _ _ he0 he1 hle _ _ ihp ihc Γ' G' Α' hΓ hK hΑ
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (ihc Γ' G' _ hΓ hK (hΑ.filterLe hΓ α))
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle hs Γ' G' Α' hΓ hK hΑ
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (hs.mono hΓ hK)
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' Α' hΓ hK hΑ)
  case resBorrow =>
    pn_circ_intros; rename_i β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf Γ' G' Α' hΓ hK hΑ
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' _ hΓ hK (hΑ.filterLe hΓ β))
      (ihf Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case resBorrowActivate =>
    pn_circ_intros; rename_i he0 he1 hd Γ' G' Α' hΓ hK hΑ
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight =>
    pn_circ_intros; rename_i he0 he1 _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    pn_circ_intros; rename_i α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G' Α' hΓ hK hΑ
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (ihc Γ' G' _ hΓ hK (hΑ.filterLe hΓ α)) (ihf Γ' G' Α' hΓ hK hΑ)
  case resLoanActivate =>
    pn_circ_intros; rename_i he0 he1 hd hcf _ ihf Γ' G' Α' hΓ hK hΑ
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hcf
      (ihf Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf Γ' G' Α' hΓ hK hΑ
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case shrLoan =>
    pn_circ_intros; rename_i β _ _ he0 he1 hle _ ih Γ' G' Α' hΓ hK hΑ
    exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' _ hΓ hK (hΑ.insert β))
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i he0 he1 hmem hle _ ih Γ' G' Α' hΓ hK hΑ
    rcases hΑ _ hmem with hd | ⟨γ, hγ, hβγ⟩
    · exact .shrLoanDeadLeft he0 he1 (hd.leDead (hΓ.lftLe hle)) (ih Γ' G' Α' hΓ hK hΑ)
    · exact .shrLoanSubsumed he0 he1 hγ (.trans (hΓ.lftLe hle) hβγ) (ih Γ' G' Α' hΓ hK hΑ)
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .box he0 he1 (ih Γ' G' Α' hΓ hK hΑ)
  case bot =>
    pn_circ_intros; rename_i he0 he1 _ hc ihf Γ' G' Α' hΓ hK hΑ
    exact .bot he0 he1 (ihf Γ' G' Α' hΓ hK hΑ) hc
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' hΓ hK hΑ)
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih Γ' G' Α' hΓ hK hΑ
    exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' hΓ hK hΑ)
  case mutLoanRight =>
    pn_circ_intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' G' Α' hΓ hK hΑ
    exact .mutLoanRight he0 he1
      (ih (Γ'.kill α) G' Α' (hΓ.kill α) (hK.killSet_kill_both α)
        (hΑ.mono (BC.Ctx.Le.kill_self _ α)))
      (ihf Γ' G' Α' hΓ hK hΑ)
  case mutLoanSame =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoanSame he0 he1 (ih Γ' G' Α' hΓ hK hΑ)
  case shrLoanRight =>
    pn_circ_intros; rename_i α _ _ he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .shrLoanRight he0 he1 (ih Γ' G' _ hΓ hK (hΑ.insert α))
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih Γ' G' Α' hΓ hK hΑ
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' Α' hΓ hK hΑ)
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ih Γ' G' Α' hΓ hK hΑ
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' hΓ hK) (fun _ _ h => absurd rfl h)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case fnPtr =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hfn Γ' G' Α' hΓ hK hΑ
    exact .fnPtr rfl he0 he1 ((BC.Subtype.mono hK hfn).retarget_alpha
      (hΑ.mono (BC.Ctx.Le.flat Γ'.toLftCtx G')))
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .symbolicSubtype he0 he1 (ih Γ' G' Α' hΓ hK hΑ)
  case ifThenElse =>
    pn_circ_intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' Α' hΓ hK hΑ
    exact .ifThenElse he0 he1 (ih₀ Γ' G' Α' hΓ hK hΑ) (ih₁ Γ' G' Α' hΓ hK hΑ)
  case covariant =>
    pn_circ_intros; rename_i _ ih Γ' G' hΓ hK
    exact .covariant (ih Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case contravariant =>
    pn_circ_intros; rename_i _ ih Γ' G' hΓ hK
    exact .contravariant (ih Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' Γ' G' hΓ hK
    exact .invariant (ih Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (ih' Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case fVar => pn_circ_intros; rename_i hv hc _ _ _ _ _ _; exact .var hv hc
  case fBox =>
    pn_circ_intros; rename_i hv _ ih Γ' G' Α' hΓ hK hΑ
    exact .box hv (ih Γ' G' Α' hΓ hK hΑ)
  case fLit => pn_circ_intros; rename_i hv _ _ _ _ _ _; exact .lit hv
  case fShrBorrow => pn_circ_intros; rename_i hv _ _ _ _ _ _; exact .shrBorrow hv
  case fBot => pn_circ_intros; rename_i hv _ _ _ _ _ _; exact .bot hv
  case fFnPtr => pn_circ_intros; rename_i hv _ _ _ _ _ _; exact .fnPtr hv
  case fTuple =>
    pn_circ_intros; rename_i hv _ ih Γ' G' Α' hΓ hK hΑ
    exact .tuple hv (fun i hi => ih i hi Γ' G' Α' hΓ hK hΑ)
  case fMutLoan =>
    pn_circ_intros; rename_i hv _ hallow ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoan hv (ih Γ' G' Α' hΓ hK hΑ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
    pn_circ_intros; rename_i hv _ hallow ih Γ' G' Α' hΓ hK hΑ
    refine .shrLoan hv (ih Γ' G' Α' hΓ hK hΑ) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl (hΓ.lftDead hdead))
    · rcases hΑ γ hγ with hd | ⟨δ, hδ, hle'⟩
      · exact Or.inr (Or.inl (hd.leDead (hΓ.lftLe hle)))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans (hΓ.lftLe hle) hle'⟩)
  case fMutBorrow =>
    pn_circ_intros; rename_i β _ _ hv _ _ ihs ihc Γ' G' Α' hΓ hK hΑ
    exact .mutBorrow hv
      (ihs (Γ'.kill β) G' ∅ (hΓ.kill β) (hK.killSet_kill_both β) (AlphaRetargetIn.empty _ _))
      (ihc Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case fResBorrow =>
    pn_circ_intros; rename_i hv _ ih Γ' G' Α' hΓ hK hΑ
    exact .resBorrow hv (ih Γ' G' Α' hΓ hK hΑ)
  case fResLoan =>
    pn_circ_intros; rename_i hv _ _ ihc ihf Γ' G' Α' hΓ hK hΑ
    exact .resLoan hv (ihc Γ' G' Α' hΓ hK hΑ) (ihf Γ' G' Α' hΓ hK hΑ)
  case fAdt =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hlft _ _ ih Γ' G' Α' hΓ hK hΑ
    exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
      (fun j hj hf => ih j hj hf Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (fun _ _ h => absurd rfl h)
  case fCons =>
    pn_circ_intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case fStruct =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G' Α' hΓ hK hΑ
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case fSymbolic => pn_circ_intros; rename_i hv _ _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    pn_circ_intros; rename_i hv _ _ ih₀ ih₁ Γ' G' Α' hΓ hK hΑ
    exact .ifThenElse hv (ih₀ Γ' G' Α' hΓ hK hΑ) (ih₁ Γ' G' Α' hΓ hK hΑ)

/-- **Weakening of `⊢_G ≤`, with a retargeting of the enclosing shared-loan set**: the
    lifetime skeleton and the forgettability premises follow a weakening of `Γ`, the
    function-pointer leaves a weakening of `kill(Γ, G)`. -/
theorem SubtypeMixed.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α') :
    SubtypeMixed D Δ Γ' G' .circ Α' τ τ' :=
  transportBlock.1 h rfl Γ' G' Α' hΓ hK hΑ

/-- **Weakening of `⊢_G^inside ≤ ⊥`, with a retargeting of the enclosing shared-loan set**
    (as `SubtypeMixed.transport`). -/
theorem ForgettableMixed.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α Α' : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α') :
    ForgettableMixed D Δ Γ' G' .circ Α' inside τ :=
  transportBlock.2 h rfl Γ' G' Α' hΓ hK hΑ

/-- **Weakening of `⊢_G^inside ≤ ⊥`.** -/
theorem ForgettableMixed.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    ForgettableMixed D Δ Γ' G' .circ Α inside τ :=
  h.transport hΓ hK (AlphaRetargetIn.refl _ _)

/-- **Retargeting the enclosing shared-loan set of `⊢_G^inside ≤ ⊥`.** -/
theorem ForgettableMixed.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΑ : ∀ β ∈ Α, LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    ForgettableMixed D Δ Γ G .circ Α' inside τ :=
  h.transport (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) hΑ

/-- **Retargeting the enclosing shared-loan set of `⊢_G^inside ≤ ⊥`** (as
    `BC.Forgettable.change_alpha`): every lifetime of `Α` is dead, below one of `Α'`, or
    irrelevant because `inside = true`. -/
theorem ForgettableMixed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α Α' : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside τ)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    ForgettableMixed D Δ Γ G ε Α' inside τ := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ Α' : BC.LftSet,
      (∀ β ∈ Α, inside = true ∨ LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) →
      ForgettableMixed D Δ Γ G ε Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h Α' hΑ
  case refl => pn_circ_intros; trivial
  case transRule => pn_circ_intros; trivial
  case literalValue => pn_circ_intros; trivial
  case mutBorrow => pn_circ_intros; trivial
  case shrBorrow => pn_circ_intros; trivial
  case mutLoan => pn_circ_intros; trivial
  case resBorrow => pn_circ_intros; trivial
  case resBorrowActivate => pn_circ_intros; trivial
  case resBorrowRight => pn_circ_intros; trivial
  case resLoan => pn_circ_intros; trivial
  case resLoanActivate => pn_circ_intros; trivial
  case resLoanDeadRight => pn_circ_intros; trivial
  case shrLoan => pn_circ_intros; trivial
  case shrLoanSubsumed => pn_circ_intros; trivial
  case box => pn_circ_intros; trivial
  case bot => pn_circ_intros; trivial
  case mutLoanDeadLeft => pn_circ_intros; trivial
  case shrLoanDeadLeft => pn_circ_intros; trivial
  case mutLoanRight => pn_circ_intros; trivial
  case mutLoanSame => pn_circ_intros; trivial
  case shrLoanRight => pn_circ_intros; trivial
  case tuple => pn_circ_intros; trivial
  case adt => pn_circ_intros; trivial
  case cons => pn_circ_intros; trivial
  case consAdt => pn_circ_intros; trivial
  case adtStruct => pn_circ_intros; trivial
  case fnPtr => pn_circ_intros; trivial
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; trivial
  case symbolicSubtype => pn_circ_intros; trivial
  case ifThenElse => pn_circ_intros; trivial
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial
  case fVar => pn_circ_intros; rename_i hv hc _ _; exact .var hv hc
  case fBox => pn_circ_intros; rename_i hv _ ih Α' _; exact .box hv (ih Α' fun _ _ => Or.inl rfl)
  case fLit => pn_circ_intros; rename_i hv _ _; exact .lit hv
  case fShrBorrow => pn_circ_intros; rename_i hv _ _; exact .shrBorrow hv
  case fBot => pn_circ_intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => pn_circ_intros; rename_i hv _ _; exact .fnPtr hv
  case fTuple =>
    pn_circ_intros; rename_i hv _ ih Α' hΑ; exact .tuple hv (fun i hi => ih i hi Α' hΑ)
  case fMutLoan =>
    pn_circ_intros; rename_i hv _ hallow ih Α' hΑ; exact .mutLoan hv (ih Α' hΑ) hallow
  case fShrLoan =>
    pn_circ_intros; rename_i hv _ hallow ih Α' hΑ
    refine .shrLoan hv (ih Α' hΑ) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl hdead)
    · rcases hΑ γ hγ with hins | hdead | ⟨δ, hδ, hle'⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hdead.leDead hle))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans hle hle'⟩)
  case fMutBorrow =>
    pn_circ_intros; rename_i hv hsub hc _ _ _ _; exact .mutBorrow hv hsub hc
  case fResBorrow => pn_circ_intros; rename_i hv _ ih Α' hΑ; exact .resBorrow hv (ih Α' hΑ)
  case fResLoan =>
    pn_circ_intros; rename_i hv _ _ ihc ihf Α' hΑ; exact .resLoan hv (ihc Α' hΑ) (ihf Α' hΑ)
  case fAdt =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hlft hfields hbc _ _ _
    exact .adt hv hd hlenα hlenτ hlft hfields hbc
  case fCons =>
    pn_circ_intros; rename_i hv hd hlenτ hn hlenυ _ ih Α' hΑ
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Α' hΑ)
  case fStruct =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Α' hΑ
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Α' hΑ)
  case fSymbolic => pn_circ_intros; rename_i hv _ _; exact .symbolic hv
  case fIfThenElse =>
    pn_circ_intros; rename_i hv _ _ ih₀ ih₁ Α' hΑ; exact .ifThenElse hv (ih₀ Α' hΑ) (ih₁ Α' hΑ)

/-- A mixed forgettability at the enclosing set `∅` holds at any enclosing set. -/
theorem ForgettableMixed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε ∅ inside τ) : ForgettableMixed D Δ Γ G ε Α inside τ :=
  h.change_alpha fun β hβ => Or.inr (AlphaRetargetIn.empty _ _ β hβ)

/-- Inside a mutable borrow the enclosing set of `⊢_G^true ≤ ⊥` is inert. -/
theorem ForgettableMixed.change_alpha_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α Α' : BC.LftSet} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α true τ) : ForgettableMixed D Δ Γ G ε Α' true τ :=
  h.change_alpha fun _ _ => Or.inl rfl

/-- **Weakening of `⊢_G ≤`.** -/
theorem SubtypeMixed.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    SubtypeMixed D Δ Γ' G' .circ Α τ τ' :=
  h.transport hΓ hK (AlphaRetargetIn.refl _ _)

/-- **Retargeting the enclosing shared-loan set of `⊢_G ≤`.** -/
theorem SubtypeMixed.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    SubtypeMixed D Δ Γ G .circ Α' τ τ' :=
  h.transport (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) hΑ

/-- A mixed subtyping at the enclosing set `∅` holds at any enclosing set. -/
theorem SubtypeMixed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ ∅ τ τ') : SubtypeMixed D Δ Γ G .circ Α τ τ' :=
  h.retarget_alpha (AlphaRetargetIn.empty _ _)

/-- Proven together: `⊢_G` ⇒ BC in any weakening of `kill(Γ, G)` (the lifetime premises
    read in `Γ ≤ kill(Γ, G)`). -/
private theorem toBCBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' → ε = .circ → ∀ K : BC.LftCtx,
        BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Subtype D Δ.toBC K Α τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ → ε = .circ → ∀ K : BC.LftCtx,
        BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Forgettable D Δ.toBC K Α inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Subtype D Δ.toBC K Α τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SubtypeV D Δ.toBC K p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Forgettable D Δ.toBC K Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Subtype D Δ.toBC K Α τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SubtypeV D Δ.toBC K p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Forgettable D Δ.toBC K Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => pn_circ_intros; rename_i heq _ _; exact .refl heq
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ K hK; exact .transRule (ih₀ K hK) (ih₁ K hK)
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hle _ _ ihp ihc K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp K hK)
      ((ihc K hK).change_alpha (BC.LftSet.filterLe_ctxLe hΓ))
  case shrBorrow =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hle hs K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (hs.toBC_le hK)
  case mutLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih K hK)
  case resBorrow =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      ((ihp K hK).change_alpha (BC.LftSet.filterLe_ctxLe hΓ)) (ihf K hK)
  case resBorrowActivate =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hd K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => pn_circ_intros; rename_i he0 he1 _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp K hK)
      ((ihc K hK).change_alpha (BC.LftSet.filterLe_ctxLe hΓ)) (ihf K hK)
  case resLoanActivate =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hd hcf _ ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hcf (ihf K hK)
  case resLoanDeadRight =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hd hpc hcf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case shrLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih K hK)
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hmem hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrLoanSubsumed he0 he1 hmem (hΓ.lftLe hle) (ih K hK)
  case box => pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .box he0 he1 (ih K hK)
  case bot =>
    pn_circ_intros; rename_i he0 he1 _ hc ihf K hK
    exact .bot he0 he1 (ihf K hK) hc
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hd _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih K hK)
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hd _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih K hK)
  case mutLoanRight =>
    pn_circ_intros; rename_i α _ _ he0 he1 _ _ ih ihf K hK
    exact .mutLoanRight he0 he1
      (ih (K.kill α) ((BC.Ctx.Le.kill_killSet _ α _).trans (hK.kill α)))
      (ihf K hK)
  case mutLoanSame => pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .mutLoanSame he0 he1 (ih K hK)
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .shrLoanRight he0 he1 (ih K hK)
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih K hK
    exact .tuple he0 he1 hlen (fun i hi => ih i hi K hK)
  case adt =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hd hlenα hlenτ hlft _ _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .adt he0 he1 hd hlenα (fun i hi => LftComp.mono hΓ (hlft i hi)) hlenτ
      (fun j hj => ih j hj K hK)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih K hK
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk K hK)
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih K hK
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ (fun k hk => ih k hk K hK)
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih K hK
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk K hK)
  case fnPtr => pn_circ_intros; rename_i hfn K hK; exact BC.Subtype.mono hK hfn
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he0 he1 _ ih K hK; exact .symbolicSubtype he0 he1 (ih K hK)
  case ifThenElse =>
    pn_circ_intros; rename_i he0 he1 _ _ ih₀ ih₁ K hK
    exact .ifThenElse he0 he1 (ih₀ K hK) (ih₁ K hK)
  case covariant => pn_circ_intros; rename_i _ ih K hK; exact .covariant (ih K hK)
  case contravariant => pn_circ_intros; rename_i _ ih K hK; exact .contravariant (ih K hK)
  case invariant => pn_circ_intros; rename_i _ _ ih ih' K hK; exact .invariant (ih K hK) (ih' K hK)
  case fVar => pn_circ_intros; rename_i hv hc _ _; exact .var hv hc
  case fBox => pn_circ_intros; rename_i hv _ ih K hK; exact .box hv (ih K hK)
  case fLit => pn_circ_intros; rename_i hv _ _; exact .lit hv
  case fShrBorrow => pn_circ_intros; rename_i hv _ _; exact .shrBorrow hv
  case fBot => pn_circ_intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => pn_circ_intros; rename_i hv _ _; exact .fnPtr hv
  case fTuple =>
    pn_circ_intros; rename_i hv _ ih K hK; exact .tuple hv (fun i hi => ih i hi K hK)
  case fMutLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ hv _ hallow ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoan hv (ih K hK) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ hv _ hallow ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    refine .shrLoan hv (ih K hK) (hallow.imp_right ?_)
    rintro (hdead | ⟨γ, hγ, hle⟩)
    · exact Or.inl (hΓ.lftDead hdead)
    · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle⟩
  case fMutBorrow =>
    pn_circ_intros; rename_i β _ _ hv _ _ ihs ihc K hK
    exact .mutBorrow hv (ihs (K.kill β) ((BC.Ctx.Le.kill_killSet _ β _).trans (hK.kill β)))
      (ihc K hK)
  case fResBorrow => pn_circ_intros; rename_i hv _ ih K hK; exact .resBorrow hv (ih K hK)
  case fResLoan =>
    pn_circ_intros; rename_i hv _ _ ihc ihf K hK; exact .resLoan hv (ihc K hK) (ihf K hK)
  case fAdt =>
    pn_circ_intros; rename_i Γ G _ _ _ _ _ _ _ hv hd hlenα hlenτ hlft _ _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .adt hv hd hlenα hlenτ (hlft.mono hΓ) (fun j hj hf => ih j hj hf K hK)
  case fCons =>
    pn_circ_intros; rename_i hv hd hlenτ hn hlenυ _ ih K hK
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk K hK)
  case fStruct =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hone hτf _ ih K hK
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk K hK)
  case fSymbolic => pn_circ_intros; rename_i hv _ _; exact .symbolic hv
  case fIfThenElse =>
    pn_circ_intros; rename_i hv _ _ ih₀ ih₁ K hK; exact .ifThenElse hv (ih₀ K hK) (ih₁ K hK)

/-- **`⊢_G ≤` ⇒ BC `≤` in any weakening of `kill(Γ, G)`.** -/
theorem SubtypeMixed.toBC_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    {K : BC.LftCtx} (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) K) :
    BC.Subtype D Δ.toBC K Α τ τ' :=
  toBCBlock.1 h rfl K hK

/-- **`⊢_G^inside ≤ ⊥` ⇒ BC forgettability in any weakening of `kill(Γ, G)`.** -/
theorem ForgettableMixed.toBC_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    {K : BC.LftCtx} (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) K) :
    BC.Forgettable D Δ.toBC K Α inside τ :=
  toBCBlock.2 h rfl K hK

/-- **`⊢_G^inside ≤ ⊥` ⇒ `kill(Γ, G) ⊢ ≤ ⊥`.** -/
theorem ForgettableMixed.toKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ) :
    BC.Forgettable D Δ.toBC (Γ.toLftCtx.killSet G) Α inside τ :=
  h.toBC_le (BC.Ctx.Le.refl _)

/-- `⊢_ghost^inside ≤ ⊥` ⇒ `Γ^ghost ⊢ ≤ ⊥`. -/
theorem ForgettableMixed.toGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value} (h : ForgettableGhost D Δ Γ Α inside τ) :
    BC.Forgettable D Δ.toBC Γ.killGhosts Α inside τ :=
  h.toKill

/-- **`⊢_G ≤` ⇒ `kill(Γ, G) ⊢ ≤`.** -/
theorem SubtypeMixed.toKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ') :
    BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G) Α τ τ' :=
  h.toBC_le (BC.Ctx.Le.refl _)

/-- `⊢_ghost ≤` ⇒ `Γ^ghost ⊢ ≤`. -/
theorem SubtypeMixed.toGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ τ' : BC.Value} (h : SubtypeGhost D Δ Γ Α τ τ') :
    BC.Subtype D Δ.toBC Γ.killGhosts Α τ τ' :=
  h.toKill

/-- On two function-pointer types, `⊢_G ≤` is BC's `≤` in `kill(Γ, G)`. -/
theorem SubtypeMixed.fnPtr_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {n : Nat} {C C' : List BC.LftVarConstraint}
    {τs τs' : List BC.Value} {τ τ' : BC.Value} :
    SubtypeMixed D Δ Γ G .circ Α (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') ↔
      BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G) Α (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') :=
  ⟨fun h => h.toKill, fun h => .fnPtr rfl rfl rfl h⟩

/-! ### From BC: `Γ ⊢ J` ⇒ `⊢_G J` -/

/-- **Retargeting the enclosing shared-loan set of `⊢_G ≤`, at any polarity** (`Γ` and `G`
    fixed): only the shared-loan rules and the function-pointer leaves read `Α`. -/
theorem SubtypeMixed.retarget_alpha_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') (hΑ : AlphaRetargetIn Γ.toLftCtx Α Α') :
    SubtypeMixed D Δ Γ G ε Α' τ τ' := by
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ Α' : BC.LftSet, AlphaRetargetIn Γ.toLftCtx Α Α' →
      SubtypeMixed D Δ Γ G ε Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => SubtypeMixedV D Δ Γ G ε p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ Α' : BC.LftSet, AlphaRetargetIn Γ.toLftCtx Α Α' →
      ForgettableMixed D Δ Γ G ε Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink
    ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h Α' hΑ
  case refl => intros; rename_i heq _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Α' hΑ; exact .transRule (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case literalValue => intros; rename_i he0 he1 _ _; exact .literalValue he0 he1
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc Α' hΑ
    exact .mutBorrow he0 he1 hle (ihp ∅ (AlphaRetargetIn.empty _ _))
      (ihc _ (hΑ.filterLe (BC.Ctx.Le.refl _) _))
  case shrBorrow => intros; rename_i he0 he1 hle hs _ _; exact .shrBorrow he0 he1 hle hs
  case mutLoan => intros; rename_i he0 he1 hle _ ih Α' hΑ; exact .mutLoan he0 he1 hle (ih Α' hΑ)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Α' hΑ
    exact .resBorrow he0 he1 hα hβ (ihp _ (hΑ.filterLe (BC.Ctx.Le.refl _) _))
      (ihf ∅ (AlphaRetargetIn.empty _ _))
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd _ _; exact .resBorrowActivate he0 he1 hd
  case resBorrowRight => intros; rename_i he0 he1 _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ _ _ _ ihp ihc ihf Α' hΑ
    exact .resLoan he0 he1 hα hβ (ihp ∅ (AlphaRetargetIn.empty _ _))
      (ihc _ (hΑ.filterLe (BC.Ctx.Le.refl _) _)) (ihf Α' hΑ)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf _ _
    exact .resLoanActivate he0 he1 hd hcf (ihf ∅ (AlphaRetargetIn.empty _ _))
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf _ _; exact .resLoanDeadRight he0 he1 hd hpc hcf
  case shrLoan =>
    intros; rename_i he0 he1 hle _ ih Α' hΑ; exact .shrLoan he0 he1 hle (ih _ (hΑ.insert _))
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih Α' hΑ
    rcases hΑ _ hmem with hd | ⟨γ, hγ, hβγ⟩
    · exact .shrLoanDeadLeft he0 he1 (hd.leDead hle) (ih Α' hΑ)
    · exact .shrLoanSubsumed he0 he1 hγ (.trans hle hβγ) (ih Α' hΑ)
  case box => intros; rename_i he0 he1 _ ih Α' hΑ; exact .box he0 he1 (ih Α' hΑ)
  case bot => intros; rename_i he0 he1 _ hc ihf Α' hΑ; exact .bot he0 he1 (ihf Α' hΑ) hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Α' hΑ; exact .mutLoanDeadLeft he0 he1 hd (ih Α' hΑ)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Α' hΑ; exact .shrLoanDeadLeft he0 he1 hd (ih Α' hΑ)
  case mutLoanRight =>
    intros; rename_i he0 he1 _ _ ih ihf Α' hΑ
    exact .mutLoanRight he0 he1 (ih Α' (hΑ.mono (BC.Ctx.Le.kill_self _ _))) (ihf Α' hΑ)
  case mutLoanSame => intros; rename_i he0 he1 _ ih Α' hΑ; exact .mutLoanSame he0 he1 (ih Α' hΑ)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Α' hΑ; exact .shrLoanRight he0 he1 (ih _ (hΑ.insert _))
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Α' hΑ
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Α' hΑ)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ih _ _
    exact .adt he0 he1 hd hlenα hlenτ hlft ih hbc
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Α' hΑ
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Α' hΑ)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Α' hΑ
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ (fun k hk => ih k hk Α' hΑ)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Α' hΑ
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Α' hΑ)
  case fnPtr =>
    intros; rename_i hε he0 he1 hfn _ hΑ
    exact .fnPtr hε he0 he1 (hfn.retarget_alpha (hΑ.mono (BC.Ctx.Le.flat _ _)))
  case fnPtrPos =>
    intros; rename_i hε he0 he1 hlen hfr hcl' hΓ' hcl hsat hk ho _ _ _ _
    exact .fnPtrPos hε he0 he1 hlen hfr hcl' hΓ' hcl hsat hk ho
  case fnPtrLink => intros; rename_i he0 he1 _ ih Α' hΑ; exact .fnPtrLink he0 he1 (ih Α' hΑ)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG hfn hpure hp _ hΑ
    exact .fnPtrNegKill he0 he1 hG (hfn.retarget_alpha (hΑ.mono (BC.Ctx.Le.flat _ _))) hpure hp
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn _ hΑ; exact .fnPtrNegLocal he0 he1 (hfn.retarget_alpha hΑ)
  case symbolicElim => intros; rename_i he0 he1 _ _; exact .symbolicElim he0 he1
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Α' hΑ; exact .symbolicSubtype he0 he1 (ih Α' hΑ)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Α' hΑ
    exact .ifThenElse he0 he1 (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case covariant => intros; rename_i ih; exact .covariant (ih ∅ (AlphaRetargetIn.empty _ _))
  case contravariant =>
    intros; rename_i ih; exact .contravariant (ih ∅ (AlphaRetargetIn.empty _ _))
  case invariant =>
    intros; rename_i ih ih'
    exact .invariant (ih ∅ (AlphaRetargetIn.empty _ _)) (ih' ∅ (AlphaRetargetIn.empty _ _))
  case fVar => intros; rename_i he hf _ _; exact .var he hf
  case fBox => intros; rename_i he _ ih Α' hΑ; exact .box he (ih Α' hΑ)
  case fLit => intros; rename_i he _ _; exact .lit he
  case fShrBorrow => intros; rename_i he _ _; exact .shrBorrow he
  case fBot => intros; rename_i he _ _; exact .bot he
  case fFnPtr => intros; rename_i he _ _; exact .fnPtr he
  case fTuple => intros; rename_i he _ ih Α' hΑ; exact .tuple he (fun i hi => ih i hi Α' hΑ)
  case fMutLoan => intros; rename_i he _ hd ih Α' hΑ; exact .mutLoan he (ih Α' hΑ) hd
  case fShrLoan =>
    intros; rename_i he _ hallow ih Α' hΑ
    refine .shrLoan he (ih Α' hΑ) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl hdead)
    · rcases hΑ γ hγ with hd | ⟨δ, hδ, hle'⟩
      · exact Or.inr (Or.inl (hd.leDead hle))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans hle hle'⟩)
  case fMutBorrow =>
    intros; rename_i he _ _ ihs ihc _ _
    exact .mutBorrow he (ihs ∅ (AlphaRetargetIn.empty _ _)) (ihc ∅ (AlphaRetargetIn.empty _ _))
  case fResBorrow => intros; rename_i he _ ih Α' hΑ; exact .resBorrow he (ih Α' hΑ)
  case fResLoan =>
    intros; rename_i he _ _ ih₀ ih₁ Α' hΑ; exact .resLoan he (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case fAdt =>
    intros; rename_i he hd hlenα hlenτ hlft _ hbc ih _ _
    exact .adt he hd hlenα hlenτ hlft (fun j hj hf => ih j hj hf ∅ (AlphaRetargetIn.empty _ _))
      hbc
  case fCons =>
    intros; rename_i he hd hlenτ hn hlenυ _ ih Α' hΑ
    exact .cons he hd hlenτ hn hlenυ (fun k hk => ih k hk Α' hΑ)
  case fStruct =>
    intros; rename_i he hd hlenα hlenτ hone hfields _ ih Α' hΑ
    exact .struct he hd hlenα hlenτ hone hfields (fun k hk => ih k hk Α' hΑ)
  case fSymbolic => intros; rename_i he _ _; exact .symbolic he
  case fIfThenElse =>
    intros; rename_i he _ _ ih₀ ih₁ Α' hΑ; exact .ifThenElse he (ih₀ Α' hΑ) (ih₁ Α' hΑ)


/-- `SubtypeMixed.of_empty_alpha` at every polarity. -/
theorem SubtypeMixed.of_empty_alpha_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε ∅ τ τ') : SubtypeMixed D Δ Γ G ε Α τ τ' :=
  h.retarget_alpha_pol (AlphaRetargetIn.empty _ _)

/-- The function-pointer case of P-mono at `+Γ_b` (at every `Γ_b`) (`-FnPtr-Pos` over BC's `SharedSubtype-FnPtr`
    and `Subtype-FnPtr`), given the induction hypothesis for the output. Discharged in
    `Ghost/MixedMonoPos.lean`, which needs the renaming of `+` derivations. Proof-only. -/
def FnPosHandlers (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  (∀ {K K₁ : BC.LftCtx} {v₀ v₁ : BC.Value} {n : Nat} {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value} {βs : List BC.Lifetime},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n C' τs' τ' → (hlen : τs.length = τs'.length) →
      BC.Fresh n βs (K.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C') →
      K₁ = K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C') →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C) →
      K₁.SatisfiesList (BC.LftVarConstraint.openFree (βs.map some) C) →
      (∀ k (hk : k < τs.length), BC.SharedSubtype D Δ.toBC K₁
        (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some))) →
      (∀ (Γ₂ : LftCtx) (G₂ : Finset BC.Lifetime) (Γ_b₂ : LftCtx), BC.Ctx.Le K₁ Γ₂.toLftCtx →
        SharedSubtypeMixed D Δ Γ₂ G₂ (.pos Γ_b₂) (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) →
      ∀ (Γ : LftCtx) (G : Finset BC.Lifetime) (Γ_b : LftCtx), BC.Ctx.Le K Γ.toLftCtx →
        SharedSubtypeMixed D Δ Γ G (.pos Γ_b) v₀ v₁) ∧
  (∀ {K K₁ : BC.LftCtx} {Α : BC.LftSet} {v₀ v₁ : BC.Value} {n : Nat}
      {C C' : List BC.LftVarConstraint}
      {τs τs' : List BC.Value} {τ τ' : BC.Value} {βs : List BC.Lifetime},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n C' τs' τ' → (hlen : τs.length = τs'.length) →
      BC.Fresh n βs (K.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C') →
      K₁ = K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C') →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C) →
      K₁.SatisfiesList (BC.LftVarConstraint.openFree (βs.map some) C) →
      (∀ k (hk : k < τs.length), BC.Subtype D Δ.toBC K₁ ∅
        (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some))) →
      (∀ (Γ₂ : LftCtx) (G₂ : Finset BC.Lifetime) (Γ_b₂ : LftCtx), BC.Ctx.Le K₁ Γ₂.toLftCtx →
        SubtypeMixed D Δ Γ₂ G₂ (.pos Γ_b₂) ∅ (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) →
      ∀ (Γ : LftCtx) (G : Finset BC.Lifetime) (Γ_b : LftCtx), BC.Ctx.Le K Γ.toLftCtx →
        SubtypeMixed D Δ Γ G (.pos Γ_b) Α v₀ v₁)

/-- Proven together: BC's shared subtyping and subtyping are mutually defined. At `+`, the
    function-pointer cases are delegated to `FnPosHandlers`. -/
theorem ofBCBlock {D : BC.DeclCtx} {Δ : TyVarCtx} (P : Polarity → Prop)
    (hpos : ∀ Γ_b, P (.pos Γ_b) → FnPosHandlers D Δ ∧ ∀ Γ_b', P (.pos Γ_b')) :
    (∀ {K : BC.LftCtx} {v₀ v₁ : BC.Value}, BC.SharedSubtype D Δ.toBC K v₀ v₁ →
      ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le K Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G ε v₀ v₁) ∧
    (∀ {K : BC.LftCtx} {Α : BC.LftSet} {v₀ v₁ : BC.Value}, BC.Subtype D Δ.toBC K Α v₀ v₁ →
      ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le K Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G ε Α v₀ v₁) ∧
    (∀ {K : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {v : BC.Value},
      BC.Forgettable D Δ.toBC K Α inside v →
      ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le K Γ'.toLftCtx →
        ForgettableMixed D Δ Γ' G ε Α inside v) := by
  refine ⟨@BC.SharedSubtype.rec D Δ.toBC
      (fun Γ v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G ε v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixedV D Δ Γ' G ε p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G ε Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixedV D Δ Γ' G ε p τ τ')
      (fun Γ Α inside v _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε →
        BC.Ctx.Le Γ Γ'.toLftCtx → ForgettableMixed D Δ Γ' G ε Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @BC.Subtype.rec D Δ.toBC
      (fun Γ v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G ε v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixedV D Δ Γ' G ε p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G ε Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixedV D Δ Γ' G ε p τ τ')
      (fun Γ Α inside v _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε →
        BC.Ctx.Le Γ Γ'.toLftCtx → ForgettableMixed D Δ Γ' G ε Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @BC.Forgettable.rec D Δ.toBC
      (fun Γ v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G ε v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixedV D Δ Γ' G ε p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G ε Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε → BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixedV D Δ Γ' G ε p τ τ')
      (fun Γ Α inside v _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime) (ε : Polarity), P ε →
        BC.Ctx.Le Γ Γ'.toLftCtx → ForgettableMixed D Δ Γ' G ε Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sRefl => intros; rename_i heq _ _ _ _ _; exact .refl heq
  case sTransRule =>
    intros; rename_i ih₀ ih₁ Γ' G ε hε hle; exact .transRule (ih₀ Γ' G ε hε hle) (ih₁ Γ' G ε hε hle)
  case sLiteralValue => intros; exact .literalValue (by assumption) (by assumption)
  case sMutBorrow =>
    intros; rename_i he0 he1 hl _ _ ihp ihc Γ' G ε hε hle
    exact .mutBorrow he0 he1 (hle.lftLe hl) (ihp Γ' G ε hε hle) (ihc Γ' G ε hε hle)
  case sShrBorrow =>
    intros; rename_i he0 he1 hl _ ih Γ' G ε hε hle
    exact .shrBorrow he0 he1 (hle.lftLe hl) (ih Γ' G ε hε hle)
  case sMutLoan =>
    intros; rename_i he0 he1 hl _ ih Γ' G ε hε hle
    exact .mutLoan he0 he1 (hle.lftLe hl) (ih Γ' G ε hε hle)
  case sShrLoan => intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .shrLoan he0 he1 (ih Γ' G ε hε hle)
  case sResBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G ε hε hle
    exact .resBorrow he0 he1 (hle.lftLe hα) (hle.lftLe hβ) (ihp Γ' G ε hε hle) (ihf Γ' G ε hε hle)
  case sResBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G ε hε hle; exact .resBorrowActivate he0 he1 (hle.lftDead hd)
  case sResBorrowRight => intros; rename_i he0 he1 _ _ _ _ _; exact .resBorrowRight he0 he1
  case sResLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G ε hε hle
    exact .resLoan he0 he1 (hle.lftLe hα) (hle.lftLe hβ) hp (ihc Γ' G ε hε hle) (ihf Γ' G ε hε hle)
  case sResLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G ε hε hle
    exact .resLoanActivate he0 he1 (hle.lftDead hd) hpc hcf
  case sResLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G ε hε hle
    exact .resLoanDeadRight he0 he1 (hle.lftDead hd) hpc hcf
  case sBox => intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .box he0 he1 (ih Γ' G ε hε hle)
  case sTuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G ε hε hle
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G ε hε hle)
  case sBot => intros; rename_i he0 he1 hc _ _ _ _ _; exact .bot he0 he1 hc
  case sMutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G ε hε hle
    exact .mutLoanDeadLeft he0 he1 (hle.lftDead hd) (ih Γ' G ε hε hle)
  case sShrLoanLeft =>
    intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .shrLoanLeft he0 he1 (ih Γ' G ε hε hle)
  case sMutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G ε hε hle
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G ε hε (hle.kill α))
  case sShrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .shrLoanRight he0 he1 (ih Γ' G ε hε hle)
  case sAdt =>
    intros; rename_i he0 he1 hd hlenα hlft hlenτ hτ ih Γ' G ε hε hle
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hle (hlft i hi))
      (fun j hj => ih j hj Γ' G ε hε hle) (fun j hj _ _ => (hτ j hj).mono hle)
  case sCons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G ε hε hle
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G ε hε hle)
  case sConsAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G ε hε hle
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G ε hε hle)
  case sAdtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G ε hε hle
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G ε hε hle)
  case sFnPtr =>
    intro Γ Γ₁ v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret _ ihret
      Γ' G ε hε hle
    cases ε with
    | circ =>
        exact .fnPtr rfl hv₀ hv₁ (BC.SharedSubtype.mono (hle.trans (BC.Ctx.Le.flat Γ'.toLftCtx G))
          (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret))
    | pos Γ_b =>
        obtain ⟨hH, hall⟩ := hpos Γ_b hε
        exact hH.1 hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs
          (fun Γ₂ G₂ Γ_b₂ hle₂ => ihret Γ₂ G₂ (.pos Γ_b₂) (hall Γ_b₂) hle₂) Γ' G Γ_b hle
    | pm Γ_b =>
        exact .fnPtrLink hv₀ hv₁ (.fnPtrNegLocal hv₀ hv₁ (BC.SharedSubtype.mono hle
          (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret)))
    | neg Γ_b =>
        exact .fnPtrNegLocal hv₀ hv₁ (BC.SharedSubtype.mono hle
          (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret))
  case sSymbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .symbolicSubtype he0 he1 (ih Γ' G ε hε hle)
  case sIfThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G ε hε hle
    exact .ifThenElse he0 he1 (ih₀ Γ' G ε hε hle) (ih₁ Γ' G ε hε hle)
  case sCovariant => intros; rename_i _ ih Γ' G ε hε hle; exact .covariant (ih Γ' G ε hε hle)
  case sContravariant => intros; rename_i _ ih Γ' G ε hε hle; exact .contravariant (ih Γ' G ε hε hle)
  case sInvariant =>
    intros; rename_i _ _ ih ih' Γ' G ε hε hle; exact .invariant (ih Γ' G ε hε hle) (ih' Γ' G ε hε hle)
  case refl => intros; rename_i heq _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G ε hε hle; exact .transRule (ih₀ Γ' G ε hε hle) (ih₁ Γ' G ε hε hle)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i α _ _ _ _ _ he0 he1 hl _ _ ihp ihc Γ' G ε hε hle
    exact .mutBorrow he0 he1 (hle.lftLe hl) (ihp Γ' G ε hε hle)
      ((ihc Γ' G ε hε hle).retarget_alpha_pol ((AlphaRetargetIn.refl _ _).filterLe hle α))
  case shrBorrow =>
    intros; rename_i he0 he1 hl _ ih Γ' G ε hε hle
    exact .shrBorrow he0 he1 (hle.lftLe hl) (ih Γ' G ε hε hle)
  case mutLoan =>
    intros; rename_i he0 he1 hl _ ih Γ' G ε hε hle
    exact .mutLoan he0 he1 (hle.lftLe hl) (ih Γ' G ε hε hle)
  case shrLoan =>
    intros; rename_i he0 he1 hl _ ih Γ' G ε hε hle
    exact .shrLoan he0 he1 (hle.lftLe hl) (ih Γ' G ε hε hle)
  case resBorrow =>
    intros; rename_i β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf Γ' G ε hε hle
    exact .resBorrow he0 he1 (hle.lftLe hα) (hle.lftLe hβ)
      ((ihp Γ' G ε hε hle).retarget_alpha_pol ((AlphaRetargetIn.refl _ _).filterLe hle β))
      (ihf Γ' G ε hε hle)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G ε hε hle; exact .resBorrowActivate he0 he1 (hle.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G ε hε hle
    exact .resLoan he0 he1 (hle.lftLe hα) (hle.lftLe hβ) (ihp Γ' G ε hε hle)
      ((ihc Γ' G ε hε hle).retarget_alpha_pol ((AlphaRetargetIn.refl _ _).filterLe hle α))
      (ihf Γ' G ε hε hle)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf Γ' G ε hε hle
    exact .resLoanActivate he0 he1 (hle.lftDead hd) hcf (ihf Γ' G ε hε hle)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G ε hε hle
    exact .resLoanDeadRight he0 he1 (hle.lftDead hd) hpc hcf
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hl _ ih Γ' G ε hε hle
    exact .shrLoanSubsumed he0 he1 hmem (hle.lftLe hl) (ih Γ' G ε hε hle)
  case box => intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .box he0 he1 (ih Γ' G ε hε hle)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G ε hε hle
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G ε hε hle)
  case bot =>
    intros; rename_i he0 he1 _ hc ihf Γ' G ε hε hle
    exact .bot he0 he1 (ihf Γ' G ε hε hle) hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G ε hε hle
    exact .mutLoanDeadLeft he0 he1 (hle.lftDead hd) (ih Γ' G ε hε hle)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G ε hε hle
    exact .shrLoanDeadLeft he0 he1 (hle.lftDead hd) (ih Γ' G ε hε hle)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' G ε hε hle
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G ε hε (hle.kill α)) (ihf Γ' G ε hε hle)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .mutLoanSame he0 he1 (ih Γ' G ε hε hle)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .shrLoanRight he0 he1 (ih Γ' G ε hε hle)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlft hlenτ hargs ih Γ' G ε hε hle
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hle (hlft i hi))
      (fun j hj => ih j hj Γ' G ε hε hle) (fun j hj _ _ => (hargs j hj).mono hle)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G ε hε hle
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G ε hε hle)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G ε hε hle
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G ε hε hle)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G ε hε hle
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G ε hε hle)
  case fnPtr =>
    intro Γ Γ₁ Α v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret _ ihret
      Γ' G ε hε hle
    cases ε with
    | circ =>
        exact .fnPtr rfl hv₀ hv₁ (BC.Subtype.mono (hle.trans (BC.Ctx.Le.flat Γ'.toLftCtx G))
          (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret))
    | pos Γ_b =>
        obtain ⟨hH, hall⟩ := hpos Γ_b hε
        exact hH.2 hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs
          (fun Γ₂ G₂ Γ_b₂ hle₂ => ihret Γ₂ G₂ (.pos Γ_b₂) (hall Γ_b₂) hle₂) Γ' G Γ_b hle
    | pm Γ_b =>
        exact .fnPtrLink hv₀ hv₁ (.fnPtrNegLocal hv₀ hv₁ (BC.Subtype.mono hle
          (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret)))
    | neg Γ_b =>
        exact .fnPtrNegLocal hv₀ hv₁ (BC.Subtype.mono hle
          (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret))
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G ε hε hle; exact .symbolicSubtype he0 he1 (ih Γ' G ε hε hle)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G ε hε hle
    exact .ifThenElse he0 he1 (ih₀ Γ' G ε hε hle) (ih₁ Γ' G ε hε hle)
  case covariant => intros; rename_i _ ih Γ' G ε hε hle; exact .covariant (ih Γ' G ε hε hle)
  case contravariant => intros; rename_i _ ih Γ' G ε hε hle; exact .contravariant (ih Γ' G ε hε hle)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G ε hε hle; exact .invariant (ih Γ' G ε hε hle) (ih' Γ' G ε hε hle)
  case fVar => intros; rename_i hv hc _ _ _ _ _; exact .var hv hc
  case fBox => intros; rename_i hv _ ih Γ' G ε hε hle; exact .box hv (ih Γ' G ε hε hle)
  case fTuple =>
    intros; rename_i hv _ ih Γ' G ε hε hle; exact .tuple hv (fun i hi => ih i hi Γ' G ε hε hle)
  case fLit => intros; rename_i hv _ _ _ _ _; exact .lit hv
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc Γ' G ε hε hle
    exact .mutBorrow hv (ihs (Γ'.kill β) G ε hε (hle.kill β)) (ihc Γ' G ε hε hle)
  case fShrBorrow => intros; rename_i hv _ _ _ _ _; exact .shrBorrow hv
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Γ' G ε hε hle
    exact .mutLoan hv (ih Γ' G ε hε hle) (hallow.imp_right hle.lftDead)
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Γ' G ε hε hle
    refine .shrLoan hv (ih Γ' G ε hε hle) (hallow.imp_right ?_)
    rintro (hdead | ⟨γ, hγ, hl⟩)
    · exact Or.inl (hle.lftDead hdead)
    · exact Or.inr ⟨γ, hγ, hle.lftLe hl⟩
  case fResBorrow => intros; rename_i hv _ ih Γ' G ε hε hle; exact .resBorrow hv (ih Γ' G ε hε hle)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Γ' G ε hε hle
    exact .resLoan hv (ihc Γ' G ε hε hle) (ihf Γ' G ε hε hle)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft hargs ih Γ' G ε hε hle
    exact .adt hv hd hlenα hlenτ (hlft.mono hle) (fun j hj hf => ih j hj hf Γ' G ε hε hle)
      (fun j hj _ hf _ => (hargs j hj hf).mono hle)
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G ε hε hle
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' G ε hε hle)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G ε hε hle
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Γ' G ε hε hle)
  case fBot => intros; rename_i hv _ _ _ _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _ _ _ _; exact .fnPtr hv
  case fSymbolic => intros; rename_i hv _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Γ' G ε hε hle
    exact .ifThenElse hv (ih₀ Γ' G ε hε hle) (ih₁ Γ' G ε hε hle)
/-- **`K ⊢ ≤&` ⇒ `⊢_G ≤&`** in every `Γ` weaker than `K`. -/
theorem SharedSubtypeMixed.of_bc_le {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC K τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ G .circ τ τ' :=
  (ofBCBlock (· = .circ) fun _ h => nomatch h).1 h Γ G .circ rfl hK

/-- **`Γ ⊢ ≤&` ⇒ `⊢_G ≤&`.** -/
theorem SharedSubtypeMixed.of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ.toLftCtx τ τ') : SharedSubtypeMixed D Δ Γ G .circ τ τ' :=
  SharedSubtypeMixed.of_bc_le h (BC.Ctx.Le.refl _)

/-- **`K ⊢ ≤` ⇒ `⊢_G ≤`** in every `Γ` weaker than `K`. -/
theorem SubtypeMixed.of_bc_le {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC K Α τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SubtypeMixed D Δ Γ G .circ Α τ τ' :=
  (ofBCBlock (· = .circ) fun _ h => nomatch h).2.1 h Γ G .circ rfl hK

/-- **P-mono at `±`** (spec § 2.5 P-mono; `doc/Proofs/llbca.typ`, *Polarity*): a BC subtyping
    read in a context below `Γ` is a `±` link. The function-pointer comparisons are read by
    `SubtypeMixed-FnPtr-Link` as `-FnPtr-Neg-Local` leaves (BC's `Subtype-FnPtr` in `Γ`), every
    other premise being a premise in `Γ`. -/
theorem SubtypeMixed.of_bc_le_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC K Α τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SubtypeMixed D Δ Γ G (.pm Γ_b) Α τ τ' :=
  (ofBCBlock (· = .pm Γ_b) fun _ h => nomatch h).2.1 h Γ G _ rfl hK

/-- **P-mono at every polarity but `+`**: a BC shared subtyping read in a context below `Γ`
    is a mixed derivation at `ε ≠ +` (function pointers: `-FnPtr` at `∘`, `-FnPtr-Link` over
    `-FnPtr-Neg-Local` at `±`, `-FnPtr-Neg-Local` at `−Γ_b`). -/
theorem SharedSubtypeMixed.of_bc_le_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value} (hε : ∀ Γ_b, ε ≠ .pos Γ_b)
    (h : BC.SharedSubtype D Δ.toBC K τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ G ε τ τ' :=
  (ofBCBlock (· = ε) fun Γ_b h => absurd h.symm (hε Γ_b)).1 h Γ G ε rfl hK

/-- **P-mono at every polarity but `+`** (`SharedSubtypeMixed.of_bc_le_pol`). -/
theorem SubtypeMixed.of_bc_le_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value}
    (hε : ∀ Γ_b, ε ≠ .pos Γ_b) (h : BC.Subtype D Δ.toBC K Α τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SubtypeMixed D Δ Γ G ε Α τ τ' :=
  (ofBCBlock (· = ε) fun Γ_b h => absurd h.symm (hε Γ_b)).2.1 h Γ G ε rfl hK

/-- **P-mono at every polarity but `+`** (`SharedSubtypeMixed.of_bc_le_pol`). -/
theorem ForgettableMixed.of_bc_le_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (hε : ∀ Γ_b, ε ≠ .pos Γ_b) (h : BC.Forgettable D Δ.toBC K Α inside τ)
    (hK : BC.Ctx.Le K Γ.toLftCtx) :
    ForgettableMixed D Δ Γ G ε Α inside τ :=
  (ofBCBlock (· = ε) fun Γ_b h => absurd h.symm (hε Γ_b)).2.2 h Γ G ε rfl hK

/-- **`Γ ⊢ ≤` ⇒ `⊢_G ≤`.** -/
theorem SubtypeMixed.of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ.toLftCtx Α τ τ') : SubtypeMixed D Δ Γ G .circ Α τ τ' :=
  SubtypeMixed.of_bc_le h (BC.Ctx.Le.refl _)

/-- **`K ⊢ ≤ ⊥` ⇒ `⊢_G ≤ ⊥`** in every `Γ` weaker than `K`. -/
theorem ForgettableMixed.of_bc_le {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC K Α inside τ) (hK : BC.Ctx.Le K Γ.toLftCtx) :
    ForgettableMixed D Δ Γ G .circ Α inside τ :=
  (ofBCBlock (· = .circ) fun _ h => nomatch h).2.2 h Γ G .circ rfl hK

/-- **`Γ ⊢ ≤ ⊥` ⇒ `⊢_G ≤ ⊥`.** -/
theorem ForgettableMixed.of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC Γ.toLftCtx Α inside τ) : ForgettableMixed D Δ Γ G .circ Α inside τ :=
  ForgettableMixed.of_bc_le h (BC.Ctx.Le.refl _)

/-! ### `≤ ⇒ ≤&` -/

/-- Killing a lifetime of `Γ` preserves `⊢_G ≤&`. -/
theorem SharedSubtypeMixed.kill_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (α : Option BC.Lifetime)
    (h : SharedSubtypeMixed D Δ Γ G .circ τ τ') : SharedSubtypeMixed D Δ (Γ.kill α) G .circ τ τ' :=
  h.mono (BC.Ctx.Le.kill_self _ α) ((BC.Ctx.Le.kill_self _ α).killSet G)

/-- **As in BC, the mixed subtyping of a (recursively) well-formed source implies its mixed
    shared subtyping**, at the same `G`. -/
theorem SubtypeMixed.toSharedRec {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ.toBC)
    (hc : v₀.Closed := by lcv_close) :
    SharedSubtypeMixed D Δ Γ G .circ v₀ v₁ := by
  have h₁ : v₁.WellFormedL D Δ.toBC := (h.toKill.wellFormedL_iff hD hc).mp h₀
  have hc₁ : v₁.Closed := (h.toKill.closed_iff hD).mp hc
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε _ v₀ v₁ _ => ε = .circ → v₀.Closed → v₁.Closed →
      v₀.WellFormedL D Δ.toBC → v₁.WellFormedL D Δ.toBC → SharedSubtypeMixed D Δ Γ G .circ v₀ v₁)
    (motive_2 := fun Γ G ε p τ τ' _ => ε = .circ → τ.Closed → τ'.Closed →
      τ.WellFormedL D Δ.toBC → τ'.WellFormedL D Δ.toBC → SharedSubtypeMixedV D Δ Γ G .circ p τ τ')
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl hc hc₁ h₀ h₁
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he₀ he₁ _ ih _ _ _ _
    exact .symbolicSubtype he₀ he₁ (ih (by lcv_close) (by lcv_close) (by simp) (by simp))
  case ifThenElse =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih₀ ih₁ _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.ifThenElse_iff] at hw₀ hw₁
    exact .ifThenElse rfl rfl (ih₀ (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ih₁ (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case resLoan =>
    pn_circ_intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.resLoan_iff] at hw₀ hw₁
    exact .resLoan rfl rfl hα hβ (hp.toKill.toCompatRec hD hw₁.2.2.1).symm
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2.2.1 hw₁.2.2.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
    pn_circ_intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
    exact .resBorrow rfl rfl hα hβ (ihp (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₁.2.2 hw₀.2.2)
  case resLoanActivate =>
    pn_circ_intros; rename_i he₀ he₁ hd hcf _ _ _ _ hw _
    subst he₀
    exact .resLoanActivate rfl he₁ hd (BC.Value.WellFormedL.resLoan_iff.mp hw).1 hcf
  case resBorrowActivate =>
    pn_circ_intros; rename_i he₀ he₁ hd _ _ _ _; exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _; exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight => pn_circ_intros; rename_i he₀ he₁ _ _ _ _; exact .resBorrowRight he₀ he₁
  case refl => pn_circ_intros; rename_i he₀ _ _ _ _; subst he₀; exact .refl rfl
  case transRule =>
    pn_circ_intros; rename_i hs₀ _ ih₀ ih₁ hc₀ hc₂ hw₀ hw₂
    have hwm := (hs₀.toKill.wellFormedL_iff hD hc₀).mp hw₀
    have hcm := (hs₀.toKill.closed_iff hD).mp hc₀
    exact .transRule (ih₀ hc₀ hcm hw₀ hwm) (ih₁ hcm hc₂ hwm hw₂)
  case mutBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ _ ihp ihc _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
    exact .mutBorrow rfl rfl hle (ihp (by lcv_close) (by lcv_close) hw₁.2.1 hw₀.2.1)
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle hss _ _ _ _; exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₀ hw₁
    exact .mutLoan rfl rfl hle (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀ hw₁
    exact .shrLoan rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i he0 he1 _ _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.box_iff] at hw₀ hw₁
    exact .box rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.tuple_iff] at hw₀ hw₁
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi (by lcv_close) (by lcv_close) (hw₀ _ (List.getElem_mem hi))
        (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
    pn_circ_intros; rename_i he0 he1 _ hcompat _ _ _ _ _; exact .bot he0 he1 hcompat.symm
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hdead _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₀
    exact .mutLoanDeadLeft rfl rfl hdead (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ _ ih _ _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₁
    exact .mutLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanSame =>
    pn_circ_intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₁
    exact .mutLoanRight rfl rfl
      (SharedSubtypeMixed.kill_mono _ (ih (by lcv_close) (by lcv_close) hw₀ hw₁))
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₁
    exact .shrLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.adt_iff] at hw₀ hw₁
    exact .adt rfl rfl hd hlenα hlenτ hlft
      (fun j hj => ih j hj (by lcv_close) (by lcv_close) (hw₀.2 _ (List.getElem_mem hj))
        (hw₁.2 _ (List.getElem_mem (by omega)))) (fun _ _ hne => absurd rfl hne)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.cons_iff] at hw₀ hw₁
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1; subst hfields
    rw [BC.Value.WellFormedL.cons_iff] at hw₀
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  case adtStruct =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1; subst hf
    rw [BC.Value.WellFormedL.cons_iff] at hw₁
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close)
        (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case fnPtr =>
    pn_circ_intros; rename_i he0 he1 hfn hc₀ _ hw₀ _
    exact .fnPtr rfl he0 he1 (hfn.toSharedRec hD hw₀ hc₀)
  case covariant =>
    pn_circ_intros; rename_i _ ih _ _ hw₀ hw₁; exact .covariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case contravariant =>
    pn_circ_intros; rename_i _ ih _ _ hw₀ hw₁
    exact .contravariant (ih (by lcv_close) (by lcv_close) hw₁ hw₀)
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' _ _ hw₀ hw₁
    exact .invariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
      (ih' (by lcv_close) (by lcv_close) hw₁ hw₀)
  case fVar => pn_circ_intros; trivial
  case fBox => pn_circ_intros; trivial
  case fLit => pn_circ_intros; trivial
  case fShrBorrow => pn_circ_intros; trivial
  case fBot => pn_circ_intros; trivial
  case fFnPtr => pn_circ_intros; trivial
  case fTuple => pn_circ_intros; trivial
  case fMutLoan => pn_circ_intros; trivial
  case fShrLoan => pn_circ_intros; trivial
  case fMutBorrow => pn_circ_intros; trivial
  case fResBorrow => pn_circ_intros; trivial
  case fResLoan => pn_circ_intros; trivial
  case fAdt => pn_circ_intros; trivial
  case fCons => pn_circ_intros; trivial
  case fStruct => pn_circ_intros; trivial
  case fSymbolic => pn_circ_intros; trivial
  case fIfThenElse => pn_circ_intros; trivial

/-- `SubtypeMixed.toSharedRec` from a well-formed source. -/
theorem SubtypeMixed.toShared {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ.toBC) :
    SharedSubtypeMixed D Δ Γ G .circ v₀ v₁ :=
  h.toSharedRec hD h₀.toL (h₀.closed v₀)

/-! ### Function-pointer types -/

/-- BC's `≤&` in `kill(Γ, G)` between two function-pointer types is `⊢_G ≤&` (their binder
    counts agree, by F-open). -/
theorem SharedSubtypeMixed.of_kill_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} {n n' : Nat}
    {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τr τr' : BC.Value}
    (hτ : τ = .fnPtr n C τs τr) (hτ' : τ' = .fnPtr n' C' τs' τr')
    (h : BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G) τ τ') :
    SharedSubtypeMixed D Δ Γ G .circ τ τ' := by
  subst hτ hτ'
  rcases h.fnPtr_open_at with heq | ⟨hn, _⟩
  · exact .refl heq
  · subst hn; exact .fnPtr rfl rfl rfl h

/-- BC's `≤` in `kill(Γ, G)` between two function-pointer types is `⊢_G ≤`. -/
theorem SubtypeMixed.of_kill_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value} {n n' : Nat}
    {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τr τr' : BC.Value}
    (hτ : τ = .fnPtr n C τs τr) (hτ' : τ' = .fnPtr n' C' τs' τr')
    (h : BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G) Α τ τ') :
    SubtypeMixed D Δ Γ G .circ Α τ τ' := by
  subst hτ hτ'
  rcases h.fnPtr_open_at with heq | ⟨hn, _⟩
  · exact .refl heq
  · subst hn; exact .fnPtr rfl rfl rfl h

/-! ### Consequences independent of the lifetime context (through `kill(Γ, G)`) -/

theorem SubtypeMixed.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) : v₀.shape = v₁.shape :=
  BC.Subtype.toShape h.toKill

theorem SubtypeMixed.toCompatRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ.toBC) (hc : v₀.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec hD h₀ hc

theorem SubtypeMixed.toCompat {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁)
    (h₀ : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompat hD h₀

theorem SubtypeMixed.wellFormedL_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁)
    (hc : v₀.Closed := by lcv_close) : v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.toKill.wellFormedL_iff hD hc

theorem SubtypeMixed.closed_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.toKill.closed_iff hD

theorem SubtypeMixed.wf_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.wf_compat hD hw

theorem SubtypeMixed.wf_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : v₁.WellFormed D Δ.toBC :=
  h.toKill.wf_fwd hD hw

theorem SubtypeMixed.wf_bwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) (hD : D.WellFormed) (hw : v₁.WellFormed D Δ.toBC) : v₀.WellFormed D Δ.toBC :=
  h.toKill.wf_bwd hD hw

theorem SharedSubtypeMixed.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁) : v₀.shape = v₁.shape :=
  BC.SharedSubtype.toShape h.toKill

theorem SharedSubtypeMixed.toCompatRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ.toBC) (hc : v₀.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec hD h₀ hc

theorem SharedSubtypeMixed.toCompat {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁)
    (h₀ : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompat hD h₀

theorem SharedSubtypeMixed.wellFormedL_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁)
    (hc : v₀.Closed := by lcv_close) : v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.toKill.wellFormedL_iff hD hc

theorem SharedSubtypeMixed.closed_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.toKill.closed_iff hD

theorem SharedSubtypeMixed.wf_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.wf_compat hD hw

theorem SharedSubtypeMixed.wf_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : v₁.WellFormed D Δ.toBC :=
  h.toKill.wf_fwd hD hw

theorem SharedSubtypeMixed.wf_bwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁) (hD : D.WellFormed) (hw : v₁.WellFormed D Δ.toBC) : v₀.WellFormed D Δ.toBC :=
  h.toKill.wf_bwd hD hw

theorem SubtypeMixed.toCompatRec_target {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ.toBC) (hc : v₁.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec_target hD h₁ hc

theorem SharedSubtypeMixed.toCompatRec_target {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ.toBC) (hc : v₁.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec_target hD h₁ hc

/-- **Changing the enclosing shared-loan set of `⊢_G ≤`** (as `BC.Subtype.change_alpha`). -/
theorem SubtypeMixed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ.toLftCtx β) :
    SubtypeMixed D Δ Γ G .circ Α' τ τ' :=
  h.retarget_alpha fun β hβ => (hΑ β hβ).elim (fun hm => Or.inr ⟨β, hm, LftLe.refl rfl⟩) Or.inl

end BorrowCheck.LLBCA

end
