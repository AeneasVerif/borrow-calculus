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
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.CompatClosed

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
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G τ τ')
    {K : BC.LftCtx} (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) K) :
    BC.SharedSubtype D Δ.toBC K τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G τ τ' _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SharedSubtype D Δ.toBC K τ τ')
    (motive_2 := fun Γ G p τ τ' _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SharedSubtypeV D Δ.toBC K p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ h K hK
  case refl => intros; rename_i heq _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ K hK; exact .transRule (ih₀ K hK) (ih₁ K hK)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hle _ _ ihp ihc K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp K hK) (ihc K hK)
  case shrBorrow =>
    intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ih K hK)
  case mutLoan =>
    intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih K hK)
  case shrLoan =>
    intros; rename_i he0 he1 _ ih K hK; exact .shrLoan he0 he1 (ih K hK)
  case resBorrow =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp K hK) (ihf K hK)
  case resBorrowActivate =>
    intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hd K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ hp _ _ ihc ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc K hK) (ihf K hK)
  case resLoanActivate =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hd hpc hcf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hpc hcf
  case resLoanDeadRight =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hd hpc hcf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case box => intros; rename_i he0 he1 _ ih K hK; exact .box he0 he1 (ih K hK)
  case bot => intros; rename_i he0 he1 hc _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    intros; rename_i Γ G _ _ _ _ _ he0 he1 hd _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih K hK)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih K hK; exact .shrLoanLeft he0 he1 (ih K hK)
  case mutLoanRight =>
    intros; rename_i Γ G _ _ α _ _ he0 he1 _ ih K hK
    exact .mutLoanRight he0 he1 (ih (K.kill α) ((BC.Ctx.Le.kill_killSet _ α G).trans
      (hK.kill α)))
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih K hK; exact .shrLoanRight he0 he1 (ih K hK)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih K hK
    exact .tuple he0 he1 hlen (fun i hi => ih i hi K hK)
  case adt =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hd hlenα hlenτ hlft _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .adt he0 he1 hd hlenα (fun i hi => LftComp.mono hΓ (hlft i hi)) hlenτ
      (fun j hj => ih j hj K hK)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih K hK
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk K hK)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih K hK
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ (fun k hk => ih k hk K hK)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih K hK
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk K hK)
  case fnPtr => intros; rename_i hfn K hK; exact BC.SharedSubtype.mono hK hfn
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih K hK; exact .symbolicSubtype he0 he1 (ih K hK)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ K hK
    exact .ifThenElse he0 he1 (ih₀ K hK) (ih₁ K hK)
  case covariant => intros; rename_i _ ih K hK; exact .covariant (ih K hK)
  case contravariant => intros; rename_i _ ih K hK; exact .contravariant (ih K hK)
  case invariant => intros; rename_i _ _ ih ih' K hK; exact .invariant (ih K hK) (ih' K hK)

/-- **Weakening of `⊢_G ≤&`**: the lifetime skeleton follows a weakening of `Γ`, the
    function-pointer leaves a weakening of `kill(Γ, G)`. -/
theorem SharedSubtypeMixed.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    SharedSubtypeMixed D Δ Γ' G' τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SharedSubtypeMixed D Δ Γ' G' τ τ')
    (motive_2 := fun Γ G p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SharedSubtypeMixedV D Δ Γ' G' p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ h Γ' G' hΓ hK
  case refl => intros; rename_i heq _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G' hΓ hK
    exact .transRule (ih₀ Γ' G' hΓ hK) (ih₁ Γ' G' hΓ hK)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' hΓ hK
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' hΓ hK) (ihc Γ' G' hΓ hK)
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih Γ' G' hΓ hK
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ih Γ' G' hΓ hK)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' hΓ hK
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' hΓ hK)
  case shrLoan =>
    intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .shrLoan he0 he1 (ih Γ' G' hΓ hK)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' hΓ hK
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp Γ' G' hΓ hK) (ihf Γ' G' hΓ hK)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' hΓ hK
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G' hΓ hK
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc Γ' G' hΓ hK)
      (ihf Γ' G' hΓ hK)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' hΓ hK
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hpc hcf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' hΓ hK
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .box he0 he1 (ih Γ' G' hΓ hK)
  case bot => intros; rename_i he0 he1 hc _ _ _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' hΓ hK
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' hΓ hK)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .shrLoanLeft he0 he1 (ih Γ' G' hΓ hK)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' hΓ hK
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G' (hΓ.kill α) (hK.killSet_kill_both α))
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G' hΓ hK; exact .shrLoanRight he0 he1 (ih Γ' G' hΓ hK)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' hΓ hK
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' hΓ hK)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ ih Γ' G' hΓ hK
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' hΓ hK)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' hΓ hK
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' hΓ hK)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' hΓ hK
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' hΓ hK)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' hΓ hK
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' hΓ hK)
  case fnPtr =>
    intros; rename_i he0 he1 hfn Γ' G' hΓ hK
    exact .fnPtr he0 he1 (BC.SharedSubtype.mono hK hfn)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G' hΓ hK
    exact .symbolicSubtype he0 he1 (ih Γ' G' hΓ hK)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' hΓ hK
    exact .ifThenElse he0 he1 (ih₀ Γ' G' hΓ hK) (ih₁ Γ' G' hΓ hK)
  case covariant => intros; rename_i _ ih Γ' G' hΓ hK; exact .covariant (ih Γ' G' hΓ hK)
  case contravariant =>
    intros; rename_i _ ih Γ' G' hΓ hK; exact .contravariant (ih Γ' G' hΓ hK)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' hΓ hK
    exact .invariant (ih Γ' G' hΓ hK) (ih' Γ' G' hΓ hK)

/-- **`⊢_G ≤&` ⇒ `kill(Γ, G) ⊢ ≤&`.** -/
theorem SharedSubtypeMixed.toKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G τ τ') :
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
    SharedSubtypeMixed D Δ Γ G (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') ↔
      BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G) (.fnPtr n C τs τ)
        (.fnPtr n C' τs' τ') :=
  ⟨fun h => h.toKill, fun h => .fnPtr rfl rfl h⟩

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
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G Α τ τ' →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        SubtypeMixed D Δ Γ' G' Α' τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G Α inside τ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        ForgettableMixed D Δ Γ' G' Α' inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      SubtypeMixed D Δ Γ' G' Α' τ τ')
    (motive_2 := fun Γ G p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SubtypeMixedV D Δ Γ' G' p τ τ')
    (motive_3 := fun Γ G Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      ForgettableMixed D Δ Γ' G' Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      SubtypeMixed D Δ Γ' G' Α' τ τ')
    (motive_2 := fun Γ G p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      SubtypeMixedV D Δ Γ' G' p τ τ')
    (motive_3 := fun Γ G Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      ForgettableMixed D Δ Γ' G' Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G' Α' hΓ hK hΑ
    exact .transRule (ih₀ Γ' G' Α' hΓ hK hΑ) (ih₁ Γ' G' Α' hΓ hK hΑ)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i α _ _ _ _ _ he0 he1 hle _ _ ihp ihc Γ' G' Α' hΓ hK hΑ
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (ihc Γ' G' _ hΓ hK (hΑ.filterLe hΓ α))
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs Γ' G' Α' hΓ hK hΑ
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (hs.mono hΓ hK)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' Α' hΓ hK hΑ)
  case resBorrow =>
    intros; rename_i β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf Γ' G' Α' hΓ hK hΑ
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' _ hΓ hK (hΑ.filterLe hΓ β))
      (ihf Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' Α' hΓ hK hΑ
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G' Α' hΓ hK hΑ
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (ihc Γ' G' _ hΓ hK (hΑ.filterLe hΓ α)) (ihf Γ' G' Α' hΓ hK hΑ)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf Γ' G' Α' hΓ hK hΑ
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hcf
      (ihf Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' Α' hΓ hK hΑ
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case shrLoan =>
    intros; rename_i β _ _ he0 he1 hle _ ih Γ' G' Α' hΓ hK hΑ
    exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' _ hΓ hK (hΑ.insert β))
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih Γ' G' Α' hΓ hK hΑ
    rcases hΑ _ hmem with hd | ⟨γ, hγ, hβγ⟩
    · exact .shrLoanDeadLeft he0 he1 (hd.leDead (hΓ.lftLe hle)) (ih Γ' G' Α' hΓ hK hΑ)
    · exact .shrLoanSubsumed he0 he1 hγ (.trans (hΓ.lftLe hle) hβγ) (ih Γ' G' Α' hΓ hK hΑ)
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .box he0 he1 (ih Γ' G' Α' hΓ hK hΑ)
  case bot =>
    intros; rename_i he0 he1 _ hc ihf Γ' G' Α' hΓ hK hΑ
    exact .bot he0 he1 (ihf Γ' G' Α' hΓ hK hΑ) hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' hΓ hK hΑ)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Α' hΓ hK hΑ
    exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' hΓ hK hΑ)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' G' Α' hΓ hK hΑ
    exact .mutLoanRight he0 he1
      (ih (Γ'.kill α) G' Α' (hΓ.kill α) (hK.killSet_kill_both α)
        (hΑ.mono (BC.Ctx.Le.kill_self _ α)))
      (ihf Γ' G' Α' hΓ hK hΑ)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoanSame he0 he1 (ih Γ' G' Α' hΓ hK hΑ)
  case shrLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .shrLoanRight he0 he1 (ih Γ' G' _ hΓ hK (hΑ.insert α))
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' Α' hΓ hK hΑ
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' Α' hΓ hK hΑ)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ ih Γ' G' Α' hΓ hK hΑ
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' hΓ hK)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hfn Γ' G' Α' hΓ hK hΑ
    exact .fnPtr he0 he1 ((BC.Subtype.mono hK hfn).retarget_alpha
      (hΑ.mono (BC.Ctx.Le.flat Γ'.toLftCtx G')))
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' hΓ hK hΑ
    exact .symbolicSubtype he0 he1 (ih Γ' G' Α' hΓ hK hΑ)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' Α' hΓ hK hΑ
    exact .ifThenElse he0 he1 (ih₀ Γ' G' Α' hΓ hK hΑ) (ih₁ Γ' G' Α' hΓ hK hΑ)
  case covariant =>
    intros; rename_i _ ih Γ' G' hΓ hK
    exact .covariant (ih Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case contravariant =>
    intros; rename_i _ ih Γ' G' hΓ hK
    exact .contravariant (ih Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' hΓ hK
    exact .invariant (ih Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
      (ih' Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case fVar => intros; rename_i hv hc _ _ _ _ _ _; exact .var hv hc
  case fBox =>
    intros; rename_i hv _ ih Γ' G' Α' hΓ hK hΑ
    exact .box hv (ih Γ' G' Α' hΓ hK hΑ)
  case fLit => intros; rename_i hv _ _ _ _ _ _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _ _ _ _ _ _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _ _ _ _ _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _ _ _ _ _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih Γ' G' Α' hΓ hK hΑ
    exact .tuple hv (fun i hi => ih i hi Γ' G' Α' hΓ hK hΑ)
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Α' hΓ hK hΑ
    exact .mutLoan hv (ih Γ' G' Α' hΓ hK hΑ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Α' hΓ hK hΑ
    refine .shrLoan hv (ih Γ' G' Α' hΓ hK hΑ) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl (hΓ.lftDead hdead))
    · rcases hΑ γ hγ with hd | ⟨δ, hδ, hle'⟩
      · exact Or.inr (Or.inl (hd.leDead (hΓ.lftLe hle)))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans (hΓ.lftLe hle) hle'⟩)
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc Γ' G' Α' hΓ hK hΑ
    exact .mutBorrow hv
      (ihs (Γ'.kill β) G' ∅ (hΓ.kill β) (hK.killSet_kill_both β) (AlphaRetargetIn.empty _ _))
      (ihc Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case fResBorrow =>
    intros; rename_i hv _ ih Γ' G' Α' hΓ hK hΑ
    exact .resBorrow hv (ih Γ' G' Α' hΓ hK hΑ)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Γ' G' Α' hΓ hK hΑ
    exact .resLoan hv (ihc Γ' G' Α' hΓ hK hΑ) (ihf Γ' G' Α' hΓ hK hΑ)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft _ ih Γ' G' Α' hΓ hK hΑ
    exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
      (fun j hj hf => ih j hj hf Γ' G' ∅ hΓ hK (AlphaRetargetIn.empty _ _))
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G' Α' hΓ hK hΑ
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G' Α' hΓ hK hΑ
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Γ' G' Α' hΓ hK hΑ)
  case fSymbolic => intros; rename_i hv _ _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Γ' G' Α' hΓ hK hΑ
    exact .ifThenElse hv (ih₀ Γ' G' Α' hΓ hK hΑ) (ih₁ Γ' G' Α' hΓ hK hΑ)

/-- **Weakening of `⊢_G ≤`, with a retargeting of the enclosing shared-loan set**: the
    lifetime skeleton and the forgettability premises follow a weakening of `Γ`, the
    function-pointer leaves a weakening of `kill(Γ, G)`. -/
theorem SubtypeMixed.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α') :
    SubtypeMixed D Δ Γ' G' Α' τ τ' :=
  transportBlock.1 h Γ' G' Α' hΓ hK hΑ

/-- **Weakening of `⊢_G^inside ≤ ⊥`, with a retargeting of the enclosing shared-loan set**
    (as `SubtypeMixed.transport`). -/
theorem ForgettableMixed.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α Α' : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α') :
    ForgettableMixed D Δ Γ' G' Α' inside τ :=
  transportBlock.2 h Γ' G' Α' hΓ hK hΑ

/-- **Weakening of `⊢_G^inside ≤ ⊥`.** -/
theorem ForgettableMixed.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    ForgettableMixed D Δ Γ' G' Α inside τ :=
  h.transport hΓ hK (AlphaRetargetIn.refl _ _)

/-- **Retargeting the enclosing shared-loan set of `⊢_G^inside ≤ ⊥`.** -/
theorem ForgettableMixed.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ)
    (hΑ : ∀ β ∈ Α, LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    ForgettableMixed D Δ Γ G Α' inside τ :=
  h.transport (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) hΑ

/-- A mixed forgettability at the enclosing set `∅` holds at any enclosing set. -/
theorem ForgettableMixed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ∅ inside τ) : ForgettableMixed D Δ Γ G Α inside τ :=
  h.retarget_alpha (AlphaRetargetIn.empty _ _)

/-- **Retargeting the enclosing shared-loan set of `⊢_G^inside ≤ ⊥`** (as
    `BC.Forgettable.change_alpha`): every lifetime of `Α` is dead, below one of `Α'`, or
    irrelevant because `inside = true`. -/
theorem ForgettableMixed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    ForgettableMixed D Δ Γ G Α' inside τ := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun Γ G Α inside τ _ => ∀ Α' : BC.LftSet,
      (∀ β ∈ Α, inside = true ∨ LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) →
      ForgettableMixed D Δ Γ G Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ h Α' hΑ
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case fnPtr => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; rename_i hv hc _ _; exact .var hv hc
  case fBox => intros; rename_i hv _ ih Α' _; exact .box hv (ih Α' fun _ _ => Or.inl rfl)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih Α' hΑ; exact .tuple hv (fun i hi => ih i hi Α' hΑ)
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Α' hΑ; exact .mutLoan hv (ih Α' hΑ) hallow
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Α' hΑ
    refine .shrLoan hv (ih Α' hΑ) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl hdead)
    · rcases hΑ γ hγ with hins | hdead | ⟨δ, hδ, hle'⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hdead.leDead hle))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans hle hle'⟩)
  case fMutBorrow =>
    intros; rename_i hv hsub hc _ _ _ _; exact .mutBorrow hv hsub hc
  case fResBorrow => intros; rename_i hv _ ih Α' hΑ; exact .resBorrow hv (ih Α' hΑ)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Α' hΑ; exact .resLoan hv (ihc Α' hΑ) (ihf Α' hΑ)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft hfields _ _ _
    exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Α' hΑ
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Α' hΑ)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Α' hΑ
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Α' hΑ)
  case fSymbolic => intros; rename_i hv _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Α' hΑ; exact .ifThenElse hv (ih₀ Α' hΑ) (ih₁ Α' hΑ)

/-- Inside a mutable borrow the enclosing set of `⊢_G^true ≤ ⊥` is inert. -/
theorem ForgettableMixed.change_alpha_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α true τ) : ForgettableMixed D Δ Γ G Α' true τ :=
  h.change_alpha fun _ _ => Or.inl rfl

/-- **Weakening of `⊢_G ≤`.** -/
theorem SubtypeMixed.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) :
    SubtypeMixed D Δ Γ' G' Α τ τ' :=
  h.transport hΓ hK (AlphaRetargetIn.refl _ _)

/-- **Retargeting the enclosing shared-loan set of `⊢_G ≤`.** -/
theorem SubtypeMixed.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    SubtypeMixed D Δ Γ G Α' τ τ' :=
  h.transport (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) hΑ

/-- A mixed subtyping at the enclosing set `∅` holds at any enclosing set. -/
theorem SubtypeMixed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ∅ τ τ') : SubtypeMixed D Δ Γ G Α τ τ' :=
  h.retarget_alpha (AlphaRetargetIn.empty _ _)

/-- Proven together: `⊢_G` ⇒ BC in any weakening of `kill(Γ, G)` (the lifetime premises
    read in `Γ ≤ kill(Γ, G)`). -/
private theorem toBCBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G Α τ τ' → ∀ K : BC.LftCtx,
        BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Subtype D Δ.toBC K Α τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G Α inside τ → ∀ K : BC.LftCtx,
        BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Forgettable D Δ.toBC K Α inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G Α τ τ' _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Subtype D Δ.toBC K Α τ τ')
    (motive_2 := fun Γ G p τ τ' _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SubtypeV D Δ.toBC K p τ τ')
    (motive_3 := fun Γ G Α inside τ _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Forgettable D Δ.toBC K Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G Α τ τ' _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Subtype D Δ.toBC K Α τ τ')
    (motive_2 := fun Γ G p τ τ' _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.SubtypeV D Δ.toBC K p τ τ')
    (motive_3 := fun Γ G Α inside τ _ => ∀ K : BC.LftCtx,
      BC.Ctx.Le (Γ.toLftCtx.killSet G) K → BC.Forgettable D Δ.toBC K Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ K hK; exact .transRule (ih₀ K hK) (ih₁ K hK)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hle _ _ ihp ihc K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp K hK)
      ((ihc K hK).change_alpha (BC.LftSet.filterLe_ctxLe hΓ))
  case shrBorrow =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hle hs K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (hs.toBC_le hK)
  case mutLoan =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih K hK)
  case resBorrow =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      ((ihp K hK).change_alpha (BC.LftSet.filterLe_ctxLe hΓ)) (ihf K hK)
  case resBorrowActivate =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hd K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp K hK)
      ((ihc K hK).change_alpha (BC.LftSet.filterLe_ctxLe hΓ)) (ihf K hK)
  case resLoanActivate =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hd hcf _ ihf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hcf (ihf K hK)
  case resLoanDeadRight =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ he0 he1 hd hpc hcf K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case shrLoan =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih K hK)
  case shrLoanSubsumed =>
    intros; rename_i Γ G _ _ _ _ _ _ _ he0 he1 hmem hle _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrLoanSubsumed he0 he1 hmem (hΓ.lftLe hle) (ih K hK)
  case box => intros; rename_i he0 he1 _ ih K hK; exact .box he0 he1 (ih K hK)
  case bot =>
    intros; rename_i he0 he1 _ hc ihf K hK
    exact .bot he0 he1 (ihf K hK) hc
  case mutLoanDeadLeft =>
    intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hd _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih K hK)
  case shrLoanDeadLeft =>
    intros; rename_i Γ G _ _ _ _ _ _ he0 he1 hd _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih K hK)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih ihf K hK
    exact .mutLoanRight he0 he1
      (ih (K.kill α) ((BC.Ctx.Le.kill_killSet _ α _).trans (hK.kill α)))
      (ihf K hK)
  case mutLoanSame => intros; rename_i he0 he1 _ ih K hK; exact .mutLoanSame he0 he1 (ih K hK)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih K hK; exact .shrLoanRight he0 he1 (ih K hK)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih K hK
    exact .tuple he0 he1 hlen (fun i hi => ih i hi K hK)
  case adt =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hd hlenα hlenτ hlft _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .adt he0 he1 hd hlenα (fun i hi => LftComp.mono hΓ (hlft i hi)) hlenτ
      (fun j hj => ih j hj K hK)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih K hK
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk K hK)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih K hK
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ (fun k hk => ih k hk K hK)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih K hK
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk K hK)
  case fnPtr => intros; rename_i hfn K hK; exact BC.Subtype.mono hK hfn
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih K hK; exact .symbolicSubtype he0 he1 (ih K hK)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ K hK
    exact .ifThenElse he0 he1 (ih₀ K hK) (ih₁ K hK)
  case covariant => intros; rename_i _ ih K hK; exact .covariant (ih K hK)
  case contravariant => intros; rename_i _ ih K hK; exact .contravariant (ih K hK)
  case invariant => intros; rename_i _ _ ih ih' K hK; exact .invariant (ih K hK) (ih' K hK)
  case fVar => intros; rename_i hv hc _ _; exact .var hv hc
  case fBox => intros; rename_i hv _ ih K hK; exact .box hv (ih K hK)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih K hK; exact .tuple hv (fun i hi => ih i hi K hK)
  case fMutLoan =>
    intros; rename_i Γ G _ _ _ _ _ hv _ hallow ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .mutLoan hv (ih K hK) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
    intros; rename_i Γ G _ _ _ _ _ hv _ hallow ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    refine .shrLoan hv (ih K hK) (hallow.imp_right ?_)
    rintro (hdead | ⟨γ, hγ, hle⟩)
    · exact Or.inl (hΓ.lftDead hdead)
    · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle⟩
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc K hK
    exact .mutBorrow hv (ihs (K.kill β) ((BC.Ctx.Le.kill_killSet _ β _).trans (hK.kill β)))
      (ihc K hK)
  case fResBorrow => intros; rename_i hv _ ih K hK; exact .resBorrow hv (ih K hK)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf K hK; exact .resLoan hv (ihc K hK) (ihf K hK)
  case fAdt =>
    intros; rename_i Γ G _ _ _ _ _ _ _ hv hd hlenα hlenτ hlft _ ih K hK
    have hΓ := (BC.Ctx.Le.flat Γ.toLftCtx G).trans hK
    exact .adt hv hd hlenα hlenτ (hlft.mono hΓ) (fun j hj hf => ih j hj hf K hK)
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih K hK
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk K hK)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih K hK
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk K hK)
  case fSymbolic => intros; rename_i hv _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ K hK; exact .ifThenElse hv (ih₀ K hK) (ih₁ K hK)

/-- **`⊢_G ≤` ⇒ BC `≤` in any weakening of `kill(Γ, G)`.** -/
theorem SubtypeMixed.toBC_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α τ τ')
    {K : BC.LftCtx} (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) K) :
    BC.Subtype D Δ.toBC K Α τ τ' :=
  toBCBlock.1 h K hK

/-- **`⊢_G^inside ≤ ⊥` ⇒ BC forgettability in any weakening of `kill(Γ, G)`.** -/
theorem ForgettableMixed.toBC_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ)
    {K : BC.LftCtx} (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) K) :
    BC.Forgettable D Δ.toBC K Α inside τ :=
  toBCBlock.2 h K hK

/-- **`⊢_G^inside ≤ ⊥` ⇒ `kill(Γ, G) ⊢ ≤ ⊥`.** -/
theorem ForgettableMixed.toKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ) :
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
    (h : SubtypeMixed D Δ Γ G Α τ τ') :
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
    SubtypeMixed D Δ Γ G Α (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') ↔
      BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G) Α (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') :=
  ⟨fun h => h.toKill, fun h => .fnPtr rfl rfl h⟩

/-! ### From BC: `Γ ⊢ J` ⇒ `⊢_G J` -/

/-- Proven together: BC's shared subtyping and subtyping are mutually defined. -/
private theorem ofBCBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {K : BC.LftCtx} {v₀ v₁ : BC.Value}, BC.SharedSubtype D Δ.toBC K v₀ v₁ →
      ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le K Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G v₀ v₁) ∧
    (∀ {K : BC.LftCtx} {Α : BC.LftSet} {v₀ v₁ : BC.Value}, BC.Subtype D Δ.toBC K Α v₀ v₁ →
      ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le K Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G Α v₀ v₁) ∧
    (∀ {K : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {v : BC.Value},
      BC.Forgettable D Δ.toBC K Α inside v →
      ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le K Γ'.toLftCtx →
        ForgettableMixed D Δ Γ' G Α inside v) := by
  refine ⟨@BC.SharedSubtype.rec D Δ.toBC
      (fun Γ v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixedV D Δ Γ' G p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixedV D Δ Γ' G p τ τ')
      (fun Γ Α inside v _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime),
        BC.Ctx.Le Γ Γ'.toLftCtx → ForgettableMixed D Δ Γ' G Α inside v)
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
      (fun Γ v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixedV D Δ Γ' G p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixedV D Δ Γ' G p τ τ')
      (fun Γ Α inside v _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime),
        BC.Ctx.Le Γ Γ'.toLftCtx → ForgettableMixed D Δ Γ' G Α inside v)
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
      (fun Γ v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixed D Δ Γ' G v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SharedSubtypeMixedV D Δ Γ' G p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixed D Δ Γ' G Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime), BC.Ctx.Le Γ Γ'.toLftCtx →
        SubtypeMixedV D Δ Γ' G p τ τ')
      (fun Γ Α inside v _ => ∀ (Γ' : LftCtx) (G : Finset BC.Lifetime),
        BC.Ctx.Le Γ Γ'.toLftCtx → ForgettableMixed D Δ Γ' G Α inside v)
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
  case sRefl => intros; rename_i heq _ _ _; exact .refl heq
  case sTransRule =>
    intros; rename_i ih₀ ih₁ Γ' G hle; exact .transRule (ih₀ Γ' G hle) (ih₁ Γ' G hle)
  case sLiteralValue => intros; exact .literalValue (by assumption) (by assumption)
  case sMutBorrow =>
    intros; rename_i he0 he1 hl _ _ ihp ihc Γ' G hle
    exact .mutBorrow he0 he1 (hle.lftLe hl) (ihp Γ' G hle) (ihc Γ' G hle)
  case sShrBorrow =>
    intros; rename_i he0 he1 hl _ ih Γ' G hle
    exact .shrBorrow he0 he1 (hle.lftLe hl) (ih Γ' G hle)
  case sMutLoan =>
    intros; rename_i he0 he1 hl _ ih Γ' G hle
    exact .mutLoan he0 he1 (hle.lftLe hl) (ih Γ' G hle)
  case sShrLoan => intros; rename_i he0 he1 _ ih Γ' G hle; exact .shrLoan he0 he1 (ih Γ' G hle)
  case sResBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G hle
    exact .resBorrow he0 he1 (hle.lftLe hα) (hle.lftLe hβ) (ihp Γ' G hle) (ihf Γ' G hle)
  case sResBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G hle; exact .resBorrowActivate he0 he1 (hle.lftDead hd)
  case sResBorrowRight => intros; rename_i he0 he1 _ _ _; exact .resBorrowRight he0 he1
  case sResLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G hle
    exact .resLoan he0 he1 (hle.lftLe hα) (hle.lftLe hβ) hp (ihc Γ' G hle) (ihf Γ' G hle)
  case sResLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G hle
    exact .resLoanActivate he0 he1 (hle.lftDead hd) hpc hcf
  case sResLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G hle
    exact .resLoanDeadRight he0 he1 (hle.lftDead hd) hpc hcf
  case sBox => intros; rename_i he0 he1 _ ih Γ' G hle; exact .box he0 he1 (ih Γ' G hle)
  case sTuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G hle
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G hle)
  case sBot => intros; rename_i he0 he1 hc _ _ _; exact .bot he0 he1 hc
  case sMutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G hle
    exact .mutLoanDeadLeft he0 he1 (hle.lftDead hd) (ih Γ' G hle)
  case sShrLoanLeft =>
    intros; rename_i he0 he1 _ ih Γ' G hle; exact .shrLoanLeft he0 he1 (ih Γ' G hle)
  case sMutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G hle
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G (hle.kill α))
  case sShrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G hle; exact .shrLoanRight he0 he1 (ih Γ' G hle)
  case sAdt =>
    intros; rename_i he0 he1 hd hlenα hlft hlenτ _ ih Γ' G hle
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hle (hlft i hi))
      (fun j hj => ih j hj Γ' G hle)
  case sCons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G hle
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G hle)
  case sConsAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G hle
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G hle)
  case sAdtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G hle
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G hle)
  case sFnPtr =>
    intro Γ Γ₁ v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret _ _
      Γ' G hle
    exact .fnPtr hv₀ hv₁ (BC.SharedSubtype.mono (hle.trans (BC.Ctx.Le.flat Γ'.toLftCtx G))
      (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret))
  case sSymbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G hle; exact .symbolicSubtype he0 he1 (ih Γ' G hle)
  case sIfThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G hle
    exact .ifThenElse he0 he1 (ih₀ Γ' G hle) (ih₁ Γ' G hle)
  case sCovariant => intros; rename_i _ ih Γ' G hle; exact .covariant (ih Γ' G hle)
  case sContravariant => intros; rename_i _ ih Γ' G hle; exact .contravariant (ih Γ' G hle)
  case sInvariant =>
    intros; rename_i _ _ ih ih' Γ' G hle; exact .invariant (ih Γ' G hle) (ih' Γ' G hle)
  case refl => intros; rename_i heq _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G hle; exact .transRule (ih₀ Γ' G hle) (ih₁ Γ' G hle)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i α _ _ _ _ _ he0 he1 hl _ _ ihp ihc Γ' G hle
    exact .mutBorrow he0 he1 (hle.lftLe hl) (ihp Γ' G hle)
      ((ihc Γ' G hle).retarget_alpha ((AlphaRetargetIn.refl _ _).filterLe hle α))
  case shrBorrow =>
    intros; rename_i he0 he1 hl _ ih Γ' G hle
    exact .shrBorrow he0 he1 (hle.lftLe hl) (ih Γ' G hle)
  case mutLoan =>
    intros; rename_i he0 he1 hl _ ih Γ' G hle
    exact .mutLoan he0 he1 (hle.lftLe hl) (ih Γ' G hle)
  case shrLoan =>
    intros; rename_i he0 he1 hl _ ih Γ' G hle
    exact .shrLoan he0 he1 (hle.lftLe hl) (ih Γ' G hle)
  case resBorrow =>
    intros; rename_i β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf Γ' G hle
    exact .resBorrow he0 he1 (hle.lftLe hα) (hle.lftLe hβ)
      ((ihp Γ' G hle).retarget_alpha ((AlphaRetargetIn.refl _ _).filterLe hle β))
      (ihf Γ' G hle)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G hle; exact .resBorrowActivate he0 he1 (hle.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G hle
    exact .resLoan he0 he1 (hle.lftLe hα) (hle.lftLe hβ) (ihp Γ' G hle)
      ((ihc Γ' G hle).retarget_alpha ((AlphaRetargetIn.refl _ _).filterLe hle α))
      (ihf Γ' G hle)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf Γ' G hle
    exact .resLoanActivate he0 he1 (hle.lftDead hd) hcf (ihf Γ' G hle)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G hle
    exact .resLoanDeadRight he0 he1 (hle.lftDead hd) hpc hcf
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hl _ ih Γ' G hle
    exact .shrLoanSubsumed he0 he1 hmem (hle.lftLe hl) (ih Γ' G hle)
  case box => intros; rename_i he0 he1 _ ih Γ' G hle; exact .box he0 he1 (ih Γ' G hle)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G hle
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G hle)
  case bot =>
    intros; rename_i he0 he1 _ hc ihf Γ' G hle
    exact .bot he0 he1 (ihf Γ' G hle) hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G hle
    exact .mutLoanDeadLeft he0 he1 (hle.lftDead hd) (ih Γ' G hle)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G hle
    exact .shrLoanDeadLeft he0 he1 (hle.lftDead hd) (ih Γ' G hle)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' G hle
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G (hle.kill α)) (ihf Γ' G hle)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih Γ' G hle; exact .mutLoanSame he0 he1 (ih Γ' G hle)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G hle; exact .shrLoanRight he0 he1 (ih Γ' G hle)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlft hlenτ _ ih Γ' G hle
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hle (hlft i hi))
      (fun j hj => ih j hj Γ' G hle)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G hle
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G hle)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G hle
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G hle)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G hle
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G hle)
  case fnPtr =>
    intro Γ Γ₁ Α v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret _ _
      Γ' G hle
    exact .fnPtr hv₀ hv₁ (BC.Subtype.mono (hle.trans (BC.Ctx.Le.flat Γ'.toLftCtx G))
      (.fnPtr hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat hargs hret))
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G hle; exact .symbolicSubtype he0 he1 (ih Γ' G hle)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G hle
    exact .ifThenElse he0 he1 (ih₀ Γ' G hle) (ih₁ Γ' G hle)
  case covariant => intros; rename_i _ ih Γ' G hle; exact .covariant (ih Γ' G hle)
  case contravariant => intros; rename_i _ ih Γ' G hle; exact .contravariant (ih Γ' G hle)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G hle; exact .invariant (ih Γ' G hle) (ih' Γ' G hle)
  case fVar => intros; rename_i hv hc _ _ _; exact .var hv hc
  case fBox => intros; rename_i hv _ ih Γ' G hle; exact .box hv (ih Γ' G hle)
  case fTuple =>
    intros; rename_i hv _ ih Γ' G hle; exact .tuple hv (fun i hi => ih i hi Γ' G hle)
  case fLit => intros; rename_i hv _ _ _; exact .lit hv
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc Γ' G hle
    exact .mutBorrow hv (ihs (Γ'.kill β) G (hle.kill β)) (ihc Γ' G hle)
  case fShrBorrow => intros; rename_i hv _ _ _; exact .shrBorrow hv
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Γ' G hle
    exact .mutLoan hv (ih Γ' G hle) (hallow.imp_right hle.lftDead)
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Γ' G hle
    refine .shrLoan hv (ih Γ' G hle) (hallow.imp_right ?_)
    rintro (hdead | ⟨γ, hγ, hl⟩)
    · exact Or.inl (hle.lftDead hdead)
    · exact Or.inr ⟨γ, hγ, hle.lftLe hl⟩
  case fResBorrow => intros; rename_i hv _ ih Γ' G hle; exact .resBorrow hv (ih Γ' G hle)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Γ' G hle
    exact .resLoan hv (ihc Γ' G hle) (ihf Γ' G hle)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft _ ih Γ' G hle
    exact .adt hv hd hlenα hlenτ (hlft.mono hle) (fun j hj hf => ih j hj hf Γ' G hle)
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G hle
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' G hle)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G hle
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Γ' G hle)
  case fBot => intros; rename_i hv _ _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _ _; exact .fnPtr hv
  case fSymbolic => intros; rename_i hv _ _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Γ' G hle
    exact .ifThenElse hv (ih₀ Γ' G hle) (ih₁ Γ' G hle)
/-- **`K ⊢ ≤&` ⇒ `⊢_G ≤&`** in every `Γ` weaker than `K`. -/
theorem SharedSubtypeMixed.of_bc_le {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC K τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ G τ τ' :=
  ofBCBlock.1 h Γ G hK

/-- **`Γ ⊢ ≤&` ⇒ `⊢_G ≤&`.** -/
theorem SharedSubtypeMixed.of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ.toLftCtx τ τ') : SharedSubtypeMixed D Δ Γ G τ τ' :=
  SharedSubtypeMixed.of_bc_le h (BC.Ctx.Le.refl _)

/-- **`K ⊢ ≤` ⇒ `⊢_G ≤`** in every `Γ` weaker than `K`. -/
theorem SubtypeMixed.of_bc_le {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC K Α τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SubtypeMixed D Δ Γ G Α τ τ' :=
  ofBCBlock.2.1 h Γ G hK

/-- **`Γ ⊢ ≤` ⇒ `⊢_G ≤`.** -/
theorem SubtypeMixed.of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ.toLftCtx Α τ τ') : SubtypeMixed D Δ Γ G Α τ τ' :=
  SubtypeMixed.of_bc_le h (BC.Ctx.Le.refl _)

/-- **`K ⊢ ≤ ⊥` ⇒ `⊢_G ≤ ⊥`** in every `Γ` weaker than `K`. -/
theorem ForgettableMixed.of_bc_le {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC K Α inside τ) (hK : BC.Ctx.Le K Γ.toLftCtx) :
    ForgettableMixed D Δ Γ G Α inside τ :=
  ofBCBlock.2.2 h Γ G hK

/-- **`Γ ⊢ ≤ ⊥` ⇒ `⊢_G ≤ ⊥`.** -/
theorem ForgettableMixed.of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC Γ.toLftCtx Α inside τ) : ForgettableMixed D Δ Γ G Α inside τ :=
  ForgettableMixed.of_bc_le h (BC.Ctx.Le.refl _)

/-! ### `≤ ⇒ ≤&` -/

/-- Killing a lifetime of `Γ` preserves `⊢_G ≤&`. -/
theorem SharedSubtypeMixed.kill_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (α : Option BC.Lifetime)
    (h : SharedSubtypeMixed D Δ Γ G τ τ') : SharedSubtypeMixed D Δ (Γ.kill α) G τ τ' :=
  h.mono (BC.Ctx.Le.kill_self _ α) ((BC.Ctx.Le.kill_self _ α).killSet G)

/-- **As in BC, the mixed subtyping of a (recursively) well-formed source implies its mixed
    shared subtyping**, at the same `G`. -/
theorem SubtypeMixed.toSharedRec {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ.toBC)
    (hc : v₀.Closed := by lcv_close) :
    SharedSubtypeMixed D Δ Γ G v₀ v₁ := by
  have h₁ : v₁.WellFormedL D Δ.toBC := (h.toKill.wellFormedL_iff hD hc).mp h₀
  have hc₁ : v₁.Closed := (h.toKill.closed_iff hD).mp hc
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      v₀.WellFormedL D Δ.toBC → v₁.WellFormedL D Δ.toBC → SharedSubtypeMixed D Δ Γ G v₀ v₁)
    (motive_2 := fun Γ G p τ τ' _ => τ.Closed → τ'.Closed →
      τ.WellFormedL D Δ.toBC → τ'.WellFormedL D Δ.toBC → SharedSubtypeMixedV D Δ Γ G p τ τ')
    (motive_3 := fun _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ h hc hc₁ h₀ h₁
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ _ ih _ _ _ _
    exact .symbolicSubtype he₀ he₁ (ih (by lcv_close) (by lcv_close) (by simp) (by simp))
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.ifThenElse_iff] at hw₀ hw₁
    exact .ifThenElse rfl rfl (ih₀ (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ih₁ (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.resLoan_iff] at hw₀ hw₁
    exact .resLoan rfl rfl hα hβ (hp.toKill.toCompatRec hD hw₁.2.2.1).symm
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2.2.1 hw₁.2.2.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
    exact .resBorrow rfl rfl hα hβ (ihp (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₁.2.2 hw₀.2.2)
  case resLoanActivate =>
    intros; rename_i he₀ he₁ hd hcf _ _ _ _ hw _
    subst he₀
    exact .resLoanActivate rfl he₁ hd (BC.Value.WellFormedL.resLoan_iff.mp hw).1 hcf
  case resBorrowActivate =>
    intros; rename_i he₀ he₁ hd _ _ _ _; exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
    intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _; exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight => intros; rename_i he₀ he₁ _ _ _ _; exact .resBorrowRight he₀ he₁
  case refl => intros; rename_i he₀ _ _ _ _; subst he₀; exact .refl rfl
  case transRule =>
    intro _ _ _ _ _ _ hs₀ _ ih₀ ih₁ hc₀ hc₂ hw₀ hw₂
    have hwm := (hs₀.toKill.wellFormedL_iff hD hc₀).mp hw₀
    have hcm := (hs₀.toKill.closed_iff hD).mp hc₀
    exact .transRule (ih₀ hc₀ hcm hw₀ hwm) (ih₁ hcm hc₂ hwm hw₂)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
    exact .mutBorrow rfl rfl hle (ihp (by lcv_close) (by lcv_close) hw₁.2.1 hw₀.2.1)
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
    intros; rename_i he0 he1 hle hss _ _ _ _; exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₀ hw₁
    exact .mutLoan rfl rfl hle (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoan =>
    intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀ hw₁
    exact .shrLoan rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 _ _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case box =>
    intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.box_iff] at hw₀ hw₁
    exact .box rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.tuple_iff] at hw₀ hw₁
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi (by lcv_close) (by lcv_close) (hw₀ _ (List.getElem_mem hi))
        (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
    intros; rename_i he0 he1 _ hcompat _ _ _ _ _; exact .bot he0 he1 hcompat.symm
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hdead _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₀
    exact .mutLoanDeadLeft rfl rfl hdead (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanRight =>
    intros; rename_i he0 he1 _ _ ih _ _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₁
    exact .mutLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₁
    exact .mutLoanRight rfl rfl
      (SharedSubtypeMixed.kill_mono _ (ih (by lcv_close) (by lcv_close) hw₀ hw₁))
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₁
    exact .shrLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.adt_iff] at hw₀ hw₁
    exact .adt rfl rfl hd hlenα hlenτ hlft
      (fun j hj => ih j hj (by lcv_close) (by lcv_close) (hw₀.2 _ (List.getElem_mem hj))
        (hw₁.2 _ (List.getElem_mem (by omega))))
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.cons_iff] at hw₀ hw₁
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1; subst hfields
    rw [BC.Value.WellFormedL.cons_iff] at hw₀
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1; subst hf
    rw [BC.Value.WellFormedL.cons_iff] at hw₁
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close)
        (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case fnPtr =>
    intros; rename_i he0 he1 hfn hc₀ _ hw₀ _
    exact .fnPtr he0 he1 (hfn.toSharedRec hD hw₀ hc₀)
  case covariant =>
    intros; rename_i _ ih _ _ hw₀ hw₁; exact .covariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case contravariant =>
    intros; rename_i _ ih _ _ hw₀ hw₁
    exact .contravariant (ih (by lcv_close) (by lcv_close) hw₁ hw₀)
  case invariant =>
    intros; rename_i _ _ ih ih' _ _ hw₀ hw₁
    exact .invariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
      (ih' (by lcv_close) (by lcv_close) hw₁ hw₀)
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- `SubtypeMixed.toSharedRec` from a well-formed source. -/
theorem SubtypeMixed.toShared {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α v₀ v₁) (h₀ : v₀.WellFormed D Δ.toBC) :
    SharedSubtypeMixed D Δ Γ G v₀ v₁ :=
  h.toSharedRec hD h₀.toL (h₀.closed v₀)

/-! ### Function-pointer types -/

/-- BC's `≤&` in `kill(Γ, G)` between two function-pointer types is `⊢_G ≤&` (their binder
    counts agree, by F-open). -/
theorem SharedSubtypeMixed.of_kill_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} {n n' : Nat}
    {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τr τr' : BC.Value}
    (hτ : τ = .fnPtr n C τs τr) (hτ' : τ' = .fnPtr n' C' τs' τr')
    (h : BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G) τ τ') :
    SharedSubtypeMixed D Δ Γ G τ τ' := by
  subst hτ hτ'
  rcases h.fnPtr_open_at with heq | ⟨hn, _⟩
  · exact .refl heq
  · subst hn; exact .fnPtr rfl rfl h

/-- BC's `≤` in `kill(Γ, G)` between two function-pointer types is `⊢_G ≤`. -/
theorem SubtypeMixed.of_kill_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value} {n n' : Nat}
    {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τr τr' : BC.Value}
    (hτ : τ = .fnPtr n C τs τr) (hτ' : τ' = .fnPtr n' C' τs' τr')
    (h : BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G) Α τ τ') :
    SubtypeMixed D Δ Γ G Α τ τ' := by
  subst hτ hτ'
  rcases h.fnPtr_open_at with heq | ⟨hn, _⟩
  · exact .refl heq
  · subst hn; exact .fnPtr rfl rfl h

/-! ### Consequences independent of the lifetime context (through `kill(Γ, G)`) -/

theorem SubtypeMixed.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α v₀ v₁) : v₀.shape = v₁.shape :=
  BC.Subtype.toShape h.toKill

theorem SubtypeMixed.toCompatRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G Α v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ.toBC) (hc : v₀.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec hD h₀ hc

theorem SubtypeMixed.toCompat {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G Α v₀ v₁)
    (h₀ : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompat hD h₀

theorem SubtypeMixed.wellFormedL_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G Α v₀ v₁)
    (hc : v₀.Closed := by lcv_close) : v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.toKill.wellFormedL_iff hD hc

theorem SubtypeMixed.closed_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G Α v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.toKill.closed_iff hD

theorem SubtypeMixed.wf_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.wf_compat hD hw

theorem SubtypeMixed.wf_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : v₁.WellFormed D Δ.toBC :=
  h.toKill.wf_fwd hD hw

theorem SubtypeMixed.wf_bwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α v₀ v₁) (hD : D.WellFormed) (hw : v₁.WellFormed D Δ.toBC) : v₀.WellFormed D Δ.toBC :=
  h.toKill.wf_bwd hD hw

theorem SharedSubtypeMixed.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G v₀ v₁) : v₀.shape = v₁.shape :=
  BC.SharedSubtype.toShape h.toKill

theorem SharedSubtypeMixed.toCompatRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ.toBC) (hc : v₀.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec hD h₀ hc

theorem SharedSubtypeMixed.toCompat {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G v₀ v₁)
    (h₀ : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompat hD h₀

theorem SharedSubtypeMixed.wellFormedL_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G v₀ v₁)
    (hc : v₀.Closed := by lcv_close) : v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.toKill.wellFormedL_iff hD hc

theorem SharedSubtypeMixed.closed_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.toKill.closed_iff hD

theorem SharedSubtypeMixed.wf_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : BC.Compat D v₀ v₁ :=
  h.toKill.wf_compat hD hw

theorem SharedSubtypeMixed.wf_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G v₀ v₁) (hD : D.WellFormed) (hw : v₀.WellFormed D Δ.toBC) : v₁.WellFormed D Δ.toBC :=
  h.toKill.wf_fwd hD hw

theorem SharedSubtypeMixed.wf_bwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G v₀ v₁) (hD : D.WellFormed) (hw : v₁.WellFormed D Δ.toBC) : v₀.WellFormed D Δ.toBC :=
  h.toKill.wf_bwd hD hw

theorem SubtypeMixed.toCompatRec_target {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {v₀ v₁ : BC.Value} (h : SubtypeMixed D Δ Γ G Α v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ.toBC) (hc : v₁.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec_target hD h₁ hc

theorem SharedSubtypeMixed.toCompatRec_target {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {v₀ v₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ.toBC) (hc : v₁.Closed := by lcv_close) : BC.Compat D v₀ v₁ :=
  h.toKill.toCompatRec_target hD h₁ hc

/-- **Changing the enclosing shared-loan set of `⊢_G ≤`** (as `BC.Subtype.change_alpha`). -/
theorem SubtypeMixed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α τ τ')
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ.toLftCtx β) :
    SubtypeMixed D Δ Γ G Α' τ τ' :=
  h.retarget_alpha fun β hβ => (hΑ β hβ).elim (fun hm => Or.inr ⟨β, hm, LftLe.refl rfl⟩) Or.inl

end BorrowCheck.LLBCA

end
