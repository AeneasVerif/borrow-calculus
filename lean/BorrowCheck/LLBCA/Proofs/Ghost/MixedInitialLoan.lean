/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedInitialLoan — initial loan paths along the mixed shared
  subtyping: the mixed port of `Typing/InitialLoanPath.lean`'s `FutureObservation` and
  `LiveInitialLoan` analyses (`InitialLoanPath.project_observationRec`,
  `SharedSubtype.resLoan_initial_projectionPol`, `resLoan_initial_lensRecPol`,
  `resLoan_initial_casesRecPol`, `resLoan_future_lensRec`), over `SharedSubtypeMixed`. The lifetime
  premises are read in the skeleton `Γ`, the type comparisons are mixed at the same `G`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedBorrowCurrent

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed)

private def FutureObservationM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (future : Value) : Value → Prop
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ.toLftCtx a) ∧ FutureObservationM D Δ Γ G ε future c
  | .shrLoan α c => LftVar.Closed α ∧ FutureObservationM D Δ Γ G ε future c
  | .resLoan α _ _ β f =>
      LftVar.Closed α ∧ (∃ b, β = LftVar.ofOpt b ∧ LftDead Γ.toLftCtx b) ∧
        FutureObservationM D Δ Γ G ε future f
  | source@(.mutBorrow α _ _) | source@(.shrBorrow α _) =>
      (∃ a, α = LftVar.ofOpt a ∧ ¬ LftDead Γ.toLftCtx a) ∧
        SharedSubtypeMixed D Δ Γ G ε source future
  | source@(.resBorrow α _ β _) =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ.toLftCtx a) ∧
        (∃ b, β = LftVar.ofOpt b ∧ ¬ LftDead Γ.toLftCtx b) ∧
        SharedSubtypeMixed D Δ Γ G ε source future
  | source@(.box _) | source@(.tuple _) | source@(.adt ..) | source@(.cons ..) =>
      SharedSubtypeMixed D Δ Γ G ε source future
  | _ => False

private theorem FutureObservationM.backward
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {source target future : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (ho : FutureObservationM D Δ Γ G ε future target) :
    FutureObservationM D Δ Γ G ε future source := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε source target _ => 
      FutureObservationM D Δ Γ G ε future target → FutureObservationM D Δ Γ G ε future source)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h ho
  case refl =>
      intros; rename_i he ho
      subst he; exact ho
  case transRule =>
      intros; rename_i ih₀ ih₁ ho
      exact ih₀ (ih₁ ho)
  case literalValue =>
      intros; rename_i hs ht ho
      subst ht
      simp only [Literal.Val.toType, FutureObservationM] at ho
  case symbolicElim | symbolicSubtype | ifThenElse | bot | fnPtr | fnPtrPos | fnPtrLink
      | fnPtrNegKill | fnPtrNegLocal =>
      intros; rename_i ho; subst_vars
      exact ho.elim
  case mutLoan =>
      intros; rename_i hs ht hl hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl),
        ih ho.2⟩
  case shrLoan =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.closed_monadLift _, ih ho.2⟩
  case resLoan =>
      intros; rename_i hs ht hα hβ hp hc hf ihc ihf ho
      subst hs; subst ht
      exact ⟨LftVar.closed_monadLift _,
        LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.2.1).leDead hβ),
        ihf ho.2.2⟩
  case resLoanActivate =>
      intros; rename_i hs ht hd hp hf ho
      subst hs; subst ht
      exact ⟨LftVar.closed_monadLift _, ho⟩
  case resLoanDeadRight =>
      intros; rename_i hs ht hd hp hf ho
      subst hs; subst ht
      exact ho.2
  case mutLoanDeadLeft =>
      intros; rename_i hs ht hd hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  case shrLoanLeft =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.closed_monadLift _, ih ho⟩
  case mutLoanRight =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      rw [LLBCA.LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  case shrLoanRight =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      exact ih ho.2
  case mutBorrow =>
      intros; rename_i hs ht hl hc hi _ _ ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr
          (fun hd => LftVar.exists_monadLift_iff.mp ho.1 (hd.leDead hl)),
        .transRule (.mutBorrow rfl rfl hl hc hi) ho.2⟩
  case shrBorrow =>
      intros; rename_i hs ht hl hi _ ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr
          (fun hd => LftVar.exists_monadLift_iff.mp ho.1 (hd.leDead hl)),
        .transRule (.shrBorrow rfl rfl hl hi) ho.2⟩
  case resBorrow =>
      intros; rename_i hs ht hα hβ hp hf _ _ ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.1).leDead hα),
        LftVar.exists_monadLift_iff.mpr
          (fun hd => LftVar.exists_monadLift_iff.mp ho.2.1 (hd.leDead hβ)),
        .transRule (.resBorrow rfl rfl hα hβ hp hf) ho.2.2⟩
  case resBorrowActivate =>
      intros; rename_i hs ht hd ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr hd, ho.1,
        .transRule (.resBorrowActivate rfl rfl hd) ho.2⟩
  case resBorrowRight =>
      intros; rename_i hs ht ho
      subst hs; subst ht
      exact ⟨ho.2.1, .transRule (.resBorrowRight rfl rfl) ho.2.2⟩
  case box =>
      intros; rename_i hs ht hi _ ho
      subst hs; subst ht
      exact .transRule (.box rfl rfl hi) ho
  case tuple =>
      intros; rename_i hs ht hn hi _ ho
      subst hs; subst ht
      exact .transRule (.tuple rfl rfl hn hi) ho
  case adt =>
      intros; rename_i hs ht hT hlenα hlenτ hα hτ hg _ ho
      subst hs; subst ht
      exact .transRule (.adt rfl rfl hT hlenα hlenτ hα hτ hg) ho
  case cons =>
      intros; rename_i hs ht hlenτ hτ hlenf hf _ ho
      subst hs; subst ht
      exact .transRule (.cons rfl rfl hlenτ hτ hlenf hf) ho
  case consAdt =>
      intros; rename_i hs ht hT hα hlenτ hτ hn hfields hlenf hf _ ho
      subst hs; subst ht
      exact .transRule (.consAdt rfl rfl hT hα hlenτ hτ hn hfields hlenf hf) ho
  case adtStruct =>
      intros; rename_i hs ht hT hα hone hlenτ hτ hfields hlenf hf _ ho
      subst hs; subst ht
      exact .transRule (.adtStruct rfl rfl hT hα hone hlenτ hτ hfields hlenf hf) ho
  case covariant | contravariant | invariant => intros; trivial

private theorem FutureObservationM.toShared
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {source target : Value}
    (h : FutureObservationM D Δ Γ G ε target source) (hw : source.WellFormedL D Δ.toBC) :
    SharedSubtypeMixed D Δ Γ G ε source target := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutLoanDeadLeft rfl rfl hd
        (FutureObservationM.toShared h.2 (Value.WellFormedL.mutLoan_iff.mp hw))
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrLoanLeft rfl rfl
        (FutureObservationM.toShared (source := c) h.2 (Value.WellFormedL.shrLoan_iff.mp hw))
  | resLoan α p c β f =>
      have hh := Value.WellFormedL.resLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      obtain ⟨b, rfl, hd⟩ := h.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      apply SharedSubtypeMixed.transRule
        (.resLoan (α' := none) (β' := b) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)
          (.refl rfl) (.refl rfl))
      exact .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl hd (FutureObservationM.toShared h.2.2 hh.2.2.2.2))
  | mutBorrow | shrBorrow => exact h.2
  | resBorrow => exact h.2.2
  | box | tuple | adt | cons => exact h
  | lit | var | bot | fnPtr => exact h.elim
termination_by sizeOf source

private theorem FutureObservationM.along
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {source projected target : Value}
    (hp : InitialLoanPath Γ.toLftCtx source projected)
    (h : FutureObservationM D Δ Γ G ε target source) :
    FutureObservationM D Δ Γ G ε target projected := by
  induction hp with
  | refl he => subst he; exact h
  | mutLoan he hd hi ih => subst he; exact ih h.2
  | shrLoan he hi ih => subst he; exact ih h.2
  | resLoan he hd hi ih => subst he; exact ih h.2.2

/-- `InitialLoanPath.project_observationRec` under `⊢_G ≤ˢ`. -/
theorem InitialLoanPath.project_observationM
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {source projected target : Value}
    (hp : InitialLoanPath Γ.toLftCtx source projected) (hw : source.WellFormedL D Δ.toBC)
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (hl : target.AllValidLifetimes Γ.toLftCtx)
    (ho : match target with
      | .box _ | .tuple _ | .adt .. | .cons .. | .mutBorrow (some _) _ _
      | .shrBorrow (some _) _ => True
      | _ => False) :
    SharedSubtypeMixed D Δ Γ G ε projected target := by
  have ht : FutureObservationM D Δ Γ G ε target target := by
    cases target with
    | symbolic | ifThenElse => cases ho
    | box | tuple | adt | cons => exact .refl rfl
    | mutBorrow α p c =>
        obtain ⟨a, rfl, ha⟩ := (Value.AllValidLifetimes_mutBorrow.mp hl).1
        cases a with
        | none => cases ho
        | some a => exact ⟨⟨some a, rfl, fun hd => hd.not_live ha⟩, .refl rfl⟩
    | shrBorrow α c =>
        obtain ⟨a, rfl, ha⟩ := (Value.AllValidLifetimes_shrBorrow.mp hl).1
        cases a with
        | none => cases ho
        | some a => exact ⟨⟨some a, rfl, fun hd => hd.not_live ha⟩, .refl rfl⟩
    | lit | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr => cases ho
  exact (FutureObservationM.along hp (FutureObservationM.backward h ht)).toShared
    (hp.wellFormedL hw)

private def LiveInitialLoanM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (observer : Lifetime) (promise current future : Value) : Value → Prop
  | .resLoan α p c β f =>
      ∃ a b, α = LftVar.ofOpt a ∧ β = LftVar.ofOpt b ∧
        ((¬ LftDead Γ.toLftCtx a ∧ LftGe Γ.toLftCtx a (some observer) ∧ LftDead Γ.toLftCtx b ∧
          Compat D p promise ∧ SharedSubtypeMixed D Δ Γ G ε c current ∧
          SharedSubtypeMixed D Δ Γ G ε f future) ∨
        (LftDead Γ.toLftCtx b ∧ LiveInitialLoanM D Δ Γ G ε observer promise current future f))
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ.toLftCtx a) ∧
        LiveInitialLoanM D Δ Γ G ε observer promise current future c
  | .shrLoan α c =>
      LftVar.Closed α ∧ LiveInitialLoanM D Δ Γ G ε observer promise current future c
  | _ => False

private theorem LiveInitialLoanM.backward
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime} {promise current future source target : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (ho : LiveInitialLoanM D Δ Γ G ε observer promise current future target) :
    LiveInitialLoanM D Δ Γ G ε observer promise current future source := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε source target _ => 
      LiveInitialLoanM D Δ Γ G ε observer promise current future target →
        LiveInitialLoanM D Δ Γ G ε observer promise current future source)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h ho
  case refl =>
      intros; rename_i he ho
      subst he; exact ho
  case transRule =>
      intros; rename_i ih₀ ih₁ ho
      exact ih₀ (ih₁ ho)
  case literalValue =>
      intros; rename_i hs ht ho
      subst ht
      simp only [Literal.Val.toType, LiveInitialLoanM] at ho
  case resLoan =>
      intros; rename_i hs ht hα hβ hp hc hf ihc ihf ho
      subst hs; subst ht
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          ho.2.2.1.leDead hβ, hp.trans ho.2.2.2.1,
          .transRule hc ho.2.2.2.2.1, .transRule hf ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  case resLoanActivate =>
      intros; rename_i hs ht hd hp hf ho
      subst hs; subst ht
      exact ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
        .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  case resLoanDeadRight =>
      intros; rename_i hs ht hd hp hf ho
      subst hs; subst ht
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      rcases ho with ho | ho
      · exact (ho.1 hd).elim
      · exact ⟨LftVar.exists_monadLift_iff.mpr ho.1, ho.2⟩
  case mutLoan =>
      intros; rename_i hs ht hl hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl),
        ih ho.2⟩
  case shrLoan =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.closed_monadLift _, ih ho.2⟩
  case mutLoanDeadLeft =>
      intros; rename_i hs ht hd hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  case shrLoanLeft =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      exact ⟨LftVar.closed_monadLift _, ih ho⟩
  case mutLoanRight =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      rw [LLBCA.LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  case shrLoanRight =>
      intros; rename_i hs ht hi ih ho
      subst hs; subst ht
      exact ih ho.2
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple
      | adt | cons | consAdt | adtStruct | bot | fnPtr | fnPtrPos | fnPtrLink | fnPtrNegKill
      | fnPtrNegLocal | symbolicElim | symbolicSubtype | ifThenElse =>
      intros; rename_i ho; subst_vars
      exact ho.elim
  case covariant | contravariant | invariant => intros; trivial

private theorem LiveInitialLoanM.extract
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime} {promise current future source : Value}
    (h : LiveInitialLoanM D Δ Γ G ε observer promise current future source) :
    ∃ (α : Option Lifetime) (p c : Value) (β : Option Lifetime) (f : Value),
      InitialLoanPath Γ.toLftCtx source (.resLoan α p c β f) ∧
      LftGe Γ.toLftCtx α (some observer) ∧ LftDead Γ.toLftCtx β ∧ Compat D p promise ∧
      SharedSubtypeMixed D Δ Γ G ε c current ∧ SharedSubtypeMixed D Δ Γ G ε f future := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | resLoan α p c β f =>
      obtain ⟨a, b, rfl, rfl, h⟩ := h
      rcases h with h | ⟨hd, h⟩
      · exact ⟨a, p, c, b, f, .refl (by simp only [LftVar.monadLift_eq_ofOpt]), h.2⟩
      · obtain ⟨a', p', c', b', f', hp, hrest⟩ := LiveInitialLoanM.extract h
        exact ⟨a', p', c', b', f',
          .resLoan (α := a) (β := b) (p := p) (current := c)
            (by simp only [LftVar.monadLift_eq_ofOpt]) hd hp, hrest⟩
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      obtain ⟨a', p, c', b, f, hp, hrest⟩ := LiveInitialLoanM.extract h.2
      exact ⟨a', p, c', b, f,
        .mutLoan (α := a) (by simp only [LftVar.monadLift_eq_ofOpt]) hd hp, hrest⟩
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      obtain ⟨a', p, c', b, f, hp, hrest⟩ := LiveInitialLoanM.extract (source := c) h.2
      exact ⟨a', p, c', b, f,
        .shrLoan (α := a) (by simp only [LftVar.monadLift_eq_ofOpt]) hp, hrest⟩
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      exact h.elim
termination_by sizeOf source

private theorem LiveInitialLoanM.toSharedRec
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime} {promise current future source : Value}
    (h : LiveInitialLoanM D Δ Γ G ε observer promise current future source)
    (hw : source.WellFormedL D Δ.toBC)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    SharedSubtypeMixed D Δ Γ G ε source (.resLoan (some observer) promise current none future) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | resLoan α p c β f =>
      obtain ⟨a, b, rfl, rfl, h⟩ := h
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hw ⊢
      rcases h with h | ⟨hd, h⟩
      · exact .resLoan (α' := some observer) (β' := none) rfl rfl h.2.1 (.deadLe h.2.2.1)
          h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      · exact .transRule
          (SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) ((InitialLoanPath.resLoan rfl hd (.refl rfl)).toSharedRec hw))
          (LiveInitialLoanM.toSharedRec h (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 hεp)
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      rw [← LftVar.monadLift_eq_ofOpt a] at hw ⊢
      exact .mutLoanDeadLeft rfl rfl hd
        (LiveInitialLoanM.toSharedRec h.2 (Value.WellFormedL.mutLoan_iff.mp hw) hεp)
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      rw [← LftVar.monadLift_eq_ofOpt a] at hw ⊢
      exact .shrLoanLeft rfl rfl
        (LiveInitialLoanM.toSharedRec (source := c) h.2 (Value.WellFormedL.shrLoan_iff.mp hw) hεp)
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      exact h.elim
termination_by sizeOf source

/-- `SharedSubtype.resLoan_initial_projectionPol` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_initial_projectionPol
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime} {promise current future source : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε source
      (.resLoan (some observer) promise current none future))
    (hl : LftLive Γ.toLftCtx observer) :
    ∃ (α : Option Lifetime) (p c : Value) (β : Option Lifetime) (f : Value),
      InitialLoanPath Γ.toLftCtx source (.resLoan α p c β f) ∧
      LftGe Γ.toLftCtx α (some observer) ∧ LftDead Γ.toLftCtx β ∧ Compat D p promise ∧
      SharedSubtypeMixed D Δ Γ G ε c current ∧ SharedSubtypeMixed D Δ Γ G ε f future :=
  LiveInitialLoanM.extract (LiveInitialLoanM.backward h ⟨some observer, none, rfl, rfl,
    .inl ⟨fun hd => hd.not_live hl, .refl rfl, .empty, .refl rfl, .refl rfl, .refl rfl⟩⟩)

/-- `SharedSubtype.resLoan_initial_lensRecPol` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_initial_lensRecPol
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime} {promise current future source : Value}
    (hw : source.WellFormedL D Δ.toBC) (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε source
      (.resLoan (some observer) promise current none future))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ f, InitialLoanPath Γ.toLftCtx source f ∧ SharedSubtypeMixed D Δ Γ G ε f future ∧
      ∀ f', SharedSubtypeMixed D Δ Γ G ε f f' →
        SharedSubtypeMixed D Δ Γ G ε source (.resLoan (some observer) promise current none f') := by
  obtain ⟨α, p, c, β, f, hp, hα, hβ, hpromise, hcurrent, hfuture⟩ :=
    h.resLoan_initial_projectionPol hl
  exact ⟨f, hp.trans (.resLoan rfl hβ (.refl rfl)), hfuture,
    fun f' hf => .transRule (SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) (hp.toSharedRec hw))
      (.resLoan (α' := some observer) (β' := none) rfl rfl hα (.deadLe hβ) hpromise hcurrent
        hf)⟩

/-- `SharedSubtype.resLoan_initial_casesRecPol` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_initial_casesRecPol
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime}
    {α β : Option Lifetime} {p c f promise current future : Value}
    (hw : (Value.resLoan α p c β f).WellFormedL D Δ.toBC) (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan α p c β f)
      (.resLoan (some observer) promise current none future))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    (LftDead Γ.toLftCtx β ∧ LftGe Γ.toLftCtx α (some observer) ∧ Compat D p promise ∧
      SharedSubtypeMixed D Δ Γ G ε c current ∧ SharedSubtypeMixed D Δ Γ G ε f future) ∨
    (LftDead Γ.toLftCtx β ∧
      SharedSubtypeMixed D Δ Γ G ε f (.resLoan (some observer) promise current none future)) := by
  have ho := LiveInitialLoanM.backward h ⟨some observer, none, rfl, rfl,
    .inl ⟨fun hd => hd.not_live hl, .refl rfl, .empty, .refl rfl, .refl rfl, .refl rfl⟩⟩
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
  rcases ho with ho | ⟨hd, ho⟩
  · exact .inl ⟨ho.2.2.1, ho.2.1, ho.2.2.2⟩
  · exact .inr ⟨hd, ho.toSharedRec (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 hεp⟩

/-- `SharedSubtype.resLoan_future_lensRec` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_future_lensRec
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α : Option LftVar} {promise current future source : Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC)
    (hi : (Value.resLoan α promise current none future).WellFormedV D Δ.toBC)
    (hl : (Value.resLoan α promise current none future).AllValidLifetimes Γ.toLftCtx)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.resLoan α promise current none future))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h)
    (hk : ∀ {x y : Value}, SharedSubtypeMixed D Δ Γ G ε x y →
      SharedSubtypeMixed D Δ Γ G .circ x y := by exact fun h => h) :
    ∃ f, InitialLoanPath Γ.toLftCtx source f ∧ SharedSubtypeMixed D Δ Γ G ε f future ∧
      ∀ f', SharedSubtypeMixed D Δ Γ G ε f' future → SharedSubtypeMixed D Δ Γ G ε f f' →
        SharedSubtypeMixed D Δ Γ G ε source (.resLoan α promise current none f') := by
  rcases α with _ | α | b
  · refine ⟨source, .refl rfl,
      .transRule h (SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) ((InitialLoanPath.resLoan (α := none) (β := none)
        rfl .empty (.refl rfl)).toSharedRec hi.2)), ?_⟩
    intro f' hf hs
    have hh := Value.WellFormedV.resLoan_iff.mp hi
    have hcomp := (hk hf).toCompatRec_target hD hh.2.2.2.2.1.2
    exact .transRule (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs))
      (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
        ((hh.1.symm.trans hh.2.1).trans hcomp.symm))
  · obtain ⟨f, hp, hf, rebuild⟩ :=
      h.resLoan_initial_lensRecPol hw (Value.AllValidLifetimes_resLoan.mp hl).1.toFree? hεp
    exact ⟨f, hp, hf, fun f' _ hh => rebuild f' hh⟩
  · exact (LftVar.LC_nil_iff.mp (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.2.1 b rfl).elim

end BorrowCheck.BC

end
