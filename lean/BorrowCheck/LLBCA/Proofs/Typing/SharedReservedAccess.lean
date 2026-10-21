module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A proof-only root observation. An accessible reserved current retains its
    shared relation and observer bound to the source; all other pointer heads
    are blocked. A pending RB can remain live but has no direct access rule. -/
def SharedReservedRoot (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (G : Finset Lifetime)
    (observe : Bool) (observer : Option Lifetime) (current : BC.Value) : BC.Value → Prop
  | .resLoan α _ c β f =>
      (BC.LftDead Γ (BC.LftVar.toFree? α) ∨
        (observe = true ∧ SharedSubtypeMixed D Δ Γ G .circ current c ∧
          BC.LftLe Γ (BC.LftVar.toFree? α) observer)) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) → SharedReservedRoot D Δ Γ G observe observer current f)
  | .resBorrow α _ β _ =>
      (¬ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨ BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α τ =>
      BC.LftDead Γ (BC.LftVar.toFree? α) → SharedReservedRoot D Δ Γ G observe observer current τ
  | .shrLoan _ τ => SharedReservedRoot D Δ Γ G observe observer current τ
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .bot _ => True
  | _ => False

theorem SharedReservedRoot.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {observe : Bool} {observer : Option Lifetime}
    {ε : Polarity} {current a b : BC.Value} (h : SharedSubtypeMixed D Δ Γ G ε a b)
    (ha : SharedReservedRoot D Δ Γ G observe observer current a) :
    SharedReservedRoot D Δ Γ G observe observer current b := by
  revert ha
  induction h using SharedSubtypeMixed.rec (motive_2 := fun _ _ _ _ _ _ _ => True) with
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ha => ih₁ (ih₀ ha)
  | resLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      refine ⟨?_, fun hd => ihf (ha.2 (BC.LftDead.leDead hd hβ))⟩
      rcases ha.1 with hd | hc₀
      · exact Or.inl (BC.LftDead.leDead hd hα)
      · exact Or.inr ⟨hc₀.1, .transRule hc₀.2.1 (SharedSubtypeMixed.pkill hc), .trans hα hc₀.2.2⟩
  | resBorrow hs ht hα hβ hc hf ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      rcases ha with ha | hb
      · exact Or.inl (fun hd => ha (BC.LftDead.leDead hd hα))
      · exact Or.inr (BC.LftDead.leDead hb hβ)
  | resLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ha.2
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      exact ha.resolve_left (fun hn => hn hd)
  | resLoanDeadRight hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ⟨Or.inl hd, ha⟩
  | resBorrowRight hs ht =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact Or.inr
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha hd => ih (ha (BC.LftDead.leDead hd hl))
  | shrLoan hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ih (ha hd)
  | shrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha hd
      rw [LLBCA.LftCtx.kill_eq_of_dead hd] at ih
      exact ih ha
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | mutBorrow hs ht hl hc hi ih | shrBorrow hs ht hl hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => BC.LftDead.leDead ha hl
  | bot hs ht hc => subst ht; exact fun _ => trivial
  | box hs | tuple hs | adt hs | cons hs | consAdt hs | adtStruct hs
  | literalValue hs | symbolicElim hs | symbolicSubtype hs | ifThenElse hs | fnPtr _ hs
  | fnPtrPos _ hs | fnPtrLink hs | fnPtrNegKill hs | fnPtrNegLocal hs =>
      subst hs
      simp only [SharedReservedRoot, false_implies]
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

theorem SharedReservedRoot.resLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {α β : Option Lifetime} {p c f τ : BC.Value}
    (hb : ¬ BC.LftDead Γ β)
    (h : SharedSubtypeMixed D Δ Γ G .circ (.resLoan α p c β f) τ) :
    SharedReservedRoot D Δ Γ G true α c τ :=
  SharedReservedRoot.transport h (by
    simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
    exact ⟨Or.inr ⟨trivial, .refl rfl, .refl rfl⟩, fun hd => (hb hd).elim⟩)

theorem SharedReservedRoot.resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {α β : Option Lifetime} {p f τ current : BC.Value}
    (ha : ¬ BC.LftDead Γ α)
    (h : SharedSubtypeMixed D Δ Γ G .circ (.resBorrow α p β f) τ) :
    SharedReservedRoot D Δ Γ G false none current τ :=
  SharedReservedRoot.transport h (by
    simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
    exact Or.inl ha)


/-- `SharedReservedRoot` at the polarity `ε` of the observed views (RC-18: the views of the
    loans are read at `±Γ_b`). A proof-only root observation. An accessible reserved current retains its
    shared relation and observer bound to the source; all other pointer heads
    are blocked. A pending RB can remain live but has no direct access rule. -/
def SharedReservedRootP (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (G : Finset Lifetime)
    (ε : Polarity)
    (observe : Bool) (observer : Option Lifetime) (current : BC.Value) : BC.Value → Prop
  | .resLoan α _ c β f =>
      (BC.LftDead Γ (BC.LftVar.toFree? α) ∨
        (observe = true ∧ SharedSubtypeMixed D Δ Γ G ε current c ∧
          BC.LftLe Γ (BC.LftVar.toFree? α) observer)) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) → SharedReservedRootP D Δ Γ G ε observe observer current f)
  | .resBorrow α _ β _ =>
      (¬ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨ BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α τ =>
      BC.LftDead Γ (BC.LftVar.toFree? α) → SharedReservedRootP D Δ Γ G ε observe observer current τ
  | .shrLoan _ τ => SharedReservedRootP D Δ Γ G ε observe observer current τ
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .bot _ => True
  | _ => False

theorem SharedReservedRootP.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {observe : Bool} {observer : Option Lifetime}
    {ε : Polarity} {current a b : BC.Value} (h : SharedSubtypeMixed D Δ Γ G ε a b)
    (ha : SharedReservedRootP D Δ Γ G ε observe observer current a) :
    SharedReservedRootP D Δ Γ G ε observe observer current b := by
  revert ha
  induction h using SharedSubtypeMixed.rec (motive_2 := fun _ _ _ _ _ _ _ => True) with
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ha => ih₁ (ih₀ ha)
  | resLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      intro ha
      refine ⟨?_, fun hd => ihf (ha.2 (BC.LftDead.leDead hd hβ))⟩
      rcases ha.1 with hd | hc₀
      · exact Or.inl (BC.LftDead.leDead hd hα)
      · exact Or.inr ⟨hc₀.1, .transRule hc₀.2.1 hc, .trans hα hc₀.2.2⟩
  | resBorrow hs ht hα hβ hc hf ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      intro ha
      rcases ha with ha | hb
      · exact Or.inl (fun hd => ha (BC.LftDead.leDead hd hα))
      · exact Or.inr (BC.LftDead.leDead hb hβ)
  | resLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      exact fun ha => ha.2
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      intro ha
      exact ha.resolve_left (fun hn => hn hd)
  | resLoanDeadRight hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      exact fun ha => ⟨Or.inl hd, ha⟩
  | resBorrowRight hs ht =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      exact Or.inr
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      exact fun ha hd => ih (ha (BC.LftDead.leDead hd hl))
  | shrLoan hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP]
      exact ih
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      exact fun ha => ih (ha hd)
  | shrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP]
      exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      intro ha hd
      rw [LLBCA.LftCtx.kill_eq_of_dead hd] at ih
      exact ih ha
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP]
      exact ih
  | mutBorrow hs ht hl hc hi ih | shrBorrow hs ht hl hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
      exact fun ha => BC.LftDead.leDead ha hl
  | bot hs ht hc => subst ht; exact fun _ => trivial
  | box hs | tuple hs | adt hs | cons hs | consAdt hs | adtStruct hs
  | literalValue hs | symbolicElim hs | symbolicSubtype hs | ifThenElse hs | fnPtr _ hs
  | fnPtrPos _ hs | fnPtrLink hs | fnPtrNegKill hs | fnPtrNegLocal hs =>
      subst hs
      simp only [SharedReservedRootP, false_implies]
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

theorem SharedReservedRootP.resLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime} {ε : Polarity} {Γ : LLBCA.LftCtx}
    {α β : Option Lifetime} {p c f τ : BC.Value}
    (hb : ¬ BC.LftDead Γ β)
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan α p c β f) τ) :
    SharedReservedRootP D Δ Γ G ε true α c τ :=
  SharedReservedRootP.transport h (by
    simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
    exact ⟨Or.inr ⟨trivial, .refl rfl, .refl rfl⟩, fun hd => (hb hd).elim⟩)

theorem SharedReservedRootP.resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime} {ε : Polarity} {Γ : LLBCA.LftCtx}
    {α β : Option Lifetime} {p f τ current : BC.Value}
    (ha : ¬ BC.LftDead Γ α)
    (h : SharedSubtypeMixed D Δ Γ G ε (.resBorrow α p β f) τ) :
    SharedReservedRootP D Δ Γ G ε false none current τ :=
  SharedReservedRootP.transport h (by
    simp only [SharedReservedRootP, BC.LftVar.toFree?_monadLift]
    exact Or.inl ha)


theorem SharedReservedRoot.copy {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime} {Δc : BC.TyVarCtx} {Γ : LLBCA.LftCtx}
    {observe : Bool} {observer : Option Lifetime} {current σ τ : BC.Value}
    (hr : SharedReservedRoot D Δ Γ G observe observer current σ)
    (hal : σ.AllValidLifetimes Γ) (hcp : BC.Copy Δc σ τ) : False := by
  induction hcp with
  | shrLoan hv hi ih =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrLoan] at hal
      exact ih hr hal.2
  | lit hv ho | var hv ho ht | tuple hv ho hn hi ih
  | symbolic hv ho | ifThenElse hv ho hi₀ hi₁ ih₀ ih₁ | fnPtr hv ho =>
      subst hv
      simp only [SharedReservedRoot] at hr
  | shrBorrow hv ho =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
      simp only [SharedReservedRoot] at hr
      exact (hr.not_live (by simpa using hal.1)).elim

theorem SharedReservedRoot.no_adt_access {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {current σ : BC.Value} {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {observer : Option Lifetime}
    (hr : SharedReservedRoot D Δ Γ G false observer current σ) (hal : σ.AllValidLifetimes Γ)
    (ha : BC.Access Γ σ P k (.adt T αs τs) Pi) : False := by
  generalize ht : BC.Value.adt T αs τs = target at ha
  induction ha with
  | base hp hv hi => rw [hv] at ht; rw [← ht] at hr; exact hr
  | enterMutableLoan hv hd hp hi ha ih =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutLoan] at hal
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift] at hr
      exact ih (hr hd) hal.2 ht
  | enterSharedLoan hv hk hp hi ha ih =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrLoan] at hal
      exact ih hr hal.2 ht
  | enterReservedLoan hv hl hk hp hi ha ih =>
      subst hv
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift] at hr
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact hl.not_dead hd
      · cases ho
  | derefMutBorrow hv hp hi hc ha ih =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hal
      simp only [SharedReservedRoot] at hr
      exact hr.not_live (by simpa using hal.1)
  | derefSharedBorrow hv hp hi hc ha ih =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
      simp only [SharedReservedRoot] at hr
      exact hr.not_live (by simpa using hal.1)
  | derefBox hv hp hi ha ih | fieldTuple hv hg hp hi ha ih | fieldCons hv hg hp hi ha ih =>
      subst hv
      exact hr

end BorrowCheck.LLBCA

end
