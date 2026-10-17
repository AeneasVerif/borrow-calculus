/-
  BorrowCheck.BC.Proofs.CompatClosed — compatibility and shared subtyping relate
  closed types to closed types: their rules only relate free lifetimes.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Closedness of compatible types -/

private theorem TypeDecl.ctor_mem' {T_d : TypeDecl} {n : Nat}
    (hn : n < T_d.constructors.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
  exact List.getElem_mem hn

/-- Opening the binder of a function-pointer body at `n` free lifetimes
    characterizes its closedness under the binder. -/
theorem Value.closedIn_iff_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) (X : Value) :
    X.ClosedIn [n] ↔ (X.openBody (γs.map some)).Closed :=
  ⟨fun h => Value.LC_openBody (by simpa using hγ) h,
    fun h => Value.closedIn_of_openLft (by simpa using hγ) X [] h⟩

/-- The constraints of a function pointer whose opening is closed are closed under
    its binder. -/
theorem LftVarConstraint.closedIn_of_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C)) :
    ∀ c ∈ C, LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer := by
  intro c hc
  have hc' := h _ (List.mem_map_of_mem (f := fun γ : LftVarConstraint =>
    (⟨γ.shorter.bind (LftVar.openLft 0 (γs.map some)),
      γ.longer.bind (LftVar.openLft 0 (γs.map some))⟩ : LftVarConstraint)) hc)
  exact ⟨LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.1,
    LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.2⟩

/-- **Compatible types are closed together**: compatibility only relates free
    lifetimes. -/
theorem Compat.closed_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.Closed ↔ τ'.Closed := by
  induction h with
  | refl he => subst he; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | literalValue hv₀ hv₁ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Literal.Val.toType]
  | mutBorrow hv₀ hv₁ _ _ ih₁ ih₂ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih₁ ih₂ ⊢
      exact and_congr ih₁ ih₂
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact and_comm.trans ih
  | resLoan hv₀ _ _ _ ihpc ihcf ihcτ =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihpc ihcf ihcτ ⊢
      constructor
      · rintro ⟨_, hc, _⟩
        exact ihcτ.mp hc
      · intro hτ
        have hc := ihcτ.mpr hτ
        exact ⟨ihpc.mpr hc, hc, ihcf.mp hc⟩
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | adt hv₀ hv₁ _ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | @consAdt v₀ v₁ T T_d n αs' τs τs' υs τf hv₀ hv₁ hd _ hlenτ _ hn hf hlenυ _ ihτ ihυ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (ihτ i (by omega)).mp (hτs i (by omega))
      · intro hτs'
        have hτs : ∀ i (hi : i < τs.length), τs[i].ClosedIn [] := fun i hi =>
          (ihτ i hi).mpr (hτs' i (by omega))
        refine ⟨hτs, fun k hk => (ihυ k hk).mpr ?_⟩
        have hk' : k < (T_d.ctor n).fields.length := by
          have hkf : k < τf.length := by omega
          subst hf
          simpa [TypeDecl.fieldTypes] using hkf
        subst hf
        simp only [TypeDecl.fieldTypes, List.getElem_map]
        exact Value.LC_substDecl _ [] _ _
          ((hD.wellFormedCtors hd) _ (TypeDecl.ctor_mem' hn) k hk').closed
          (fun α hα => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
            exact LftVar.LC_ofOpt [] a)
          (Values.LC_iff.mpr (List.forall_mem_iff_forall_getElem.mpr hτs'))
  | fnPtr hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀ hv₁
      have hCn := LftVarConstraint.closedIn_of_openBody hγ hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ' hC'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨fun i hi => hCn' _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ' _).mpr (ih.mp ((Value.closedIn_iff_openBody hγ _).mp hτ))⟩
        have := (ihs k (by omega)).mp ((Value.closedIn_iff_openBody hγ _).mp (hτs k (by omega)))
        exact (Value.closedIn_iff_openBody hγ' _).mpr this
      · rintro ⟨_, hτs', hτ'⟩
        refine ⟨fun i hi => hCn _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mpr ((Value.closedIn_iff_openBody hγ' _).mp hτ'))⟩
        have := (ihs k hk).mpr ((Value.closedIn_iff_openBody hγ' _).mp (hτs' k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
  | symbolic hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, true_iff] at ih ⊢
      exact ih
  | ifThenElse hv₀ _ _ ih₀ ih₁ =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn] at ih₀ ih₁ ⊢
      constructor
      · rintro ⟨h₀, _⟩
        exact ih₀.mp h₀
      · intro h
        exact ⟨ih₀.mpr h, ih₁.mpr h⟩

/-- **Shared subtyping relates closed types to closed types.** Its rules only relate
    free lifetimes, and layout annotations are related by compatibility. -/
theorem SharedSubtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') : τ.Closed ↔ τ'.Closed := by
  induction h using SharedSubtype.recShared
    (motive_2 := fun _ _ τ τ' _ => τ.Closed ↔ τ'.Closed) with
  | refl he => subst he; exact Iff.rfl
  | transRule _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Literal.Val.toType]
  | symbolicElim hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn]
  | symbolicSubtype hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn]
  | ifThenElse hs ht _ _ ih₀ ih₁ =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn] at ih₀ ih₁ ⊢
      exact and_congr ih₀ ih₁
  | mutBorrow hs ht _ _ _ ihp ihc =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ⊢
      exact and_congr ihp.symm ihc
  | shrBorrow hs ht _ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | mutLoan hs ht _ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoan hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hs ht _ _ _ _ ihp ihf =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihf ⊢
      exact and_congr ihp ihf.symm
  | resBorrowActivate hs ht _ =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and]
      exact and_comm
  | resBorrowRight hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and]
      exact and_comm
  | resLoan hs ht _ _ hp _ _ ihc ihf =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihc ihf ⊢
      exact and_congr (Compat.closed_iff hD hp) (and_congr ihc ihf)
  | resLoanActivate hs ht _ hpc hcf =>
      subst hs ht
      have hpc' := Compat.closed_iff hD hpc
      have hcf' := Compat.closed_iff hD hcf
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at hpc' hcf' ⊢
      constructor
      · rintro ⟨_, _, hf⟩
        exact hf
      · intro hf
        exact ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩
  | resLoanDeadRight hs ht _ hpc hcf =>
      subst hs ht
      have hpc' := Compat.closed_iff hD hpc
      have hcf' := Compat.closed_iff hD hcf
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at hpc' hcf' ⊢
      constructor
      · intro hf
        exact ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩
      · rintro ⟨_, _, hf⟩
        exact hf
  | box hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | tuple hs ht hlen _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | bot hs ht hc =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn]
      exact Compat.closed_iff hD hc
  | mutLoanDeadLeft hs ht _ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoanLeft hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | mutLoanRight hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoanRight hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | adt hs ht _ _ _ hlenτ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | cons hs ht hlenτ hτ hlenυ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · rintro ⟨hτs, hυs⟩
        exact ⟨fun i hi => (Compat.closed_iff hD (hτ i (by omega))).mp (hτs i (by omega)),
          fun k hk => (ih k (by omega)).mp (hυs k (by omega))⟩
      · rintro ⟨hτs, hυs⟩
        exact ⟨fun i hi => (Compat.closed_iff hD (hτ i hi)).mpr (hτs i (by omega)),
          fun k hk => (ih k hk).mpr (hυs k (by omega))⟩
  | consAdt hs ht hd _ hlenτ hτ hn hf hlenυ _ ih =>
      subst hs ht hf
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (Compat.closed_iff hD (hτ i (by omega))).mp (hτs i (by omega))
      · intro hτs'
        refine ⟨fun i hi => (Compat.closed_iff hD (hτ i hi)).mpr (hτs' i (by omega)),
          fun k hk => (ih k hk).mpr ?_⟩
        exact TypeDecl.fieldTypes_closed hD hd
          (List.forall_mem_iff_forall_getElem.mpr hτs') _ (List.getElem_mem (by omega))
  | adtStruct hs ht hd _ hone hlenτ hτ hf hlenυ _ ih =>
      subst hs ht hf
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · intro hτs
        refine ⟨fun i hi => (Compat.closed_iff hD (hτ i (by omega))).mp (hτs i (by omega)),
          fun k hk => (ih k (by omega)).mp ?_⟩
        exact TypeDecl.fieldTypes_closed hD hd
          (List.forall_mem_iff_forall_getElem.mpr hτs) _ (List.getElem_mem (by omega))
      · rintro ⟨hτs', _⟩ i hi
        exact (Compat.closed_iff hD (hτ i hi)).mpr (hτs' i (by omega))
  | fnPtr hs ht hlen hfr hC' _ hC _ _ _ ihs ih =>
      subst hs ht
      have hγ := hfr.1
      have hCn := LftVarConstraint.closedIn_of_openBody hγ hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ hC'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨fun i hi => hCn' _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mp ((Value.closedIn_iff_openBody hγ _).mp hτ))⟩
        have := (ihs k (by omega)).mpr ((Value.closedIn_iff_openBody hγ _).mp (hτs k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
      · rintro ⟨_, hτs', hτ'⟩
        refine ⟨fun i hi => hCn _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mpr ((Value.closedIn_iff_openBody hγ _).mp hτ'))⟩
        have := (ihs k hk).mp ((Value.closedIn_iff_openBody hγ _).mp (hτs' k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
  | covariant _ ih => exact ih
  | contravariant _ ih => exact ih.symm
  | invariant _ _ ih _ => exact ih

/-! ### Well-formedness along compatibility and subtyping

Compatibility and (shared) subtyping between a well-formed type and another type
relate closed types to closed types, so they preserve `Value.WellFormed` (closedness
included), in both directions. -/

theorem Compat.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.mpr
    ⟨(h.closed_iff hD).mp hw.closed, (Compat.wellFormedL_iff hD h).mp hw.toL⟩

theorem Compat.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  h.symm.wf_fwd hD hw

theorem Subtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.toCompatRec hD hw.toL).wf_fwd hD hw

theorem Subtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  (h.toCompatRec_target hD hw.toL).wf_bwd hD hw

theorem Subtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

theorem SharedSubtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.toCompatRec hD hw.toL).wf_fwd hD hw

theorem SharedSubtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  (h.toCompatRec_target hD hw.toL).wf_bwd hD hw

theorem SharedSubtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

end BorrowCheck.BC

end
