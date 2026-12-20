module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitPhi

@[expose] public section

namespace BorrowCheck.LLBCA

/-!
# `phi_fold_exists` along an End phase

Proof-only (`reports/bc3-hcs-design-v17.md` R27.8.1; closes #19, `Env.ExitKit.endPhaseRest`). No
step of an End phase creates a fold with `φ = true` and no hidden lifetime:

* every `ReorgEnd` step writes either a leaf, or a node with the children of the overwritten one,
  or a value obtained by LLBCα subtyping from a value read in the source (`subtypedValSequence`,
  `Subtype.phiOk`: Subtype-Adt keeps `η⃗` and does not turn `φ` on), possibly with a leaf written
  inside it (`Env.PhiFoldExists.reorgEndStep`);
* the closing lifetime-ending judgement keeps `η⃗` and `φ` of every fold
  (`Value.EndLifetimes.phiOk`).
-/

/-- A subtyped sequence keeps the structural form of `phi_fold_exists` (`Subtype.phiOk`). -/
theorem subtypedValSequence.phiOk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty} {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f → v.PhiOk → v_f.PhiOk
  | _, _, [], _, h => h ▸ id
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      fun h => subtypedValSequence.phiOk hrest (Subtype.phiOk hs h)

/-- A value written at a loan position by a give-back, possibly behind a fake mutable loan. -/
theorem Value.PhiOk.ite_fake {c : Bool} {α : Option Lifetime} {v : Value} (h : v.PhiOk) :
    (if c then Value.fakeMutLoan α v else v).PhiOk := by
  cases c with
  | true => exact h
  | false => exact h

/-- **The closing lifetime-ending judgement keeps the structural form**: it keeps the hidden
    lifetimes and `φ` of every fold (`Value.EndLifetimes.adt_keeps`, structurally). -/
theorem Value.EndLifetimes.phiOk {D : BC.DeclCtx} {Γ : BC.LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') : v.PhiOk → v'.PhiOk := by
  induction h with
  | lit _ hv' | mutLoan _ hv' | cyclicMutLoan _ hv' | shrBorrow _ hv' | deadShrBorrowNone _ hv'
  | resBorrow _ hv' | cyclicResBorrow _ hv' | botNone _ hv' | deadMutBorrowNone _ hv'
  | fnPtr _ hv' =>
      subst hv'
      intro _
      trivial
  | var hv hv' _ ih | fakeMutLoan hv hv' _ ih | shrLoan hv hv' _ ih | box hv hv' _ ih
  | botSome hv hv' _ _ ih =>
      subst hv hv'
      exact ih
  | deadShrBorrowSome hv hv' _ _ _ ih =>
      subst hv hv'
      exact ih
  | deadMutBorrowSome hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact ih
  | activatedResBorrow hv hv' _ _ _ ih | resLoan hv hv' _ _ _ _ _ ih
  | mutBorrow hv hv' _ _ _ ih | virtualMutLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact ih
  | activatedResLoan hv hv' _ _ _ _ ih | pinnedMutBorrow hv hv' _ _ _ _ ih
  | ifThenElse hv hv' _ _ _ ih =>
      subst hv hv'
      exact ih
  | cyclicResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact ih
  | cyclicMutBorrow hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hp
      exact Values.PhiOk.of_get fun k hk =>
        ih k (by omega) (Values.PhiOk.get hp k (by omega))
  | variants hv hv' hlen _ _ ih =>
      subst hv hv'
      intro hp
      exact Values.PhiOk.of_get fun k hk =>
        ih k (by omega) (Values.PhiOk.get hp k (by omega))
  | adt hv hv' _ _ _ _ _ hlenυ _ _ ih =>
      subst hv hv'
      rintro ⟨hφ, hp⟩
      exact ⟨hφ, Values.PhiOk.of_get fun k hk =>
        ih k (by omega) (Values.PhiOk.get hp k (by omega))⟩
  | cons hv hv' _ _ hlenυ _ ih =>
      subst hv hv'
      rintro ⟨hφ, hp⟩
      exact ⟨hφ, Values.PhiOk.of_get fun k hk =>
        ih k (by omega) (Values.PhiOk.get hp k (by omega))⟩

/-- **The closing lifetime-ending judgement keeps `phi_fold_exists`.** -/
theorem Env.PhiFoldExists.endLifetimes {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PhiFoldExists Ω) (hend : Env.EndLifetimes D Γ Ω Ω') : Env.PhiFoldExists Ω' := by
  refine Env.phiFoldExists_iff.mpr fun b v' hm => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hend.2.1
  obtain ⟨hi', hgi⟩ := List.getElem?_eq_some_iff.mp hi
  have hrel := (hget i (by omega) hi').2
  simp only [List.get_eq_getElem, hgi] at hrel
  have hi0 : i < Ω.bindings.length := by omega
  have hsrc := Env.phiFoldExists_iff.mp h _ _ (List.getElem_mem hi0)
  exact (hrel.phiOk hsrc.phiOk).phiFoldExists

/-- A write of a value with the structural form keeps `phi_fold_exists`. -/
theorem Env.PhiFoldExists.envWrite_phiOk {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.PhiFoldExists Ω) (hw : EnvWrite Ω π nt Ω') (hnt : nt.PhiOk) :
    Env.PhiFoldExists Ω' :=
  h.envWrite hw hnt.phiFoldExists

/-- A write of a node whose structural form follows from the overwritten one's. -/
theorem Env.PhiFoldExists.nodeWrite {Ω Ω' : Env} {π : Path} {old nt : Value}
    (h : Env.PhiFoldExists Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hnt : old.PhiOk → nt.PhiOk) : Env.PhiFoldExists Ω' :=
  h.envWrite hw (hnt (h.envRead hr).phiOk).phiFoldExists

/-- The structural form of a value read in an environment with `phi_fold_exists`. -/
theorem Env.PhiFoldExists.phiOk_of_read {Ω : Env} {π : Path} {v : Value}
    (h : Env.PhiFoldExists Ω) (hr : EnvRead Ω π v) : v.PhiOk :=
  (h.envRead hr).phiOk

/-- The structural form of a child of a value read in an environment with `phi_fold_exists`. -/
theorem Env.PhiFoldExists.child {Ω : Env} {π : Path} {old c : Value} {e : PathElem}
    (h : Env.PhiFoldExists Ω) (hr : EnvRead Ω π old) (hc : old.childAt e = some c) : c.PhiOk :=
  Read.phiOk (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) (h.phiOk_of_read hr)

/-- A write of a leaf (a value with the structural form) inside a value with the structural
    form. -/
theorem Value.PhiOk.write {w w' nt : Value} {P : PathElems} (hw : Write w P nt w')
    (h : w.PhiOk) (hnt : nt.PhiOk) : w'.PhiOk :=
  (Value.PhiFoldExists.write hw h.phiFoldExists hnt.phiFoldExists).phiOk

/-- Resetting the lifetime of a dead borrow keeps the structural form of its value. -/
theorem Value.PhiOk.deadMutBorrow_reset {α α' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {v? : Option Value} (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).PhiOk) :
    (Value.deadMutBorrow α' τ_p_0 τ_p τ_c_0 τ_c v?).PhiOk := by
  cases v? with
  | none => trivial
  | some v => exact h

/-- Resetting the lifetime of a dead shared borrow keeps the structural form of its value. -/
theorem Value.PhiOk.deadShrBorrow_reset {α α' : Option Lifetime} {τ₀ τ : BC.Ty}
    {v? : Option Value} (h : (Value.deadShrBorrow α τ₀ τ v?).PhiOk) :
    (Value.deadShrBorrow α' τ₀ τ v?).PhiOk := by
  cases v? with
  | none => trivial
  | some v => exact h

/-- **Every single `ReorgEnd` step keeps `phi_fold_exists`.** -/
theorem Env.PhiFoldExists.reorgEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.PhiFoldExists Ω) (hstep : DirectReorgEnd D Δ Γ Ω Ω') :
    Env.PhiFoldExists Ω' := by
  cases hstep with
  | deadMutBorrow hr hw => exact h.nodeWrite hr hw Value.PhiOk.deadMutBorrow_reset
  | pinnedMutBorrowReset hr _ hw => exact h.nodeWrite hr hw id
  | deadShrBorrow hr hw => exact h.nodeWrite hr hw Value.PhiOk.deadShrBorrow_reset
  | shrBorrowKeep _ _ _ hw => exact h.envWrite_phiOk hw trivial
  | shrBorrowKill _ _ hw => exact h.envWrite_phiOk hw trivial
  | shrLoan hr _ hw => exact h.nodeWrite hr hw id
  | mutBorrowKeep hr _ _ hw => exact h.nodeWrite hr hw id
  | mutBorrowKill hb _ _ _ _ hw₀ _ _ hseq hw₁ =>
      exact Env.PhiFoldExists.envWrite_phiOk (h.envWrite_phiOk hw₀ trivial) hw₁
        (hseq.phiOk (h.child (e := .deref) hb rfl)).ite_fake
  | virtualMutLoan hr _ _ _ _ hseq hw =>
      exact h.envWrite_phiOk hw (hseq.phiOk (h.child (e := .loan) hr rfl))
  | fakeMutLoan hr _ hw => exact h.nodeWrite hr hw id
  | cyclicMutBorrowKeep hr hw => exact h.nodeWrite hr hw id
  | cyclicMutLoan _ _ hw => exact h.envWrite_phiOk hw trivial
  | mutBorrowCyclic hb _ _ _ hwi hw =>
      exact h.envWrite_phiOk hw (by
        have hx := Value.PhiOk.write hwi (h.child (e := .deref) hb rfl) (by exact trivial)
        exact hx)
  | pinnedMutBorrowKill hb _ _ _ _ hw₀ _ _ hseq hw₁ =>
      exact Env.PhiFoldExists.envWrite_phiOk (h.envWrite_phiOk hw₀ trivial) hw₁
        (hseq.phiOk (h.child (e := .deref) hb rfl)).ite_fake
  | pinnedMutBorrowCyclic hb _ _ _ hwi hw =>
      exact h.envWrite_phiOk hw (by
        have hx := Value.PhiOk.write hwi (h.child (e := .deref) hb rfl) (by exact trivial)
        exact hx)
  | cyclicMutBorrow hb _ _ hw₀ _ _ hseq hw₁ =>
      exact Env.PhiFoldExists.envWrite_phiOk (h.envWrite_phiOk hw₀ trivial) hw₁
        (hseq.phiOk (h.child (e := .cycle) hb rfl)).ite_fake
  | resBorrowKeep _ _ _ hw => exact h.envWrite_phiOk hw trivial
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl _ _ _ _ _ hseq hvb hv'b _ _ hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hvl hv'l hv''l
      have hvp : v_p.PhiOk := hseq.phiOk (h.child (e := .loan) hl rfl)
      have hl' : Value.PhiOk (if res_l then
          Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
            (if vis && β_l.isNone then .fakeMutLoan none
              (.mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l)
            else .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l)
          else (if vis && β_l.isNone then .fakeMutLoan none
              (.mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l)
            else .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l)) := by
        cases res_l with
        | true => exact Value.PhiOk.ite_fake (v := Value.mutLoan _ _ _ _ _ _) trivial
        | false => exact Value.PhiOk.ite_fake (v := Value.mutLoan _ _ _ _ _ _) trivial
      have hb' : Value.PhiOk (if res_b then
          Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
            (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
          else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) := by
        cases res_b with
        | true => exact hvp
        | false => exact hvp
      have h₁ : Env.PhiFoldExists Ω₁ := by
        apply Env.PhiFoldExists.envWrite_phiOk h hw₀
        exact hl'
      apply Env.PhiFoldExists.envWrite_phiOk h₁ hw₁
      exact hb'
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ _ hvb hv'b hwi
      _ _ hvl hv'l hv''l hw =>
      subst hvb hv'b hvl hv'l hv''l
      have hb' : Value.PhiOk (if res_b then
          Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
            (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
          else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) := by
        cases res_b with
        | true => trivial
        | false => trivial
      have hv'c : v'_c.PhiOk := Value.PhiOk.write hwi (h.child (e := .loan) hl rfl) hb'
      have hcl : Value.PhiOk
          (.cyclicResLoan vis' ℓ Α_c β₀ β'_l τ_f_l τ_s_l v'_c) := hv'c
      apply Env.PhiFoldExists.envWrite_phiOk h hw
      cases res_l with
      | true => exact Value.PhiOk.ite_fake hcl
      | false => exact Value.PhiOk.ite_fake hcl
  | cyclicResBorrow hl _ _ _ _ hseq hw₀ hw₁ =>
      exact Env.PhiFoldExists.envWrite_phiOk (h.envWrite_phiOk hw₀ trivial) hw₁
        (hseq.phiOk (h.child (e := .loan) hl rfl))
  | cyclicResBorrowMutReturn hl _ _ hwi hseq₁ _ _ hseq₂ _ hv'f hw =>
      subst hv'f
      exact h.envWrite_phiOk hw
        (hseq₂.phiOk (hseq₁.phiOk
          (Value.PhiOk.write hwi (h.child (e := .loan) hl rfl) trivial))).ite_fake
  | cyclicResBorrowKeep _ _ _ hw => exact h.envWrite_phiOk hw trivial
  | activatedResBorrow hr _ _ hw => exact h.nodeWrite hr hw id
  | resLoanKeep hr _ _ hw => exact h.nodeWrite hr hw id
  | activatedResLoan hr _ _ hw => exact h.nodeWrite hr hw id
  | enlargeCyclicSets he =>
      induction he with
      | refl => exact h
      | tail _ hs ih =>
          cases hs with
          | mutable hrb _ _ _ hw₁ hw₂ =>
              exact Env.PhiFoldExists.envWrite_phiOk (ih.nodeWrite hrb hw₁ id) hw₂ trivial
          | reserved hrl _ _ _ hw₁ hw₂ =>
              exact Env.PhiFoldExists.envWrite_phiOk (ih.nodeWrite hrl hw₁ id) hw₂ trivial

/-- **A `ReorgEnd` trace keeps `phi_fold_exists`.** -/
theorem Env.PhiFoldExists.reorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.PhiFoldExists Ω) (hs : ReorgEnd D Δ Γ Ω Ω') :
    Env.PhiFoldExists Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact ih.reorgEndStep hstep

end BorrowCheck.LLBCA

end
