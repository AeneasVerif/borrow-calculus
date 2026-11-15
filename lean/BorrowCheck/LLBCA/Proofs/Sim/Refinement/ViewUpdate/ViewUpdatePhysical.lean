/- Physical constructor unfolding at the enclosing-loan index. -/
module

public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Values.WellFormed.of_get {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.WellFormed D Δ Γ Α vs[i]) :
    Values.WellFormed D Δ Γ Α vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem BC.Values.AllValidLifetimes.of_mem {Γ : LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    BC.Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => exact BC.Values.AllValidLifetimes.ofUnfoldStep trivial
  | cons τ τs ih =>
      exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩)

/-- Common proof of `Value.retargetFoldedAdt` and `Value.retargetFoldedAdtExists`: the unfold
    step is taken in `Γs`, the context itself or its seal, whose `hidden_step` allows it.

    Each field is retargeted from its ordinary `HasType` witness. Freshness
    includes the whole source environment and all previously produced fields.
    The result retains local well-formedness, lifetime validity, and linkage
    to the original environment; no shared-typing-to-ordinary-subtyping
    implication is assumed. -/
private theorem Value.retargetFoldedAdtIn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γs : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ Ω)
    (hΓs : Γs = Γ ∨ Γs = Γ.seal) (hstep : Γs.HiddenStep false ηs true [])
    (hT : D.HasTypeDecl T T_d)
    (hr : EnvRead Ω π (.adt T c false αs τs vs ηs τ_h_0?))
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false αs τs vs ηs τ_h_0?))
    (hfree : (Value.adt T c false αs τs vs ηs τ_h_0?).ListsFree Γ.toLftCtx)
    (hcon : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) :
    ∃ target : Value,
      Subtype D Δ Γs Α Ω.loanSet (.adt T c false αs τs vs ηs τ_h_0?) target ∧
      target.toBC = .cons T c τs (T_d.fieldTypes c αs τs (ηs.map some)) ∧
      Value.AllValidLifetimes Γ target ∧
      Value.WellFormed D Δ Γ Α target ∧
      target.MutLoanLinked D Δ Γ ∧
      target.MutBorrowLinked D Δ Γ Ω ∧
      target.SharedBorrowLinked D Δ Γ Ω ∧
      ∃ outs : List Value, target = .adt T c true none τs outs [] none ∧
        outs.length = vs.length ∧
        ∀ i (hi : i < vs.length) (ho : i < outs.length),
          ∃ Λ' : Finset LoanId, Subtype D Δ Γ.seal Α Λ' vs[i] outs[i] := by
  have hal := hΩ.allLive_of_envRead hr
  obtain ⟨hwfs, hhead, T_d', hT', hshape, hclt, hτs, hαs, hηs, -, hlenvs, -, htyped, -⟩ := hwf
  have hdecl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
  subst T_d'
  let targetTypes := T_d.fieldTypes c αs τs (ηs.map some)
  have hlenT : vs.length = targetTypes.length :=
    length_eq_fieldTypes hlenvs αs τs (ηs.map some)
  let Good := fun (outs : List Value) (i : Nat)
      (hi : i < vs.length) (hiTarget : i < targetTypes.length)
      (hiOut : i < outs.length) =>
    Subtype D Δ Γs Α
        ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (outs.take i)).loanSet) vs[i] outs[i] ∧
      outs[i].toBC = targetTypes[i] ∧
      Value.AllValidLifetimes Γ outs[i] ∧
      Value.WellFormed D Δ Γ Α outs[i] ∧
      outs[i].MutBorrowLinked D Δ Γ Ω ∧
      outs[i].SharedBorrowLinked D Δ Γ Ω ∧
      Subtype D Δ Γ.seal Α
        ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (outs.take i)).loanSet) vs[i] outs[i]
  have build : ∀ i (hi : i ≤ vs.length),
      ∃ outs : List Value, outs.length = i ∧
        ∀ j (hj : j < i) (hjSource : j < vs.length)
          (hjTarget : j < targetTypes.length) (hjOut : j < outs.length),
          Good outs j hjSource hjTarget hjOut := by
    intro i hi
    induction i with
    | zero => exact ⟨[], rfl, fun _ hj => by omega⟩
    | succ i ih =>
        have hiSource : i < vs.length := by omega
        have hiTarget : i < targetTypes.length := by omega
        obtain ⟨outs, hlenOut, hgood⟩ := ih (by omega)
        have hr_i := hr.append
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hiSource) rfl
            (Read.base rfl rfl))
        have hvalid_i : vs[i].loanSet ⊆
            (Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet := by
          intro ℓ hℓ
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (hr_i.loanSet_subset hℓ))))
        have hal_i : BC.Value.AllValidLifetimes Γ targetTypes[i] :=
          BC.TypeDecl.fieldTypes_allLive hD hT (fun α hα => hal.1 α hα)
            (BC.Values.AllValidLifetimes.of_mem hal.2.1) c
            (fun γ hγ => by
              obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
              exact hal.2.2.2.1 η hη)
            (List.getElem_mem hiTarget)
        obtain ⟨target, hsealTarget, htoTarget, halTarget,
            hwfTarget, -, hmutTarget, hsharedTarget⟩ :=
          BC.Subtype.retargetValueSeal (htyped αs ⟨rfl, rfl⟩ i hiSource hiTarget) rfl
            (Values.AllValidLifetimes.get hal.2.2.1 i hiSource)
            (Values.WellFormed.get hwfs i hiSource)
            (hΩ.mutBorrowLinked_of_envRead hr_i)
            (hΩ.sharedBorrowLinked_of_envRead hr_i) hvalid_i hal_i hD
            (hfree.read (.fieldAdt rfl (List.getElem?_eq_getElem hiSource) rfl (.base rfl rfl))) hcon
        have hsubTarget : Subtype D Δ Γs Α
            ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet) vs[i] target := by
          rcases hΓs with rfl | rfl
          · exact hsealTarget.unseal
          · exact hsealTarget
        refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
        intro j hj hjSource hjTarget hjOut
        by_cases hji : j < i
        · have hold := hgood j hji hjSource hjTarget (by omega)
          simpa [Good,
            List.take_append_of_le_length (show j ≤ outs.length by omega),
            List.getElem_append_left (show j < outs.length by omega)] using hold
        · have hjiEq : j = i := by omega
          subst j
          have htakeOut : outs.take i = outs :=
            (List.take_eq_self_iff outs).mpr (by omega)
          simpa [Good, hlenOut, htakeOut,
            List.take_append_of_le_length (show i ≤ outs.length by omega)] using
            (show Subtype D Δ Γs Α
                ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet) vs[i] target ∧
              target.toBC = targetTypes[i] ∧
              Value.AllValidLifetimes Γ target ∧
              Value.WellFormed D Δ Γ Α target ∧
              target.MutBorrowLinked D Δ Γ Ω ∧
              target.SharedBorrowLinked D Δ Γ Ω ∧
              Subtype D Δ Γ.seal Α
                ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet) vs[i] target from
              ⟨hsubTarget, htoTarget, halTarget, hwfTarget, hmutTarget, hsharedTarget,
                hsealTarget⟩)
  obtain ⟨outs, hlenOut, hgood⟩ := build vs.length le_rfl
  have hlenTarget : outs.length = targetTypes.length := by omega
  have hto_out : (Value.adt T c true none τs outs [] none).toBC =
      .cons T c τs targetTypes := by
    simp only [Value.toBC]
    exact congrArg (BC.Value.cons T c τs)
      (Values.toBC_map_eq hlenTarget (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.1))
  have hheader : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp [hαs αs rfl], hτs.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlayout :
      (BC.Value.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hT, by simp [BC.TypeDecl.emptyLftArgs], hτs.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
  have hwf_out : Value.WellFormed D Δ Γ Α (.adt T c true none τs outs [] none) := by
    refine ⟨Values.WellFormed.of_get (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.2.2.1), hhead, T_d, hT, by simp, hclt,
      hτs, by simp, Or.inl rfl, by simp, ?_, ?_, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ => rfl⟩
    · rw [hlenTarget]
      simp only [targetTypes, BC.TypeDecl.fieldTypes, List.length_map,
        BC.Constructor.length_types]
    · intro τ''s k hk hk'
      show BC.Compat D outs[k].toBC
        (T_d.fieldTypes c T_d.emptyLftArgs τs (T_d.emptyExistsArgs c))[k]
      rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
      have hcl : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hhead τ hτ).closed _
      exact BC.TypeDecl.fieldTypes_compatRec hD hT hheader hlayout rfl hcl hcl k (by
        change k < targetTypes.length
        omega) hk'
  refine ⟨.adt T c true none τs outs [] none,
    .adt rfl rfl (by simp) (by simp)
      hstep
      (fun _ h => (h rfl).elim) rfl (fun _ _ => .refl rfl)
      (by simp) (fun _ => rfl) (fun _ h => absurd h.2 (by simp)) hlenOut.symm
      (fun i hi => (hgood i hi hi (by omega) (by omega)).1)
      (by simp), hto_out,
    ⟨Values.AllValidLifetimes.of_get (fun i hi =>
      (hgood i (by omega) (by omega) (by omega) hi).2.2.1), by simp⟩,
    hwf_out, hwf_out.mutLoanLinked, ?_, ?_,
    ⟨outs, rfl, hlenOut, fun i hi ho =>
      ⟨_, (hgood i (by omega) (by omega) (by omega) ho).2.2.2.2.2.2⟩⟩⟩
  · intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        rw [← hget] at hread
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.1 hread
    | _ => simp only [reduceCtorEq] at *
  · intro Q ℓ α₀ τ₀ α τ hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        rw [← hget] at hread
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.2.1 hread
    | _ => simp only [reduceCtorEq] at *

/-- A physically reached folded ADT of a constructor without existential lifetimes unfolds,
    in the sealed context, to its declared constructor at exactly the index supplied by its
    local well-formedness proof.

    Each field is retargeted from its ordinary `HasType` witness. Freshness
    includes the whole source environment and all previously produced fields.
    The result retains local well-formedness, lifetime validity, and linkage
    to the original environment; no shared-typing-to-ordinary-subtyping
    implication is assumed. -/
theorem Value.retargetFoldedAdt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ Ω)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hr : EnvRead Ω π (.adt T c false αs τs vs ηs τ_h_0?))
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false αs τs vs ηs τ_h_0?))
    (hfree : (Value.adt T c false αs τs vs ηs τ_h_0?).ListsFree Γ.toLftCtx)
    (hcon : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) :
    ∃ target : Value,
      Subtype D Δ Γ.seal Α Ω.loanSet (.adt T c false αs τs vs ηs τ_h_0?) target ∧
      target.toBC = .cons T c τs (T_d.fieldTypes c αs τs []) ∧
      Value.AllValidLifetimes Γ target ∧
      Value.WellFormed D Δ Γ Α target ∧
      target.MutLoanLinked D Δ Γ ∧
      target.MutBorrowLinked D Δ Γ Ω ∧
      target.SharedBorrowLinked D Δ Γ Ω := by
  have hηnil : ηs = [] := by
    obtain ⟨-, -, T_d', hT', -, -, -, -, hηs, -⟩ := hwf
    obtain rfl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
    rcases hηs with h | h
    · exact h
    · rw [hex] at h
      exact List.eq_nil_of_length_eq_zero h
  subst hηnil
  obtain ⟨target, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := Value.retargetFoldedAdtIn hD hΩ (Or.inr rfl)
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by simp, fun h => (h rfl).elim⟩))) hT hr hwf hfree hcon
  exact ⟨target, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- `Value.retargetFoldedAdt` for a constructor with existential lifetimes whose hidden list
    `η⃗` has just been revealed (no lifetime of `η⃗` is hidden): Subtype-Adt unfolds it in the
    unsealed context (a non-empty list cannot be unfolded in a sealed one), and its fields are
    retargeted to `field_types(T_d, c, α⃗, τ⃗, η⃗)`. This is the LLBCα step of the simulation of
    Eval-Match-Adt, after the list is renamed onto BC's fresh `γ⃗_c` and revealed. -/
theorem Value.retargetFoldedAdtExists {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ Ω)
    (hT : D.HasTypeDecl T T_d)
    (hhid : ηs.toFinset ∩ Γ.hidden = ∅) (hseal : ηs ≠ [] → Γ.sealed = false)
    (hr : EnvRead Ω π (.adt T c false αs τs vs ηs τ_h_0?))
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false αs τs vs ηs τ_h_0?))
    (hfree : (Value.adt T c false αs τs vs ηs τ_h_0?).ListsFree Γ.toLftCtx)
    (hcon : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) :
    ∃ target : Value,
      Subtype D Δ Γ Α Ω.loanSet (.adt T c false αs τs vs ηs τ_h_0?) target ∧
      target.toBC = .cons T c τs (T_d.fieldTypes c αs τs (ηs.map some)) ∧
      Value.AllValidLifetimes Γ target ∧
      Value.WellFormed D Δ Γ Α target ∧
      target.MutLoanLinked D Δ Γ ∧
      target.MutBorrowLinked D Δ Γ Ω ∧
      target.SharedBorrowLinked D Δ Γ Ω ∧
      ∃ outs : List Value, target = .adt T c true none τs outs [] none ∧
        outs.length = vs.length ∧
        ∀ i (hi : i < vs.length) (ho : i < outs.length),
          ∃ Λ' : Finset LoanId, Subtype D Δ Γ.seal Α Λ' vs[i] outs[i] :=
  Value.retargetFoldedAdtIn hD hΩ (Or.inl rfl)
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hhid, hseal⟩))) hT hr hwf hfree hcon

end BorrowCheck.LLBCA

end
