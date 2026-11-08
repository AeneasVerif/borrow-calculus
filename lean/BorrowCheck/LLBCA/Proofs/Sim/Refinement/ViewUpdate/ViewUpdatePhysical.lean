/- Physical constructor unfolding at the enclosing-loan index. -/
module

public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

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

/-- A physically reached folded ADT can be unfolded to its declared constructor
    at exactly the index supplied by its local well-formedness proof.

    Each field is retargeted from its ordinary `HasType` witness. Freshness
    includes the whole source environment and all previously produced fields.
    The result retains local well-formedness, lifetime validity, and linkage
    to the original environment; no shared-typing-to-ordinary-subtyping
    implication is assumed. -/
theorem Value.retargetFoldedAdt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {vs : List Value}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ Ω)
    (hT : D.HasTypeDecl T T_d)
    (hr : EnvRead Ω π (.adt T c false (some (αs, θ₀)) τs vs [] none φ))
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false (some (αs, θ₀)) τs vs [] none φ))
    (hal : Value.AllValidLifetimes Γ (.adt T c false (some (αs, θ₀)) τs vs [] none φ))
    (hHL : (Value.adt T c false (some (αs, θ₀)) τs vs [] none φ).HiddenLive Γ) :
    Value.Retargets D Δ Γ Α Ω Ω.loanSet (.adt T c false (some (αs, θ₀)) τs vs [] none φ)
      (.cons T c τs (T_d.fieldTypes c αs τs [])) := by
  have hex := hwf.adt_ctorExists_nil hT
  obtain ⟨T_d', hT', hshape, hαs, hτs, hclt, -, -, hlen, hcompat, htyped, hwfs, hhead⟩ := hwf
  have hdecl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
  subst T_d'
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.map_nil]
    at hlen hcompat htyped
  let targetTypes := T_d.fieldTypes c αs τs []
  have hlenT : vs.length = targetTypes.length := hlen
  let Good := fun (outs : List Value) (i : Nat)
      (hi : i < vs.length) (hiTarget : i < targetTypes.length)
      (hiOut : i < outs.length) =>
    Subtype D Δ Γ Α
        ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (outs.take i)).loanSet) vs[i] outs[i] ∧
      outs[i].toBC = targetTypes[i] ∧
      Value.AllValidLifetimes Γ outs[i] ∧
      Value.WellFormed D Δ Γ Α outs[i] ∧
      outs[i].MutBorrowLinked D Δ Γ Ω ∧
      outs[i].SharedBorrowLinked D Δ Γ Ω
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
            (BC.Values.AllValidLifetimes.of_mem hal.2.1) c (γs := []) (fun _ hγ => by simp at hγ)
            (List.getElem_mem hiTarget)
        obtain ⟨target, hsubTarget, htoTarget, halTarget,
            hwfTarget, -, hmutTarget, hsharedTarget⟩ :=
          BC.Subtype.retargetValue (htyped trivial i hiSource hiTarget) (Ω := Ω) rfl
            (Values.AllValidLifetimes.get hal.2.2.2.2 i hiSource)
            (Values.WellFormed.get hwfs i hiSource)
            (hΩ.mutBorrowLinked_of_envRead hr_i)
            (hΩ.sharedBorrowLinked_of_envRead hr_i) hvalid_i hal_i hD
            (fun η hη => hHL η (by
              simp only [Value.hidden, List.nil_append]
              exact Values.mem_hidden_of_getElem hiSource hη))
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
            (show Subtype D Δ Γ Α
                ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet) vs[i] target ∧
              target.toBC = targetTypes[i] ∧
              Value.AllValidLifetimes Γ target ∧
              Value.WellFormed D Δ Γ Α target ∧
              target.MutBorrowLinked D Δ Γ Ω ∧
              target.SharedBorrowLinked D Δ Γ Ω from
              ⟨hsubTarget, htoTarget, halTarget, hwfTarget, hmutTarget, hsharedTarget⟩)
  obtain ⟨outs, hlenOut, hgood⟩ := build vs.length le_rfl
  have hlenTarget : outs.length = targetTypes.length := by omega
  have hto_out : (Value.adt T c true none τs outs [] none false).toBC =
      .cons T c τs targetTypes := by
    simp only [Value.toBC]
    exact congrArg (BC.Value.cons T c τs)
      (Values.toBC_map_eq hlenTarget (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.1))
  have hheader : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp [(hαs αs θ₀ rfl).1], hτs.symm⟩,
      (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlayout :
      (BC.Value.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs).WellFormedL
        D Δ.toBC :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτs.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlenLayout : targetTypes.length =
      (T_d.fieldTypes c (List.replicate T_d.lifetimes.length none) τs []).length := by
    simp only [targetTypes, BC.TypeDecl.fieldTypes, List.length_map]
  have hwf_out : Value.WellFormed D Δ Γ Α (.adt T c true none τs outs [] none false) := by
    refine ⟨T_d, hT, by simp, by simp, hτs, hclt, fun _ => ⟨rfl, rfl, rfl⟩, by simp, ?_, ?_,
      by simp, Values.WellFormed.of_get (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.2.2.1), hhead⟩
    · simp only [↓reduceIte, show List.replicate (T_d.ctorExists c).length none =
        T_d.emptyExistsArgs c from rfl, BC.TypeDecl.fieldTypes_emptyExistsArgs]
      exact hlenTarget.trans hlenLayout
    simp only [↓reduceIte, show List.replicate (T_d.ctorExists c).length none =
      T_d.emptyExistsArgs c from rfl, BC.TypeDecl.fieldTypes_emptyExistsArgs]
    intro k hk hk'
    show BC.Compat D outs[k].toBC
      (T_d.fieldTypes c (List.replicate T_d.lifetimes.length none) τs [])[k]
    rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
    have hcl : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hhead τ hτ).closed _
    exact BC.TypeDecl.fieldTypes_compatRec hD hT hheader hlayout rfl hcl hcl k (by
      change k < targetTypes.length
      omega) hk'
  refine ⟨.adt T c true none τs outs [] none false,
    .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => .refl rfl)
      (by simp) (fun h => (h rfl).elim) (by simp) (by simp) (fun _ => ⟨T_d, hT, hex⟩)
      hlenOut.symm
      (fun i hi => (hgood i hi hi (by omega) (by omega)).1)
      (by simp), hto_out,
    ⟨by simp [BC.LftLiveOpt], Values.AllValidLifetimes.of_get (fun i hi =>
      (hgood i (by omega) (by omega) (by omega) hi).2.2.1)⟩,
    hwf_out, hwf_out.mutLoanLinked, ?_, ?_⟩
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
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.2 hread
    | _ => simp only [reduceCtorEq] at *

end BorrowCheck.LLBCA

end
