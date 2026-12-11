module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.NUnfoldFF487

/-!
# R10.3 against the chain walks' leftovers (m482I, ported in round m487A)

`reports/bc3-wI-m482.md` cp. 6 (kernel-checked there in scratch, ported unchanged): DESC-TRACK
started at `∅` from R10.3's node fact (`Value.fieldDescTr_of_ff_m482I`), and **every leftover
`Env.ChainLeftLS_m476A` of the loan-spine chain walk admits NUNFOLD** under R10.3
(`Env.chainLeftLS_nunfold_m482I`) — R2's key step, once R10.3 is available in the walks.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

/-- **DESC-TRACK started at `∅`** from the R10.3 node fact (the fold's fields typed at `∅`): the
    reached index is then bounded by the field type's lifetimes alone (`ArlBound Γ ∅ τ`). -/
theorem Value.fieldDescTr_of_ff_m482I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {R : PathElems} {R' : BC.PathElems} {u : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hff : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedFieldsLocal D Δ Γh)
    (hk : k < vs.length) (hsR : vs[k].SLPathFP R R') (hru : Read vs[k] R u) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescTr_m457I D Δ.toBC Γh ∅ vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' u.toBC := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, -, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hty := hff T n αs θ₀ τs vs ηs none φ T_d rfl hT k hk hk'
  have hty' : BC.Subtype D Δ.toBC Γh ∅ vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    simpa only [HasType, BC.LftCtx.killOpt] using hty
  exact ⟨T_d, hT, hk', BC.SubtypeTF.fieldDescTr_m457I hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hru) hfwf (hty'.toTransFree hD hfwf)⟩

/-- **Under R10.3 every leftover of the loan-spine chain walk admits NUNFOLD** (exit cascade kind 10):
    in each disjunct of `Env.ChainLeftLS_m476A` the nested fold `K` is a one-constructor
    existential-free struct, hence (well-formedness) has no hidden lifetime, and
    `Env.nestedUnfoldLSF_m482I` applies on its segment whatever mutable borrows it crosses. -/
theorem Env.chainLeftLS_nunfold_m482I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {G : Option Lifetime → Prop} {Ω : Env} {root : Value} {π : Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hffe : root.FoldedFieldsAtEmpty D Δ (Env.hctx Γ Ω))
    (hcf : ∀ Q₀ k₀ R S, π.projs = Q₀ ++ .field k₀ :: (R ++ S) →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k₀ :: R⟩)
    (hL : Env.ChainLeftLS_m476A D Δ Γ G Ω root π) :
    ∃ out, Env.NestedUnfoldStep_m468A D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, R, S, R', k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, T_d₀, hk₀, hk₀', T, n, αs, θ, τs, vs,
    ηs, φ, hπ, -, hrK, hpin, -, hR, hrN, -, hcase⟩ := hL
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hQ₀ : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpin
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfN := Value.WellFormed.read_at_spine hrN (hwfK₀.foldedField hk₀).1
    (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
  have hwfN' := hwfN
  obtain ⟨T_d, hT, -, -, -, hn, -, hcons, -⟩ := hwfN'
  -- every disjunct: `K`'s declaration is a one-constructor existential-free struct
  have hstruct : T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] := by
    rcases hcase with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ |
      ⟨-, -, -, T_d', hT', -, -, -, h1, h2, -⟩ | ⟨-, -, -, -, -, hs, -⟩
    · exact hs T_d hT
    · cases hT.unique hT'
      exact ⟨h1, h2⟩
    · exact hs T_d hT
  have hn0 : n = 0 := by
    have := hstruct.1
    omega
  subst hn0
  have hηs : ηs = [] := by
    have := (hcons rfl).1
    rw [hstruct.2] at this
    exact List.length_eq_zero_iff.mp this
  subst hηs
  obtain ⟨f₀', out, -, -, -, hstep⟩ := Env.nestedUnfoldLSF_m482I hwf hk₀ hget hcur
    (hcf Q₀ k₀ R S hπ) hQ₀ hrK hR hffe hrN hT hstruct.2
  exact ⟨out, hstep⟩


/-- `Env.chainLeftLS_nunfold_m482I` from the environment's R10.3 (round m487A). -/
theorem Env.chainLeftLS_nunfold_ff_m487A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {G : Option Lifetime → Prop} {Ω : Env} {root : Value} {π : Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hcf : ∀ Q₀ k₀ R S, π.projs = Q₀ ++ .field k₀ :: (R ++ S) →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k₀ :: R⟩)
    (hL : Env.ChainLeftLS_m476A D Δ Γ G Ω root π) :
    ∃ out, Env.NestedUnfoldStep_m468A D Δ Γ i Ω (Ω.update i out) :=
  Env.chainLeftLS_nunfold_m482I hwf hget hcur
    (Value.foldedFieldsAtEmpty_iff_ffar.mpr (hff.root_m487A hget)) hcf hL

end BorrowCheck.LLBCA

end
