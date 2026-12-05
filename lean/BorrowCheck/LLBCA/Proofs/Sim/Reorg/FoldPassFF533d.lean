module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF529d
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

/-! # R10.3 round I, round m533B: the NUNFOLD candidate (low in the import graph)

Proof-only (`reports/bc3-wB-m533.md`). The candidate of the pass's NUNFOLD-first choice under
R10.3 (`fold_pass_unfoldFF_m533B`, `Reorg/FoldPassFF533a.lean`), and the fact that a
one-constructor existential-free structure nested at a loan spine of a field in the current frame
is one. Placed low so that the P-RELAX producers (`Reorg/FoldPassInvisible.lean`) can export it. -/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Proof-only (round m533B): **a NUNFOLD candidate of the pass** — in a current-frame named binding,
    an existential-free nested fold `K₁` (unanchored, no existentials) at a loan spine `R` of the
    field `k₀` of the unanchored fold `K₀` read at `Q₀` along a folded spine. -/
def Env.UnfoldCand_m533B (D : BC.DeclCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (Q₀ R : PathElems) (k₀ : Nat) (T₀ : String)
    (n₀ : Nat) (αs₀ : List (Option Lifetime)) (θ₀ : BC.Ty) (τs₀ : List BC.Ty)
    (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool) (hk₀ : k₀ < vs₀.length) (T : String)
    (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (φ : Bool) (T_d : BC.TypeDecl),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧
    vs₀[k₀].LoanSpineAlong false R ∧
    Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ) ∧
    D.HasTypeDecl T T_d ∧ T_d.ctorExists n = []

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **A one-constructor existential-free structure at a loan spine of a field is a NUNFOLD
    candidate** (round m533B): in a current-frame named binding, the fold `K` at a folded spine
    (unanchored: `Env.HiddenWf`), the nested fold `K₁` at the loan spine `P` of its field `k`,
    unanchored, well formed at some index (so it has no existentials). -/
theorem Env.UnfoldCand_m533B.of_struct {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {T₁ : String} {n₁ : Nat} {αs₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
    {τs₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
    {T_d₁ : BC.TypeDecl} {Γ' : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hwf₁ : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ Γ' Α ad)
    (hT₁ : D.HasTypeDecl T₁ T_d₁) (hst : ¬ T_d₁.NonStruct_m529B) :
    Env.UnfoldCand_m533B D Ω := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden hQ.var_bot_not_mem.2 (hhw.2.2.2 _ _ hmem)
  obtain ⟨hlen1, hex0⟩ : T_d₁.constructors.length = 1 ∧ T_d₁.ctorExists 0 = [] := by
    by_contra hn
    exact hst hn
  obtain ⟨T_d', hT', -, -, -, hn₁, -, hη, -⟩ := hwf₁
  cases hT₁.unique hT'
  have hn0 : n₁ = 0 := by omega
  subst hn0
  obtain ⟨hηl, -, -⟩ := hη rfl
  rw [hex0, List.length_nil, List.length_eq_zero_iff] at hηl
  subst hηl
  exact ⟨i, x, root, Q, P, k, T, n, αs, θ₀, τs, vs, ηs, φ, hk, T₁, 0, αs₁, θ₁, τs₁, vs₁, φ₁, T_d₁,
    hcur, hget, hQ, hrK, hP, hrc, hT₁, hex0⟩

end BorrowCheck.LLBCA

end
