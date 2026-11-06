/-
  BorrowCheck.BC.Proofs.Basic — Proof-only definitions and theorems moved out of the definition layer
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.StrongReorganization

@[expose] public section

namespace BorrowCheck.BC

/-- The static lifetime -/
def Lifetime.static : Lifetime := ⟨ "static" ⟩

/-- Derived Lft-Le-Dead, not a primitive rule. -/
@[grind →]
theorem LftDead.leDead {Γ : LftCtx} {α β : Option Lifetime}
    (hdead : LftDead Γ α) (hle : LftLe Γ β α) : LftDead Γ β := by
  induction hle with
  | refl heq => exact heq ▸ hdead
  | assum hc =>
      cases hdead with
      | mem hn => exact False.elim (hn (Γ.liveValid _ hc).2)
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁ (ih₂ hdead)
  | deadLe hd => exact hd

@[rules_ext LftLe "Lft" 3, docRule "Eq"]
theorem lftEqRule
    {Γ : LftCtx} {α β : Option Lifetime}
    (hleft : LftLe Γ α β)
    (hright : LftLe Γ β α) :
    LftEq Γ α β :=
  ⟨hleft, hright⟩

/-- A nonempty instantiated endpoint is the image of a declared binder. -/
@[grind →]
theorem TypeDecl.lftArg_some_bound {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {α : Lifetime} {β : L}
    (h : T_d.lftArg αs α = some β) :
    ∃ b ∈ T_d.lifetimes, T_d.lftArg αs b.name = some β := by
  cases hi : T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [TypeDecl.lftArg, hi] at h
  | some i =>
      have hsome : (T_d.lifetimes.findIdx? (fun b => b.name = α)).isSome = true :=
        by simp [hi]
      rw [List.findIdx?_isSome, List.any_eq_true] at hsome
      obtain ⟨b, hb, hname⟩ := hsome
      have heq : b.name = α := by simpa using hname
      exact ⟨b, hb, heq ▸ h⟩

/-- Is this value a bottom? -/
def Value.isBot : Value → Bool
  | .bot _ => true
  | _ => false

abbrev Values.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed D Δ

/-- `Γ ⊢ live(τ⃗)`: `Γ ⊢ live(τ)` lifted pointwise to lists of types. -/
@[typst "jalllive" [true, true]]
def Values.AllLiveLifetimes (Γ : LftCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ

/-- Extend a path with further projections: `π ++ pe = ⟨π.pos, π.projs ++ pe⟩`. -/
instance : HAppend Path PathElems Path where
  hAppend π pe := ⟨π.pos, π.projs ++ pe⟩

/-! ### Path prefixes and disjointness

We reuse Mathlib's list prefix definition `π <+: π'` (`List.IsPrefix`) to define
the prefix relation between two `PathElems`. -/

/-- Two value paths are disjoint iff neither is a prefix of the other. -/
def PathElems.Disjoint (π π' : PathElems) : Prop :=
  ¬ (π <+: π') ∧ ¬ (π' <+: π)

/-- `p ≺ p'`: environment-path prefix. -/
def Path.IsPrefix (p p' : Path) : Prop :=
  p.pos = p'.pos ∧ p.projs <+: p'.projs

/-- Two environment paths are disjoint iff neither is a prefix of the other. -/
@[typst "pdisjoint" [true, true] false]
def Path.Disjoint (p p' : Path) : Prop :=
  ¬ p.IsPrefix p' ∧ ¬ p'.IsPrefix p

/-- Lifetime ending selects exactly the killed target context. -/
@[typst "lend" [true, true] false]
noncomputable def LftCtx.endLifetimes (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  Γ.killSet Alpha

end BorrowCheck.BC

end
