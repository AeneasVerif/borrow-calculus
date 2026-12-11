module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLoanSpineCore250

/-! # R10.3 round I, round m529B: the data of a carried P-RELAX (definitions only)

Proof-only (`reports/bc3-wB-m529.md`). Placed low in the import graph so that the P-RELAX
producers (`Reorg/FoldPassLoanSpine.lean`) can export the data that `Env.relaxFF_m529B`
(`Reorg/FoldPassFF529a.lean`) reads. -/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m529B): the declaration is NOT a one-constructor existential-free structure
    (no structure round trip applies to its ADT types). -/
def TypeDecl.NonStruct_m529B (T_d : TypeDecl) : Prop :=
  ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only (round m529B): **a P-RELAX carried under R10.3** — `Env.RelaxStepAtDepthF`'s data
    in the subject's binding, the relaxed fold `K₁` at an `SLPathFP` path `P` of the field above
    the subject (`π_b.projs = Q ++ field k :: (P ++ S)`), its declaration not a one-constructor
    existential-free structure. -/
def Env.RelaxStepGood_m529B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (π_b : Path)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P S : PathElems) (P' : BC.PathElems) (T₁ : String) (n₁ : Nat)
    (αs₁ αs'₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value)
    (ηs₁ : List Lifetime) (φ₁ : Bool) (T_d₁ : BC.TypeDecl) (f' : Value),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    vs[k].SLPathFP P P' ∧ π_b.projs = Q ++ .field k :: (P ++ S) ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧ T_d₁.NonStruct_m529B ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) T₁ T_d₁ n₁
      αs₁ αs'₁ τs₁ τs'₁ ηs₁ ∧
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update π_b.pos out

/-- Proof-only (round m529B): `Env.RelaxStepGood_m529B` along a STRUCTURAL path (the shape of
    `fold_pass_invisibleFold_relax`). -/
def Env.RelaxStepGoodS_m529B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (π_b : Path)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P S : PathElems) (T₁ : String) (n₁ : Nat)
    (αs₁ αs'₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value)
    (ηs₁ : List Lifetime) (φ₁ : Bool) (T_d₁ : BC.TypeDecl) (f' : Value),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    vs[k].StructAlong P ∧ π_b.projs = Q ++ .field k :: (P ++ S) ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧ T_d₁.NonStruct_m529B ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) T₁ T_d₁ n₁
      αs₁ αs'₁ τs₁ τs'₁ ηs₁ ∧
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update π_b.pos out

end BorrowCheck.LLBCA

end
