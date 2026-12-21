/-
  BorrowCheck.BC.Proofs.ReorgLegacy — reorganizations as the reflexive-transitive
  closure of the direct rules.

  The definition layer states the reorganization judgement `Reorg` as in the
  reference: one inductive judgement whose rules include Reorg-Refl and
  Reorg-Trans. The proofs were written against an earlier presentation, where
  `Reorg` was the reflexive-transitive closure of a judgement `DirectReorg`
  holding the other rules. This module restores that presentation in the proof
  layer: `DirectReorg` (the former direct rules, with the former freshness
  predicate `LftCtx.fresh`, equivalent to `α ∉ Γ`), the inclusion
  `DirectReorg.toReorg`, the conversions `Reorg.toRTG`/`Reorg.ofRTG` with the
  reflexive-transitive closure, the closure combinators (`Reorg.single`,
  `Reorg.tail`, `Reorg.head`) and the eliminators `Reorg.legacyRec`
  (on the last step, registered as the default `induction` eliminator) and
  `Reorg.headInduction` (on the first step).
-/
module

public import BorrowCheck.BC.Reorganization
public import Mathlib.Logic.Relation

@[expose] public section

namespace BorrowCheck.BC

/-- `α` is fresh for `Γ`: neither live nor frozen, and absent from every
    constraint (the former side condition of Reorg-FreshLifetime). Equivalent to
    `α ∉ Γ` (`LftCtx.fresh_iff`). -/
def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints, c.shorter ≠ α ∧ c.longer ≠ α

theorem LftCtx.fresh_iff {Γ : LftCtx} {α : Lifetime} : Γ.fresh α ↔ α ∉ Γ := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun hf => h (Γ.frozenLive hf), fun c hc => ⟨fun he => ?_, fun he => ?_⟩⟩
    · exact h (he ▸ (Γ.liveValid c hc).1)
    · exact h (he ▸ (Γ.liveValid c hc).2)

/-- The reorganization rules other than Reorg-Refl and Reorg-Trans, with their
    former premises. -/
inductive DirectReorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      NoOutliveFrozen Γ Alpha →
      Env.Endable D Δ (Γ.kill Alpha) Ω →
      Env.EndLifetimes D (Γ.kill Alpha) Ω Ω' →
      Γ' = Γ.kill Alpha →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | equiv :
      LftCtx.Le Γ Γ' →
      LftCtx.Le Γ' Γ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      (hfresh : Γ.fresh α) →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      (hα : LftLive Γ α) →
      (hβ : LftLive Γ β) →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      Γ' = LftCtx.substLifetimes σ Γ →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | eliminateLifetime : ∀ {α : Lifetime},
      α ∉ Γ.frozen →
      α ∉ Ω.lifetimes →
      Γ' = Γ.remove α →
      (∀ β γ : Lifetime, β ≠ α → γ ≠ α →
        LftLe Γ (some β) (some γ) → LftLe Γ' (some β) (some γ)) →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | subtype :
      Γ' = Γ →
      Env.Subtype D Δ Γ Ω Ω' →
      Env.ValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | fold : ∀ {p : Place} {π : Path} {τ τ' : Ty} {γs : List Lifetime},
      Env.PlaceProj Γ Ω p .mut τ π →
      Fold D Δ Γ γs τ τ' →
      γs.toFinset ⊆ Γ.live →
      γs.toFinset ∩ Γ.frozen = ∅ →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
        c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset) →
      (γs ≠ [] → Env.Endable D Δ Γ Ω) →
      Env.Write Ω π τ' Ω' →
      Γ' = Γ.kill γs.toFinset →
      Env.ValidLifetimes Γ' Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | unfold : ∀ {p : Place} {π : Path} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty} {T_d : TypeDecl} {γs : List Lifetime},
      Env.PlaceProj Γ Ω p .mut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      Fresh (T_d.ctorExists 0).length γs Γ.lifetimes →
      Γ' = Γ.extend γs [] →
      Env.Write Ω π (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | forgetMutBorrow : ∀ {p : Place} {π : Path} {β : Lifetime} {τ_p τ_c : Ty} {n : Nat}
      {Pis : List PathElems} {γss : List (List Lifetime)} {τs υs υs' : List Ty}
      {H : Finset Lifetime},
      Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π →
      (hlenPi : Pis.length = γss.length) →
      (hlenγ : γss.length = n) →
      (hlenτ : τs.length = n + 1) →
      (hlenυ : υs.length = n) →
      (hlenυ' : υs'.length = n) →
      τs[0] = τ_c →
      H = γss.flatten.toFinset →
      (∀ k (hk : k < n),
        NoBorrowLoanPath τs[k] Pis[k] ∧
        Ty.Read τs[k] Pis[k] υs[k] ∧
        Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
        Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1]) →
      γss.flatten.Nodup →
      H ⊆ Γ.live →
      H ∩ Γ.frozen = ∅ →
      β ∉ H →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) →
      H ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅ →
      (H ≠ ∅ → Env.Endable D Δ Γ Ω) →
      Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p →
      Forgettable D Δ (Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : LftConstraint))))
        ∅ true τ_c →
      Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω' →
      Γ' = Γ.kill H →
      Env.ValidLifetimes Γ' Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshSymbolic : ∀ {s : SymbolicId} {p : Place} {π : Path} {τ_lit : Literal.Ty},
      s ∉ Ω.symbolicIds →
      Env.PlaceProj Γ Ω p .mut (.lit τ_lit) π →
      Env.Write Ω π (.symbolic s τ_lit) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseTrue : ∀ {s : SymbolicId} {p p' : Place} {π π' : Path} {τ τ' : Ty},
      Env.PlaceProj Γ Ω p .immut (.symbolic s (.val (.bool true))) π →
      Env.PlaceProj Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ →
      Env.Write Ω π' (.ifThenElse s τ τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseFalse : ∀ {s : SymbolicId} {p p' : Place} {π π' : Path} {τ τ' : Ty},
      Env.PlaceProj Γ Ω p .immut (.symbolic s (.val (.bool false))) π →
      Env.PlaceProj Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ →
      Env.Write Ω π' (.ifThenElse s τ' τ) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- A direct rule is a reorganization. -/
theorem DirectReorg.toReorg {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' := by
  cases h with
  | endLifetimes hno hend hΩ hΓ => exact .endLifetimes hno hend hΩ hΓ
  | equiv hle hle' hΩ =>
      subst hΩ
      exact .equiv hle hle'
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ hΩ
      exact .freshLifetime (LftCtx.fresh_iff.mp hfresh)
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ hΩ
      exact .addConstraint hα hβ
  | collapseLifetimes hmap heq hfr hfixed hΓ hΩ =>
      subst hΓ hΩ
      exact .collapseLifetimes hmap heq hfr hfixed
  | eliminateLifetime hfr hα hΓ hle hΩ =>
      subst hΩ
      exact .eliminateLifetime hfr hα hΓ hle
  | substLifetimes hinj hfixed hΓ hΩ => exact .substLifetimes hinj hfixed hΓ hΩ
  | subtype hΓ hsub hval =>
      subst hΓ
      exact .subtype hsub hval
  | fold hacc hf hl hfr hc he hw hΓ hv => exact .fold hacc hf hl hfr hc he hw hΓ hv
  | unfold hacc hd h1 hfr hΓ hw => exact .unfold hacc hd h1 hfr hΓ hw
  | forgetMutBorrow hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hk hnd hl hfr hβ hc hd he hs hf hw hΓ hv =>
      exact .forgetMutBorrow hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hk hnd hl hfr hβ hc hd he hs hf hw hΓ hv
  | freshSymbolic hs hacc hw hΓ =>
      subst hΓ
      exact .freshSymbolic hs hacc hw
  | addIfThenElseTrue hacc hacc' hc hv hw hW hΓ =>
      subst hΓ
      exact .addIfThenElseTrue hacc hacc' hc hv hw hW
  | addIfThenElseFalse hacc hacc' hc hv hw hW hΓ =>
      subst hΓ
      exact .addIfThenElseFalse hacc hacc' hc hv hw hW

/-- The reflexive-transitive closure of the direct rules, on pairs. -/
abbrev DirectReorgRTG (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (Γ' : LftCtx)
    (Ω' : Env) : Prop :=
  Relation.ReflTransGen (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-- A reorganization is a sequence of direct rules. -/
theorem Reorg.toRTG {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') :
    DirectReorgRTG D Δ Γ Ω Γ' Ω' := by
  induction h using Reorg.rec with
  | refl => exact .refl
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | endLifetimes hno hend hΩ hΓ => exact .single (.endLifetimes hno hend hΩ hΓ)
  | equiv hle hle' => exact .single (.equiv hle hle' rfl)
  | freshLifetime hfresh => exact .single (.freshLifetime (LftCtx.fresh_iff.mpr hfresh) rfl rfl)
  | addConstraint hα hβ => exact .single (.addConstraint hα hβ rfl rfl)
  | collapseLifetimes hmap heq hfr hfixed =>
      exact .single (.collapseLifetimes hmap heq hfr hfixed rfl rfl)
  | eliminateLifetime hfr hα hΓ hle =>
      exact .single (.eliminateLifetime hfr hα hΓ hle rfl)
  | substLifetimes hinj hfixed hΓ hΩ => exact .single (.substLifetimes hinj hfixed hΓ hΩ)
  | subtype hsub hval => exact .single (.subtype rfl hsub hval)
  | fold hacc hf hl hfr hc he hw hΓ hv => exact .single (.fold hacc hf hl hfr hc he hw hΓ hv)
  | unfold hacc hd h1 hfr hΓ hw => exact .single (.unfold hacc hd h1 hfr hΓ hw)
  | forgetMutBorrow hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hk hnd hl hfr hβ hc hd he hs hf hw hΓ hv =>
      exact .single (.forgetMutBorrow hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hk hnd hl hfr hβ hc hd he hs hf hw hΓ hv)
  | freshSymbolic hs hacc hw => exact .single (.freshSymbolic hs hacc hw rfl)
  | addIfThenElseTrue hacc hacc' hc hv hw hW =>
      exact .single (.addIfThenElseTrue hacc hacc' hc hv hw hW rfl)
  | addIfThenElseFalse hacc hacc' hc hv hw hW =>
      exact .single (.addIfThenElseFalse hacc hacc' hc hv hw hW rfl)

/-- A sequence of direct rules is a reorganization. -/
theorem Reorg.ofRTG {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : DirectReorgRTG D Δ Γ Ω Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' := by
  have key : ∀ (t : LftCtx × Env), Relation.ReflTransGen
      (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) (Γ, Ω) t →
      Reorg D Δ Γ Ω t.1 t.2 := by
    intro t hr
    induction hr with
    | refl => exact .refl
    | tail _ hbc ih => exact .trans ih hbc.toReorg
  exact key (Γ', Ω') h

theorem Reorg.iff_RTG {Γ Γ' : LftCtx} {Ω Ω' : Env} :
    Reorg D Δ Γ Ω Γ' Ω' ↔ DirectReorgRTG D Δ Γ Ω Γ' Ω' :=
  ⟨Reorg.toRTG, Reorg.ofRTG⟩

theorem Reorg.single {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : DirectReorg D Δ Γ Ω Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  h.toReorg

theorem Reorg.tail {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env} (h : Reorg D Δ Γ Ω Γ₁ Ω₁)
    (hd : DirectReorg D Δ Γ₁ Ω₁ Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  .trans h hd.toReorg

theorem Reorg.head {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env} (hd : DirectReorg D Δ Γ Ω Γ₁ Ω₁)
    (h : Reorg D Δ Γ₁ Ω₁ Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  .trans hd.toReorg h

/-- Induction on a reorganization, on its last direct step. -/
@[induction_eliminator]
theorem Reorg.legacyRec {Γ : LftCtx} {Ω : Env}
    {motive : (Γ' : LftCtx) → (Ω' : Env) → Reorg D Δ Γ Ω Γ' Ω' → Prop}
    (refl : motive Γ Ω .refl)
    (tail : ∀ {Γ₁ Γ' : LftCtx} {Ω₁ Ω' : Env} (h : Reorg D Δ Γ Ω Γ₁ Ω₁)
      (hd : DirectReorg D Δ Γ₁ Ω₁ Γ' Ω'), motive Γ₁ Ω₁ h → motive Γ' Ω' (h.tail hd))
    {Γ' : LftCtx} {Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') : motive Γ' Ω' h := by
  have key : ∀ (t : LftCtx × Env) (hr : Relation.ReflTransGen
      (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) (Γ, Ω) t),
      motive t.1 t.2 (Reorg.ofRTG hr) := by
    intro t hr
    induction hr with
    | refl => exact refl
    | @tail b c hab hbc ih => exact tail (Reorg.ofRTG hab) hbc ih
  exact key (Γ', Ω') h.toRTG

/-- Induction on a reorganization, on its first direct step. -/
theorem Reorg.headInduction {Γ' : LftCtx} {Ω' : Env}
    {motive : (Γ : LftCtx) → (Ω : Env) → Reorg D Δ Γ Ω Γ' Ω' → Prop}
    (refl : motive Γ' Ω' .refl)
    (head : ∀ {Γ Γ₁ : LftCtx} {Ω Ω₁ : Env} (hd : DirectReorg D Δ Γ Ω Γ₁ Ω₁)
      (h : Reorg D Δ Γ₁ Ω₁ Γ' Ω'), motive Γ₁ Ω₁ h → motive Γ Ω (Reorg.head hd h))
    {Γ : LftCtx} {Ω : Env} (h : Reorg D Δ Γ Ω Γ' Ω') : motive Γ Ω h := by
  have key : ∀ (s : LftCtx × Env) (hr : Relation.ReflTransGen
      (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s (Γ', Ω')),
      motive s.1 s.2 (Reorg.ofRTG hr) := by
    intro s hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact refl
    | head hab hbc ih => exact head hab (Reorg.ofRTG hbc) ih
  exact key (Γ, Ω) h.toRTG

end BorrowCheck.BC

end
