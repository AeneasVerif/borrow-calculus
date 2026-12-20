module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSync335
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax

/-!
# NRAISE-L then NORM at the End exit's walk (round m420A; `reports/bc3-wI-m414.md` ranks 2–3)

Crate HBV-L of `reports/bc3-wI-m414.md` (confirmed by `reports/bc3-wC-m417.md`): a current-frame
walk violator `M` in the field of an invisible folded value `K₁` whose LIFETIME-argument header
names a hidden lifetime (`W<'j>`), `K₁` nested in the field of a fold `K₀` whose field type at
`K₁`'s position is a raised instance (`W<∅>`). NORM's re-check against `K₁`'s own field type
(`&∅ mut u32 ≤ &'j mut u32`) fails; after NRAISE-L (cascade kind 6 since round m420A, the lifetime
arguments of `K₁` re-chosen along their variance) it succeeds against `K₁'`'s field type.

* `Env.NRaiseLNormCand_m414I` — the candidate (m414I's statement, with the path from `K₀`'s field
  to `K₁` STRUCTURAL and `K₀` unanchored, as `Env.NRaiseData_m335A`).
* `Env.nestedRaiseL_m420A` — the NRAISE-L step written from the candidate's data (the leaf
  from `Subtype.relaxFoldedHeader`, the producer twin of `Env.nestedRaise_m335A`).
* `Env.NoNRaiseLNorm_m414I` — the residue's new premise shape.

The walk-level closing theorem `Env.exitLiveWalk_nraiseLNorm_m414I` is in `ExitLive.lean` (it
reads `Env.WalkViolator` / `Env.WalkOutcome`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m414I, round m420A): **the NRAISE-L-then-NORM candidate of a walk violator** (the
    exit twin of the fold pass's `Env.FoldPassInvisibleFold` / `fold_pass_invisibleFold_relax`, one
    level): `M`'s pin path is `Q₀ ++ field k₀ :: R ++ field k :: P`; at `Q₀` an unanchored fold `K₀`
    (folded spine); at the STRUCTURAL path `R` of its field `k₀` an unanchored fold `K₁` (header
    `(αs₁, θ₁)`, type arguments `τs₁`); `M` at the `SLPathFP` path `P` of `K₁`'s field `k`. The
    re-chosen arguments `αs'₁`, `τs'₁` are P-RELAX's header data in `Γ^Ω` at `K₁`'s index
    (`Env.RelaxHeaderData`: the declared variances, or a structure round trip), are valid (round
    m446B, NRAISE-B: no erased-shape clause); `K₀`'s field re-checks with
    `K₁'` written at `R`; and `K₁'`'s field `k` with `M` NORMED at `P` re-checks against `K₁'`'s
    NEW field type (at the index of `K₁`'s position). At HBV-L: `K₀ = kk`, `R = []`, `K₁ = k`,
    `αs₁ = ['j] ↦ αs'₁ = [∅]` (covariant), `P = []`. -/
def Env.NRaiseLNormCand_m414I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (Q₀ R P : PathElems) (k₀ k : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime)
    (φ₀ : Bool) (hk₀ : k₀ < vs₀.length) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime) (φ₁ : Bool)
    (T_d₁ : BC.TypeDecl) (c c' f₀' : Value) (Q' : BC.PathElems),
    π.projs = Q₀ ++ .field k₀ :: (R ++ .field k :: P) ∧
    root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧
    vs₀[k₀].StructAlong R ∧
    Read vs₀[k₀] R (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    D.HasTypeDecl T₁ T_d₁ ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs₀[k₀] R)
      T₁ T_d₁ n₁ αs₁ αs'₁ τs₁ τs'₁ ηs₁ ∧
    (∀ v ∈ τs'₁, v.ValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ a ∈ αs'₁, BC.LftValid (Env.hctx Γ Ω) a) ∧
    Write vs₀[k₀] R (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f₀' ∧
    (∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
          f₀'.toBC (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) ∧
    vs₁[k]? = some c ∧ c.SLPathFP P Q' ∧
    Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
    k < (T_d₁.fieldTypesExists n₁ αs'₁ τs'₁ (ηs₁.map some)).length ∧
    (∀ (hk' : k < (T_d₁.fieldTypesExists n₁ αs'₁ τs'₁ (ηs₁.map some)).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root (Q₀ ++ .field k₀ :: R)) c'.toBC
        (T_d₁.fieldTypesExists n₁ αs'₁ τs'₁ (ηs₁.map some))[k])

/-- Proof-only (m414I, round m420A): **the residue's NRAISE-L premise** — in the current frame, no
    NRAISE-L-then-NORM candidate with a revealable path, `M`'s full form, or a root named in `E`
    (where NORM at `K₁'` gives the full form, `Env.normFullForm_endable_m348A`). Added to
    `Env.exitLiveWalk_folded_descRes_m398A` (dispatcher: `Env.exitLiveWalk_nraiseLNorm_m414I`); it
    refutes crate HBV-L. -/
def Env.NoNRaiseLNorm_m414I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop)
    (Ω : Env) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π →
    ¬ (Env.NRaiseLNormCand_m414I D Δ Γ Ω root π ℓ α₀ (some α) τ_p_0 τ_p w ∧
      (root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p ∨ E x))

/-- **NRAISE-L from its data** (round m420A; the producer twin of `Env.nestedRaise_m335A`): in the
    named binding `i` of the CURRENT frame, with (CF) at `K₁`'s position, the unanchored fold `K₁`
    at the structural path `R` of the field `k₀` of the unanchored fold `K₀` (folded spine `Q₀`),
    re-typed to `K₁'` (lifetime and type arguments `αs'₁`, `τs'₁` by P-RELAX's header data,
    valid; the leaf `Subtype.relaxFoldedHeaderData`), with `K₀`'s field re-checking, is written by
    one NRAISE-L step (round m446B: NRAISE-B, the erased shape may change). -/
theorem Env.nestedRaiseL_m420A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T₁ : String} {n₁ : Nat}
    {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value}
    {ηs₁ : List Lifetime} {φ₁ : Bool} {T_d₁ : BC.TypeDecl} {f₀' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k₀ :: R⟩)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].StructAlong R)
    (hrN : Read vs₀[k₀] R (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hT₁ : D.HasTypeDecl T₁ T_d₁)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs₀[k₀] R)
      T₁ T_d₁ n₁ αs₁ αs'₁ τs₁ τs'₁ ηs₁)
    (hτval : ∀ v ∈ τs'₁, v.ValidLifetimes (Env.hctx Γ Ω))
    (hαval : ∀ a ∈ αs'₁, BC.LftValid (Env.hctx Γ Ω) a)
    (hwP : Write vs₀[k₀] R (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f₀')
    (hre : ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
          f₀'.toBC (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Write root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) out ∧
      Write root (Q₀ ++ .field k₀ :: R)
        (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out ∧
      Env.NestedRaiseStep_m334I D Δ Γ i Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hnwf, -, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk₀ hR hrN
  obtain ⟨hleaf, hwf'⟩ := Subtype.relaxFoldedHeaderData hD hT₁ hdata hnwf
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  refine ⟨out, hwK, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK,
    x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T₁, n₁, αs₁, αs'₁, θ₁,
    τs₁, τs'₁, vs₁, ηs₁, φ₁, f₀', hget, hQ₀, hrK, hwK,
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀,
    Value.StructAlong.loanSpine R hR, hrN, hwP, hleaf, hwf', hτval, hαval, ?_, ?_, hcur, hcf,
    rfl⟩
  · exact fun h => absurd hcur (Nat.not_lt.mpr h)
  · intro T_d' hT' hk'
    simpa only [BC.LftCtx.killOpt] using hre T_d' hT' hk'

/-! ### The producer: an invisible fold below a visible one (round m420A, rank 2) -/

/-- Proof-only (round m420A): **the exit's invisible-fold shape** (the exit twin of the fold
    pass's `Env.FoldPassInvisibleFold`): `M`'s path is `Q₀ ++ field k₀ :: R ++ field k :: Q`; at
    the VISIBLE prefix `Q₀` a fold `K₀`; at the STRUCTURAL path `R` of its field `k₀` an unanchored
    fold `K` (header `(αs, θ)`); `M` at the STRUCTURAL path `Q` of `K`'s field `k`. `K₀`'s declared
    field type has, at `R`, an instance `K'` of `K`'s ADT (header `(αs', τs')`, the type arguments
    of the old one's erased shape), and the field type of `K'` has, at `Q`, a mutable-borrow type. -/
def Env.ExitInvisibleFold_m420A (D : BC.DeclCtx) (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ R Q : PathElems) (k₀ k : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (ζ₀ : Option Lifetime)
    (φ₀ : Bool) (f₀ : Value) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value),
    π.projs = Q₀ ++ .field k₀ :: (R ++ .field k :: Q) ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ ζ₀ φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧ f₀.StructAlong R ∧
    Read f₀ R (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.StructAlong Q ∧
    ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        ∃ (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
          BC.Ty.StructAt (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]
            (PathElems.toBCS R) (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC ∧
          τs'.map BC.Ty.eraseLifetimes = τs.map BC.Ty.eraseLifetimes ∧
          ∀ T_d, D.HasTypeDecl T T_d →
            ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
              ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
                BC.Ty.StructAt (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]
                  (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c)


/-! #### Self-contained index and region facts (the fold pass's `NormBad` kit is downstream of
`ExitLive.lean`; these are its exit-side twins, stated for a down-closed "good" predicate) -/

/-- A set of lifetimes all of whose members are good stays so under `filterLe` (its members are
    below members of the set), for a down-closed predicate. -/
theorem BC.LftSet.filterLe_good_m420A {Θ : BC.LftCtx} {G : Option Lifetime → Prop}
    (hG : ∀ x b, BC.LftLe Θ x b → G b → G x) {c : Option Lifetime} {Α : BC.LftSet}
    (h : ∀ μ ∈ Α, G μ) : ∀ μ ∈ BC.LftSet.filterLe Θ c Α, G μ := by
  intro μ hμ
  obtain ⟨-, -, b, hb, hμb⟩ := BC.LftSet.mem_filterLe.mp hμ
  exact hG μ b hμb (h b hb)

/-- Good indices stay good along a structural path of a BC value (`Ty.alphaS` only filters). -/
theorem BC.Ty.alphaS_good_m420A {Θ : BC.LftCtx} {G : Option Lifetime → Prop}
    (hG : ∀ x b, BC.LftLe Θ x b → G b → G x) :
    ∀ {σ Q u}, BC.Ty.StructAt σ Q u → ∀ {Α : BC.LftSet}, (∀ μ ∈ Α, G μ) →
      ∀ μ ∈ BC.Ty.alphaS Θ Α σ Q, G μ := by
  intro σ Q u hσ
  induction hσ with
  | nil => intro Α h; simpa only [BC.Ty.alphaS] using h
  | box _ ih => intro Α h; simpa only [BC.Ty.alphaS] using ih h
  | tuple hget _ ih => intro Α h; simpa only [BC.Ty.alphaS, hget] using ih h
  | cons hget _ ih => intro Α h; simpa only [BC.Ty.alphaS, hget] using ih h
  | mutBorrow _ ih =>
      intro Α h
      simpa only [BC.Ty.alphaS] using ih (BC.LftSet.filterLe_good_m420A hG h)

/-- Good indices stay good along a structural path of an LLBCα value (`Value.alphaAt` only
    filters there). -/
theorem Value.alphaAt_good_struct_m420A {Θ : BC.LftCtx} {G : Option Lifetime → Prop}
    (hG : ∀ x b, BC.LftLe Θ x b → G b → G x) :
    ∀ (R : PathElems) {v : Value} {Α : BC.LftSet}, v.StructAlong R → (∀ μ ∈ Α, G μ) →
      ∀ μ ∈ Value.alphaAt Θ Α v R, G μ
  | [], v, Α, _, h => by
      cases v with
      | _ => simpa only [Value.alphaAt] using h
  | e :: R, v, Α, hR, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hwR⟩ := hR
              simpa only [Value.alphaAt, hw] using Value.alphaAt_good_struct_m420A hG R hwR h
          | _ => exact hR.elim
      | box w =>
          cases e with
          | deref => simpa only [Value.alphaAt] using Value.alphaAt_good_struct_m420A hG R hR h
          | _ => exact hR.elim
      | mutBorrow _ α₀ _ _ _ w =>
          cases e with
          | deref =>
              simpa only [Value.alphaAt] using Value.alphaAt_good_struct_m420A hG R hR
                (BC.LftSet.filterLe_good_m420A hG h)
          | _ => exact hR.elim
      | adt T n cons h' τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hwR⟩ := hR
                  simpa only [Value.alphaAt, hw] using Value.alphaAt_good_struct_m420A hG R hwR h
              | _ => exact hR.elim
          | false =>
              cases e with
              | _ => exact hR.elim
      | _ =>
          cases e with
          | _ => exact hR.elim

/-- Good indices stay good along a VISIBLE path of an LLBCα value whose BC lifetimes are good: the
    index grows only by the regions of visible shared loans (lifetimes of the BC view). -/
theorem Value.alphaAt_good_visible_m420A {Θ : BC.LftCtx} {G : Option Lifetime → Prop}
    (hG : ∀ x b, BC.LftLe Θ x b → G b → G x) (hnone : G none) :
    ∀ (Q : PathElems) {v : Value} {Α : BC.LftSet}, v.VisibleAlong Q →
      (∀ y ∈ v.toBC.lifetimes, G (some y)) → (∀ μ ∈ Α, G μ) →
      ∀ μ ∈ Value.alphaAt Θ Α v Q, G μ
  | [], v, Α, _, _, h => by
      cases v with
      | _ => simpa only [Value.alphaAt] using h
  | e :: Q, v, Α, hvis, hlf, h => by
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hvis
      have hcl : ∀ y ∈ c.toBC.lifetimes, G (some y) := fun y hy =>
        hlf y (Value.toBC_lifetimes_visibleChildAt hc hy)
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at hc
              simpa only [Value.alphaAt, hc] using
                Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl
                (BC.LftSet.filterLe_good_m420A hG h)
          | _ => simp [Value.visibleChildAt] at hc
      | fakeMutLoan ℓ u =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | shrLoan vis ℓ α u =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              cases vis with
              | false =>
                  simpa only [Value.alphaAt, Bool.false_eq_true, if_false] using
                    Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
              | true =>
                  have hα : G α := by
                    cases α with
                    | none => exact hnone
                    | some x =>
                        refine hlf x ?_
                        simp only [Value.toBC, BC.Ty.lifetimes]
                        exact Finset.mem_union_left _ (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
                  have hins : ∀ μ ∈ insert α Α, G μ := by
                    intro μ hμ
                    rcases Finset.mem_insert.mp hμ with rfl | hμ
                    · exact hα
                    · exact h μ hμ
                  simpa only [Value.alphaAt, if_true] using
                    Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl hins
          | _ => simp [Value.visibleChildAt] at hc
      | resLoan res ℓ α₀ α τ_p u vis' β₀ β τ_f τs_f =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  simp only [Value.visibleChildAt, Option.some.injEq] at hc
                  subst hc
                  simpa only [Value.alphaAt] using Value.alphaAt_good_visible_m420A hG hnone Q hcQ
                    hcl (BC.LftSet.filterLe_good_m420A hG h)
              | false => simp [Value.visibleChildAt] at hc
          | _ => simp [Value.visibleChildAt] at hc
      | box u =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | adt T n cons hdr τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | true =>
                  simp only [Value.visibleChildAt] at hc
                  simpa only [Value.alphaAt, hc] using
                    Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
              | false => simp [Value.visibleChildAt] at hc
          | _ => simp [Value.visibleChildAt] at hc
      | variants T n τs vs V =>
          cases e with
          | field i =>
              have hc' : vs[i]? = some c := by
                simp only [Value.visibleChildAt] at hc
                split at hc
                · exact hc
                · cases hc
              simpa only [Value.alphaAt, hc'] using
                Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | ifThenElse s b u τ₀ τ₁ =>
          cases e with
          | ifThenElse =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_good_visible_m420A hG hnone Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | _ =>
          cases e with
          | _ => simp [Value.visibleChildAt] at hc


/-- Lifetimes of a type argument are lifetimes of the folded type list (the twin of
    `BC.List.mem_foldl_union_lifetimes`, downstream of `ExitLive.lean`). -/
theorem BC.List.mem_foldl_union_lifetimes_m420A {τs : List BC.Ty} {τ : BC.Ty} (hτ : τ ∈ τs) :
    ∀ (acc : Finset Lifetime), τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  have hmono : ∀ (l : List BC.Ty) (acc : Finset Lifetime),
      acc ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro l
    induction l with
    | nil => intro acc; exact subset_rfl
    | cons x l ih => intro acc; exact Finset.union_subset_left (ih (acc ∪ x.lifetimes))
  induction τs with
  | nil => cases hτ
  | cons x l ih =>
      intro acc
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact (Finset.subset_union_right).trans (hmono l _)
      · exact ih hτ _

/-- **A lifetime of an instantiated field type** is a header argument, an existential, or a
    lifetime of a type argument (the twin of `BC.TypeDecl.mem_fieldTypes_lifetimes`, downstream of
    `ExitLive.lean`). -/
theorem BC.TypeDecl.mem_fieldTypes_lifetimes_m420A {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {k : Nat}
    {τf : BC.Ty} (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τf) {y : Lifetime}
    (hy : y ∈ τf.lifetimes) : some y ∈ αs ∨ some y ∈ γs ∨ ∃ v ∈ τs, y ∈ v.lifetimes := by
  simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hk
  obtain ⟨τ₀, -, rfl⟩ := Option.map_eq_some_iff.mp hk
  rcases BC.Ty.mem_substDecl_lifetimes τ₀ hy with hα | hv
  · simp only [List.mem_map, List.mem_append] at hα
    obtain ⟨o, ho, he⟩ := hα
    have ho' : o = some y := by
      cases o with
      | none => simp [BC.LftVar.ofOpt] at he
      | some z => simpa [BC.LftVar.ofOpt] using he
    subst ho'
    rcases ho with ho | ho
    · obtain ⟨i, -, hi⟩ := List.mem_mapIdx.mp ho
      left
      cases hai : αs[i]? with
      | none => simp [hai] at hi
      | some o => simpa [hai, ← hi] using List.mem_of_getElem? hai
    · exact .inr (.inl ho)
  · exact .inr (.inr hv)

/-- Validity descends along a structural path of a BC type (the twin of
    `BC.Ty.StructAt.allValid_foldPass`, downstream of `ExitLive.lean`). -/
theorem BC.Ty.StructAt.allValid_m420A {Γ : BC.LftCtx} {τ u : BC.Ty} {R : BC.PathElems}
    (h : BC.Ty.StructAt τ R u) (hv : BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes Γ u := by
  induction h with
  | nil => exact hv
  | box _ ih => exact ih (BC.Ty.ValidLifetimes_box.mp hv)
  | tuple hget _ ih =>
      exact ih (BC.Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact ih (BC.Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (BC.Ty.ValidLifetimes_mutBorrow.mp hv).2.2

/-- `LftVar.ofOpt` is injective. -/
theorem BC.LftVar.ofOpt_injective_m420A : Function.Injective BC.LftVar.ofOpt := by
  intro a b h
  simpa only [BC.LftVar.toFree?_ofOpt] using congrArg BC.LftVar.toFree? h

/-- **The header data of P-RELAX from a trans-free subtyping between two headers of the same ADT**
    (the twin of `BC.SubtypeTF.relaxData_foldPass`, downstream of `ExitLive.lean`): Subtype-Refl /
    Subtype-Adt give the variance premises; the proof-only structure round trip
    (`adtStructAdt`: one constructor, no existential) gives the field-wise subtyping. -/
theorem BC.SubtypeTF.relaxData_m420A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {αs αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} (hT : D.HasTypeDecl T T_d) (hτwf : ∀ v ∈ τs, v.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ Γ (T_d.adtMode j .regular)
        (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ v ∈ τs', v.WellFormed D Δ)) ∨
    (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] ∧ αs.length = αs'.length ∧
      ∃ (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ v ∈ τs', v.WellFormed D Δ) ∧
      ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        BC.SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [BC.TypeDecl.fieldTypes_eq_substDecl,
              BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk))) := by
  have hinj := List.map_injective_iff.mpr BC.LftVar.ofOpt_injective_m420A
  cases h with
  | refl he =>
      simp only [BC.Ty.adt.injEq, true_and] at he
      obtain ⟨hα, rfl⟩ := he
      obtain rfl := hinj hα
      exact .inl ⟨rfl, rfl, fun _ _ => BC.LftComp.refl_self, fun _ _ => BC.SubtypeMV.refl_self,
        fun _ _ => BC.Compat.reflOld rfl, hτwf⟩
  | adt h0 h1 hd hlenα hα hlenτ hτ hfn hwf' hwf =>
      simp only [BC.Ty.adt.injEq] at h0 h1
      obtain ⟨rfl, hα0, rfl⟩ := h0
      obtain ⟨-, hα1, rfl⟩ := h1
      obtain rfl := hinj hα0
      obtain rfl := hinj hα1
      cases hT.unique hd
      have hMV : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ Γ (T_d.adtMode j .regular)
          (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
        intro j hj
        unfold BC.TypeDecl.adtMode
        split
        · exact hfn j hj ‹_›
        · exact (hτ j hj).toSubtypeV
      refine .inl ⟨hlenα, hlenτ, hα, hMV, fun j hj => ?_, fun v hv => ?_⟩
      · have hw := hwf j hj
        have hw' := hwf' j (hlenτ ▸ hj)
        exact (BC.Compat.iff_shape hw.toL hw'.toL hw.closed hw'.closed).mpr (hMV j hj).toShape
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hwf' j hj
  | adtStructAdt _ h0 h1 hd hone hex hlα hlα' hlenτ hcτ hwf' hfs =>
      simp only [BC.Ty.adt.injEq] at h0 h1
      obtain ⟨rfl, hα0, rfl⟩ := h0
      obtain ⟨-, hα1, rfl⟩ := h1
      obtain rfl := hinj hα0
      obtain rfl := hinj hα1
      cases hT.unique hd
      refine .inr ⟨hone, hex, hlα.trans hlα'.symm, hlenτ, hcτ, fun v hv => ?_, hfs⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hwf' j hj
  | _ => simp_all

/-- **NORM's leaf below a structural path, with a dead target region and an empty filter**
    (round m420A; `BC.SubtypeTF.replace_norm_struct_ok` with `NormBad` replaced by its two
    consequences, the target region dead once below the view and the filter below the view empty):
    the field with the borrow normed re-checks — or the typing crosses, at or above the borrow, a
    mutable borrow related only by Subtype-MutableBorrow-Dead-Right. -/
theorem BC.SubtypeTF.replace_norm_struct_m420A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Θ : BC.LftCtx} {Α : BC.LftSet} {a : Lifetime} {σ σ' τ τ_p τ_c τ'_p τ'_c : BC.Ty}
    {Q : BC.PathElems} {β : Option Lifetime}
    (hσQ : BC.Ty.StructAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c))
    (hwfσ : σ.WellFormed D Δ) (h : BC.SubtypeTF D Δ Θ Α σ τ)
    (hτQ : BC.Ty.StructAt τ Q (.mutBorrow β τ'_p τ'_c))
    (hβ : BC.LftLe Θ β (some a) → BC.LftDead Θ β)
    (hF : BC.LftSet.filterLe Θ (some a) (BC.Ty.alphaS Θ Α σ Q) = ∅)
    (hrep : BC.Ty.ReplaceAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c)
      (.mutBorrow (none : Option Lifetime) τ_p τ_c) σ') :
    BC.SubtypeTF D Δ Θ Α σ' τ ∨ BC.SubtypeTF.DeadRightAlong D Δ Θ Α σ τ (Q ++ [.deref]) ∨
      (BC.LftDead Θ β ∧
        BC.Forgettable D Δ Θ (BC.Ty.alphaS Θ Α σ Q) false
          (.mutBorrow (some a : Option Lifetime) τ_p τ_c) ∧
        BC.Compat D (.mutBorrow (some a : Option Lifetime) τ_p τ_c) (.mutBorrow β τ'_p τ'_c)) := by
  have hwfu := hσQ.wellFormed hwfσ
  rcases BC.SubtypeTF.structPath_inv hσQ hwfσ h with ⟨τu, hst, hsub, hc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ | hdr
  · cases hst.det hτQ
    have hF0 : BC.LftSet.filterLe Θ (none : Option Lifetime) (BC.Ty.alphaS Θ Α σ Q) =
        BC.LftSet.filterLe Θ (some a) (BC.Ty.alphaS Θ Α σ Q) := by
      rw [hF]
      rfl
    cases hsub with
    | refl he =>
        simp only [BC.Ty.mutBorrow.injEq] at he
        obtain ⟨e, rfl, rfl⟩ := he
        have e' := congrArg BC.LftVar.toFree? e
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
        subst e'
        exact .inl (hc _ _ hrep (.mutBorrow rfl rfl (.deadLe (hβ .refl)) (.refl rfl) (.refl rfl)
          (BC.Ty.WellFormed.mutBorrow_iff.mp hwfu).2.1))
    | mutBorrow h0 h1 hge hp hcur hwfp =>
        simp only [BC.Ty.mutBorrow.injEq] at h0 h1
        obtain ⟨e0, rfl, rfl⟩ := h0
        obtain ⟨e1, rfl, rfl⟩ := h1
        have e0' := congrArg BC.LftVar.toFree? e0
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
        subst e0'
        have e1' := congrArg BC.LftVar.toFree? e1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e1'
        subst e1'
        refine .inl (hc _ _ hrep (.mutBorrow rfl rfl (.deadLe (hβ hge)) hp ?_ hwfp))
        rw [hF0]
        exact hcur
    | mutBorrowDeadRight h1 hd hf _ hcomp =>
        simp only [BC.Ty.mutBorrow.injEq] at h1
        obtain ⟨e1, rfl, rfl⟩ := h1
        have e1' := congrArg BC.LftVar.toFree? e1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e1'
        subst e1'
        exact .inr (.inr ⟨hd, hf, hcomp⟩)
    | _ => simp only [reduceCtorEq] at *
  · subst hQ
    exact absurd (hτQ.prefix_structHead hst) hn
  · obtain ⟨Q₁, Q₂, α', β', p, c, p', c', rfl, h₁, h₂, h₃⟩ := hdr
    exact .inr (.inl ⟨Q₁, Q₂ ++ [.deref], α', β', p, c, p', c', by simp, h₁, h₂, h₃⟩)


/-- Proof-only (round m420A): **a Dead-Right crossing of an enclosing fold's field typing** along a
    structural prefix `R` of `M`'s path in the field `k₀` of the unanchored fold `K₀` read at `Q₀`
    (`Env.FoldDRCrossing` at `K₀`; the walk's W-DR outcome, `Env.exitLiveWalk_foldedDR`). -/
def Env.EnclFoldDR_m420A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ R S : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value) (T_d₀ : BC.TypeDecl),
    π.projs = Q₀ ++ .field k₀ :: (R ++ S) ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧
    vs₀[k₀]? = some f₀ ∧ f₀.StructAlong R ∧ D.HasTypeDecl T₀ T_d₀ ∧
    ∃ hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length,
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f₀.toBC
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] (PathElems.toBCS R)

/-- Proof-only (round m420A): **the NORM after NRAISE-L meets a Dead-Right** — for the fold `K` read
    at `Q₁` (header `(αs, θ)`) and a re-chosen header `(αs', τs')` (NRAISE-L's image), the field `k`
    of `K` holding `M` at the structural path `Q`, typed against the RE-CHOSEN field type: a mutable
    borrow at or above `M` is related to it only by Subtype-MutableBorrow-Dead-Right
    (`BC.SubtypeTF.DeadRightAlong` at `Q ++ [deref]`), or `M` itself is related to its dead target
    region only by Dead-Right (`M` forgettable, compatible). NORM is then not a re-check (CEX-N). -/
def Env.NRaiseLNormDR_m420A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q₁ Q : PathElems) (k : Nat) (T : String) (n : Nat) (αs αs' : List (Option Lifetime))
    (θ : BC.Ty) (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (c : Value) (T_d : BC.TypeDecl),
    π.projs = Q₁ ++ .field k :: Q ∧ Read root Q₁ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
    vs[k]? = some c ∧ c.StructAlong Q ∧ D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length,
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) c.toBC
          (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] (PathElems.toBCS (Q ++ [.deref])) ∨
        ∃ (a β : Option Lifetime) (σ_p σ_c τ'_p τ'_c : BC.Ty),
          BC.Ty.StructAt c.toBC (PathElems.toBCS Q) (.mutBorrow a σ_p σ_c) ∧
          BC.Ty.StructAt (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]
            (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c) ∧
          BC.LftDead (Env.hctx Γ Ω) β ∧
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
            (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) c.toBC
              (PathElems.toBCS Q)) false (.mutBorrow a σ_p σ_c) ∧
          BC.Compat D (.mutBorrow a σ_p σ_c) (.mutBorrow β τ'_p τ'_c)

/-- **A hidden lifetime below an unprotected hidden view is below no lifetime that is not hidden**
    (round m420A): above a hidden lifetime `Γ^Ω` orders only hidden lifetimes
    (`Env.hctx_lftLe_hidden`). The "good" predicate of the producer's index facts. -/
theorem Env.hidLe_notHidden_m420A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {γ : Lifetime} (hγ : γ ∈ Ω.hidden) {y : Lifetime}
    (hy : y ∉ Ω.hidden) (hupY : ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some y)) :
    ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) (some y) := by
  intro hle
  rcases Env.hctx_lftLe_hidden hhw.not_live hup hle γ rfl hγ with
    ⟨y', hy', hy'h⟩ | ⟨c, hcu, y', hy', hcy⟩
  · cases hy'
    exact hy hy'h
  · cases hy'
    exact hupY c hcu hcy

/-- **A hidden lifetime is below no BC-view lifetime of a named binding** (round m420A + `up_wf`):
    such lifetimes are neither hidden (`HiddenWf`) nor above an upward target (`UpWf`). -/
theorem Env.hidLe_notNamed_m420A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {x : String} {root : Value}
    (hbind : (BC.Binder.named x, root) ∈ Ω.bindings) {γ : Lifetime} (hγ : γ ∈ Ω.hidden)
    {y : Lifetime} (hy : y ∈ root.toBC.lifetimes) :
    ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) (some y) := by
  refine Env.hidLe_notHidden_m420A hhw hup hγ ?_ ?_
  · intro hyh
    have h3 := hhw.2.2.1 x root hbind
    have : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hy⟩
    rw [h3] at this
    exact Finset.notMem_empty y this
  · exact fun c hcu hcy => hup.2.1 c hcu y hcy x root hbind hy

/-- **An existential of an unanchored fold on a pinnable path is not below the view** (round m420A;
    the exit twin of `Env.foldPass_existential_not_normBad`): a hidden `η ≤ a ≤ α₀` is `α₀` or in
    `α₀`'s anchor chain (`Env.hidden_le_chain`), so the fold hiding `η` blocks pinning on the path
    — against `hpin`. -/
theorem Env.existential_not_le_view_m420A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {a α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hnpα₀ : α₀ ∉ Env.prot Γ Ω)
    (haα₀ : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) {i : Nat}
    {b : BC.Binder} {root : Value} (hget : Ω.bindings[i]? = some (b, root)) {P : PathElems}
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P) {Q₁ S : PathElems}
    {e : PathElem} (hP : P = Q₁ ++ e :: S) {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q₁ (.adt T n false hdr τs vs ηs ζ φ)) {η : Lifetime} (hη : η ∈ ηs) :
    ¬ BC.LftLe (Env.hctx Γ Ω) (some η) (some a) := by
  intro hle
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hηh : η ∈ Ω.hidden := (EnvRead.base (π := ⟨i, Q₁⟩) hl hrK).hidden_subset η
    (by simp [Value.hidden, hη])
  refine hpin Q₁ e S _ hP hrK ⟨η, by simp [Value.ownHidden, Value.foldInfo, hη], ?_⟩
  exact Env.hidden_le_chain hhw hηh hα₀ hnpα₀ (hle.trans haα₀)


/-- The BC image of a path is taken element-wise. -/
theorem PathElems.toBCS_append_m420A :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m420A P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m420A P R]

/-- A structural path is an `SLPathFP` path, with its element-wise BC image. -/
theorem Value.StructAlong.slPathFP_m420A : ∀ {v : Value} {R : PathElems}, v.StructAlong R →
    v.SLPathFP R (PathElems.toBCS R)
  | _, [], _ => .nil
  | v, e :: R, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hwR⟩ := h
              exact .tuple hw (Value.StructAlong.slPathFP_m420A hwR)
          | _ => exact h.elim
      | box w =>
          cases e with
          | deref => exact .box (Value.StructAlong.slPathFP_m420A (v := w) h)
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact .mutBorrow (Value.StructAlong.slPathFP_m420A (v := w) h)
          | _ => exact h.elim
      | adt T n cons h' τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hwR⟩ := h
                  exact .adt hw (Value.StructAlong.slPathFP_m420A hwR)
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- **The NRAISE-L-then-NORM candidate of an invisible fold below a visible one** (round m420A; the
    exit twin of `fold_pass_invisibleFold_relax`, `reports/bc3-wI-m414.md` rank 2): in the shape
    `Env.ExitInvisibleFold_m420A`, at an unprotected hidden view `a ≤ α₀` with `M`'s path pinnable
    for `α₀`, either the candidate `Env.NRaiseLNormCand_m414I` holds, or `K₀`'s field typing
    crosses a Dead-Right borrow along `R` (`Env.EnclFoldDR_m420A`, the walk's W-DR), or the NORM
    re-check against `K'`'s field type meets a Dead-Right (`Env.NRaiseLNormDR_m420A`).
    1. *Relax data*: `Env.pathInversion` at `K₀` gives `K.toBC ≤ K'.toBC` (trans-free) and the
       rebuild of `K₀`'s field re-check; `BC.SubtypeTF.relaxData_m420A` gives P-RELAX's header data;
       the new header is valid (the field type of `K₀` is valid in `Γ^Ω`).
    2. *NORM at `K'`*: `K'` is well formed at `K`'s index (`Subtype.relaxFoldedHeaderData`), so its
       field `k` re-checks against `K'`'s field type; the target region at `M` is a lifetime of
       `K₀`'s BC view (not hidden), or an existential of `K₀` / `K` (not below the view by
       pinnability, `Env.existential_not_le_view_m420A`), so once below the view it is dead; the index
       at `M` is a set of BC-view lifetimes of the root (visible `Q₀`) filtered along `R` and `Q`, so
       its filter below the view is empty (a live member below the view is either live in `Γ` —
       protecting the view — or hidden, below a non-hidden member). Then
       `BC.SubtypeTF.replace_norm_struct_m420A`. -/
theorem Env.nraiseLCand_of_invisibleFold_m420A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {π : Path}
    {x : String} {root : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hpa : root.PinAlong π.projs) {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : a ∈ Ω.hidden) (hnp : a ∉ Env.prot Γ Ω)
    (hα₀ : α₀ ∈ Ω.hidden) (hnpα₀ : α₀ ∉ Env.prot Γ Ω)
    (haα₀ : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀))
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hshape : Env.ExitInvisibleFold_m420A D root π) :
    Env.NRaiseLNormCand_m414I D Δ Γ Ω root π ℓ α₀ (some a) τ_p_0 τ_p w ∨
      Env.EnclFoldDR_m420A D Δ Γ Ω root π ∨ Env.NRaiseLNormDR_m420A D Δ Γ Ω root π := by
  obtain ⟨Q₀, R, Q, k₀, k, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T, n, αs, θ, τs, vs, ηs, φ,
    f, hP, hK₀, hvQ₀, hf₀, hR, hK, hf, hQ, hτ⟩ := hshape
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hP' : π.projs = (Q₀ ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpaP := hpa
  rw [hP] at hpaP
  have hspK₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpaP)
  have hbot : PathElem.bot ∉ Q₀ := fun hb => hpaP.bot_not_mem (List.mem_append_left _ hb)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  obtain ⟨T_d₀, hT₀, -, -, -, -, -, -, hlen₀, -, -, -, -⟩ := id hwfK₀
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₀
  have hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length := hlen₀ ▸ hk₀
  obtain ⟨αs', τs', hst', -, hτQ'⟩ := hτ T_d₀ hT₀ hk₀'
  obtain ⟨hζ₀, -, -, hinvp⟩ := Env.pathInversion hD hhw hget hwfR hbot hK₀ hT₀ hk₀ hk₀' hR hK
  subst hζ₀
  set Γh := Env.hctx Γ Ω with hΓh
  rcases hinvp with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQe, hst, hn⟩ | hdr
  rotate_left
  · rw [hQe] at hst'
    exact absurd (hst'.prefix_structHead hst) hn
  · exact .inr (.inl ⟨Q₀, R, .field k :: Q, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, vs₀[k₀], T_d₀,
      hP, hK₀, List.getElem?_eq_getElem hk₀, hR, hT₀, hk₀', hdr⟩)
  cases hst.det hst'
  -- the facts of `K` at its index
  obtain ⟨hwfKi, -, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hspK₀ hK₀ hk₀ hR hK
  obtain ⟨T_d, hT, -, -, -, hnK, -, hc2K, hlenK, -, -, -, hτwf⟩ := id hwfKi
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenK
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hsub
  set ΑK := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] R with hΑK
  -- 1. the relax data
  have hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs := by
    rcases BC.SubtypeTF.relaxData_m420A hT hτwf hsub with
      ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, hlen, hlenτ, hcτ, hτ'wf, hfs⟩
    · exact .inl ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩
    · -- the structure round trip: `n = 0`, no existential; lift the index to `K`'s own
      obtain rfl : n = 0 := by omega
      obtain ⟨hηl, -, -⟩ := hc2K rfl
      rw [hex] at hηl
      obtain rfl : ηs = [] := List.length_eq_zero_iff.mp hηl
      have hview : ∀ R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w', R = R₁ ++ .deref :: R₂ →
          Read vs₀[k₀] R₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') → BC.LftLe Γh α' (some α₀') :=
        fun R₁ _ ℓ' α₀' α' τ_p_0' τ_p' w' _ hr₁ => hwf.toWellFormed.view_le_init
          (EnvRead.base (π := ⟨π.pos, Q₀ ++ .field k₀ :: R₁⟩) hl
            (hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hr₁)))
      have hle := Value.alphaS_le_alphaAt_foldPass (Α := Value.alphaAt Γh ∅ root Q₀)
        (Α' := Value.alphaAt Γh ∅ root Q₀) R hR hview (fun β hβ => ⟨β, hβ, .reflOld rfl⟩)
      refine .inr ⟨hlen, hlenτ, hcτ, hτ'wf,
        hsub.toSubtype.retarget_alpha fun β hβ => .inr (hle β hβ), fun k' hk' => ?_⟩
      have he := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
      have he' := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs' τs' 0
      simp only [List.replicate_zero] at he he'
      simp only [List.map_nil, he, he']
      exact (hfs k' (he ▸ hk')).toSubtype.retarget_alpha fun β hβ => .inr (hle β hβ)
  -- the write of `K'`
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  -- validity of the new header
  have hal₀ : Value.AllValidLifetimes Γh (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) :=
    hwf.allLive_read_hctx (.base (π := ⟨π.pos, Q₀⟩) hl hK₀)
  obtain ⟨hαs₀, hτs₀, -, -, -⟩ := hal₀
  have hηs₀ : ∀ γ ∈ ηs₀.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π.pos, Q₀⟩) hl hK₀).hidden_subset η
        (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n₀
    (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk₀')
  have hK'v := BC.Ty.StructAt.allValid_m420A hst hτf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hK'v
  obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
  have hαval : ∀ a' ∈ αs', BC.LftValid Γh a' := fun a' ha' =>
    BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
  -- `K₀`'s field re-check with `K'` written at `R` (the inversion's congruence at Refl)
  have hre : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f₀'.toBC
          (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    intro T_d' hT' hk'
    cases hT'.unique hT₀
    exact (hc _ _ (Write.toBC_replaceAt_struct R hR hK hwP) (.refl rfl)).toSubtype
  -- 2. NORM at `K'`: `K'` well formed at `K`'s index, its field `k` re-checks
  obtain ⟨-, hwfK'⟩ := Subtype.relaxFoldedHeaderData hD hT hdata hwfKi
  obtain ⟨hwff, -⟩ := hwfKi.foldedField hk
  obtain ⟨-, hfield'⟩ := hwfK'.foldedField hk
  have hk'new : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length := by
    rw [BC.TypeDecl.length_fieldTypesExists] at hlenK ⊢
    exact hlenK ▸ hk
  obtain ⟨-, hold⟩ := hfield' T_d hT hk'new
  obtain ⟨β, τ'_p, τ'_c, hτQ⟩ := hτQ' T_d hT hk'new
  have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hrr' := hrr
    rw [hP'] at hrr'
    obtain ⟨m, hm, hmr⟩ := hrr'.split
    cases Read.det hm hrK
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  obtain ⟨c', hwM⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hrep := Write.toBC_replaceAt_struct Q hQ hrM hwM
  have hσQ := Read.structAt_toBC hrM hQ
  simp only [Value.toBC] at hrep hσQ
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  rw [hkill] at hold
  -- the good predicate: no hidden lifetime below the view is below it
  set G : Option Lifetime → Prop := fun μ =>
    ∀ γ ∈ Ω.hidden, BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ with hGdef
  have hGd : ∀ x b, BC.LftLe Γh x b → G b → G x := fun x b hxb hb γ hγ hγa hγx =>
    hb γ hγ hγa (hγx.trans hxb)
  have hGn : G none := fun γ hγ _ hle =>
    BC.LftLe.not_le_none ((Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)) hle
  have hroot : ∀ y ∈ root.toBC.lifetimes, y ∉ Ω.hidden := by
    intro y hy hyh
    have h3 := hhw.2.2.1 x root hmemΩ
    have : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hy⟩
    rw [h3] at this
    simp at this
  have hGroot : ∀ y ∈ root.toBC.lifetimes, G (some y) := fun y hy γ hγ _ =>
    Env.hidLe_notNamed_m420A hhw hup hmemΩ hγ hy
  have hGΑ₀ : ∀ μ ∈ Value.alphaAt Γh ∅ root Q₀, G μ :=
    Value.alphaAt_good_visible_m420A hGd hGn Q₀ hvQ₀ hGroot (by simp)
  have hGΑK : ∀ μ ∈ ΑK, G μ := Value.alphaAt_good_struct_m420A hGd R hR hGΑ₀
  have hGleaf : ∀ μ ∈ BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS Q), G μ :=
    BC.Ty.alphaS_good_m420A hGd hσQ hGΑK
  have hF : BC.LftSet.filterLe Γh (some a) (BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS Q)) =
      ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun μ hμ => ?_
    obtain ⟨hlive, hle, b, hb, hμb⟩ := BC.LftSet.mem_filterLe.mp hμ
    cases μ with
    | none => exact absurd hlive id
    | some γ =>
        rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hlive with hΓ | hh
        · exact hnp (Env.prot_of_liveLe hhw hΓ ha hle)
        · exact hGleaf b hb γ hh hle hμb
  -- the target region: dead once below the view
  have hβ : BC.LftLe Γh β (some a) → BC.LftDead Γh β := by
    intro hle
    cases β with
    | none => exact .emptyDead rfl
    | some b =>
        by_contra hnd
        have hbl : b ∈ Γh.live := by
          by_contra hn
          exact hnd (.dead rfl hn)
        rcases (Env.hctx_live_mem_iff Γ Ω b).mp hbl with hΓ | hbh
        · exact hnp (Env.prot_of_liveLe hhw hΓ ha hle)
        -- `b` hidden: a lifetime of `K'`'s field type, so of `K₀`'s view or an existential
        have hbF : b ∈ (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k].lifetimes :=
          BC.Ty.StructAt.lifetimes_subset hτQ (by
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
        have hK0lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
            y ∉ Ω.hidden := fun y hy => hroot y (Read.toBC_lifetimes_subset hK₀ hvQ₀ hy)
        have hex : ∀ η ∈ ηs₀ ++ ηs, ¬ BC.LftLe Γh (some η) (some a) := by
          intro η hη
          rcases List.mem_append.mp hη with hη | hη
          · exact Env.existential_not_le_view_m420A hhw hα₀ hnpα₀ haα₀ hget hpin hP hK₀ hη
          · exact Env.existential_not_le_view_m420A hhw hα₀ hnpα₀ haα₀ hget hpin hP' hrK hη
        -- the lifetimes of `K'`'s header are those of `K₀`'s field type at `R`
        have hK'sub : ∀ y, (some y ∈ αs' ∨ ∃ v ∈ τs', y ∈ v.lifetimes) →
            y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes := by
          intro y hy
          refine BC.Ty.StructAt.lifetimes_subset hst ?_
          simp only [Value.toBC, BC.Ty.lifetimes]
          rcases hy with hy | ⟨v, hv, hyv⟩
          · refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
            exact ⟨_, List.mem_flatMap.mpr ⟨some y, hy, List.mem_singleton_self _⟩,
              by simp [BC.LftVar.toFree?]⟩
          · exact Finset.mem_union_right _ (BC.List.mem_foldl_union_lifetimes_m420A hv _ hyv)
        have hK₀F : ∀ y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes,
            y ∉ Ω.hidden ∨ y ∈ ηs₀ := by
          intro y hy
          rcases BC.TypeDecl.mem_fieldTypes_lifetimes_m420A (List.getElem?_eq_getElem hk₀') hy with
            hαs | hηs' | ⟨v, hv, hyv⟩
          · refine .inl (hK0lf y ?_)
            simp only [Value.toBC, BC.Ty.lifetimes]
            refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
            exact ⟨_, List.mem_flatMap.mpr ⟨some y, hαs, List.mem_singleton_self _⟩,
              by simp [BC.LftVar.toFree?]⟩
          · obtain ⟨y', hy', he⟩ := List.mem_map.mp hηs'
            cases he
            exact .inr hy'
          · refine .inl (hK0lf y ?_)
            simp only [Value.toBC, BC.Ty.lifetimes]
            exact Finset.mem_union_right _ (BC.List.mem_foldl_union_lifetimes_m420A hv _ hyv)
        rcases BC.TypeDecl.mem_fieldTypes_lifetimes_m420A (List.getElem?_eq_getElem hk'new) hbF with
          hαs | hηs' | ⟨v, hv, hyv⟩
        · rcases hK₀F b (hK'sub b (.inl hαs)) with h | h
          · exact h hbh
          · exact hex b (List.mem_append_left _ h) hle
        · obtain ⟨b', hb', he⟩ := List.mem_map.mp hηs'
          cases he
          exact hex b (List.mem_append_right _ hb') hle
        · rcases hK₀F b (hK'sub b (.inr ⟨v, hv, hyv⟩)) with h | h
          · exact h hbh
          · exact hex b (List.mem_append_left _ h) hle
  rcases BC.SubtypeTF.replace_norm_struct_m420A hσQ hwfσ (hold.toTransFree hD hwfσ) hτQ hβ hF
      hrep with hok | hdr1 | hdr2
  · refine .inl ⟨Q₀, R, Q, k₀, k, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, hk₀, T, n, αs, αs', θ, τs, τs',
      vs, ηs, φ, T_d, vs[k], c', f₀', PathElems.toBCS Q, hP, hspK₀, hK₀, hR, hK, hT, hdata, hτ'v,
      hαval, hwP, hre, List.getElem?_eq_getElem hk, hQ.slPathFP_m420A, hrM, hwM, hk'new,
      fun hk'' => ?_⟩
    rw [Value.alphaAt_append hK₀]
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hok.toSubtype
  · refine .inr (.inr ⟨Q₀ ++ .field k₀ :: R, Q, k, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, vs[k], T_d,
      hP', hrK, List.getElem?_eq_getElem hk, hQ, hT, hk'new, .inl ?_⟩)
    rw [Value.alphaAt_append hK₀]
    simp only [Value.alphaAt, List.getElem?_eq_getElem hk₀, PathElems.toBCS_append_m420A]
    exact hdr1
  · obtain ⟨hd, hfg, hcomp⟩ := hdr2
    refine .inr (.inr ⟨Q₀ ++ .field k₀ :: R, Q, k, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, vs[k], T_d,
      hP', hrK, List.getElem?_eq_getElem hk, hQ, hT, hk'new, .inr ⟨some a, β, τ_p, w.toBC, τ'_p,
      τ'_c, hσQ, hτQ, hd, ?_, hcomp⟩⟩)
    rw [Value.alphaAt_append hK₀]
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hfg

/-! ### Round m432A: the outermost-first NRAISE-L chain (m420A's round 3)

Every level of the chain is analysed at the CURRENT state of the walk (after the NRAISE-L steps
of the levels above): the parent's field type is the image header's field type, so only the
type-level images are part of the shape. -/

/-- Proof-only (round m432A): **an NRAISE-L chain below a fold field** — the field value `f` of a
    fold, checked against the type `τ` (the fold's field type), with `M`'s path `S` in it:
    * `leaf`: `M` at the structural path `Q` of `f`, and `τ` has a mutable-borrow type at `Q`;
    * `step`: an unanchored fold `K` at the structural path `R` of `f`; `τ` has at `R` the image
      `K'` (`K`'s ADT, header `(αs', θ)`, type arguments `τs'` of the old ones' erased shape), and
      `K`'s field `k` is again such a chain, checked against `K'`'s field type.
    The exit twin of the fold pass's `Env.FoldChainFP` (structural version, m420A's checkpoint 6).
    The `none` anchor of `K` is no restriction on a pin path (`Read.adt_anchor_none`). -/
inductive Env.ExitChainFP_m432A (D : BC.DeclCtx) : Value → BC.Ty → PathElems → Prop
  | leaf {f : Value} {τ : BC.Ty} {Q : PathElems} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
      (hQ : f.StructAlong Q)
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c)) :
      Env.ExitChainFP_m432A D f τ Q
  | step {f : Value} {τ : BC.Ty} {R S : PathElems} {k : Nat} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {f' : Value} {T_d : BC.TypeDecl}
      (hR : f.StructAlong R)
      (hK : Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS R)
        (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
      (herase : τs'.map BC.Ty.eraseLifetimes = τs.map BC.Ty.eraseLifetimes)
      (hf' : vs[k]? = some f') (hT : D.HasTypeDecl T T_d)
      (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length)
      (hnext : Env.ExitChainFP_m432A D f' (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] S) :
      Env.ExitChainFP_m432A D f τ (R ++ .field k :: S)

/-- Proof-only (round m432A): **the exit's NRAISE-L chain shape** — `M`'s path is
    `Q₀ ++ field k₀ :: S` with a VISIBLE fold `K₀` at `Q₀` and an NRAISE-L chain
    (`Env.ExitChainFP_m432A`) of its field `k₀` against its declared field type. With no step
    (`leaf`) it is the fold `K` holding `M` being visible; `Env.ExitInvisibleFold_m420A` is the
    one-step instance. -/
def Env.ExitChainShape_m432A (D : BC.DeclCtx) (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ S : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime)
    (ζ₀ : Option Lifetime) (φ₀ : Bool) (f₀ : Value) (T_d₀ : BC.TypeDecl)
    (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
    π.projs = Q₀ ++ .field k₀ :: S ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ ζ₀ φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧ D.HasTypeDecl T₀ T_d₀ ∧
    Env.ExitChainFP_m432A D f₀ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] S

/-- Proof-only (round m446B; m439I's `Env.ExitChainFPB_m439I` as corrected by m442C): **the exit's
    NRAISE-B chain below a fold field** — `Env.ExitChainFP_m432A` without the erased-shape clause at
    a `step` (NRAISE-B: the image header of `K` may put a `⊥` in a type argument) and with a third
    constructor:
    * `botLeaf`: a node `c₀` at the structural path `R` of `f`, crossing no mutable borrow strictly
      and without hard initial lifetime, where `τ` has `⊥ A` — the terminal fold-field WRAP of `c₀`
      (the rest `P` of `M`'s path below `c₀` is arbitrary).
    At crate HBV-NBI (`reports/bc3-wI-m439.md`): `step` at `k` (image `W<⊥(W2<&∅ mut u32>)>` in
    `kk`'s field type), then `botLeaf` at `k2` (`k'`'s field type `⊥(W2<&∅ mut u32>)`). The exit's
    walk consumes this one; the fold pass keeps `Env.ExitChainFP_m432A` (`toB_m446B`). -/
inductive Env.ExitChainFPB_m446B (D : BC.DeclCtx) : Value → BC.Ty → PathElems → Prop
  | leaf {f : Value} {τ : BC.Ty} {Q : PathElems} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
      (hQ : f.StructAlong Q)
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c)) :
      Env.ExitChainFPB_m446B D f τ Q
  | step {f : Value} {τ : BC.Ty} {R S : PathElems} {k : Nat} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {f' : Value} {T_d : BC.TypeDecl}
      (hR : f.StructAlong R)
      (hK : Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS R)
        (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
      (hf' : vs[k]? = some f') (hT : D.HasTypeDecl T T_d)
      (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length)
      (hnext : Env.ExitChainFPB_m446B D f' (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] S) :
      Env.ExitChainFPB_m446B D f τ (R ++ .field k :: S)
  | botLeaf {f : Value} {τ : BC.Ty} {R P : PathElems} {c₀ : Value} {A : BC.Ty}
      (hR : f.StructAlong R)
      (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read f R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
      (hrc : Read f R c₀) (hhi : c₀.hardInitLfts = ∅)
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS R) (.bot A)) :
      Env.ExitChainFPB_m446B D f τ (R ++ P)

/-- The NRAISE-L chain is an NRAISE-B chain (round m446B). -/
theorem Env.ExitChainFP_m432A.toB_m446B {D : BC.DeclCtx} {f : Value} {τ : BC.Ty}
    {S : PathElems} (h : Env.ExitChainFP_m432A D f τ S) : Env.ExitChainFPB_m446B D f τ S := by
  induction h with
  | leaf hQ hτ => exact .leaf hQ hτ
  | step hR hK hτ _ hf' hT hk _ ih => exact .step hR hK hτ hf' hT hk ih

/-- Proof-only (round m446B): **the exit's NRAISE-B chain shape** — `Env.ExitChainShape_m432A` with
    the chain `Env.ExitChainFPB_m446B`. -/
def Env.ExitChainShapeB_m446B (D : BC.DeclCtx) (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ S : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime)
    (ζ₀ : Option Lifetime) (φ₀ : Bool) (f₀ : Value) (T_d₀ : BC.TypeDecl)
    (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
    π.projs = Q₀ ++ .field k₀ :: S ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ ζ₀ φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧ D.HasTypeDecl T₀ T_d₀ ∧
    Env.ExitChainFPB_m446B D f₀ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] S

/-- The NRAISE-L chain shape is an NRAISE-B chain shape (round m446B). -/
theorem Env.ExitChainShape_m432A.toB_m446B {D : BC.DeclCtx} {root : Value} {π : Path}
    (h : Env.ExitChainShape_m432A D root π) : Env.ExitChainShapeB_m446B D root π := by
  obtain ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀, hπ, hK₀, hv, hf, hT,
    hch⟩ := h
  exact ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀, hπ, hK₀, hv, hf, hT,
    hch.toB_m446B⟩

/-- A rewrite of a node keeping its children and its pin blocking keeps the pinnable paths (the
    twin of `Write.pinnableAlong_header_foldPass`, downstream of `ExitLive.lean`). -/
theorem Write.pinnableAlong_header_m432A {H : Lifetime → Prop} {root out K K' : Value}
    {P S₀ : PathElems} (hr : Read root P K) (hw : Write root P K' out)
    (hch : ∀ e, K'.childAt e = K.childAt e) (hpb : K'.PinBlocks H → K.PinBlocks H)
    (hp : root.PinnableAlong H (P ++ S₀)) : out.PinnableAlong H (P ++ S₀) := by
  intro P₁ e P₂ y hsplit hy hb
  rcases Write.read_cases hw hy with ⟨-, h⟩ | ⟨S, rfl, hn⟩ | ⟨S, -, hS, old, hold, hwo⟩
  · exact hp P₁ e P₂ y hsplit h hb
  · cases S with
    | nil =>
        cases Read.det hn (.base rfl rfl)
        rw [List.append_nil] at hsplit
        exact hp P e P₂ K hsplit hr (hpb hb)
    | cons e' S' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hn
        exact hp _ e P₂ y hsplit
          (Read.append hr (Read.cons_iff.mpr ⟨c, (hch e').symm.trans hc, hcr⟩)) hb
  · obtain ⟨e', S', rfl⟩ := List.exists_cons_of_ne_nil hS
    exact hp P₁ e P₂ old hsplit hold ((Write.pinBlocks_iff hwo).mp hb)

/-- **The relax half of one chain level** (round m432A; the first half of
    `Env.nraiseLCand_of_invisibleFold_m420A`, for ANY unanchored parent fold `K₀` on a folded
    spine): with `K₀`'s field type having at the structural path `R` of its field `k₀` the image
    `K'` of the fold `K` read there, either `K₀`'s field typing crosses a Dead-Right borrow along
    `R` (the walk's W-DR at `K₀`), or the NRAISE-L data of `K ↦ K'` hold: P-RELAX's header data at
    `K`'s index, the new header valid, and `K₀`'s field re-checking with `K'` written at `R`. -/
theorem Env.chainRelax_m432A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root)) {Q₀ : PathElems}
    (hQ₀ : root.FoldedSpineAlong Q₀) (hbot : PathElem.bot ∉ Q₀) {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool}
    (hK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    {k₀ : Nat} (hk₀ : k₀ < vs₀.length) {T_d₀ : BC.TypeDecl} (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    {R : PathElems} (hR : vs₀[k₀].StructAlong R) {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hst' : BC.Ty.StructAt (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]
      (PathElems.toBCS R) (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs₀[k₀].toBC
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] (PathElems.toBCS R) ∨
      ∃ (T_d : BC.TypeDecl) (f₀' : Value), D.HasTypeDecl T T_d ∧
        Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs₀[k₀] R)
          T T_d n αs αs' τs τs' ηs ∧
        (∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ Ω)) ∧
        (∀ a ∈ αs', BC.LftValid (Env.hctx Γ Ω) a) ∧
        Write vs₀[k₀] R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀' ∧
        (∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
          ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
              f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨-, -, -, hinvp⟩ := Env.pathInversion hD hhw hget hwfR hbot hK₀ hT₀ hk₀ hk₀' hR hK
  set Γh := Env.hctx Γ Ω with hΓh
  rcases hinvp with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQe, hst, hn⟩ | hdr
  rotate_left
  · rw [hQe] at hst'
    exact absurd (hst'.prefix_structHead hst) hn
  · exact .inl hdr
  cases hst.det hst'
  obtain ⟨hwfKi, -, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hK₀ hk₀ hR hK
  obtain ⟨T_d, hT, -, -, -, hnK, -, hc2K, -, -, -, -, hτwf⟩ := id hwfKi
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hsub
  set ΑK := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] R with hΑK
  -- the relax data
  have hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs := by
    rcases BC.SubtypeTF.relaxData_m420A hT hτwf hsub with
      ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, hlen, hlenτ, hcτ, hτ'wf, hfs⟩
    · exact .inl ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩
    · obtain rfl : n = 0 := by omega
      obtain ⟨hηl, -, -⟩ := hc2K rfl
      rw [hex] at hηl
      obtain rfl : ηs = [] := List.length_eq_zero_iff.mp hηl
      have hview : ∀ R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w', R = R₁ ++ .deref :: R₂ →
          Read vs₀[k₀] R₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') → BC.LftLe Γh α' (some α₀') :=
        fun R₁ _ ℓ' α₀' α' τ_p_0' τ_p' w' _ hr₁ => hwf.toWellFormed.view_le_init
          (EnvRead.base (π := ⟨i, Q₀ ++ .field k₀ :: R₁⟩) hl
            (hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hr₁)))
      have hle := Value.alphaS_le_alphaAt_foldPass (Α := Value.alphaAt Γh ∅ root Q₀)
        (Α' := Value.alphaAt Γh ∅ root Q₀) R hR hview (fun β hβ => ⟨β, hβ, .reflOld rfl⟩)
      refine .inr ⟨hlen, hlenτ, hcτ, hτ'wf,
        hsub.toSubtype.retarget_alpha fun β hβ => .inr (hle β hβ), fun k' hk' => ?_⟩
      have he := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
      have he' := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs' τs' 0
      simp only [List.replicate_zero] at he he'
      simp only [List.map_nil, he, he']
      exact (hfs k' (he ▸ hk')).toSubtype.retarget_alpha fun β hβ => .inr (hle β hβ)
  -- the write of `K'`
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  -- validity of the new header
  have hal₀ : Value.AllValidLifetimes Γh (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) :=
    hwf.allLive_read_hctx (.base (π := ⟨i, Q₀⟩) hl hK₀)
  obtain ⟨hαs₀, hτs₀, -, -, -⟩ := hal₀
  have hηs₀ : ∀ γ ∈ ηs₀.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl hK₀).hidden_subset η
        (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n₀
    (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk₀')
  have hK'v := BC.Ty.StructAt.allValid_m420A hst hτf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hK'v
  obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
  have hαval : ∀ a' ∈ αs', BC.LftValid Γh a' := fun a' ha' =>
    BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
  -- `K₀`'s field re-check with `K'` written at `R`
  have hre : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f₀'.toBC
          (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    intro T_d' hT' hk'
    cases hT'.unique hT₀
    exact (hc _ _ (Write.toBC_replaceAt_struct R hR hK hwP) (.refl rfl)).toSubtype
  exact .inr ⟨T_d, f₀', hT, hdata, hτ'v, hαval, hwP, hre⟩

/-- **NORM's leaf below a structural path, with the rebuild at a Dead-Right leaf** (round m432A;
    `BC.SubtypeTF.replace_norm_struct_m420A` whose third outcome also carries the rebuild of the
    whole judgement from a judgement at the leaf, for the W-DR step at the leaf). -/
theorem BC.SubtypeTF.replace_norm_struct_m432A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Θ : BC.LftCtx} {Α : BC.LftSet} {a : Lifetime} {σ σ' τ τ_p τ_c τ'_p τ'_c : BC.Ty}
    {Q : BC.PathElems} {β : Option Lifetime}
    (hσQ : BC.Ty.StructAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c))
    (hwfσ : σ.WellFormed D Δ) (h : BC.SubtypeTF D Δ Θ Α σ τ)
    (hτQ : BC.Ty.StructAt τ Q (.mutBorrow β τ'_p τ'_c))
    (hβ : BC.LftLe Θ β (some a) → BC.LftDead Θ β)
    (hF : BC.LftSet.filterLe Θ (some a) (BC.Ty.alphaS Θ Α σ Q) = ∅)
    (hrep : BC.Ty.ReplaceAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c)
      (.mutBorrow (none : Option Lifetime) τ_p τ_c) σ') :
    BC.SubtypeTF D Δ Θ Α σ' τ ∨ BC.SubtypeTF.DeadRightAlong D Δ Θ Α σ τ (Q ++ [.deref]) ∨
      (BC.LftDead Θ β ∧
        BC.Forgettable D Δ Θ (BC.Ty.alphaS Θ Α σ Q) false
          (.mutBorrow (some a : Option Lifetime) τ_p τ_c) ∧
        BC.Compat D (.mutBorrow (some a : Option Lifetime) τ_p τ_c) (.mutBorrow β τ'_p τ'_c) ∧
        ∀ w σ'', BC.Ty.ReplaceAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c) w σ'' →
          BC.SubtypeTF D Δ Θ (BC.Ty.alphaS Θ Α σ Q) w (.mutBorrow β τ'_p τ'_c) →
          BC.SubtypeTF D Δ Θ Α σ'' τ) := by
  have hwfu := hσQ.wellFormed hwfσ
  rcases BC.SubtypeTF.structPath_inv hσQ hwfσ h with ⟨τu, hst, hsub, hc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ | hdr
  · cases hst.det hτQ
    have hF0 : BC.LftSet.filterLe Θ (none : Option Lifetime) (BC.Ty.alphaS Θ Α σ Q) =
        BC.LftSet.filterLe Θ (some a) (BC.Ty.alphaS Θ Α σ Q) := by
      rw [hF]
      rfl
    cases hsub with
    | refl he =>
        simp only [BC.Ty.mutBorrow.injEq] at he
        obtain ⟨e, rfl, rfl⟩ := he
        have e' := congrArg BC.LftVar.toFree? e
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
        subst e'
        exact .inl (hc _ _ hrep (.mutBorrow rfl rfl (.deadLe (hβ .refl)) (.refl rfl) (.refl rfl)
          (BC.Ty.WellFormed.mutBorrow_iff.mp hwfu).2.1))
    | mutBorrow h0 h1 hge hp hcur hwfp =>
        simp only [BC.Ty.mutBorrow.injEq] at h0 h1
        obtain ⟨e0, rfl, rfl⟩ := h0
        obtain ⟨e1, rfl, rfl⟩ := h1
        have e0' := congrArg BC.LftVar.toFree? e0
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
        subst e0'
        have e1' := congrArg BC.LftVar.toFree? e1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e1'
        subst e1'
        refine .inl (hc _ _ hrep (.mutBorrow rfl rfl (.deadLe (hβ hge)) hp ?_ hwfp))
        rw [hF0]
        exact hcur
    | mutBorrowDeadRight h1 hd hf _ hcomp =>
        simp only [BC.Ty.mutBorrow.injEq] at h1
        obtain ⟨e1, rfl, rfl⟩ := h1
        have e1' := congrArg BC.LftVar.toFree? e1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e1'
        subst e1'
        exact .inr (.inr ⟨hd, hf, hcomp, hc⟩)
    | _ => simp only [reduceCtorEq] at *
  · subst hQ
    exact absurd (hτQ.prefix_structHead hst) hn
  · obtain ⟨Q₁, Q₂, α', β', p, c, p', c', rfl, h₁, h₂, h₃⟩ := hdr
    exact .inr (.inl ⟨Q₁, Q₂ ++ [.deref], α', β', p, c, p', c', by simp, h₁, h₂, h₃⟩)

/-- **The NORM half of one chain level** (round m432A; the second half of
    `Env.nraiseLCand_of_invisibleFold_m420A`, at the CURRENT state, for any unanchored fold `K` on
    a folded spine): with `M` (view `a`, hidden, unprotected) at the structural path `Q` of `K`'s
    field `k`, `K`'s field type having a mutable-borrow type at `Q`, every lifetime of that field
    type not hidden or not below `a`, and no index member at `K` above a hidden `γ ≤ a`: the field
    with `M` NORMED re-checks; or a mutable borrow at or above `M` is related only by Dead-Right
    (`DeadRightAlong` at `Q ++ [deref]`); or `M` itself is related to its dead target region by
    Dead-Right (`M` forgettable, compatible), with the rebuild of the field's judgement. -/
theorem Env.chainNormData_m432A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root)) {Q₁ : PathElems}
    (hQ₁ : root.FoldedSpineAlong Q₁) {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q₁ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) {k : Nat}
    (hk : k < vs.length) {Q : PathElems} (hQ : vs[k].StructAlong Q) {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hτQ : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
      (.mutBorrow β τ'_p τ'_c))
    (ha : a ∈ Ω.hidden) (hnp : a ∉ Env.prot Γ Ω)
    (hGF : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      y ∉ Ω.hidden ∨ ¬ BC.LftLe (Env.hctx Γ Ω) (some y) (some a))
    (hGI : ∀ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁, ∀ γ ∈ Ω.hidden,
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ) :
    (∃ c', Write vs[k] Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) c'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁)
      vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (PathElems.toBCS (Q ++ [.deref])) ∨
    (BC.LftDead (Env.hctx Γ Ω) β ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) vs[k].toBC
          (PathElems.toBCS Q)) false (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC ∧
      BC.Compat D (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC (.mutBorrow β τ'_p τ'_c) ∧
      ∀ w' σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS Q)
          (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
          (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) vs[k].toBC
            (PathElems.toBCS Q)) w' (.mutBorrow β τ'_p τ'_c) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω with hΓh
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₁
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hold⟩ := hfield T_d hT hk'
  obtain ⟨c', hwM⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hrep := Write.toBC_replaceAt_struct Q hQ hrM hwM
  have hσQ := Read.structAt_toBC hrM hQ
  simp only [Value.toBC] at hrep hσQ
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  rw [hkill] at hold
  set G : Option Lifetime → Prop := fun μ =>
    ∀ γ ∈ Ω.hidden, BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ with hGdef
  have hGd : ∀ x b, BC.LftLe Γh x b → G b → G x := fun x b hxb hb γ hγ hγa hγx =>
    hb γ hγ hγa (hγx.trans hxb)
  have hGleaf : ∀ μ ∈ BC.Ty.alphaS Γh (Value.alphaAt Γh ∅ root Q₁) vs[k].toBC
      (PathElems.toBCS Q), G μ :=
    BC.Ty.alphaS_good_m420A hGd hσQ hGI
  have hF : BC.LftSet.filterLe Γh (some a)
      (BC.Ty.alphaS Γh (Value.alphaAt Γh ∅ root Q₁) vs[k].toBC (PathElems.toBCS Q)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun μ hμ => ?_
    obtain ⟨hlive, hle, b, hb, hμb⟩ := BC.LftSet.mem_filterLe.mp hμ
    cases μ with
    | none => exact absurd hlive id
    | some γ =>
        rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hlive with hΓ | hh
        · exact hnp (Env.prot_of_liveLe hhw hΓ ha hle)
        · exact hGleaf b hb γ hh hle hμb
  -- the target region: dead once below the view
  have hβ : BC.LftLe Γh β (some a) → BC.LftDead Γh β := by
    intro hle
    cases β with
    | none => exact .emptyDead rfl
    | some b =>
        by_contra hnd
        have hbl : b ∈ Γh.live := by
          by_contra hn
          exact hnd (.dead rfl hn)
        rcases (Env.hctx_live_mem_iff Γ Ω b).mp hbl with hΓ | hbh
        · exact hnp (Env.prot_of_liveLe hhw hΓ ha hle)
        have hbF : b ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes :=
          BC.Ty.StructAt.lifetimes_subset hτQ (by
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
        rcases hGF b hbF with h | h
        · exact h hbh
        · exact h hle
  rcases BC.SubtypeTF.replace_norm_struct_m432A hσQ hwfσ (hold.toTransFree hD hwfσ) hτQ hβ hF
      hrep with hok | hdr1 | ⟨hd, hfg, hcomp, hreb⟩
  · exact .inl ⟨c', hwM, hok.toSubtype⟩
  · refine .inr (.inl ?_)
    simpa only [PathElems.toBCS_append_m420A, PathElems.toBCS] using hdr1
  · refine .inr (.inr ⟨hd, ?_, ?_, ?_⟩)
    · simpa only [Value.toBC] using hfg
    · simpa only [Value.toBC] using hcomp
    · intro w' σ' hr' hj
      simp only [Value.toBC] at hr'
      exact hreb w' σ' hr' hj

end BorrowCheck.LLBCA

end
