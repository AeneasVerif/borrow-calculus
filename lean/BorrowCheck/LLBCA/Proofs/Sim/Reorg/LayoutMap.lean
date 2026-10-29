module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

/-! # Renaming the layout annotations only

`Reorg-RenameHidden` renames a hidden (or dead) lifetime outside the layout annotations
(`σ_nl`, `doc/Proofs/llbca.typ`, § Reorganizations). For an involutive renaming `σ` (a swap),
`σ_nl(v)` is `σ(v)` whose layout annotations are renamed back by `σ`: `σ_nl = L_σ ∘ σ`, where
the *layout map* `L_φ` renames, by `φ`, the lifetimes of the layout annotations only (the type
`τ` of `⊥(v?, τ)`, the type arguments of the ADT values whose `cons` is true and, in BC types,
the bottom annotations and the type arguments of unfolded constructors). The simulation
invariant is preserved by `σ` (`Env.SimInvariant.substLifetimes`); this file reduces its
preservation by `σ_nl` to its preservation by a layout map, in a fixed lifetime context. -/

namespace BorrowCheck.LLBCA

/-- `L_φ(τ)` on a BC type: the layout annotations (bottom annotations, type arguments of the
    unfolded constructors) are renamed by `φ`; nothing else changes. Proof-only. -/
def BCValue.layoutMap (φ : Lifetime → Lifetime) : BC.Value → BC.Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (BCValue.layoutMap φ))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (BCValue.layoutMap φ τ_p) (BCValue.layoutMap φ τ_c)
  | .shrBorrow α τ => .shrBorrow α (BCValue.layoutMap φ τ)
  | .mutLoan α τ => .mutLoan α (BCValue.layoutMap φ τ)
  | .shrLoan α τ => .shrLoan α (BCValue.layoutMap φ τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow α (BCValue.layoutMap φ τ_p) β (BCValue.layoutMap φ τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (BCValue.layoutMap φ τ_p) (BCValue.layoutMap φ τ_c) β
        (BCValue.layoutMap φ τ_f)
  | .box τ => .box (BCValue.layoutMap φ τ)
  | .adt T αs τs => .adt T αs (τs.map (BCValue.layoutMap φ))
  | .cons T n τs υs =>
      .cons T n (τs.map (BC.Value.substLifetimes φ)) (υs.map (BCValue.layoutMap φ))
  | .bot τ => .bot (τ.substLifetimes φ)
  | .fnPtr n C τs τ => .fnPtr n C (τs.map (BCValue.layoutMap φ)) (BCValue.layoutMap φ τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (BCValue.layoutMap φ τ₀) (BCValue.layoutMap φ τ₁)

local notation "BCL" => BCValue.layoutMap

/-- `L_φ(v)` on an LLBC^α value: the layout annotations of `v` and of its embedded BC types
    are renamed by `φ`; nothing else changes. Proof-only. -/
def Value.layoutMap (φ : Lifetime → Lifetime) : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name (v.layoutMap φ)
  | .tuple vs => .tuple (vs.map (Value.layoutMap φ))
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α (BCL φ τ_f) (τs.map (BCL φ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α (BCL φ τ_p_0) (BCL φ τ_p) (v.layoutMap φ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
      .deadMutBorrow α (BCL φ τ_p_0) (BCL φ τ_p) (BCL φ τ_c_0) (BCL φ τ_c) ηs
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ Α_c α (BCL φ τ_f) (τs.map (BCL φ))
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c β (BCL φ τ_p_0) (BCL φ τ_p) (BCL φ τ_c_0) (BCL φ τ_c)
        (v.layoutMap φ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.layoutMap φ) (BCL φ τ_f) (τs.map (BCL φ))
  | .fakeMutLoan α v => .fakeMutLoan α (v.layoutMap φ)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.layoutMap φ)
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ (BCL φ τ₀) α (BCL φ τ)
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α (BCL φ τ₀) (BCL φ τ)
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ α₀ α (BCL φ τ_p) (τs.map (BCL φ)) β₀ β (BCL φ τ_f_0) (BCL φ τ_f)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α (BCL φ τ_p) β (BCL φ τ_f) (v_b.layoutMap φ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ Α_c β₀ β (BCL φ τ_f_0) (BCL φ τ_f) (BCL φ τ_p) (τs.map (BCL φ))
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (BCL φ τ_p) (v_c.layoutMap φ) vis β₀ β (BCL φ τ_f)
        (τs.map (BCL φ))
  | .activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
      .activatedResLoan α (BCL φ τ_p) (BCL φ τ_c) β (BCL φ τ_f) (v_l.layoutMap φ) ηs
  | .ghost v ηs => .ghost (v.layoutMap φ) ηs
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ Α_c β₀ β (BCL φ τ_f) (τs.map (BCL φ)) (v_c.layoutMap φ)
  | .box v => .box (v.layoutMap φ)
  | .adt T n cons αs? τs vs ηs =>
      .adt T n cons αs?
        (if cons then τs.map (BC.Value.substLifetimes φ) else τs.map (BCL φ))
        (vs.map (Value.layoutMap φ)) ηs
  | .bot none τ => .bot none (τ.substLifetimes φ)
  | .bot (some v) τ => .bot (some (v.layoutMap φ)) (τ.substLifetimes φ)
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (BCL φ)) (BCL φ τ_fn) (BCL φ τ_fn_0)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse s b (v.layoutMap φ) (BCL φ τ_i_0) (BCL φ τ)

/-- `L_φ(Ω)`: `L_φ` applied to every bound value, preserving binders and frames. -/
def Env.layoutMap (φ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding b (v.layoutMap φ)
      | .frame => .frame) }

/-- An involution undoes itself on BC types. -/
theorem BCValue.substLifetimes_invol {σ : Lifetime → Lifetime} (hσ : ∀ x, σ (σ x) = x)
    (τ : BC.Value) : (τ.substLifetimes σ).substLifetimes σ = τ := by
  rw [BC.Value.substLifetimes_comp]
  have h : σ ∘ σ = id := funext hσ
  rw [h, BC.Value.substLifetimes_id]

/-- `σ_nl = L_σ ∘ σ` on BC types, for an involution `σ`. -/
theorem BCValue.substLifetimesNL_eq_layoutMap {σ : Lifetime → Lifetime}
    (hσ : ∀ x, σ (σ x) = x) :
    ∀ τ : BC.Value, BCValue.substLifetimesNL σ τ = BCL σ (τ.substLifetimes σ)
  | .lit _ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap]
  | .var _ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap]
  | .tuple τs => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => BCValue.substLifetimesNL_eq_layoutMap hσ τ
  | .mutBorrow _ τ_p τ_c => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ_p, BCValue.substLifetimesNL_eq_layoutMap hσ τ_c]
  | .shrBorrow _ τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ]
  | .mutLoan _ τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ]
  | .shrLoan _ τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ]
  | .resBorrow _ τ_p _ τ_f => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ_p, BCValue.substLifetimesNL_eq_layoutMap hσ τ_f]
  | .resLoan _ τ_p τ_c _ τ_f => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ_p, BCValue.substLifetimesNL_eq_layoutMap hσ τ_c,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ_f]
  | .box τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ]
  | .adt _ _ τs => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => BCValue.substLifetimesNL_eq_layoutMap hσ τ
  | .cons _ _ τs υs => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map]
      congr 1
      · conv => lhs; rw [← List.map_id τs]
        exact List.map_congr_left fun τ _ => (BCValue.substLifetimes_invol hσ τ).symm
      · exact List.map_congr_left fun τ _ => BCValue.substLifetimesNL_eq_layoutMap hσ τ
  | .bot τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimes_invol hσ τ]
  | .fnPtr _ _ τs τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map, BCValue.substLifetimesNL_eq_layoutMap hσ τ]
      congr 1
      exact List.map_congr_left fun τ _ => BCValue.substLifetimesNL_eq_layoutMap hσ τ
  | .symbolic _ _ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap]
  | .ifThenElse _ τ₀ τ₁ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        BCValue.substLifetimesNL_eq_layoutMap hσ τ₀, BCValue.substLifetimesNL_eq_layoutMap hσ τ₁]

/-- `σ_nl = L_σ ∘ σ` on LLBC^α values, for an involution `σ`. -/
theorem Value.substLifetimesNL_eq_layoutMap {σ : Lifetime → Lifetime} (hσ : ∀ x, σ (σ x) = x)
    (hfun : BCValue.substLifetimesNL σ = BCL σ ∘ BC.Value.substLifetimes σ) :
    ∀ v : Value, v.substLifetimesNL σ = (v.substLifetimes σ).layoutMap σ
  | .lit _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap]
  | .var _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .tuple vs => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, List.map_map]
      congr 1
      exact List.map_congr_left fun v _ => Value.substLifetimesNL_eq_layoutMap hσ hfun v
  | .mutLoan .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .deadMutBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply]
  | .cyclicMutLoan .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .fakeMutLoan _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .shrLoan _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .shrBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply]
  | .deadShrBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply]
  | .resBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .cyclicResBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .activatedResLoan _ _ _ _ _ v _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .ghost v _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .box v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .adt _ _ cons _ τs vs _ => by
      have hvs : vs.map (Value.substLifetimesNL σ) =
          (vs.map (Value.substLifetimes σ)).map (Value.layoutMap σ) := by
        rw [List.map_map]
        exact List.map_congr_left fun v _ => Value.substLifetimesNL_eq_layoutMap hσ hfun v
      cases cons with
      | true =>
          have hτs : (τs.map (BC.Value.substLifetimes σ)).map (BC.Value.substLifetimes σ) = τs := by
            rw [List.map_map]
            conv => rhs; rw [← List.map_id τs]
            exact List.map_congr_left fun τ _ => BCValue.substLifetimes_invol hσ τ
          simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, if_true, hτs,
            hvs]
      | false =>
          simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap,
            Bool.false_eq_true, if_false, hfun, List.map_map, hvs]
  | .bot none τ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, BCValue.substLifetimes_invol hσ τ]
  | .bot (some v) τ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, BCValue.substLifetimes_invol hσ τ, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | .fnPtr .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, Value.substLifetimesNL_eq_layoutMap hσ hfun v]

/-- `σ_nl = L_σ ∘ σ` on environments, for an involution `σ`. -/
theorem Env.substLifetimesNL_eq_layoutMap {σ : Lifetime → Lifetime} (hσ : ∀ x, σ (σ x) = x)
    (Ω : Env) : Ω.substLifetimesNL σ = (Ω.substLifetimes σ).layoutMap σ := by
  have hfun : BCValue.substLifetimesNL σ = BCL σ ∘ BC.Value.substLifetimes σ :=
    funext (BCValue.substLifetimesNL_eq_layoutMap hσ)
  simp only [Env.substLifetimesNL, Env.substLifetimes, Env.layoutMap, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  cases e with
  | binding b v =>
      simp only [Function.comp_apply, Value.substLifetimesNL_eq_layoutMap hσ hfun v]
  | frame => rfl

/-! ### Reads along a layout map -/

theorem Env.bindings_layoutMap (φ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.layoutMap φ).bindings = Ω.bindings.map (fun (b, v) => (b, v.layoutMap φ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.layoutMap] using ih
          | binding b v => simpa [Env.layoutMap] using ih

theorem Env.lookup_layoutMap (φ : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.layoutMap φ).lookup i = (Ω.lookup i).map (Value.layoutMap φ) := by
  unfold Env.lookup
  rw [Env.bindings_layoutMap]
  simp [List.getElem?_map, Function.comp_def]

/-- Taking a child commutes with `L_φ`. -/
theorem Value.childAt_layoutMap (φ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.layoutMap φ).childAt e = (v.childAt e).map (Value.layoutMap φ) := by
  cases v with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan
  | box | adt | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.layoutMap, Value.childAt, List.getElem?_map]
  | bot inner τ =>
      cases inner with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.layoutMap, Value.childAt]
      | some w =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.layoutMap, Value.childAt]

/-- A read in `v` gives the `L_φ`-image read in `L_φ(v)`. -/
theorem Read.layoutMap (φ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v w : Value}, Read v P w → Read (v.layoutMap φ) P (w.layoutMap φ) := by
  intro P
  induction P with
  | nil =>
      intro v w h
      rw [h.det (.base rfl rfl)]
      exact .base rfl rfl
  | cons e P ih =>
      intro v w h
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      refine Read.cons_iff.mpr ⟨c.layoutMap φ, ?_, ih hr⟩
      rw [Value.childAt_layoutMap, hc]
      rfl

/-- A read in `L_φ(v)` is the `L_φ`-image of a read in `v`. -/
theorem Read.layoutMap_inv (φ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v w : Value}, Read (v.layoutMap φ) P w →
      ∃ w₀, Read v P w₀ ∧ w₀.layoutMap φ = w := by
  intro P
  induction P with
  | nil =>
      intro v w h
      exact ⟨v, .base rfl rfl, (h.det (.base rfl rfl)).symm⟩
  | cons e P ih =>
      intro v w h
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [Value.childAt_layoutMap] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨w₀, hr₀, hw⟩ := ih hr
      exact ⟨w₀, Read.cons_iff.mpr ⟨c₀, hc₀, hr₀⟩, hw⟩

theorem EnvRead.layoutMap (φ : Lifetime → Lifetime) {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) : EnvRead (Ω.layoutMap φ) π (v.layoutMap φ) := by
  cases h with
  | base hlook hread =>
      exact .base (by rw [Env.lookup_layoutMap, hlook]; rfl) (Read.layoutMap φ _ hread)

theorem EnvRead.layoutMap_inv (φ : Lifetime → Lifetime) {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead (Ω.layoutMap φ) π v) : ∃ v₀, EnvRead Ω π v₀ ∧ v₀.layoutMap φ = v := by
  cases h with
  | base hlook hread =>
      rw [Env.lookup_layoutMap] at hlook
      obtain ⟨u₀, hlook₀, rfl⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨w₀, hread₀, hw⟩ := Read.layoutMap_inv φ _ hread
      exact ⟨w₀, .base hlook₀ hread₀, hw⟩

variable {D : BC.DeclCtx}

/-- **The simulation invariant ignores the lifetimes of the layout annotations**: renaming them
    (`L_φ`) in a fixed lifetime context keeps it. Layout annotations are not validated, are
    compared with each other only by equality (both renamed by `L_φ`), and with non-layout
    types only up to compatibility (`Compat`, which only depends on the shapes), except in
    ExtSubtype-Shared-Adt-Struct-View (`adt(T, α⃗, τ⃗) ≤ cons(T, 0, τ⃗, τ⃗_f)`). -/
theorem Env.SimInvariant.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] (Ω.layoutMap φ) := by
  -- TODO(exadt-w3): each conjunct of the simulation invariant along `L_φ`, `Γ` fixed. Reads,
  -- loans, borrows, hidden lists, retained lists and the non-layout lifetimes are unchanged, so
  -- closedCycles, borrowDepAcyclic, hidden_wf, hidden_constraints_valid, cyclic_sets_covered,
  -- shc_closed and the outer frames transfer through `EnvRead` along `L_φ`. The work is
  -- `Env.WellFormedAndLive`: every BC and LLBCα judgement it stores is closed under `L_φ`
  -- (one induction per judgement: Compat is shape-invariant, layout-to-layout equalities are
  -- mapped alike). ExtSubtype-Shared-Adt-Struct-View instances, whose unfolded type arguments
  -- become `φ(τ⃗)` while the folded ones become `L_φ(τ⃗)`, are re-derived by ExtSubtype-Trans
  -- (sealed premises; `.ext Γ` is sealed) of the view and ExtSubtype-Cons (Compat on the type
  -- arguments). Avoid the proof cases of the rules under change (shared variance premise of
  -- ExtSubtype-Shared-Adt-Struct-View, SharedSubtype-Lower, InstExists-Reveal).
  sorry

end BorrowCheck.LLBCA

end
