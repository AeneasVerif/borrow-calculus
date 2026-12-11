module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldEndableM29
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealLoanM30
public import BorrowCheck.BC.Proofs.FieldPath

/-!
# Type-argument nodes of a fold through loans, without the `Forget` premise (round m30)

`Env.foldEndable_killForm_m29` asked the declared node `&b mut(X_p | X_c)` (`b` dead) of a field
to be reached in a type argument selected by `Forget` (premise `varIsForget j`), along structural
paths only. Both are dropped here:
- the `Forget` check is the declaration's well-formedness (`BC.Ty.Endable.adt_fieldHeader_np`,
  round 29: a node with a dead lifetime reached in an instantiated field type, through structural
  steps and loan contents, lies in a type argument, which WfForgettable's descent makes
  `Forget`-selected, hence endable by Endable-Adt, so `X_c ≤ X_p`); it needs the ADT's
  existential lifetimes not to be dead (a declared node's region is a lifetime argument or an
  existential), which holds as they are hidden (`EnvRead.hiddenLive_hctx`);
- the paths are loan-aware (`Value.StructSeeL30`, `BC.Ty.StructAtL`, `BC.SubtypeTF.structPathL_inv`),
  also from the endable root to the fold (`BC.Ty.Endable.structAtL_m30`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Endability descends along loan-aware structural paths. -/
theorem BC.Ty.Endable.structAtL_m30 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}, BC.Ty.StructAtL τ P u →
      BC.Ty.Endable D Δ Γ τ → BC.Ty.Endable D Δ Γ u := by
  intro τ P u h
  induction h with
  | nil => exact id
  | box _ ih =>
      intro hE
      cases hE with
      | box hv hτ =>
          cases hv
          exact ih hτ
      | _ => simp_all
  | tuple hget _ ih =>
      intro hE
      cases hE with
      | tuple hv hall =>
          cases hv
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          exact ih (hall _ hi)
      | _ => simp_all
  | cons hget _ ih =>
      intro hE
      cases hE with
      | cons hv hall =>
          cases hv
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          exact ih (hall _ hi)
      | _ => simp_all
  | mutBorrow _ ih =>
      intro hE
      cases hE with
      | mutBorrow hv _ hc =>
          cases hv
          exact ih hc
      | _ => simp_all
  | mutLoan _ ih =>
      intro hE
      cases hE with
      | mutLoan hv hc =>
          injection hv with _ hτ
          subst hτ
          exact ih hc
      | _ => simp_all
  | shrLoan _ ih =>
      intro hE
      cases hE with
      | shrLoan hv hc =>
          injection hv with _ hτ
          subst hτ
          exact ih hc
      | _ => simp_all

/-- Proof-only (m30): **a type-argument-sealed position through loans**: as `Env.FoldSealAtM30`,
    but the field's declared type reaches along `P_d` a mutable-borrow type `&b mut(X_p | X_c)`
    (promise and current may differ) with `b` dead in `Ξ`; the ADT has no pending lifetime
    argument. No `Forget` premise: it follows from the declaration's well-formedness
    (`BC.Ty.Endable.adt_fieldHeader_np`). -/
def Env.FoldArgSealAtM30 (D : BC.DeclCtx) (Ξ : BC.LftCtx) (s : Env) (ρ : Path) : Prop :=
  ∃ (π_f : Path) (k : Nat) (R : PathElems) (Q P_d : BC.PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl) (c m : Value) (τk : BC.Ty)
    (b : Option Lifetime) (X_p X_c : BC.Ty),
    ρ = π_f ++ (PathElem.field k :: R) ∧
    EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    D.HasTypeDecl T T_d ∧ vs[k]? = some c ∧ c.StructSeeL30 R Q m ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAtL τk P_d (.mutBorrow (BC.LftVar.ofOpt b) X_p X_c) ∧
    Q.eraseLoans = P_d.eraseLoans ∧ BC.LftDead Ξ b ∧ ¬ BC.AdtLftPending Ξ αs

/-- **The type-argument seal through loans, from endability** (m30): at a position of
    `Env.FoldArgSealAtM30`, if the folded values on its path have endable BC views in `Ξ` (`hE`)
    and every read node is well formed in `Ξ` (`hread`) with live hidden lifetimes (`hlive`: the
    fold's existentials are not dead), the member has its kill-form. -/
theorem Env.foldArgEndable_killForm_m30 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {s : Env} {ρ : Path} (hD : D.WellFormed)
    (hread : ∀ {π : Path} {v : Value}, EnvRead s π v → ∃ Α : BC.LftSet, v.WellFormed D Δ Ξ Α true)
    (hlive : ∀ {π : Path} {v : Value}, EnvRead s π v → v.HiddenLive Ξ)
    (h : Env.FoldArgSealAtM30 D Ξ s ρ)
    (hE : ∀ {π_f : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool},
      EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → ρ.pos = π_f.pos →
      π_f.projs <+: ρ.projs →
      BC.Ty.Endable D Δ.toBC Ξ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨π_f, k, R, Q, P_d, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, b, X_p, X_c, rfl, hrf,
    hT, hc, hsee, hk, hτk, he, hdead, hnp⟩ := h
  have hEF := hE hrf rfl (List.prefix_append _ _)
  simp only [Value.toBC] at hEF
  obtain ⟨Α, hvwf⟩ := hread hrf
  have hwF : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.WellFormed D Δ.toBC :=
    (Value.WellFormed.toBC hvwf).toWF (Value.WellFormed.toBC_closed hvwf)
  simp only [Value.toBC] at hwF
  simp only [Value.WellFormed, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    Option.getD_some] at hvwf
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -, -, hty, -⟩ := hvwf
  obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
  have hγ : ∀ g ∈ ηs.map some, ¬ BC.LftDead Ξ g := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    have hxl : x ∈ Ξ.live := hlive hrf x (by simp [Value.hidden, hx])
    exact fun hd => BC.LftDead.not_live hd hxl
  have hEF' : BC.Ty.Endable D Δ.toBC Ξ (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
    convert hEF using 2
    simp [List.map_eq_flatMap]
  have hwF' : BC.Ty.WellFormed D Δ.toBC (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
    convert hwF using 2
    simp [List.map_eq_flatMap]
  have hcp := (BC.Ty.Endable.adt_fieldHeader_np hD hwF' hEF' hnp hγ hT
    (by simpa using (hex trivial).1) hk hτk.forgetAt hdead).1
  have hrc : EnvRead s (π_f ++ [PathElem.field k]) c :=
    EnvRead.append hrf (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩)
  have hrm : EnvRead s (π_f ++ (PathElem.field k :: R)) m := by
    have h' := EnvRead.append hrc hsee.read
    obtain ⟨pos, Q₀⟩ := π_f
    change EnvRead s ⟨pos, (Q₀ ++ [PathElem.field k]) ++ R⟩ m at h'
    rw [List.append_assoc] at h'
    exact h'
  cases EnvRead.det hr hrm
  obtain ⟨hkf, hkτ⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hkv, hkc⟩ := List.getElem?_eq_some_iff.mp hc
  have hsub := hty trivial k hkv hkf
  rw [hkc, hkτ] at hsub
  unfold HasType at hsub
  simp only [BC.LftCtx.killOpt] at hsub
  obtain ⟨Α₁, hcwf⟩ := hread hrc
  have hwc : c.toBC.WellFormed D Δ.toBC :=
    (Value.WellFormed.toBC hcwf).toWF (Value.WellFormed.toBC_closed hcwf)
  have htf := BC.Subtype.toTransFree hD hwc hsub
  obtain ⟨Α₂, hmwf⟩ := hread hr
  have hwm : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (Value.WellFormed.toBC (v := .mutBorrow ℓ α₀ α τ_p_0 τ_p w) hmwf).toWF
      (Value.WellFormed.toBC_closed (v := .mutBorrow ℓ α₀ α τ_p_0 τ_p w) hmwf)
  have hσ := hsee.structAtL
  simp only [Value.toBC] at hσ
  rcases BC.SubtypeTF.structPathL_inv Q P_d hσ hτk he hwc htf with
    ⟨Α₃, hsubu⟩ | ⟨Α₃, inside, σ₁, hf, hwσ, hat⟩
  · exact Env.killForm_of_mbTF_m29 hD hwm (by simpa only [Value.toBC] using hsubu) hcp
  · exact Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf hwσ
      (by simpa only [Value.toBC] using hat) (BC.Ctx.Le.refl _)

/-- Proof-only (m30): **a type-argument-sealed position through loans below an endable root**:
    as `Env.FoldArgRootAtM29`, for `Env.FoldArgSealAtM30`, every folded value on the path being
    read from the root along a loan-aware structural path. -/
def Env.FoldArgRootAtM30 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (s : Env) (ρ : Path) :
    Prop :=
  Env.FoldArgSealAtM30 D Ξ s ρ ∧ ∃ (x : String) (root : Value),
    s.bindings[ρ.pos]? = some (.named x, root) ∧ root.Endable D Δ Ξ ∧
    ∀ {π_f : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool},
      EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → ρ.pos = π_f.pos →
      π_f.projs <+: ρ.projs → ∃ Q : BC.PathElems,
        root.StructSeeL30 π_f.projs Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)

/-- The m29 type-argument seal is one through loans (its `Forget` premise is dropped). -/
theorem Env.FoldArgRootAtM29.toM30 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {ρ : Path} (h : Env.FoldArgRootAtM29 D Δ Ξ s ρ) : Env.FoldArgRootAtM30 D Δ Ξ s ρ := by
  obtain ⟨⟨π_f, k, P, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, b, X_p, X_c, j, τj, P₂, hρ,
    hrf, hT, hc, hsee, hk, hτk, hdead, -, -, -, hnp⟩, x, root, hb, hend, hst⟩ := h
  refine ⟨⟨π_f, k, BC.PathElems.toLLBCA P, P, P, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, b,
    X_p, X_c, hρ, hrf, hT, hc, hsee.toL30, hk, hτk.structAtL, rfl, hdead, hnp⟩, x, root, hb,
    hend, fun hrf' hpos hpre => ?_⟩
  obtain ⟨Q, hQ, hQs⟩ := hst hrf' hpos hpre
  exact ⟨Q, hQ ▸ hQs.toL30⟩

/-- **A member at a type-argument-sealed position through loans below an endable root has its
    kill-form** (m30). -/
theorem Env.FoldArgRootAtM30.killForm_m30 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {s : Env} {ρ : Path} (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (h : Env.FoldArgRootAtM30 D Δ Ξ s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨hseal, x, root, hb, hend, hst⟩ := h
  have hwr : root.WellFormed D Δ Ξ ∅ true := by
    have h' := hwf.bindingsWf _ (List.mem_of_getElem? hb)
    rw [hΞ] at h'
    exact h'
  have hendBC : BC.Ty.Endable D Δ.toBC Ξ root.toBC := by
    have h' := Value.Endable.toBC (Γ := Ξ) (Alpha := ∅) hwr
      (by rw [BC.LftCtx.kill_empty_m29]; exact hend)
    rwa [BC.LftCtx.kill_empty_m29] at h'
  refine Env.foldArgEndable_killForm_m30 hwf.declsWf (fun h' => hwf.readValue_ext hΞ h')
    (fun h' => by
      have hl := EnvRead.hiddenLive_hctx h' Ξ
      rwa [hΞ] at hl) hseal (fun hrf hpos hpre => ?_) hr
  obtain ⟨Q, hQ⟩ := hst hrf hpos hpre
  exact BC.Ty.Endable.structAtL_m30 hQ.structAtL hendBC

end BorrowCheck.LLBCA

end
