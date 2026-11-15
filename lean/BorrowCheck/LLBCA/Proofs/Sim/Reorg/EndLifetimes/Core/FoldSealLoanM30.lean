module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealM18
public import BorrowCheck.BC.Proofs.StructPathInvL

/-!
# The fold seal through loans (round m30)

`Env.foldSeal_killForm_read_m19` along loan-aware paths. A mutable borrow read in a field of a
folded value without fold anchor, along a path of the field crossing (besides the structural
steps) fake mutable loans and shared loans (`Value.StructSeeL30`; a hidden shared loan has no BC
node), has its kill-form when the field's declared type reaches, along a loan-aware structural path
with the same loan erasure, a mutable-borrow type with the same promise and current
(`Env.foldSealL_killForm_read_m30`). The field typing is inverted along the two paths
(`BC.SubtypeTF.structPathL_inv`), which may differ by loan steps: Subtype-MutableLoan-Right
(a give-back into a declared loan of the fold, non-visible, removes the value's loan node),
…-Dead-Left, Subtype-SharedLoan-Subsumed. This covers the members landed into a fold's loans and
the new borrow of CyclicReservedBorrow inside a fold. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m30): **a loan-aware structural path of a value**: `Value.StructSeeM18` plus the
    contents of fake mutable loans and shared loans; `R` is the LLBCα path, `Q` its BC image (a
    hidden shared loan is transparent in the BC view, so its step has no BC image). -/
inductive Value.StructSeeL30 : Value → PathElems → BC.PathElems → Value → Prop
  | nil {v : Value} : Value.StructSeeL30 v [] [] v
  | tuple {vs : List Value} {i : Nat} {c m : Value} {R : PathElems} {Q : BC.PathElems} :
      vs[i]? = some c → Value.StructSeeL30 c R Q m →
      Value.StructSeeL30 (.tuple vs) (.field i :: R) (.field i :: Q) m
  | box {c m : Value} {R : PathElems} {Q : BC.PathElems} :
      Value.StructSeeL30 c R Q m → Value.StructSeeL30 (.box c) (.deref :: R) (.deref :: Q) m
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {c m : Value} {R : PathElems} {Q : BC.PathElems} :
      Value.StructSeeL30 c R Q m →
      Value.StructSeeL30 (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) (.deref :: R) (.deref :: Q) m
  | cons {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c m : Value}
      {R : PathElems} {Q : BC.PathElems} :
      vs[i]? = some c → Value.StructSeeL30 c R Q m →
      Value.StructSeeL30 (.adt T n true hdr τs vs ηs ζ φ) (.field i :: R) (.field i :: Q) m
  | fakeMutLoan {α : Option Lifetime} {c m : Value} {R : PathElems} {Q : BC.PathElems} :
      Value.StructSeeL30 c R Q m →
      Value.StructSeeL30 (.fakeMutLoan α c) (.loan :: R) (.loan :: Q) m
  | shrLoanVis {ℓ : LoanId} {α : Option Lifetime} {c m : Value} {R : PathElems}
      {Q : BC.PathElems} :
      Value.StructSeeL30 c R Q m →
      Value.StructSeeL30 (.shrLoan true ℓ α c) (.loan :: R) (.loan :: Q) m
  | shrLoanHid {ℓ : LoanId} {α : Option Lifetime} {c m : Value} {R : PathElems}
      {Q : BC.PathElems} :
      Value.StructSeeL30 c R Q m →
      Value.StructSeeL30 (.shrLoan false ℓ α c) (.loan :: R) Q m

/-- A loan-aware structural path is a read along its LLBCα path. -/
theorem Value.StructSeeL30.read {v m : Value} {R : PathElems} {Q : BC.PathElems}
    (h : v.StructSeeL30 R Q m) : Read v R m := by
  induction h with
  | nil => exact .base rfl rfl
  | tuple hc _ ih => exact Read.cons_iff.mpr ⟨_, by simp only [Value.childAt]; exact hc, ih⟩
  | box _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | mutBorrow _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | cons hc _ ih => exact Read.cons_iff.mpr ⟨_, by simp only [Value.childAt]; exact hc, ih⟩
  | fakeMutLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | shrLoanVis _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | shrLoanHid _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩

/-- A loan-aware structural path of a value is one of its BC view, along its BC image. -/
theorem Value.StructSeeL30.structAtL {v m : Value} {R : PathElems} {Q : BC.PathElems}
    (h : v.StructSeeL30 R Q m) : BC.Ty.StructAtL v.toBC Q m.toBC := by
  induction h with
  | nil => exact .nil
  | tuple hc _ ih =>
      simp only [Value.toBC]
      exact .tuple (by simp [hc]) ih
  | box _ ih =>
      simp only [Value.toBC]
      exact .box ih
  | mutBorrow _ ih =>
      simp only [Value.toBC]
      exact .mutBorrow ih
  | cons hc _ ih =>
      simp only [Value.toBC]
      exact .cons (by simp [hc]) ih
  | fakeMutLoan _ ih =>
      simp only [Value.toBC]
      exact .mutLoan ih
  | shrLoanVis _ ih =>
      simp only [Value.toBC]
      exact .shrLoan ih
  | shrLoanHid _ ih =>
      simp only [Value.toBC]
      exact ih

/-- A structural path (m18) is loan-aware structural. -/
theorem Value.StructSeeM18.toL30 {v m : Value} {Q : BC.PathElems} (h : v.StructSeeM18 Q m) :
    v.StructSeeL30 (BC.PathElems.toLLBCA Q) Q m := by
  induction h with
  | nil => exact .nil
  | tuple hc _ ih => exact .tuple hc ih
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | cons hc _ ih => exact .cons hc ih

/-- Proof-only (m30): **a fold-sealed position through loans**: `ρ` is reached from the field `k`
    of a folded value without fold anchor read at `π_f` along a loan-aware structural path of the
    field (`Value.StructSeeL30`, BC image `Q`), and the field's declared type reaches, along a
    loan-aware structural path `P_d` with the loan erasure of `Q`, a mutable-borrow type with the
    same promise and current. It contains `Env.FoldSealAtM18` (`Env.FoldSealAtM18.toM30`). -/
def Env.FoldSealAtM30 (D : BC.DeclCtx) (s : Env) (ρ : Path) : Prop :=
  ∃ (π_f : Path) (k : Nat) (R : PathElems) (Q P_d : BC.PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl) (c m : Value) (τk : BC.Ty)
    (β : Option BC.LftVar) (X : BC.Ty),
    ρ = π_f ++ (PathElem.field k :: R) ∧
    EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    D.HasTypeDecl T T_d ∧ vs[k]? = some c ∧ c.StructSeeL30 R Q m ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAtL τk P_d (.mutBorrow β X X) ∧ Q.eraseLoans = P_d.eraseLoans

/-- The fold seal along a structural path is the fold seal through loans. -/
theorem Env.FoldSealAtM18.toM30 {D : BC.DeclCtx} {s : Env} {ρ : Path}
    (h : Env.FoldSealAtM18 D s ρ) : Env.FoldSealAtM30 D s ρ := by
  obtain ⟨π_f, k, P, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, β, X, hρ, hrf, hT, hc, hsee,
    hk, hτk⟩ := h
  exact ⟨π_f, k, BC.PathElems.toLLBCA P, P, P, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, β, X,
    hρ, hrf, hT, hc, hsee.toL30, hk, hτk.structAtL, rfl⟩

/-- **The fold seal through loans, from the local well-formedness of the reads** (m30). -/
theorem Env.foldSealL_killForm_read_m30 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {s : Env} {ρ : Path} (hD : D.WellFormed)
    (hread : ∀ {π : Path} {v : Value}, EnvRead s π v → ∃ Α : BC.LftSet, v.WellFormed D Δ Ξ Α true)
    (h : Env.FoldSealAtM30 D s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨π_f, k, R, Q, P_d, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, β, X, rfl, hrf, hT, hc,
    hsee, hk, hτk, he⟩ := h
  have hrc : EnvRead s (π_f ++ [PathElem.field k]) c :=
    EnvRead.append hrf (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩)
  have hrm : EnvRead s (π_f ++ (PathElem.field k :: R)) m := by
    have h' := EnvRead.append hrc hsee.read
    obtain ⟨pos, Q₀⟩ := π_f
    change EnvRead s ⟨pos, (Q₀ ++ [PathElem.field k]) ++ R⟩ m at h'
    rw [List.append_assoc] at h'
    exact h'
  cases EnvRead.det hr hrm
  -- the field typing
  obtain ⟨Α, hvwf⟩ := hread hrf
  simp only [Value.WellFormed, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    Option.getD_some] at hvwf
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, hty, -⟩ := hvwf
  obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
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
  · exact Env.killForm_of_mbTF_m18 hD hwm (by simpa only [Value.toBC] using hsubu)
  · exact Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf hwσ
      (by simpa only [Value.toBC] using hat) (BC.Ctx.Le.refl _)

/-- **The fold seal through loans** (m30), in the phase context. -/
theorem Env.foldSealL_killForm_m30 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {ρ : Path} (hD : D.WellFormed) (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (h : Env.FoldSealAtM30 D s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p :=
  Env.foldSealL_killForm_read_m30 hD (fun h' => hwf.readValue_ext hΞ h') h hr

end BorrowCheck.LLBCA

end
