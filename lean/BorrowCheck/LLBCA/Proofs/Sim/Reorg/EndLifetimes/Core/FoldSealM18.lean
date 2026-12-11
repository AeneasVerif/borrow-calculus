module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealM17
public import BorrowCheck.BC.Proofs.DeadRightAlongF

/-!
# The fold seal along structural paths of a field (round m18)

`Env.foldSeal_killForm_m17` iterated: a mutable borrow read in a field of a folded value without
fold anchor, along a structural path of the field (`Value.StructSeeM18`: tuple and constructor
fields, boxes, mutable-borrow currents), has its kill-form when the field's declared type reaches,
along the same path, a mutable-borrow type with the same promise and current
(`Env.foldSeal_killForm_m18`). The field typing is inverted along the path
(`BC.SubtypeTF.structPath_inv`): either the borrow is related to the declared node, whose
promise is its current (`Env.killForm_of_mbTF_m18`); or a mutable borrow crossed on the way is
related only by Subtype-MutableBorrow-Dead-Right, whose forgettability gives the kill-step below
it (`BC.SubtypeTF.DeadRightAlong.toF`). This also covers a type-variable field whose type argument
has, at the path, such a borrow type. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m18): **a structural path of a value**, a BC path through tuple and constructor
    fields, boxes and mutable-borrow currents (the steps along which `Value.toBC` is
    structural). -/
inductive Value.StructSeeM18 : Value → BC.PathElems → Value → Prop
  | nil {v : Value} : Value.StructSeeM18 v [] v
  | tuple {vs : List Value} {i : Nat} {c m : Value} {Q : BC.PathElems} :
      vs[i]? = some c → Value.StructSeeM18 c Q m →
      Value.StructSeeM18 (.tuple vs) (.field i :: Q) m
  | box {c m : Value} {Q : BC.PathElems} :
      Value.StructSeeM18 c Q m → Value.StructSeeM18 (.box c) (.deref :: Q) m
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {c m : Value} {Q : BC.PathElems} :
      Value.StructSeeM18 c Q m →
      Value.StructSeeM18 (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) (.deref :: Q) m
  | cons {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c m : Value}
      {Q : BC.PathElems} :
      vs[i]? = some c → Value.StructSeeM18 c Q m →
      Value.StructSeeM18 (.adt T n true hdr τs vs ηs ζ φ) (.field i :: Q) m

/-- A structural path is a read along its LLBCα image. -/
theorem Value.StructSeeM18.read {v m : Value} {Q : BC.PathElems} (h : v.StructSeeM18 Q m) :
    Read v (BC.PathElems.toLLBCA Q) m := by
  induction h with
  | nil => exact .base rfl rfl
  | tuple hc _ ih =>
      exact Read.cons_iff.mpr ⟨_, by simp only [BC.PathElem.toLLBCA, Value.childAt]; exact hc, ih⟩
  | box _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | mutBorrow _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | cons hc _ ih =>
      exact Read.cons_iff.mpr ⟨_, by simp only [BC.PathElem.toLLBCA, Value.childAt]; exact hc, ih⟩

/-- A structural path of a value is a structural path of its BC view. -/
theorem Value.StructSeeM18.structAt {v m : Value} {Q : BC.PathElems} (h : v.StructSeeM18 Q m) :
    BC.Ty.StructAt v.toBC Q m.toBC := by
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

/-- **The kill-form from a trans-free subtyping into a borrow type with equal promise and
    current** (m18; the inversion of `Env.foldSeal_killForm_m17`), at any index. -/
theorem Env.killForm_of_mbTF_m18 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option BC.LftVar} {X : BC.Ty}
    (hwτ : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC)
    (htf : BC.SubtypeTF D Δ.toBC Ξ Α (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
      (.mutBorrow β X X)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hwτ' := hwτ
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hwτ' htf
  have hle : BC.Ctx.Le Ξ (Ξ.killOpt α) := BC.Ctx.Le.kill_self Ξ α
  unfold HasType
  cases htf with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .reflOld rfl
  | mutBorrow h0 h1 hge hp hcur hwp =>
      simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h0 h1
      obtain ⟨rfl, rfl, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      have hc' : BC.SubtypeTF D Δ.toBC (Ξ.killOpt α) ∅ w.toBC X :=
        (hcur.mono hle).retarget_alpha fun b hb =>
          Or.inl (BC.LftDead.of_le_kill (hle.lftLe (BC.LftSet.le_of_mem_filterLe hb)))
      exact hc'.toSubtype.trans (hp.mono hle).toSubtype
  | mutBorrowDeadRight h1 hd hf hc₁ hc₂ =>
      refine Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf hwτ' ?_
        (BC.Ctx.Le.refl _)
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
      exact .nil
  | _ => simp_all

/-- Proof-only (m18): **a fold-sealed position along a structural path**: `ρ` is reached from the
    field `k` of a folded value without fold anchor read at `π_f` along a structural path `P` of
    the field (`Value.StructSeeM18`), and the field's declared type reaches along `P` a
    mutable-borrow type with the same promise and current. For `P = []` it is
    `Env.FoldSealAtM17`. -/
def Env.FoldSealAtM18 (D : BC.DeclCtx) (s : Env) (ρ : Path) : Prop :=
  ∃ (π_f : Path) (k : Nat) (P : BC.PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (T_d : BC.TypeDecl) (c m : Value) (τk : BC.Ty) (β : Option BC.LftVar) (X : BC.Ty),
    ρ = π_f ++ (PathElem.field k :: BC.PathElems.toLLBCA P) ∧
    EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    D.HasTypeDecl T T_d ∧ vs[k]? = some c ∧ c.StructSeeM18 P m ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAt τk P (.mutBorrow β X X)

/-- The direct fields of `Env.FoldSealAtM17` are fold-sealed along the empty path. -/
theorem Env.FoldSealAtM17.toM18 {D : BC.DeclCtx} {s : Env} {ρ : Path}
    (h : Env.FoldSealAtM17 D s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.FoldSealAtM18 D s ρ := by
  obtain ⟨π_f, k, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, β, X, rfl, hrf, hT, hk⟩ := h
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π_f.projs) (π₁ := [PathElem.field k])
    (pos := π_f.pos) hr
  obtain rfl := EnvRead.det hv₁ hrf
  obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrx
  simp only [Value.childAt] at hc
  exact ⟨π_f, k, [], T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, c, _, β, X, rfl, hrf, hT, hc, .nil,
    hk, .nil⟩

/-- **The fold seal along a structural path, from the local well-formedness of the reads**
    (m18; m19: any context `Ξ` in which every node read in `s` is locally well formed, e.g. the
    simulation state's `hctx Γ Ω`). -/
theorem Env.foldSeal_killForm_read_m19 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {ρ : Path} (hD : D.WellFormed)
    (hread : ∀ {π : Path} {v : Value}, EnvRead s π v → ∃ Α : BC.LftSet, v.WellFormed D Δ Ξ Α true)
    (h : Env.FoldSealAtM18 D s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨π_f, k, P, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, β, X, rfl, hrf, hT, hc, hsee,
    hk, hτk⟩ := h
  -- the subject is the end of the structural path
  have hrc : EnvRead s (π_f ++ [PathElem.field k]) c :=
    EnvRead.append hrf (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩)
  have hrm : EnvRead s (π_f ++ (PathElem.field k :: BC.PathElems.toLLBCA P)) m := by
    have h' := EnvRead.append hrc hsee.read
    obtain ⟨pos, Q⟩ := π_f
    change EnvRead s ⟨pos, (Q ++ [PathElem.field k]) ++ BC.PathElems.toLLBCA P⟩ m at h'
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
  have hσ := hsee.structAt
  rcases BC.SubtypeTF.structPath_inv hσ hwc htf with
    ⟨τu, hst, hsubu, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hnh⟩ | hdr
  · cases hst.det hτk
    exact Env.killForm_of_mbTF_m18 hD hwm hsubu
  · subst hQ
    exact absurd (hτk.prefix_structHead hst) hnh
  · obtain ⟨Q₁, Q₂, α', β', p, c', p', c'', hQ, hσ₁, -, -, hf, -⟩ :=
      BC.SubtypeTF.DeadRightAlong.toF hwc htf hdr
    subst hQ
    obtain ⟨N, hN₁, hN₂⟩ := BC.SubtypeTF.DeadRightAlongF.structAt_split hσ
    cases hN₁.det hσ₁
    refine Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf
      (hσ₁.wellFormed hwc) hN₂.forgetAt (BC.Ctx.Le.refl _)

/-- **The fold seal along a structural path** (m18), in the phase context. -/
theorem Env.foldSeal_killForm_m18 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {ρ : Path} (hD : D.WellFormed) (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (h : Env.FoldSealAtM18 D s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p :=
  Env.foldSeal_killForm_read_m19 hD (fun h' => hwf.readValue_ext hΞ h') h hr

end BorrowCheck.LLBCA

end
