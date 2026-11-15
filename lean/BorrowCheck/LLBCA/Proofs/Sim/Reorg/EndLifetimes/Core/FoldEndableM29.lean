module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealM18
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable

/-!
# The fold seal at type-argument nodes, from endability (round m29)

`Env.foldSeal_killForm_read_m19` needs the field's declared type to reach the member's node as a
mutable-borrow type whose promise is its current. At a node coming from a type argument the two
may differ (`reports/bc3-w2-m18.md` §1.2). If the folded value's BC view is endable and a
`Forget`-selected type argument reaches, along a structural path, the same node `&β mut(X_p | X_c)`
with `β` dead, Endable-MutableBorrow gives `X_c ≤ X_p`, and the inverted field typing
`w ≤ X_c`, `X_p ≤ τ_p`: the member has its kill-form (`Env.foldEndable_killForm_m29`). An ADT with a
pending (dead) lifetime argument is endable by Endable-Adt-Pending instead and is left to the
caller. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Endability descends along a structural path** (m29): boxes, tuples, constructor values and
    mutable-borrow currents (Endable-MutableBorrow recurses into the current unconditionally). -/
theorem BC.Ty.Endable.structAt_m29 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}, BC.Ty.StructAt τ P u →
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

/-- **The dead clause of an endable mutable-borrow type** (m29). -/
theorem BC.Ty.Endable.mutBorrow_dead_m29 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b : Option Lifetime} {X_p X_c : BC.Ty}
    (hE : BC.Ty.Endable D Δ Γ (.mutBorrow (BC.LftVar.ofOpt b) X_p X_c)) (hd : BC.LftDead Γ b) :
    BC.Subtype D Δ Γ ∅ X_c X_p := by
  cases hE with
  | mutBorrow hv hdc _ =>
      simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact hdc hd
  | _ => simp_all

/-- **The kill-form from a trans-free subtyping into a borrow type whose dead clause holds** (m29;
    `Env.killForm_of_mbTF_m18` with promise `X_p` and current `X_c`, given `X_c ≤ X_p`). -/
theorem Env.killForm_of_mbTF_m29 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option BC.LftVar} {X_p X_c : BC.Ty}
    (hwτ : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC)
    (htf : BC.SubtypeTF D Δ.toBC Ξ Α (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
      (.mutBorrow β X_p X_c))
    (hcp : BC.Subtype D Δ.toBC Ξ ∅ X_c X_p) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hwτ' := hwτ
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hwτ' htf
  have hle : BC.Ctx.Le Ξ (Ξ.killOpt α) := BC.Ctx.Le.kill_self Ξ α
  unfold HasType
  cases htf with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact hcp.mono hle
  | mutBorrow h0 h1 hge hp hcur hwp =>
      simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h0 h1
      obtain ⟨rfl, rfl, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      have hc' : BC.SubtypeTF D Δ.toBC (Ξ.killOpt α) ∅ w.toBC X_c :=
        (hcur.mono hle).retarget_alpha fun b hb =>
          Or.inl (BC.LftDead.of_le_kill (hle.lftLe (BC.LftSet.le_of_mem_filterLe hb)))
      exact (hc'.toSubtype.trans (hcp.mono hle)).trans (hp.mono hle).toSubtype
  | mutBorrowDeadRight h1 hd hf hc₁ hc₂ =>
      refine Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf hwτ' ?_
        (BC.Ctx.Le.refl _)
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
      exact .nil
  | _ => simp_all

/-- Proof-only (m29): **a type-argument-sealed position**: as `Env.FoldSealAtM18`, but the field's
    declared type reaches along `P` a mutable-borrow type `&b mut(X_p | X_c)` (promise and current
    may differ), with `b` dead in `Ξ`, which a `Forget`-selected type argument `τs[j]` also reaches
    along a structural path; the ADT has no pending lifetime argument (Endable-Adt-Pending would
    replace the check of its arguments by forgettability). -/
def Env.FoldArgSealAtM29 (D : BC.DeclCtx) (Ξ : BC.LftCtx) (s : Env) (ρ : Path) : Prop :=
  ∃ (π_f : Path) (k : Nat) (P : BC.PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (T_d : BC.TypeDecl) (c m : Value) (τk : BC.Ty) (b : Option Lifetime) (X_p X_c : BC.Ty)
    (j : Nat) (τj : BC.Ty) (P₂ : BC.PathElems),
    ρ = π_f ++ (PathElem.field k :: BC.PathElems.toLLBCA P) ∧
    EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    D.HasTypeDecl T T_d ∧ vs[k]? = some c ∧ c.StructSeeM18 P m ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAt τk P (.mutBorrow (BC.LftVar.ofOpt b) X_p X_c) ∧ BC.LftDead Ξ b ∧
    τs[j]? = some τj ∧ T_d.varIsForget j = true ∧
    BC.Ty.StructAt τj P₂ (.mutBorrow (BC.LftVar.ofOpt b) X_p X_c) ∧ ¬ BC.AdtLftPending Ξ αs

/-- **The fold seal at a type-argument node, from endability** (m29): at a position of
    `Env.FoldArgSealAtM29`, if the folded values on its path have endable BC views in `Ξ` (`hE`)
    and every read node is well formed in `Ξ` (`hread`), the member has its kill-form. -/
theorem Env.foldEndable_killForm_m29 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {ρ : Path} (hD : D.WellFormed)
    (hread : ∀ {π : Path} {v : Value}, EnvRead s π v → ∃ Α : BC.LftSet, v.WellFormed D Δ Ξ Α true)
    (h : Env.FoldArgSealAtM29 D Ξ s ρ)
    (hE : ∀ {π_f : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool},
      EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → ρ.pos = π_f.pos →
      π_f.projs <+: ρ.projs →
      BC.Ty.Endable D Δ.toBC Ξ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨π_f, k, P, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, c, m, τk, b, X_p, X_c, j, τj, P₂, rfl,
    hrf, hT, hc, hsee, hk, hτk, hdead, hj, hfg, hP₂, hnp⟩ := h
  have hEF := hE hrf rfl (List.prefix_append _ _)
  simp only [Value.toBC] at hEF
  have hcp : BC.Subtype D Δ.toBC Ξ ∅ X_c X_p := by
    cases hEF with
    | adtPending hv _ hpend _ =>
        simp only [BC.Ty.adt.injEq] at hv
        obtain ⟨rfl, hαs, rfl⟩ := hv
        have hinj : Function.Injective (List.map BC.LftVar.ofOpt) :=
          List.map_injective_iff.mpr fun _ _ h => BC.LftVar.ofOpt_inj.mp h
        have heq := hinj (Eq.trans
          (show List.map BC.LftVar.ofOpt αs = _ by simp [List.map_eq_flatMap]) hαs)
        subst heq
        exact absurd hpend hnp
    | adt hv hT' _ hall =>
        simp only [BC.Ty.adt.injEq] at hv
        obtain ⟨rfl, -, rfl⟩ := hv
        obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
        obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
        exact BC.Ty.Endable.mutBorrow_dead_m29
          (BC.Ty.Endable.structAt_m29 hP₂ (hall j hjl hfg)) hdead
    | _ => simp_all
  have hrc : EnvRead s (π_f ++ [PathElem.field k]) c :=
    EnvRead.append hrf (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩)
  have hrm : EnvRead s (π_f ++ (PathElem.field k :: BC.PathElems.toLLBCA P)) m := by
    have h' := EnvRead.append hrc hsee.read
    obtain ⟨pos, Q⟩ := π_f
    change EnvRead s ⟨pos, (Q ++ [PathElem.field k]) ++ BC.PathElems.toLLBCA P⟩ m at h'
    rw [List.append_assoc] at h'
    exact h'
  cases EnvRead.det hr hrm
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
    exact Env.killForm_of_mbTF_m29 hD hwm hsubu hcp
  · subst hQ
    exact absurd (hτk.prefix_structHead hst) hnh
  · obtain ⟨Q₁, Q₂, α', β', p, c', p', c'', hQ, hσ₁, -, -, hf, -⟩ :=
      BC.SubtypeTF.DeadRightAlong.toF hwc htf hdr
    subst hQ
    obtain ⟨N, hN₁, hN₂⟩ := BC.SubtypeTF.DeadRightAlongF.structAt_split hσ
    cases hN₁.det hσ₁
    exact Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf
      (hσ₁.wellFormed hwc) hN₂.forgetAt (BC.Ctx.Le.refl _)

/-- Killing no lifetime changes nothing. -/
theorem BC.LftCtx.kill_empty_m29 (Γ : BC.LftCtx) : Γ.kill ∅ = Γ := by
  cases Γ
  simp [BC.LftCtx.kill]

/-- Proof-only (m29): **a type-argument-sealed position below an endable root**: the position is
    `Env.FoldArgSealAtM29`, its binding is a named root `root` that is endable in `Ξ`, and every
    folded value on its path is read from the root along a structural path (so endability reaches
    it, `BC.Ty.Endable.structAt_m29`). -/
def Env.FoldArgRootAtM29 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (s : Env) (ρ : Path) :
    Prop :=
  Env.FoldArgSealAtM29 D Ξ s ρ ∧ ∃ (x : String) (root : Value),
    s.bindings[ρ.pos]? = some (.named x, root) ∧ root.Endable D Δ Ξ ∧
    ∀ {π_f : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool},
      EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → ρ.pos = π_f.pos →
      π_f.projs <+: ρ.projs → ∃ Q : BC.PathElems, π_f.projs = BC.PathElems.toLLBCA Q ∧
        root.StructSeeM18 Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)

/-- **A member at a type-argument-sealed position below an endable root has its kill-form**
    (m29): the root's endability, carried to its BC view (`Value.Endable.toBC`) and down the
    structural path to the folded value (`BC.Ty.Endable.structAt_m29`), feeds
    `Env.foldEndable_killForm_m29`. -/
theorem Env.FoldArgRootAtM29.killForm_m29 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {s : Env} {ρ : Path} (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (h : Env.FoldArgRootAtM29 D Δ Ξ s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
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
  refine Env.foldEndable_killForm_m29 hwf.declsWf (fun h' => hwf.readValue_ext hΞ h') hseal
    (fun hrf hpos hpre => ?_) hr
  obtain ⟨Q, -, hQ⟩ := hst hrf hpos hpre
  exact BC.Ty.Endable.structAt_m29 hQ.structAt hendBC

end BorrowCheck.LLBCA

end
