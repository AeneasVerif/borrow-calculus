module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitCascade

@[expose] public section

namespace BorrowCheck.LLBCA

/-!
# The second component of the walk measure: the reserved loans with a current

`reports/bc3-w3-carry-run554.md` Checkpoint 6. P-DEMOTE (`Env.DemoteStepAtDepthF`) turns one
`RL(true)` (a reserved loan with a current) into an `RL(false)` and keeps the mutable borrows, so
it does not decrease `Env.openMbCount`. The count of `RL(true)` nodes (`Env.rlTrueCount`, every
node counted, below a `⊥` too) strictly decreases across it, and no other step of a live step
increases it (`Value.HeaderChange.rlTrueCount_le`, a pin and a wrap keep it). The lexicographic
pair `(Env.rlTrueCount, Env.openMbCount)` is therefore a measure for a live step that may end
with a P-DEMOTE.
-/

mutual
/-- The number of reserved loans with a current, `RL(true)`, of a value. -/
def Value.rlTrueCount : Value → Nat
  | .resLoan true _ _ _ _ v _ _ _ _ _ => v.rlTrueCount + 1
  | .resLoan false _ _ _ _ v _ _ _ _ _ => v.rlTrueCount
  | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .box v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.rlTrueCount
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.rlTrueCount vs
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

def Values.rlTrueCount : List Value → Nat
  | [] => 0
  | v :: vs => v.rlTrueCount + Values.rlTrueCount vs
end

theorem Values.rlTrueCount_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.rlTrueCount (vs.set i x) + y.rlTrueCount = Values.rlTrueCount vs + x.rlTrueCount
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.rlTrueCount]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.rlTrueCount_set (x := x) h
      simp only [List.set_cons_succ, Values.rlTrueCount]
      omega

/-- **A write replaces the count of the overwritten node by that of the new one.** -/
theorem Write.rlTrueCount_add {v nv v' : Value} {P : PathElems} (hw : Write v P nv v') :
    ∀ {old : Value}, Read v P old → v'.rlTrueCount + old.rlTrueCount = v.rlTrueCount + nv.rlTrueCount := by
  induction hw with
  | base hP hout =>
      intro old hr
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | derefBox hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | derefMutBorrow hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | cyclicMutBorrow hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | pinnedMutBorrow hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | virtualMutLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | fakeMutLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | shrLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | activatedResBorrow hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | @resLoan v₀ v_n out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      cases res with
      | true =>
          simp only [Value.rlTrueCount]
          omega
      | false =>
          simp only [Value.rlTrueCount]
          omega
  | activatedResLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | cyclicResLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc
      have hs := Values.rlTrueCount_set (x := v_i') hi
      simp only [Value.rlTrueCount]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.rlTrueCount_set (x := υ') hf
      simp only [Value.rlTrueCount]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.rlTrueCount_set (x := υ') hf
      simp only [Value.rlTrueCount]
      omega
  | ifThenElse hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.rlTrueCount]
      omega

/-- The number of `RL(true)` nodes of an environment. -/
def Env.rlTrueCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.rlTrueCount).sum

private theorem sum_map_set_rl {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_rl (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- **An environment write replaces the count of the overwritten node by that of the new one.** -/
theorem EnvWrite.rlTrueCount_add {Ω Ω' : Env} {π : Path} {old nv : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nv Ω') :
    Ω'.rlTrueCount + old.rlTrueCount = Ω.rlTrueCount + nv.rlTrueCount := by
  obtain ⟨hl, hwv, hΩ⟩ := hw
  rename_i root out
  subst hΩ
  obtain ⟨⟨b, r⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change r = root at he
  subst he
  have hro : Read r π.projs old := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hv := Write.rlTrueCount_add hwv hro
  have hs : ((Ω.bindings.set π.pos (b, out)).map fun q => q.2.rlTrueCount).sum + r.rlTrueCount =
      (Ω.bindings.map fun q => q.2.rlTrueCount).sum + out.rlTrueCount :=
    sum_map_set_rl (f := fun q : BC.Binder × Value => q.2.rlTrueCount) hget
  unfold Env.rlTrueCount
  rw [Env.bindings_update Ω π.pos out hget]
  omega

/-- **A header change does not increase the count** (it keeps the children; P-DEMOTE turns an
    `RL(true)` into an `RL(false)`). -/
theorem Value.HeaderChange.rlTrueCount_le {old new : Value} (hc : old.HeaderChange new) :
    new.rlTrueCount ≤ old.rlTrueCount := by
  rcases hc with ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · simp only [Value.rlTrueCount, le_refl]
  · simp only [Value.rlTrueCount, le_refl]
  · simp only [Value.rlTrueCount, le_refl]
  · simp only [Value.rlTrueCount]
    omega
  · simp only [Value.rlTrueCount, le_refl]
  · simp only [Value.rlTrueCount, le_refl]
  · simp only [Value.rlTrueCount, le_refl]

/-- **A step of the live cascade does not increase the count.** -/
theorem Env.ExitCascadeStep.rlTrueCount_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed) (hs : Env.ExitCascadeStep D Δ Γ Ω Ω') :
    Ω'.rlTrueCount ≤ Ω.rlTrueCount := by
  rcases hs.headerChange hD with ⟨π, x, root, old, new, -, hr, hw, hc, -, -⟩ | ⟨i, hAM⟩
  · have := EnvWrite.rlTrueCount_add hr hw
    have := hc.rlTrueCount_le
    omega
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, -, -, -, -, -, -, hrAll, hwAll, -,
      rfl⟩ := hAM.pos_m475B
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ [.loan]⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
    simp only [Value.rlTrueCount] at this
    omega

/-- **P-DEMOTE strictly decreases the count.** -/
theorem Env.DemoteStepAtDepthF.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.DemoteStepAtDepthF D Δ Γ i Ω Ω') :
    Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrP, hwP, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf := Write.rlTrueCount_add hwP hrP
  simp only [Value.rlTrueCount] at hf
  have hroot := Write.rlTrueCount_add hwK hrK
  have hs := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

/-- **ActDEMOTE strictly decreases the count** (round m339A: its live reservation becomes an
    `RL(false)` with the same content). -/
theorem Env.ActDemoteStep_m334I.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') :
    Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
    -, -, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := h.pos_m339A
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at this
  omega

/-- **A pin keeps the count** (the pinned borrow has the children of the borrow it pins). -/
theorem EnvWrite.rlTrueCount_pin {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  have := EnvWrite.rlTrueCount_add hr hw
  simp only [Value.rlTrueCount] at this
  omega

/-- **A wrap keeps the count** (`⊥(some n)` counts `n`). -/
theorem EnvWrite.rlTrueCount_wrap {Ω Ω' : Env} {π : Path} {n : Value} {τ_b : BC.Ty}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π (.bot (some n) τ_b) Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  have := EnvWrite.rlTrueCount_add hr hw
  simp only [Value.rlTrueCount] at this
  omega

/-! ### The third component of the walk measure: the folded ADT nodes

Round m590A (`reports/bc3-wA-m590.md`): `Value.foldCount_m533B` and its write lemmas MOVED here
unchanged from `Reorg/FoldPassFF533a.lean` (where they are the fourth component of the fold pass's
measure), so that the End exit's live step can lower it (FF-NORM then NUNFOLD). -/

mutual
/-- Proof-only (round m533B): **the number of folded ADT nodes** (`cons = false`) of a value (every
    node counted, below a `⊥` too). NUNFOLD removes one and keeps the other components of the pass
    measure. -/
def Value.foldCount_m533B : Value → Nat
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .box v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.foldCount_m533B
  | .tuple vs | .variants _ _ _ vs _ => Values.foldCount_m533B vs
  | .adt _ _ cons _ _ vs _ _ _ => Values.foldCount_m533B vs + (if cons = true then 0 else 1)
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

/-- `Value.foldCount_m533B` of a list of values. -/
def Values.foldCount_m533B : List Value → Nat
  | [] => 0
  | v :: vs => v.foldCount_m533B + Values.foldCount_m533B vs
end

theorem Values.foldCount_set_m533B :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.foldCount_m533B (vs.set i x) + y.foldCount_m533B =
        Values.foldCount_m533B vs + x.foldCount_m533B
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.foldCount_m533B]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.foldCount_set_m533B (x := x) h
      simp only [List.set_cons_succ, Values.foldCount_m533B]
      omega

/-- **A write replaces the count of the overwritten node by that of the new one.** -/
theorem Write.foldCount_add_m533B {v nv v' : Value} {P : PathElems} (hw : Write v P nv v') :
    ∀ {old : Value}, Read v P old →
      v'.foldCount_m533B + old.foldCount_m533B = v.foldCount_m533B + nv.foldCount_m533B := by
  induction hw with
  | base hP hout =>
      intro old hr
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.foldCount_m533B]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc
      have hs := Values.foldCount_set_m533B (x := v_i') hi
      simp only [Value.foldCount_m533B]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.foldCount_set_m533B (x := υ') hf
      simp only [Value.foldCount_m533B]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.foldCount_set_m533B (x := υ') hf
      simp only [Value.foldCount_m533B]
      omega

/-- Proof-only (round m533B): the number of folded ADT nodes of an environment. -/
def Env.foldCount_m533B (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.foldCount_m533B).sum

private theorem sum_map_set_m533B {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_m533B (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- A one-binding update replaces the binding's count of folded ADT nodes. -/
theorem Env.foldCount_update_add_m533B {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    (Ω.update i out).foldCount_m533B + root.foldCount_m533B =
      Ω.foldCount_m533B + out.foldCount_m533B := by
  unfold Env.foldCount_m533B
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m533B (f := fun q => q.2.foldCount_m533B) hget


/-! ### The walk measure -/

/-- The measure of a live step: the `RL(true)` count, then the number of mutable borrows not
    below a `⊥`, then (round m590A) the number of folded ADT nodes. -/
def Env.walkMeasure (Ω : Env) : Nat × Nat × Nat :=
  (Ω.rlTrueCount, Ω.openMbCount, Ω.foldCount_m533B)

/-- Proof-only: `Ω'` is below `Ω` for the lexicographic walk measure. -/
def Env.WalkLt (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) Ω'.walkMeasure Ω.walkMeasure

theorem Env.walkLt_iff {Ω' Ω : Env} :
    Env.WalkLt Ω' Ω ↔ Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ (Ω'.openMbCount < Ω.openMbCount ∨
        (Ω'.openMbCount = Ω.openMbCount ∧ Ω'.foldCount_m533B < Ω.foldCount_m533B))) := by
  unfold Env.WalkLt Env.walkMeasure
  rw [Prod.lex_def, Prod.lex_def]

theorem Env.walkLt_wf : WellFounded Env.WalkLt :=
  InvImage.wf Env.walkMeasure (WellFounded.prod_lex Nat.lt_wfRel.wf
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))

theorem Env.WalkLt.of_om {Ω' Ω : Env} (hrl : Ω'.rlTrueCount ≤ Ω.rlTrueCount)
    (hom : Ω'.openMbCount < Ω.openMbCount) : Env.WalkLt Ω' Ω := by
  rw [Env.walkLt_iff]
  omega

theorem Env.WalkLt.of_rl {Ω' Ω : Env} (hrl : Ω'.rlTrueCount < Ω.rlTrueCount) :
    Env.WalkLt Ω' Ω :=
  Env.walkLt_iff.mpr (.inl hrl)

/-- (round m590A) Below by the third component: neither of the first two raised, the folded ADT
    nodes lowered (FF-NORM then NUNFOLD). -/
theorem Env.WalkLt.of_fc {Ω' Ω : Env} (hrl : Ω'.rlTrueCount ≤ Ω.rlTrueCount)
    (hom : Ω'.openMbCount ≤ Ω.openMbCount) (hfc : Ω'.foldCount_m533B < Ω.foldCount_m533B) :
    Env.WalkLt Ω' Ω := by
  rw [Env.walkLt_iff]
  omega

/-- Below a state reached by steps not increasing any component. -/
theorem Env.WalkLt.trans_le {Ω'' Ω' Ω : Env} (h : Env.WalkLt Ω'' Ω')
    (hrl : Ω'.rlTrueCount ≤ Ω.rlTrueCount) (hom : Ω'.openMbCount ≤ Ω.openMbCount)
    (hfc : Ω'.foldCount_m533B ≤ Ω.foldCount_m533B) :
    Env.WalkLt Ω'' Ω := by
  rw [Env.walkLt_iff] at h ⊢
  omega

/-- (round m590A) **A header change does not increase the folded ADT nodes** (it keeps the
    children; NUNFOLD removes one fold, no header change folds). -/
theorem Value.HeaderChange.foldCount_le_m590A {old new : Value} (hc : old.HeaderChange new) :
    new.foldCount_m533B ≤ old.foldCount_m533B := by
  rcases hc with ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · simp only [Value.foldCount_m533B, le_refl]
  · simp only [Value.foldCount_m533B, le_refl]
  · simp only [Value.foldCount_m533B, le_refl]
  · simp only [Value.foldCount_m533B, le_refl]
  · simp only [Value.foldCount_m533B, le_refl]
  · simp only [Value.foldCount_m533B, Bool.false_eq_true, if_false, if_true]
    omega
  · simp only [Value.foldCount_m533B, le_refl]

/-- **An environment write replaces the folded ADT nodes of the overwritten node by those of the
    new one** (round m590A; the twin of `EnvWrite.rlTrueCount_add`). -/
theorem EnvWrite.foldCount_add_m590A {Ω Ω' : Env} {π : Path} {old nv : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nv Ω') :
    Ω'.foldCount_m533B + old.foldCount_m533B = Ω.foldCount_m533B + nv.foldCount_m533B := by
  obtain ⟨hl, hwv, hΩ⟩ := hw
  rename_i root out
  subst hΩ
  obtain ⟨⟨b, r⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change r = root at he
  subst he
  have hro : Read r π.projs old := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hv := Write.foldCount_add_m533B hwv hro
  have hs := Env.foldCount_update_add_m533B hget out
  omega

/-- (round m590A) **A step of the live cascade does not increase the folded ADT nodes** (header
    changes keep or lower them; ActMAT inserts a shared loan). -/
theorem Env.ExitCascadeStep.foldCount_le_m590A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed) (hs : Env.ExitCascadeStep D Δ Γ Ω Ω') :
    Ω'.foldCount_m533B ≤ Ω.foldCount_m533B := by
  rcases hs.headerChange hD with ⟨π, x, root, old, new, -, hr, hw, hc, -, -⟩ | ⟨i, hAM⟩
  · have := EnvWrite.foldCount_add_m590A hr hw
    have := hc.foldCount_le_m590A
    omega
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, -, -, -, -, -, -, hrAll, hwAll, -,
      rfl⟩ := hAM.pos_m475B
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have := EnvWrite.foldCount_add_m590A (π := ⟨i, Q ++ [.loan]⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
    simp only [Value.foldCount_m533B] at this
    omega

/-- (round m590A) **A run of the live cascade does not increase the folded ADT nodes.** -/
theorem Env.exitCascade_foldCount_le_m590A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hD : D.WellFormed)
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) :
    Ω₁.foldCount_m533B ≤ Ω.foldCount_m533B := by
  induction h with
  | refl => exact le_refl _
  | tail _ hs ih => exact (hs.foldCount_le_m590A hD).trans ih

/-- **A run of the live cascade does not increase the count.** -/
theorem Env.exitCascade_rlTrueCount_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hD : D.WellFormed)
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) :
    Ω₁.rlTrueCount ≤ Ω.rlTrueCount := by
  induction h with
  | refl => exact le_refl _
  | tail _ hs ih => exact (hs.rlTrueCount_le hD).trans ih

/-- The pins keep the count (`Env.PinStable` instance). -/
theorem Env.rlTrueCount_pinStable (Γ : BC.LftCtx) (c : Nat) :
    Env.PinStable Γ (fun Ω => Ω.rlTrueCount = c) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  rw [EnvWrite.rlTrueCount_pin (.base hl hm) hw]
  exact h

/-- (round m590A) **The pins keep the folded ADT nodes** (`Env.PinStable` instance: the pinned
    borrow has the children of the borrow it pins). -/
theorem Env.foldCount_pinStable_m590A (Γ : BC.LftCtx) (c : Nat) :
    Env.PinStable Γ (fun Ω => Ω.foldCount_m533B = c) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have := EnvWrite.foldCount_add_m590A (.base hl hm) hw
  simp only [Value.foldCount_m533B] at this
  omega

end BorrowCheck.LLBCA

end
