module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposedSubst252
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype

@[expose] public section

/-! # P3-N at the fold pass's own outer ⊥-wraps: the consumer (round m169A, task K1)

Port of the kernel-checked scratch of investigators m164C (`reports/bc3-wC-m164.md` Q1) and m165C
(`reports/bc3-wC-m165.md` cp. 2, 4.3). Additive: no consumer is switched in this round.

* m164C's reduction (`Env.StepCrossUnburied_m164C`, residue (U): "a tracked crossed borrow is
  unburied"; `Env.TrackedUnexposed.crossed_m164C`, `Env.WrapStepAtDepthF.killX_of_unexposed_m164C`,
  `Env.TrackedUnexposed.ownSubject_buried_m164C`). (U) is FALSE at a reachable state for the pass as
  it stood before round m169A (m165C crates KFF / KFFC): kept for reference.
* m165C's corrected consumer: (U′) "a tracked crossed borrow is unburied, or KEPT"
  (`Env.WrapCrossKeptOrUnburiedAt_m165C`, `Env.StepCrossKeptOrUnburied_m165C`), its kept carry twins
  (`Call.Env.KillStepsCarry.outerWrapAt_kept_m165C`, `Call.Env.KillStepsCarryV.outerWrapAt_kept_m165C`),
  `Env.WrapStepAtDepthF.killX_of_unexposed_kept_m165C`, the exact leftover
  `Env.StepCrossBuriedKept_m165C` with `toKeptOrUnburied`, and (U) ⟹ (U′)
  (`Env.StepCrossKeptOrUnburied_m165C.of_unburied_m169A`).
* (deleted, round m188B) the residue record `Env.FoldPassCrossResidueN_m164C` and
  `Env.FoldPassCrossOpenR.of_residue_m175A`: the crossing record of the pass is a theorem
  (`Env.FoldPassCrossOpen.of_guards`, `Reorg/FoldPassGuardCarry.lean`), so nothing is owed.

Proof-only.
-/

/- The kept carry twins `Call.Env.KillStepsCarry.outerWrapAt_kept_m165C` and
   `Call.Env.KillStepsCarryV.outerWrapAt_kept_m165C` moved to `Reorg/FoldPassWrapRt.lean` (round
   m182B: read by the gated crossing WRAP of the fold pass, upstream of this file); names unchanged. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The tracked disjunction of P3 at depth `d`. -/
def Env.TrackedAt_m165C (L Φ : Nat → Finset Lifetime) (d : Nat) (α₀ : Lifetime)
    (α : Option Lifetime) : Prop :=
  (α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d

/-- **(X) An exposed borrow that a wrap of its own fold crosses is not tracked** (round m182B,
    port of m176C's kernel-checked lemma (X), `reports/bc3-wC-m176.md` cp. 2.2): P3-X itself,
    contraposed. It is the fact the gated crossing WRAP's carry
    (`Env.FoldPassCarryX.wrapGuarded_m179C`) uses inline: the crossing callback of the kept carry
    twins is void at every exposed crossed borrow, whatever its header. -/
theorem Env.exposedCross_untracked_m176C {L Φ : Nat → Finset Lifetime} {Ω : Env} {d : Nat}
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hX : Env.TrackedUncrossableX D L Φ Ω)
    (hout : (Env.outFrames^[d] Ω).OutsideCurFrame π)
    (hb : (Env.outFrames^[d] Ω).bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hexp : root.ExposedMB D π.projs) (hcross : root.WrapCrossableAt D π.projs) :
    ¬ Env.TrackedAt_m165C L Φ d α₀ α :=
  fun ht => hX d π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ht hexp hcross

/-- **(U′) at one ⊥-wrap write** into the field `f` (field `k` of the folded value read at `Q` of
    the binding `i`, root `root`), wrapping `c` at `P`: every tracked mutable borrow crossed by `P`
    is unburied, or kept. -/
def Env.WrapCrossKeptOrUnburiedAt_m165C (D : BC.DeclCtx) (Δ : TyVarCtx)
    (L Φ : Nat → Finset Lifetime) (Ω : Env) (i : Nat) (root : Value) (Q : PathElems) (k : Nat)
    (f : Value) (P : PathElems) (c : Value) (τ_b : BC.Ty) : Prop :=
  ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
    Env.TrackedAt_m165C L Φ d α₀ α →
    (¬ root.BelowBotD D (Q ++ .field k :: P₁) ∧ ¬ root.InArlArbContent (Q ++ .field k :: P₁)) ∨
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- **(U′) for a step `Ω → Ω'`**: at every decomposition of the step as a ⊥-wrap inside a field of
    a folded value of a named binding. -/
def Env.StepCrossKeptOrUnburied_m165C (D : BC.DeclCtx) (Δ : TyVarCtx)
    (L Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
    (c : Value) (τ_b : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) → Read root Q (.adt T n false h τs vs ηs ζ φ) →
    Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out → Ω' = Ω.update i out →
    Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' →
    Env.WrapCrossKeptOrUnburiedAt_m165C D Δ L Φ Ω i root Q k vs[k] P c τ_b

/-- **The leftover row, exact form**: the tracked crossed borrows that ARE buried (deep below `⊥`
    or in activated content) are kept. Under P3-N this is all of (U′). -/
def Env.StepCrossBuriedKept_m165C (D : BC.DeclCtx) (Δ : TyVarCtx)
    (L Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
    (c : Value) (τ_b : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) → Read root Q (.adt T n false h τs vs ηs ζ φ) →
    Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out → Ω' = Ω.update i out →
    Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' →
    ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Env.TrackedAt_m165C L Φ d α₀ α →
      (root.BelowBotD D (Q ++ .field k :: P₁) ∨ root.InArlArbContent (Q ++ .field k :: P₁)) →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- The leftover row gives (U′). -/
theorem Env.StepCrossBuriedKept_m165C.toKeptOrUnburied {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.StepCrossBuriedKept_m165C D Δ L Φ Ω Ω') :
    Env.StepCrossKeptOrUnburied_m165C D Δ L Φ Ω Ω' := by
  intro i x root out Q T n hd τs vs ηs ζ φ k hk P c τ_b f' hget hrK hwK hΩ' hrc hwP d hoff P₁ P₂ ℓ
    α₀ α τ_p_0 τ_p w w' hP h₁ h₂ htr
  by_cases hb : root.BelowBotD D (Q ++ .field k :: P₁) ∨
      root.InArlArbContent (Q ++ .field k :: P₁)
  · exact .inr (h i x root out Q T n hd τs vs ηs ζ φ k hk P c τ_b f' hget hrK hwK hΩ' hrc hwP d
      hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ htr hb)
  · exact .inl ⟨fun hc => hb (.inl hc), fun hc => hb (.inr hc)⟩

/-- **The kill-step halves of an outer ⊥-wrap at depth from P3-N and (U′)** (the corrected form of
    `Env.WrapStepAtDepthF.killX_of_unexposed_m164C`): a tracked crossed borrow is on the folded
    spine (the wrap's path is structural), so by P3-N it is buried, so by (U′) it is kept. -/
theorem Env.WrapStepAtDepthF.killX_of_unexposed_kept_m165C {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hN : Env.TrackedUnexposed D L Φ Ω) (h : Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω')
    (hU : Env.StepCrossKeptOrUnburied_m165C D Δ L Φ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FoldPassKillX D Δ Γ₀ L Φ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, hQ,
    hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
  have hUat := hU i x root out Q T n _ τs vs ηs ζ φ k hk P c τ_b f' hget hrK hwK rfl hrc hwP
  have hspP : vs[k].FoldedSpineAlong P := Value.StructAlong.foldedSpine P hP
  have hkeep : ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' → Env.TrackedAt_m165C L Φ d α₀ α →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p := by
    intro d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ htr
    rcases hUat d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ htr with ⟨hnb, hna⟩ | hk'
    · exfalso
      subst hPe
      have hrd : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
        hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt], h₁⟩)
      have hsp : root.FoldedSpineAlong (Q ++ .field k :: P₁) :=
        (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
          ⟨hQ, vs[k], List.getElem?_eq_getElem hk,
            Value.FoldedSpineAlong.prefix_m73D (A := P₁) hspP⟩
      have hoff' : Call.Env.outOffset d Ω +
          (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i := by
        rw [← Call.Env.outOffset_succ_iterate]
        exact hoff
      have hge : Call.Env.outOffset d Ω ≤ i := le_trans (Nat.le_add_right _ _) hoff'
      have hb : (Env.outFrames^[d] Ω).bindings[i - Call.Env.outOffset d Ω]? =
          some (.named x, root) := by
        rw [Call.Env.iterate_outFrames_getElem?, Nat.sub_add_cancel hge]
        exact hget
      refine hN d ⟨i - Call.Env.outOffset d Ω, Q ++ .field k :: P₁⟩ x root ℓ α₀ α τ_p_0 τ_p w ?_
        hb hrd htr ⟨hsp, hnb, hna⟩
      unfold Env.OutsideCurFrame
      show (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i - Call.Env.outOffset d Ω
      omega
    · exact hk'
  refine ⟨Call.Env.KillStepsCarry.outerWrapAt_kept_m165C hk hr hw hrc hwP (hctx Γ₀).symm ?_,
    Call.Env.KillStepsCarryV.outerWrapAt_kept_m165C hk hr hw hrc hwP (hctx Γ₀.thaw) ?_⟩
  · intro d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hl₀ hn
    exact hkeep d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ (.inl ⟨hl₀, hn⟩)
  · intro d hoff P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hPe h₁ h₂ hl₀ hla hn
    refine hkeep d hoff P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hPe h₁ h₂ ?_
    by_cases hα₀ : α₀ ∈ Φ d
    · rcases hn with hn | hn
      · exact absurd hα₀ hn
      · exact .inr ⟨a, rfl, hla, hn⟩
    · exact .inl ⟨hl₀, hα₀⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Residue (U), at one write: the mutable borrows of `root` (binding `i` of `Ω`) strictly above
    the written position `W` whose initial lifetime or view is tracked at a depth `d` whose outer
    frames contain the binding are unburied. The fold-pass twin of `Env.CrossedUnburied`,
    restricted to the tracked borrows. -/
def Env.CrossUnburiedAt_m164C (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) (i : Nat)
    (root : Value) (W : PathElems) : Prop :=
  ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value), W = P₁ ++ .deref :: P₂ →
    Read root P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d) →
    ¬ root.BelowBotD D P₁ ∧ ¬ root.InArlArbContent P₁

/-- Residue (U) for a step `Ω → Ω'`: at every decomposition of the step as a write into a field of
    a folded value of a named binding. -/
def Env.StepCrossUnburied_m164C (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω Ω' : Env) :
    Prop :=
  ∀ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (P : PathElems) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) → Read root Q (.adt T n false h τs vs ηs ζ φ) →
    Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out → Ω' = Ω.update i out →
    Env.CrossUnburiedAt_m164C D L Φ Ω i root (Q ++ .field k :: P)

/-- **Under P3-N, a tracked borrow crossed at an unburied position of a folded spine does not
    exist** (the P3-N twin of `Env.TrackedUncrossable.crossed`; no box/borrow premise, no `⊥` of
    the field type: only the spine and (U)). -/
theorem Env.TrackedUnexposed.crossed_m164C {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hN : Env.TrackedUnexposed D L Φ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {W : PathElems}
    (hU : Env.CrossUnburiedAt_m164C D L Φ Ω i root W)
    {d : Nat} (hoff : Call.Env.outOffset (d + 1) Ω ≤ i)
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hW : W = P₁ ++ .deref :: P₂)
    (hsp : root.FoldedSpineAlong P₁)
    (h₁ : Read root P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ¬ ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d) := by
  intro htr
  have hoff' : Call.Env.outOffset d Ω +
      (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i := by
    rw [← Call.Env.outOffset_succ_iterate]
    exact hoff
  have hge : Call.Env.outOffset d Ω ≤ i := le_trans (Nat.le_add_right _ _) hoff'
  have hb : (Env.outFrames^[d] Ω).bindings[i - Call.Env.outOffset d Ω]? =
      some (.named x, root) := by
    rw [Call.Env.iterate_outFrames_getElem?, Nat.sub_add_cancel hge]
    exact hget
  obtain ⟨hnb, hna⟩ := hU d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hW h₁ htr
  refine hN d ⟨i - Call.Env.outOffset d Ω, P₁⟩ x root ℓ α₀ α τ_p_0 τ_p w ?_ hb h₁ htr
    ⟨hsp, hnb, hna⟩
  unfold Env.OutsideCurFrame
  show (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i - Call.Env.outOffset d Ω
  omega

/-- **The kill-step halves of an outer ⊥-wrap at depth from P3-N and (U)**, along any structural
    path (`Env.WrapStepAtDepthF`: the former `wrap` and `structWrap` fields of the pass's crossing
    record, deleted round m175A). Kept for reference; no reader. -/
theorem Env.WrapStepAtDepthF.killX_of_unexposed_m164C {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hN : Env.TrackedUnexposed D L Φ Ω) (h : Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω')
    (hU : Env.StepCrossUnburied_m164C D L Φ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FoldPassKillX D Δ Γ₀ L Φ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, hQ,
    hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
  have hUat := hU i x root out Q T n _ τs vs ηs ζ φ k hk P f' hget hrK hwK rfl
  have hspP : vs[k].FoldedSpineAlong P := Value.StructAlong.foldedSpine P hP
  have hno : ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d) := by
    intro d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁
    subst hPe
    have hrd : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt], h₁⟩)
    have hsp : root.FoldedSpineAlong (Q ++ .field k :: P₁) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
        ⟨hQ, vs[k], List.getElem?_eq_getElem hk, Value.FoldedSpineAlong.prefix_m73D (A := P₁) hspP⟩
    exact hN.crossed_m164C hget hUat hoff (P₂ := P₂) (by simp) hsp hrd
  refine ⟨Call.Env.KillStepsCarry.outerWrapAt_unc hk hr hw hrc hwP (hctx Γ₀).symm ?_,
    Call.Env.KillStepsCarryV.outerWrapAt_unc hk hr hw hrc hwP (hctx Γ₀.thaw) ?_⟩
  · intro d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁ hl₀ hn
    exact hno d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁ (.inl ⟨hl₀, hn⟩)
  · intro d hoff P₁ P₂ ℓ α₀ a τ_p_0 τ_p w hPe h₁ hl₀ hla hn
    refine hno d hoff P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hPe h₁ ?_
    by_cases hα₀ : α₀ ∈ Φ d
    · rcases hn with hn | hn
      · exact absurd hα₀ hn
      · exact .inr ⟨a, rfl, hla, hn⟩
    · exact .inl ⟨hl₀, hα₀⟩

/-- **Under P3-N, a tracked outer subject of the pass is buried**: a mutable borrow of an outer
    named binding on a pin path (the pass's subjects, `fold_pass_wrap`'s `hpa`) whose initial
    lifetime is tracked at depth `0` is deep below ⊥ or in activated content. With P3-NL at the
    fold's context, every outer subject with `α₀ ∈ γs` (live, not frozen) is of this kind. -/
theorem Env.TrackedUnexposed.ownSubject_buried_m164C {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hN : Env.TrackedUnexposed D L Φ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hout : Ω.curFrame.bindings.length ≤ i)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong S)
    (htr : α₀ ∈ L 0 ∧ α₀ ∉ Φ 0) : root.BelowBotD D S ∨ root.InArlArbContent S := by
  by_contra hcon
  have hnb : ¬ root.BelowBotD D S := fun h => hcon (.inl h)
  have hna : ¬ root.InArlArbContent S := fun h => hcon (.inr h)
  exact hN 0 ⟨i, S⟩ x root ℓ α₀ α τ_p_0 τ_p w hout hget hr (.inl htr)
    ⟨Value.PinAlong.foldedSpine S hpa, hnb, hna⟩

/-! ### The kept form of the residue (round m169A) -/

/-- Residue (U) gives (U′): m164C's residue is the special case "unburied everywhere". -/
theorem Env.StepCrossKeptOrUnburied_m165C.of_unburied_m169A {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.StepCrossUnburied_m164C D L Φ Ω Ω') :
    Env.StepCrossKeptOrUnburied_m165C D Δ L Φ Ω Ω' := by
  intro i x root out Q T n hd τs vs ηs ζ φ k hk P c τ_b f' hget hrK hwK hΩ' _ _ d hoff P₁ P₂ ℓ
    α₀ α τ_p_0 τ_p w w' hP h₁ _ htr
  have hrd : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt], h₁⟩)
  refine .inl (h i x root out Q T n hd τs vs ηs ζ φ k hk (P₁ ++ .deref :: P₂) f' hget hrK hwK hΩ'
    d hoff (Q ++ .field k :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w (by simp) hrd ?_)
  rcases htr with h | ⟨a, ha, h⟩
  · exact .inl h
  · exact .inr ⟨a, ha, h⟩

end BorrowCheck.LLBCA

end
