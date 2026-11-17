module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeep

@[expose] public section

/-! # `fks_view_all` across the REAL step classes (round m77B, K2)

Proof-only (`reports/bc3-wB-m77.md`). Every class of `Env.RealStepClass_m75D` rewrites one node `N`
of a current-frame binding (at a path `π` inside a folded field) into a node `nt` that either
**wraps** `N` (its only child, at one path element: DEAD-RIGHT-F at `.bot`, WRAP-V-F and ARL-WRAP
at `.loan`) or has **the same children** as `N` (D-RES; the nested retarget and unfold of the
class `rewriteK`). Then every live mutable borrow of the new binding reads back in the old one
(`Value.FksBack_m77B`): at the same path, or one wrapper step up; visibility is kept backward and
the folds hiding a chain are kept forward. The content of a borrow read back is the same value,
**except for the ancestors of `N`**, whose content has `N` rewritten. When the content's BC view is
unchanged (every ancestor above the fold of the field: a folded value's view ignores its fields)
the source's kill-step typing transports; otherwise (an ancestor inside the field, between the
field's root and `N`) nothing relates the two typings — `N.toBC ≤ nt.toBC` is the wrong direction.
That case is the residue `Env.FksVAChanged_m77B`, stated location-free over the step: `fks_view_all`
for the borrows whose content's BC view the step changed. `Env.FksVAChanged_m77B.of_fksViewAll`:
it is implied by the target's `fks_view_all`, hence dischargeable by the existing residue row
(`Env.CoreSimInvariant.fksViewAllTODO`, row `Env.SimKitOpen.fksVA`).

* `Env.FksViewAll.update_back_m77B`: the transport across a one-binding update with
  `Value.FksBack_m77B`, modulo `Env.FksVAChanged_m77B`;
* `Value.FksBack_m77B.wrap_m77B`, `Value.FksBack_m77B.same_m77B`: the two shapes;
* per class: `Env.FoldDeadRightStep.fksViewAll_m77B`, `Env.FoldWrapVStepEC_m72D.fksViewAll_m77B`,
  `Env.FoldWrapVStepM.fksViewAll_m77B`, `Env.FoldArlWrapStep.fksViewAll_m77B`,
  `Env.FoldResFlipStep.fksViewAll_m77B`, and `Env.FoldFieldRewrite.fksViewAll_same_m77B` (the
  class `rewriteK`, under the same-children hypotheses its producers meet).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The residue and the read-back relation -/

/-- Proof-only (round m77B): **`fks_view_all` for the borrows whose content's BC view a step
    changed** — the open part of `fks_view_all` across a REAL step: a live mutable borrow read at
    the same position before and after the step, whose content's BC view changed, and which is a
    subject of `fks_view_all` after the step, keeps its kill-step at its view. On the REAL step
    classes these are exactly the live mutable borrows strictly between the root of the rewritten
    folded field and the rewritten node (on the field's loan spine). Verdict: UNKNOWN (see
    `reports/bc3-wB-m77.md` cp. 2; implied by the target's `fks_view_all`,
    `Env.FksVAChanged_m77B.of_fksViewAll`). -/
def Env.FksVAChanged_m77B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
    ¬ Ω'.VisiblePath π → α₀ ∈ Ω'.hidden.toFinset → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ →
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p

/-- The residue is a slice of the target's `fks_view_all` (fallback: the existing row
    `Env.SimKitOpen.fksVA`). -/
theorem Env.FksVAChanged_m77B.of_fksViewAll {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FksViewAll D Δ Γ Ω') : Env.FksVAChanged_m77B D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p _ w' _ hr' _ hvis hh ha hf => h π ℓ α₀ a τ_p_0 τ_p w' hr' hvis hh ha hf

/-- Proof-only (round m77B): **every live mutable borrow of `v'` reads back in `v`** (at a path
    `S₀`, with the same content or at the same path), visibility kept backward, the folds hiding a
    chain kept forward. -/
def Value.FksBack_m77B (v v' : Value) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
    ∃ (S₀ : PathElems) (w : Value), Read v S₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (S₀ = S ∨ w = w') ∧ (v.VisibleAlong S₀ → v'.VisibleAlong S) ∧
      ∀ ch, v.InsideFoldedHidingIn α₀ ch S₀ → v'.InsideFoldedHidingIn α₀ ch S

/-- **`fks_view_all` across a one-binding update reading back** (`Value.FksBack_m77B`), keeping the
    hidden lifetimes and the anchor pairs, modulo the borrows whose content's BC view changed
    (`Env.FksVAChanged_m77B`). Twin of `Env.FksViewAll.update_of_backL_m22`, whose relation
    `Value.OuterBackLS` asks the typing transport for every borrow, ancestors of the rewritten
    node included. -/
theorem Env.FksViewAll.update_back_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {v v' : Value} (h : Env.FksViewAll D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) (hb : Value.FksBack_m77B v v')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω (Ω.update i v')) :
    Env.FksViewAll D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hC : Env.chain (Ω.update i v') = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hvis hh ha hf
  have hh₀ : α₀ ∈ Ω.hidden.toFinset :=
    List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))
  obtain ⟨k, S⟩ := π_b
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
  by_cases hki : k = i
  · subst hki
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    obtain ⟨S₀, w, hrd, hsw, hvb, hib⟩ := hb S ℓ α₀ a τ_p_0 τ_p w' hrd'
    have hr₀ : EnvRead Ω ⟨k, S₀⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
      EnvRead.iff_bindings.mpr ⟨_, v, hget, hrd⟩
    have hnv₀ : ¬ Ω.VisiblePath ⟨k, S₀⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      rw [hget] at hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
      exact hvis ⟨x, v', by rw [hbind, List.getElem?_set_self hlt], hvb hvu⟩
    have hnf₀ : ¬ Ω.InsideFoldedHidingChain ⟨k, S₀⟩ α₀ := by
      intro hi
      obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      rw [hget] at hb₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
      refine hf (Env.insideFoldedHidingChain_iff_value.mpr
        ⟨_, v', by rw [hbind, List.getElem?_set_self hlt], ?_⟩)
      rw [hC]
      exact hib _ hin
    have hsrc := h ⟨k, S₀⟩ ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hh₀ ha hnf₀
    rcases hsw with hS | hw
    · subst hS
      by_cases hbc : w'.toBC = w.toBC
      · rw [hK]
        unfold HasType at hsrc ⊢
        rw [hbc]
        exact hsrc
      · exact hres _ ℓ α₀ a τ_p_0 τ_p w w' hr₀ hr hbc hvis hh ha hf
    · subst hw
      rw [hK]
      exact hsrc
  · have hne : (Ω.update i v').bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    rw [hne] at hb'
    rw [hK]
    refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb', hrd'⟩)
      (fun ⟨x, u, hu, hvu⟩ => hvis ⟨x, u, hne.trans hu, hvu⟩) hh₀ ha fun hi => ?_
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    refine hf (Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩)
    · exact (show (Ω.update i v').bindings[(⟨k, S⟩ : Path).pos]? = _ from hne).trans hb₀
    · rw [hC]
      exact hin

/-! ## Value level: reads across a node rewrite -/

section NodeRewrite

variable {root out N nt : Value} {π : PathElems}

/-- A live mutable borrow of the target at a position not extending the rewrite position is a
    mutable borrow of the source at the same position (with the same header). -/
theorem Write.mb_nonext_m77B (hW : Write root π nt out) (hr : Read root π N)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {S : PathElems} (hS : ∀ T, S ≠ π ++ T) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w' : Value} (h : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  obtain ⟨r, hrd, hrel⟩ := hW.read_back_nonext hr hS h
  rcases hrel with he | ⟨T, -, hw, -⟩
  · subst he
    exact ⟨w', hrd⟩
  · cases T with
    | nil =>
        cases hw with
        | base _ ho => exact absurd ho.symm (hnt _ _ _ _ _ _)
        | _ => simp_all
    | cons e T =>
        obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hw
        exact ⟨w, hrd⟩

/-- A fold above a position not extending the rewrite position is kept (any rewrite; the
    argument of `Value.InsideFoldedHidingIn.hiddenWrap_nonext`). -/
theorem Value.InsideFoldedHidingIn.nonext_m77B {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root π nt out) (hr : Read root π N)
    {S : PathElems} (hS : ∀ T, S ≠ π ++ T) (h : root.InsideFoldedHidingIn α₀ ch S) :
    out.InsideFoldedHidingIn α₀ ch S := by
  obtain ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hη⟩ := h
  have hQf : ∀ U, Q_f ≠ π ++ U := fun U hU => hS (U ++ e :: S') (by rw [hU]; simp)
  obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
  rcases hrel with rfl | ⟨T', hQ, hw, -⟩
  · exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr', hη⟩
  · cases T' with
    | nil => exact absurd (by simpa using hQ.symm) (hQf [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
        exact ⟨Q_f, e, S', T, n, αs, τs, vs', ηs, ζ, φ, rfl, hr', hη⟩

/-- A fold read at a strict prefix of the rewrite position is kept, same metadata. -/
theorem Write.fold_fwd_strictPrefix_m77B (hW : Write root π nt out) (hr : Read root π N)
    {Q_f : PathElems} (hQf : ∀ U, Q_f ≠ π ++ U) {T : String} {n : Nat} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrf : Read root Q_f (.adt T n false αs τs υs ηs ζ φ)) :
    ∃ υs', Read out Q_f (.adt T n false αs τs υs' ηs ζ φ) := by
  obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
  rcases hrel with rfl | ⟨T', hQ, hw, -⟩
  · exact ⟨υs, hr'⟩
  · cases T' with
    | nil => exact absurd (by simpa using hQ.symm) (hQf [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
        exact ⟨vs', hr'⟩

/-- **Wrap**: a live mutable borrow of the target below the wrapper `nt` (whose only child is
    `N`, at `e₀`) is the source's, one wrapper step up, with the same content. -/
theorem Write.mb_ext_wrap_m77B (hW : Write root π nt out) (hr : Read root π N) {e₀ : PathElem}
    (hchild : ∀ e c, nt.childAt e = some c ↔ e = e₀ ∧ c = N)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {T : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Read out (π ++ T) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ T', T = e₀ :: T' ∧ Read root (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨m, hm, hmT⟩ := Read.split h
  rw [Read.det hm hW.readback] at hmT
  rcases Read.head_cases_frf hmT with ⟨-, he⟩ | ⟨e, T', c, rfl, hc, hcr⟩
  · exact absurd he.symm (hnt _ _ _ _ _ _)
  · obtain ⟨rfl, rfl⟩ := (hchild e c).mp hc
    exact ⟨T', rfl, hr.append hcr⟩

/-- **Wrap**: a fold above a position below the rewrite position is kept, at the position shifted
    by the wrapper step (the argument of `Value.InsideFoldedHidingIn.hiddenWrap_ext`). -/
theorem Value.InsideFoldedHidingIn.wrap_ext_m77B {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root π nt out) (hr : Read root π N) {e₀ : PathElem}
    (hc0 : nt.childAt e₀ = some N) {T : PathElems}
    (h : root.InsideFoldedHidingIn α₀ ch (π ++ T)) :
    out.InsideFoldedHidingIn α₀ ch (π ++ e₀ :: T) := by
  obtain ⟨Q_f, e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, hP, hrf, hη⟩ := h
  have hrn : Read out π nt := hW.readback
  have key : ∀ a', Q_f = π ++ a' → T = a' ++ e :: S' →
      out.InsideFoldedHidingIn α₀ ch (π ++ e₀ :: T) := by
    intro a' hQf hT
    subst hQf hT
    obtain ⟨m, hm, hma⟩ := Read.split hrf
    rw [Read.det hm hr] at hma
    exact ⟨π ++ e₀ :: a', e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, by simp,
      hrn.append (Read.cons_iff.mpr ⟨N, hc0, hma⟩), hη⟩
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQf, hrest⟩ | ⟨c', hQ, hrest⟩
  · exact key a' hQf hrest
  · cases c' with
    | nil => exact key [] (by simpa using hQ.symm) (by simpa using hrest.symm)
    | cons e' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        have hQf : ∀ U, Q_f ≠ π ++ U := fun U hU => by
          have := congrArg List.length (hQ.trans (congrArg (· ++ e :: c'') hU))
          simp at this
        obtain ⟨vs', hr'⟩ := hW.fold_fwd_strictPrefix_m77B hr hQf hrf
        exact ⟨Q_f, e, c'' ++ e₀ :: T, T₀, n, αs, τs, vs', ηs, ζ, φ, by rw [hQ]; simp, hr', hη⟩

/-- **Same children**: a live mutable borrow of the target strictly below the rewritten node is
    the source's at the same position, with the same content. -/
theorem Write.mb_ext_same_m77B (hW : Write root π nt out) (hr : Read root π N)
    (hch : ∀ e, nt.childAt e = N.childAt e)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {T : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Read out (π ++ T) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    Read root (π ++ T) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨m, hm, hmT⟩ := Read.split h
  rw [Read.det hm hW.readback] at hmT
  rcases Read.head_cases_frf hmT with ⟨-, he⟩ | ⟨e, T', c, rfl, hc, hcr⟩
  · exact absurd he.symm (hnt _ _ _ _ _ _)
  · exact hr.append (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcr⟩)

/-- **Same children**: a fold above a position at or below the rewrite position is kept, when a
    folded rewritten node that hides something stays folded with the same hidden lifetimes
    (`hfold`). -/
theorem Value.InsideFoldedHidingIn.same_ext_m77B {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root π nt out) (hr : Read root π N) (hch : ∀ e, nt.childAt e = N.childAt e)
    (hfold : ∀ T n h τs vs ηs ζ φ, N = .adt T n false h τs vs ηs ζ φ →
      ηs = [] ∨ ∃ T' n' h' τs' vs' ζ' φ', nt = .adt T' n' false h' τs' vs' ηs ζ' φ')
    {T : PathElems} (h : root.InsideFoldedHidingIn α₀ ch (π ++ T)) :
    out.InsideFoldedHidingIn α₀ ch (π ++ T) := by
  obtain ⟨Q_f, e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, hP, hrf, hη⟩ := h
  have hrn : Read out π nt := hW.readback
  have key : ∀ a', Q_f = π ++ a' → T = a' ++ e :: S' →
      out.InsideFoldedHidingIn α₀ ch (π ++ T) := by
    intro a' hQf hT
    subst hQf hT
    obtain ⟨m, hm, hma⟩ := Read.split hrf
    rw [Read.det hm hr] at hma
    cases a' with
    | nil =>
        have hN : N = .adt T₀ n false αs τs υs ηs ζ φ := Read.det (.base rfl rfl) hma
        rcases hfold T₀ n αs τs υs ηs ζ φ hN with hnil | ⟨T', n', h', τs', vs', ζ', φ', hnt'⟩
        · subst hnil
          simp at hη
        · exact ⟨π, e, S', T', n', h', τs', vs', ηs, ζ', φ', by simp, hnt' ▸ hrn, hη⟩
    | cons e' a'' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hma
        exact ⟨π ++ e' :: a'', e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, by simp,
          hrn.append (Read.cons_iff.mpr ⟨c, (hch e').trans hc, hcr⟩), hη⟩
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQf, hrest⟩ | ⟨c', hQ, hrest⟩
  · exact key a' hQf hrest
  · cases c' with
    | nil => exact key [] (by simpa using hQ.symm) (by simpa using hrest.symm)
    | cons e' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        have hQf : ∀ U, Q_f ≠ π ++ U := fun U hU => by
          have := congrArg List.length (hQ.trans (congrArg (· ++ e :: c'') hU))
          simp at this
        obtain ⟨vs', hr'⟩ := hW.fold_fwd_strictPrefix_m77B hr hQf hrf
        exact ⟨Q_f, e, c'' ++ T, T₀, n, αs, τs, vs', ηs, ζ, φ, by rw [hQ]; simp, hr', hη⟩

/-- Below an invisible position nothing is visible. -/
theorem Value.not_visibleAlong_ext_m77B (hr : Read root π N) (hnv : ¬ root.VisibleAlong π)
    (T : PathElems) : ¬ root.VisibleAlong (π ++ T) :=
  fun hv => hnv ((Read.visibleAlong_append hr T).mp hv).1

/-- **The read-back relation across a wrap** (DEAD-RIGHT-F, WRAP-V-F, ARL-WRAP), at an invisible
    position. -/
theorem Value.FksBack_m77B.wrap_m77B (hW : Write root π nt out) (hr : Read root π N)
    {e₀ : PathElem} (hchild : ∀ e c, nt.childAt e = some c ↔ e = e₀ ∧ c = N)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnv : ¬ root.VisibleAlong π) : Value.FksBack_m77B root out := by
  intro S ℓ α₀ a τ_p_0 τ_p w' h
  by_cases hS : ∀ T, S ≠ π ++ T
  · obtain ⟨w, hrd⟩ := hW.mb_nonext_m77B hr hnt hS h
    exact ⟨S, w, hrd, .inl rfl, (hW.visibleAlong_nonext hS).mpr,
      fun _ hi => hi.nonext_m77B hW hr hS⟩
  · push Not at hS
    obtain ⟨T, rfl⟩ := hS
    obtain ⟨T', rfl, hrd⟩ := hW.mb_ext_wrap_m77B hr hchild hnt h
    exact ⟨π ++ T', w', hrd, .inr rfl,
      fun hv => absurd hv (Value.not_visibleAlong_ext_m77B hr hnv T'),
      fun _ hi => hi.wrap_ext_m77B hW hr ((hchild e₀ N).mpr ⟨rfl, rfl⟩)⟩

/-- **The read-back relation across a node rewrite keeping the children** (D-RES, nested retarget,
    nested unfold), at an invisible position. -/
theorem Value.FksBack_m77B.same_m77B (hW : Write root π nt out) (hr : Read root π N)
    (hch : ∀ e, nt.childAt e = N.childAt e)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hfold : ∀ T n h τs vs ηs ζ φ, N = .adt T n false h τs vs ηs ζ φ →
      ηs = [] ∨ ∃ T' n' h' τs' vs' ζ' φ', nt = .adt T' n' false h' τs' vs' ηs ζ' φ')
    (hnv : ¬ root.VisibleAlong π) : Value.FksBack_m77B root out := by
  intro S ℓ α₀ a τ_p_0 τ_p w' h
  by_cases hS : ∀ T, S ≠ π ++ T
  · obtain ⟨w, hrd⟩ := hW.mb_nonext_m77B hr hnt hS h
    exact ⟨S, w, hrd, .inl rfl, (hW.visibleAlong_nonext hS).mpr,
      fun _ hi => hi.nonext_m77B hW hr hS⟩
  · push Not at hS
    obtain ⟨T, rfl⟩ := hS
    exact ⟨π ++ T, w', hW.mb_ext_same_m77B hr hch hnt h, .inr rfl,
      fun hv => absurd hv (Value.not_visibleAlong_ext_m77B hr hnv T),
      fun _ hi => hi.same_ext_m77B hW hr hch hfold⟩

end NodeRewrite

/-- A position inside a field of a folded value is not visible. -/
theorem Value.not_visibleAlong_foldField_m77B {root : Value} {Q P : PathElems} {T : String}
    {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ)) :
    ¬ root.VisibleAlong (Q ++ .field k :: P) := by
  intro hv
  have h2 := ((Read.visibleAlong_append hrK (.field k :: P)).mp hv).2
  simp [Value.VisibleAlong] at h2

/-! ## Per class -/

/-- `fks_view_all` across a rewrite of a folded field reading back, modulo the residue: the
    common tail of the class lemmas. -/
theorem Env.FoldFieldRewrite.fksViewAll_of_back_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hfva : Env.FksViewAll D Δ Γ Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hback : ∀ (root out : Value) (π : PathElems), Write root π u out → Read root π N →
      ¬ root.VisibleAlong π → Value.FksBack_m77B root out)
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  exact hfva.update_back_m77B hget hH hA
    (hback root out _ hwAll hrAll (Value.not_visibleAlong_foldField_m77B hrK)) hres

/-- **`fks_view_all` across DEAD-RIGHT-F** (class `dr`), modulo `Env.FksVAChanged_m77B`: the dead
    borrow retains the borrow as its only child (at `.bot`). -/
theorem Env.FoldDeadRightStep.fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  have hfva : Env.FksViewAll D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewAll
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
  refine h.fksViewAll_of_back_m77B hfva hhid hanc (fun root out π hW hr hnv => ?_) hres
  refine Value.FksBack_m77B.wrap_m77B hW hr (e₀ := .bot) (fun e c => ?_)
    (fun _ _ _ _ _ _ he => by cases he) hnv
  cases e with
  | bot => simp [Value.childAt, eq_comm]
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt]

/-- **`fks_view_all` across ARL-WRAP** (class `arl`), modulo `Env.FksVAChanged_m77B`. -/
theorem Env.FoldArlWrapStep.fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  have hfva : Env.FksViewAll D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewAll
  obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
  refine h.fksViewAll_of_back_m77B hfva hhid hanc (fun root out π hW hr hnv => ?_) hres
  refine Value.FksBack_m77B.wrap_m77B hW hr (e₀ := .loan) (fun e c => ?_)
    (fun _ _ _ _ _ _ he => by cases he) hnv
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **`fks_view_all` across D-RES** (class `dres`), modulo `Env.FksVAChanged_m77B`: the
    de-reserved loan has the reservation's content as its only child. -/
theorem Env.FoldResFlipStep.fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldResFlipStep D Δ Γ Ω Ω')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  have hfva : Env.FksViewAll D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewAll
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  refine h.fksViewAll_of_back_m77B hfva hhid hanc (fun root out π hW hr hnv => ?_) hres
  refine Value.FksBack_m77B.same_m77B hW hr (fun e => ?_)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he) hnv
  cases e with
  | loan => rfl
  | var | deref | bot | cycle | field | ifThenElse => rfl

/-- **`fks_view_all` across a restricted rewrite** (class `rewriteK`), modulo
    `Env.FksVAChanged_m77B`, when the new node has the old one's children, is no mutable borrow,
    and a folded old node hiding something stays folded with the same hidden lifetimes (the nested
    retarget and the nested unfold, whose fields are kept, meet these [A]). -/
theorem Env.FoldFieldRewrite.fksViewAll_same_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hch : ∀ e, u.childAt e = N.childAt e)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hfold : ∀ T n h τs vs ηs ζ φ, N = .adt T n false h τs vs ηs ζ φ →
      ηs = [] ∨ ∃ T' n' h' τs' vs' ζ' φ', u = .adt T' n' false h' τs' vs' ηs ζ' φ')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc'⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxr hanc
  have hfva : Env.FksViewAll D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewAll
  exact h.fksViewAll_of_back_m77B hfva hhid hanc'
    (fun _ _ _ hW hr hnv => Value.FksBack_m77B.same_m77B hW hr hch hnt hfold hnv) hres

/-- **`fks_view_all` across WRAP-V-F, EC form** (class `wrapEC`, any side condition), modulo
    `Env.FksVAChanged_m77B`: the virtual loan has the wrapped node as its only child. -/
theorem Env.FoldWrapVStepEC_m72D.fksViewAll_m77B {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') :
    Env.FksViewAll D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg_m72D hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  have hfva : Env.FksViewAll D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewAll
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, -, hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  refine hfva.update_back_m77B hget hH hA
    (Value.FksBack_m77B.wrap_m77B hwAll hrAll (e₀ := .loan) (fun e c => ?_)
      (fun _ _ _ _ _ _ he => by cases he) (Value.not_visibleAlong_foldField_m77B hrK)) hres
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **`fks_view_all` across WRAP-V-F** (class `wrapV`), modulo `Env.FksVAChanged_m77B`. -/
theorem Env.FoldWrapVStepM.fksViewAll_m77B {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') :
    Env.FksViewAll D Δ Γ Ω' :=
  h.toEC_m72D.fksViewAll_m77B hI hres

end BorrowCheck.LLBCA

end
