module

public import BorrowCheck.LLBCA.Proofs.Typing.PinOrigin

@[expose] public section

/-!
  **The positional origin of the mutable borrows of a subtyping target**
  (`reports/bc3-hcs-design-v17.md` R3.1, reformulated in `reports/bc3-migrate-P2.md` Round 58 §2).

  A mutable borrow at a path `P'` of the target of an LLBCα subtyping is
  - kept: the same borrow (signature) at a path `P` of the source, whose folded ancestors hiding a
    lifetime, forgettable blockers and reserved loans are ancestors of `P'` too (`Value.MbKeptAt`);
  - or re-derived from a borrow of the source with the same loan, initial lifetime and initial
    promise at a path weakly pinnable for `H` (`Value.PinW`);
  - or below a bottom, a virtual mutable loan or a cyclic reserved loan of the target
    (`Value.ForgetBlockedAlong`);
  - or inside a folded value of the target hiding a lifetime of `H`.
  No well-formedness is needed, so the `trans` case composes.
-/

namespace BorrowCheck.LLBCA

/-- A bottom or a dead borrow with a content, a virtual mutable loan or a cyclic reserved loan:
    the nodes whose content local well-formedness makes forgettable. -/
def Value.IsForgetBlocker : Value → Prop
  | .bot (some _) _ | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _)
  | .virtualMutLoan .. | .cyclicResLoan .. => True
  | _ => False

/-- A strict prefix of `P` reads, in `v`, a forgettable blocker (`Value.IsForgetBlocker`). -/
def Value.ForgetBlockedAlong (v : Value) (P : PathElems) : Prop :=
  ∃ Q e R u, P = Q ++ e :: R ∧ Read v Q u ∧ u.IsForgetBlocker

/-- The mutable borrow of signature `s` at `P'` of `v'` is one of `v`, at a path whose folded
    ancestors hiding a lifetime, forgettable blockers and reserved loans are ancestors of `P'`. -/
def Value.MbKeptAt (v v' : Value) (P' : PathElems) (s : MutBorrowSig) : Prop :=
  ∃ P w, Read v P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ w.toBC = s.τ_c ∧
    (∀ a, v.InsideFoldedHidingAlong P a → v'.InsideFoldedHidingAlong P' a) ∧
    (v.ForgetBlockedAlong P → v'.ForgetBlockedAlong P') ∧
    (∀ r, v.RLOn P r → v'.RLOn P' r)

/-- The four origins of a mutable borrow of signature `s` at `P'` of `v'`. -/
def Value.MbOriginAt (H : Lifetime → Prop) (v v' : Value) (P' : PathElems) (s : MutBorrowSig) :
    Prop :=
  v.MbKeptAt v' P' s ∨
    (∃ P α τ_p w, Read v P (.mutBorrow s.ℓ s.α₀ α s.τ_p_0 τ_p w) ∧ v.PinW H P ∧
      ∀ r, v.RLOn P r → v'.RLOn P' r) ∨
    v'.ForgetBlockedAlong P' ∨
    ∃ a, H a ∧ v'.InsideFoldedHidingAlong P' a

/-- Every mutable borrow of `v'` has one of the origins of `Value.MbOriginAt` in `v`. -/
def Value.MbOrigin (H : Lifetime → Prop) (v v' : Value) : Prop :=
  ∀ (P' : PathElems) (s : MutBorrowSig) (w' : Value),
    Read v' P' (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
    v.MbOriginAt H v' P' s

namespace MbOrigin

open InvisibleBorrowsAt PinOriginW

theorem fb_cons {v c : Value} {e : PathElem} {P : PathElems} (hc : v.childAt e = some c) :
    v.ForgetBlockedAlong (e :: P) ↔ v.IsForgetBlocker ∨ c.ForgetBlockedAlong P := by
  constructor
  · rintro ⟨Q, e', R, u, hP, hu, hb⟩
    cases Q with
    | nil =>
        cases Read.det hu (.base rfl rfl)
        exact .inl hb
    | cons q Q =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hu
        rw [hc] at hd
        cases hd
        exact .inr ⟨Q, e', R, u, rfl, hdu, hb⟩
  · rintro (hb | ⟨Q, e', R, u, rfl, hu, hb⟩)
    · exact ⟨[], e, P, v, rfl, .base rfl rfl, hb⟩
    · exact ⟨e :: Q, e', R, u, rfl, Read.cons_iff.mpr ⟨c, hc, hu⟩, hb⟩

theorem fb_prefix {v' c' : Value} {E' : PathElem} {R : PathElems}
    (hc' : v'.childAt E' = some c') (h : c'.ForgetBlockedAlong R) :
    v'.ForgetBlockedAlong (E' :: R) :=
  (fb_cons hc').mpr (.inr h)

theorem pinW_nil {H : Lifetime → Prop} {v : Value} : v.PinW H [] := by
  intro P₁ e P₂ u hP
  have := congrArg List.length hP
  simp at this

/-- The origin at a target path below a child, on the target side only. -/
theorem lift_target {H : Lifetime → Prop} {v v' c' : Value} {E' : PathElem} {R : PathElems}
    {s : MutBorrowSig} (hc' : v'.childAt E' = some c') (h : v.MbOriginAt H c' R s) :
    v.MbOriginAt H v' (E' :: R) s := by
  rcases h with ⟨P, w, hr, hw, hH, hF, hR⟩ | ⟨P, α, τ, w, hr, hp, hR⟩ | hF | ⟨a, ha, hh⟩
  · exact .inl ⟨P, w, hr, hw, fun a h => (hiding_cons hc').mpr (.inr (hH a h)),
      fun h => fb_prefix hc' (hF h), fun r h => rlOn_cons.mpr (.inr ⟨c', hc', hR r h⟩)⟩
  · exact .inr (.inl ⟨P, α, τ, w, hr, hp, fun r h => rlOn_cons.mpr (.inr ⟨c', hc', hR r h⟩)⟩)
  · exact .inr (.inr (.inl (fb_prefix hc' hF)))
  · exact .inr (.inr (.inr ⟨a, ha, (hiding_cons hc').mpr (.inr hh)⟩))

/-- A kept borrow below matching children. -/
theorem kept_lift {v v' c c' : Value} {E E' : PathElem} {R : PathElems} {s : MutBorrowSig}
    (hc : v.childAt E = some c) (hc' : v'.childAt E' = some c')
    (hhid : ∀ a, FoldedHiding v a → FoldedHiding v' a)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrl : ∀ r, v.resLoanId = some r → v'.resLoanId = some r)
    (h : c.MbKeptAt c' R s) : v.MbKeptAt v' (E' :: R) s := by
  obtain ⟨P, w, hr, hw, hH, hF, hR⟩ := h
  refine ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hr⟩, hw, fun a h => ?_, fun h => ?_,
    fun r h => ?_⟩
  · rcases (hiding_cons hc).mp h with h | h
    · exact (hiding_cons hc').mpr (.inl (hhid a h))
    · exact (hiding_cons hc').mpr (.inr (hH a h))
  · rcases (fb_cons hc).mp h with h | h
    · exact (fb_cons hc').mpr (.inl (hfb h))
    · exact fb_prefix hc' (hF h)
  · rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
    · exact rlOn_cons.mpr (.inl (hrl r h))
    · rw [hc] at hc₀
      cases hc₀
      exact rlOn_cons.mpr (.inr ⟨c', hc', hR r h⟩)

/-- The origin below matching children. -/
theorem lift {H : Lifetime → Prop} {v v' c c' : Value} {E E' : PathElem} {R : PathElems}
    {s : MutBorrowSig} (hc : v.childAt E = some c) (hc' : v'.childAt E' = some c')
    (hhid : ∀ a, FoldedHiding v a → FoldedHiding v' a)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrl : ∀ r, v.resLoanId = some r → v'.resLoanId = some r)
    (hblk : v.PinBlocksW H → v'.IsForgetBlocker ∨ ∃ a, H a ∧ FoldedHiding v' a)
    (h : c.MbOriginAt H c' R s) : v.MbOriginAt H v' (E' :: R) s := by
  rcases h with hk | ⟨P, α, τ, w, hr, hp, hR⟩ | hF | ⟨a, ha, hh⟩
  · exact .inl (kept_lift hc hc' hhid hfb hrl hk)
  · by_cases hb : v.PinBlocksW H
    · rcases hblk hb with h | ⟨a, ha, h⟩
      · exact .inr (.inr (.inl ((fb_cons hc').mpr (.inl h))))
      · exact .inr (.inr (.inr ⟨a, ha, (hiding_cons hc').mpr (.inl h)⟩))
    · refine .inr (.inl ⟨E :: P, α, τ, w, Read.cons_iff.mpr ⟨c, hc, hr⟩,
        pinW_cons.mpr ⟨hb, fun c₀ hc₀ => by rw [hc] at hc₀; cases hc₀; exact hp⟩,
        fun r h => ?_⟩)
      rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
      · exact rlOn_cons.mpr (.inl (hrl r h))
      · rw [hc] at hc₀
        cases hc₀
        exact rlOn_cons.mpr (.inr ⟨c', hc', hR r h⟩)
  · exact .inr (.inr (.inl (fb_prefix hc' hF)))
  · exact .inr (.inr (.inr ⟨a, ha, (hiding_cons hc').mpr (.inr hh)⟩))

theorem refl {H : Lifetime → Prop} (v : Value) : v.MbOrigin H v :=
  fun P' _ w' hr hw => .inl ⟨P', w', hr, hw, fun _ h => h, id, fun _ h => h⟩

theorem trans {H : Lifetime → Prop} {v₀ v₁ v₂ : Value} (h₁ : v₀.MbOrigin H v₁)
    (h₂ : v₁.MbOrigin H v₂) (hp₁ : v₀.PinOriginW H v₁) : v₀.MbOrigin H v₂ := by
  intro P' s w' hr hw
  rcases h₂ P' s w' hr hw with ⟨P₁, w₁, hr₁, hw₁, hH₂, hF₂, hR₂⟩ | ⟨P₁, α, τ, w, hr₁, hp, hR⟩ |
      hF | hh
  · rcases h₁ P₁ s w₁ hr₁ hw₁ with ⟨P₀, w₀, hr₀, hw₀, hH₁, hF₁, hR₁⟩ |
        ⟨P₀, α, τ, w, hr₀, hp₀, hR₀⟩ | hF | ⟨a, ha, hh⟩
    · exact .inl ⟨P₀, w₀, hr₀, hw₀, fun a h => hH₂ a (hH₁ a h), fun h => hF₂ (hF₁ h),
        fun r h => hR₂ r (hR₁ r h)⟩
    · exact .inr (.inl ⟨P₀, α, τ, w, hr₀, hp₀, fun r h => hR₂ r (hR₀ r h)⟩)
    · exact .inr (.inr (.inl (hF₂ hF)))
    · exact .inr (.inr (.inr ⟨a, ha, hH₂ a hh⟩))
  · obtain ⟨P₀, α', τ', w₀, hr₀, hp₀, hrl₀⟩ := hp₁ P₁ s.ℓ s.α₀ α s.τ_p_0 τ w hr₁ hp
    exact .inr (.inl ⟨P₀, α', τ', w₀, hr₀, hp₀, fun r h => hR r (hrl₀ r h)⟩)
  · exact .inr (.inr (.inl hF))
  · exact .inr (.inr (.inr hh))

/-- A target node whose children are stepped to from the source's children at the same edges. -/
theorem node {H : Lifetime → Prop} {v v' : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' →
      ∃ α₁ τ₁ w, v = .mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w)
    (hch : ∀ e c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ c.MbOrigin H c')
    (hhid : ∀ a, FoldedHiding v a → FoldedHiding v' a)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrl : ∀ r, v.resLoanId = some r → v'.resLoanId = some r)
    (hblk : v.PinBlocksW H → v'.IsForgetBlocker ∨ ∃ a, H a ∧ FoldedHiding v' a) :
    v.MbOrigin H v' := by
  intro P' s w' hr hw
  cases P' with
  | nil =>
      obtain ⟨α₁, τ₁, w, rfl⟩ := hroot _ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm
      exact .inr (.inl ⟨[], α₁, τ₁, w, .base rfl rfl, pinW_nil, fun r h => absurd h rlOn_nil⟩)
  | cons e R =>
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain ⟨c, hc, ih⟩ := hch e c' hc'
      exact lift hc hc' hhid hfb hrl hblk (ih R s w' hr' hw)

/-- A target node with a single child `E`, stepped to from the source's child at `E`. -/
theorem single {H : Lifetime → Prop} {v v' c c' : Value} {E : PathElem}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' →
      ∃ α₁ τ₁ w, v = .mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w)
    (hch' : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (hc : v.childAt E = some c) (ih : c.MbOrigin H c')
    (hhid : ∀ a, FoldedHiding v a → FoldedHiding v' a)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrl : ∀ r, v.resLoanId = some r → v'.resLoanId = some r)
    (hblk : v.PinBlocksW H → v'.IsForgetBlocker ∨ ∃ a, H a ∧ FoldedHiding v' a) :
    v.MbOrigin H v' :=
  node hroot (fun e d hd => by
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      exact ⟨c, hc, ih⟩) hhid hfb hrl hblk

/-- A target node with the same children as the source (pinned and cyclic mutable borrows). -/
theorem same {H : Lifetime → Prop} {v v' : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hch : ∀ e, v.childAt e = v'.childAt e)
    (hhid : ∀ a, FoldedHiding v a → FoldedHiding v' a)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrl : ∀ r, v.resLoanId = some r → v'.resLoanId = some r) : v.MbOrigin H v' := by
  intro P' s w' hr hw
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      exact .inl (kept_lift ((hch e).trans hc') hc' hhid hfb hrl
        ⟨R, w', hr', hw, fun _ h => h, id, fun _ h => h⟩)

/-- A target forgettable blocker. -/
theorem blocked {H : Lifetime → Prop} {v v' : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hb : v'.IsForgetBlocker) : v.MbOrigin H v' := by
  intro P' s w' hr _
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R => exact .inr (.inr (.inl ⟨[], e, R, v', rfl, .base rfl rfl, hb⟩))

/-- A target without children that is not a mutable borrow. -/
theorem leaf {H : Lifetime → Prop} {v v' : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (h : ∀ e, v'.childAt e = none) : v.MbOrigin H v' := by
  intro P' s w' hr _
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      rw [h e] at hd
      cases hd

/-- A target wrapper the subtyping adds (the `-Right` rules). -/
theorem wrap {H : Lifetime → Prop} {v v' c' : Value} {E : PathElem}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hch' : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (ih : v.MbOrigin H c') : v.MbOrigin H v' := by
  intro P' s w' hr hw
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      exact lift_target hd (ih R s w' hrd hw)

/-- A source wrapper the subtyping removes (the `-Left` rules). -/
theorem unwrap {H : Lifetime → Prop} {v c v' : Value} {E : PathElem}
    (hc : v.childAt E = some c) (ih : c.MbOrigin H v') (hnf : NotFolded v)
    (hfb : ¬ v.IsForgetBlocker) (hnb : ¬ v.PinBlocksW H) (hrl : v.resLoanId = none) :
    v.MbOrigin H v' := by
  intro P' s w' hr hw
  have hrl' : ∀ {P r}, v.RLOn (E :: P) r → c.RLOn P r := fun h => by
    rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
    · rw [hrl] at h
      cases h
    · rw [hc] at hc₀
      cases hc₀
      exact h
  rcases ih P' s w' hr hw with ⟨P, w, hr₀, hw₀, hH, hF, hR⟩ | ⟨P, α, τ, w, hr₀, hp, hR⟩ | hF | hh
  · refine .inl ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hr₀⟩, hw₀, fun a h => ?_, fun h => ?_,
      fun r h => hR r (hrl' h)⟩
    · rcases (hiding_cons hc).mp h with h | h
      · exact absurd h (not_foldedHiding hnf)
      · exact hH a h
    · rcases (fb_cons hc).mp h with h | h
      · exact absurd h hfb
      · exact hF h
  · exact .inr (.inl ⟨E :: P, α, τ, w, Read.cons_iff.mpr ⟨c, hc, hr₀⟩,
      pinW_cons.mpr ⟨hnb, fun c₀ hc₀ => by rw [hc] at hc₀; cases hc₀; exact hp⟩,
      fun r h => hR r (hrl' h)⟩)
  · exact .inr (.inr (.inl hF))
  · exact .inr (.inr (.inr hh))

/-- The children of a tuple or ADT value, pointwise. -/
theorem fields_ch {H : Lifetime → Prop} {v v' : Value} {vs vs' : List Value}
    (hc : ∀ k, v.childAt (.field k) = vs[k]?) (hc' : ∀ k, v'.childAt (.field k) = vs'[k]?)
    (hother : ∀ e, (∀ k, e ≠ .field k) → v'.childAt e = none)
    (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs[k].MbOrigin H vs'[k]) :
    ∀ e c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ c.MbOrigin H c' := by
  intro e c' hd
  by_cases he : ∃ k, e = .field k
  · obtain ⟨k, rfl⟩ := he
    rw [hc'] at hd
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd
    have hk : k < vs.length := hlen ▸ hk'
    exact ⟨vs[k], by rw [hc, List.getElem?_eq_getElem hk], ih k hk hk'⟩
  · rw [hother e (fun k h => he ⟨k, h⟩)] at hd
    cases hd

end MbOrigin

open MbOrigin InvisibleBorrowsAt in
/-- **The positional origin of the mutable borrows of a subtyping target.** -/
theorem Subtype.mbOrigin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (H : Lifetime → Prop)
    (h : Subtype D Δ Γ Α Λ v v') : v.VmlLive Γ → v.MbOrigin H v' := by
  induction h with
  | refl he =>
      subst he
      exact fun _ => MbOrigin.refl _
  | transRule h₁ _ ih₁ ih₂ =>
      intro hvl
      obtain ⟨hu, hp⟩ := h₁.pinOriginW H hvl
      exact MbOrigin.trans (ih₁ hvl) (ih₂ hu) hp
  | literalValue hv hv' | shrBorrow hv hv'
  | mutLoan hv hv' | cyclicMutLoan hv hv' | resBorrow hv hv' | cyclicResBorrow hv hv'
  | fnPtr hv hv' | botBotEmpty hv hv' | symbolicElim hv hv' | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e with | _ => rfl)
  | deadMutBorrow hv hv' | deadShrBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact fun _ => leaf (fun _ _ _ _ _ _ h => by cases h)
            (fun e => by cases e with | _ => rfl)
      | some w => exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .deref) (fun _ _ _ _ _ _ h => by cases h; exact ⟨_, _, _, rfl⟩)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .deref) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .loan) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .loan) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .loan) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .loan) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.resLoanId]))
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .loan) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | box hv hv' _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .deref) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .deref) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      refine single (E := .ifThenElse) (fun _ _ _ _ _ _ h => by cases h)
        (fun e d h => ?_) rfl (ih (VmlLive.child hvl (E := .ifThenElse) rfl))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [Value.childAt] at h
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact fun _ => same (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e with | _ => rfl)
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
  | pinnedMutBorrow hv hv' =>
      subst hv hv'
      exact fun _ => same (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e with | _ => rfl)
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | virtualMutLoan hv hv' =>
      subst hv hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | virtualMutLoanRight hv hv' =>
      subst hv hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | bot hv hv' =>
      subst hv hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | botBotValue hv hv' =>
      subst hv hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv hdead =>
      subst hv
      intro hvl
      exfalso
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      cases hdead with
      | dead he hn =>
          cases he
          exact hn hα
      | emptyDead he => cases he
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      intro hvl
      exact unwrap (E := .loan) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun h => False.elim h)
        (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo]) rfl
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      intro hvl
      exact unwrap (E := .loan) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun h => False.elim h)
        (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo]) rfl
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      intro hvl
      exact unwrap (E := .loan) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun h => False.elim h)
        (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo]) rfl
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      intro hvl
      exact unwrap (E := .loan) rfl (ih (VmlLive.child hvl (E := .loan) rfl))
        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun h => False.elim h)
        (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo]) rfl
  | activatedResBorrowRight hv' _ =>
      subst hv'
      exact fun _ => wrap (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | _ => simp [Value.childAt] at h) (MbOrigin.refl _)
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact fun _ => wrap (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | _ => simp [Value.childAt] at h) (MbOrigin.refl _)
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      exact fun hvl => wrap (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | _ => simp [Value.childAt] at h) (ih hvl)
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact fun hvl => wrap (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | _ => simp [Value.childAt] at h) (ih hvl)
  | deadMutBorrowValue hv hv' | deadShrBorrowValue hv hv' =>
      subst hv hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | mutBorrowDeadRight hv' | shrBorrowDeadRight hv' =>
      subst hv'
      exact fun _ => blocked (fun _ _ _ _ _ _ h => by cases h) trivial
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hvl
      exact node (fun _ _ _ _ _ _ h => by cases h)
        (fields_ch (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | _ => rfl)
          hlen (fun k hk _ => ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
  | adt hv hv' _ _ _ _ _ hηs _ _ _ hlen _ _ ih =>
      subst hv hv'
      intro hvl
      refine node (fun _ _ _ _ _ _ h => by cases h)
        (fields_ch (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | _ => rfl)
          hlen (fun k hk _ => ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))))
        (fun a ⟨_, _, _, _, _, _, _, _, he, ha⟩ => ?_) (fun h => False.elim h)
        (fun r h => by simp [Value.resLoanId] at h) (fun ⟨hb, _⟩ => ?_)
      · cases he
        rw [(hηs (List.ne_nil_of_mem ha)).2]
        exact ⟨_, _, _, _, _, _, _, _, rfl, ha⟩
      · obtain ⟨a, ha, hHa⟩ := hb
        simp only [Value.ownHidden, Value.foldInfo] at ha
        refine .inr ⟨a, hHa, ?_⟩
        rw [(hηs (List.ne_nil_of_mem ha)).2]
        exact ⟨_, _, _, _, _, _, _, _, rfl, ha⟩
  | variants hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih =>
      subst hv hv'
      intro hvl
      exact node (fun _ _ _ _ _ _ h => by cases h)
        (fields_ch (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | _ => rfl)
          hlen (fun k hk _ => ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
  | consVariants hv hv' _ _ _ _ hlen _ ih =>
      subst hv hv'
      intro hvl
      exact node (fun _ _ _ _ _ _ h => by cases h)
        (fields_ch (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | _ => rfl)
          hlen (fun k hk _ => ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
  | variantsCons hv hv' _ _ _ hlen _ ih =>
      subst hv hv'
      intro hvl
      exact node (fun _ _ _ _ _ _ h => by cases h)
        (fields_ch (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | _ => rfl)
          hlen (fun k hk _ => ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))))
        (fun _ h => absurd h (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun h => False.elim h) (fun r h => by simp [Value.resLoanId] at h)
        (fun h => absurd h (by simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden,
          Value.foldInfo]))
  | variantsAdt hv hv' _ _ hlen _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      refine node (fun _ _ _ _ _ _ h => by cases h)
        (fields_ch (fun _ => rfl) (fun _ => rfl)
          (fun e he => by
            cases e with
            | field k => exact absurd rfl (he k)
            | _ => rfl)
          hlen (fun k hk _ => ih k hk (VmlLive.child hvl (E := .field k)
            (by simp [Value.childAt, hk]))))
        (fun a ⟨_, _, _, _, _, _, _, _, he, ha⟩ => ?_) (fun h => False.elim h)
        (fun r h => by simp [Value.resLoanId] at h) (fun ⟨hb, _⟩ => ?_)
      · cases he
      · obtain ⟨a, ha, -⟩ := hb
        simp [Value.ownHidden, Value.foldInfo] at ha

/-- Every folded value of `v'` with hidden lifetimes is a folded value of `v` with the same hidden
    lifetimes and the same fields, or their strict views (`Value.strictView`, which keeps every
    mutable borrow's signature), at a path whose folded ancestors hiding a lifetime are ancestors
    of its path in `v'` (`reports/bc3-hcs-design-v17.md` R3.1, R19.1, `hff`). -/
def Value.FoldFieldsKept (v v' : Value) : Prop :=
  ∀ (Q' : PathElems) (T : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v' Q' (.adt T n false αs τs υs ηs ζ φ) → ηs ≠ [] →
    ∃ (Q : PathElems) (αs₀ : Option AdtHeader) (τs₀ : List BC.Ty) (υs₀ : List Value)
      (ζ₀ : Option Lifetime) (φ₀ : Bool), Read v Q (.adt T n false αs₀ τs₀ υs₀ ηs ζ₀ φ₀) ∧
      (υs = υs₀ ∨ υs = Values.strictView υs₀) ∧
      ∀ a, v.InsideFoldedHidingAlong Q a → v'.InsideFoldedHidingAlong Q' a

theorem Value.FoldFieldsKept.refl (v : Value) : v.FoldFieldsKept v :=
  fun Q' _ _ _ _ _ _ _ _ hr _ => ⟨Q', _, _, _, _, _, hr, .inl rfl, fun _ h => h⟩

theorem Value.resLoanFlag_of_resLoanId {u : Value} {r : LoanId} (h : u.resLoanId = some r) :
    ∃ b, u.resLoanFlag = some (r, b) := by
  cases u with
  | resLoan res =>
      simp only [Value.resLoanId, Option.some.injEq] at h
      subst h
      exact ⟨res, rfl⟩
  | _ => simp [Value.resLoanId] at h

namespace MbOrigin

open InvisibleBorrowsAt

theorem hiding_append {v : Value} {a : Lifetime} {R : PathElems} :
    ∀ {Q : PathElems} {u : Value}, Read v Q u → v.InsideFoldedHidingAlong (Q ++ R) a →
      v.InsideFoldedHidingAlong Q a ∨ u.InsideFoldedHidingAlong R a
  | [], u, hu, h => by
      cases Read.det hu (.base rfl rfl)
      exact .inr h
  | q :: Q, u, hu, h => by
      obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hu
      rcases (hiding_cons hc).mp h with h | h
      · exact .inl ((hiding_cons hc).mpr (.inl h))
      · rcases hiding_append hcu h with h | h
        · exact .inl ((hiding_cons hc).mpr (.inr h))
        · exact .inr h

theorem hiding_of_read {v u : Value} {Q R : PathElems} {a : Lifetime} (hu : Read v Q u)
    (h : u.InsideFoldedHidingAlong R a) : v.InsideFoldedHidingAlong (Q ++ R) a := by
  obtain ⟨Q₁, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  exact ⟨Q ++ Q₁, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp, Read.append hu hr, hη⟩

theorem hiding_mono {v : Value} {Q R : PathElems} {a : Lifetime}
    (h : v.InsideFoldedHidingAlong Q a) : v.InsideFoldedHidingAlong (Q ++ R) a := by
  obtain ⟨Q₁, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  exact ⟨Q₁, e, S ++ R, T, n, αs, τs, υs, ηs, ζ, φ, by simp, hr, hη⟩

end MbOrigin

open InvisibleBorrowsAt in
/-- `Value.strictView_mutBorrow_back`, with the transport of the folded ancestors hiding a
    lifetime (`reports/bc3-hcs-design-v17.md` R3.5, R19.1): `Value.strictView` keeps every folded
    value and its hidden lifetimes. -/
theorem Value.strictView_mutBorrow_hiding {v : Value} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Read v.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ Q w, Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      ∀ b, v.InsideFoldedHidingAlong Q b → v.strictView.InsideFoldedHidingAlong P b := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v P with
  | h n ih =>
      subst hsize
      by_cases hsl : ∃ ℓ' u, v = .shrLoan false ℓ' none u
      · obtain ⟨ℓ', u, rfl⟩ := hsl
        have hu : Read u.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
          simpa only [Value.strictView] using h
        obtain ⟨Q, w, hr, hto, hH⟩ := ih (sizeOf u) (by simp) hu rfl
        refine ⟨.loan :: Q, w, Read.cons_iff.mpr ⟨u, rfl, hr⟩, hto, fun b hb => ?_⟩
        simp only [Value.strictView]
        rcases (hiding_cons (c := u) rfl).mp hb with ⟨_, _, _, _, _, _, _, _, he, -⟩ | hb
        · cases he
        · exact hH b hb
      · have hv : ∀ ℓ' u, v ≠ .shrLoan false ℓ' none u := fun ℓ' u he => hsl ⟨ℓ', u, he⟩
        obtain ⟨f, hf, hch, -⟩ := Value.strictView_children v hv
        have hfold : ∀ b, FoldedHiding v b → FoldedHiding v.strictView b := by
          rintro b ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hb⟩
          exact ⟨T, n, αs, τs, Values.strictView υs, ηs, ζ, φ, by simp only [Value.strictView], hb⟩
        cases P with
        | nil =>
            have he := h.det (.base rfl rfl)
            have hnil : ∀ b, ¬ Value.InsideFoldedHidingAlong v [] b := by
              rintro b ⟨Q, e, S, _, _, _, _, _, _, _, _, hP, -⟩
              simp at hP
            cases v with
            | mutBorrow ℓ₁ a₁ b₁ p₁ q₁ c =>
                simp only [Value.strictView, Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                exact ⟨[], c, .base rfl rfl, (Value.strictView_toBC c).symm,
                  fun b hb => absurd hb (hnil b)⟩
            | shrLoan vis ℓ₁ a u =>
                cases vis with
                | true => simp [Value.strictView] at he
                | false =>
                    cases a with
                    | none => exact absurd rfl (hv ℓ₁ u)
                    | some a => simp [Value.strictView] at he
            | bot o τ =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | deadMutBorrow a p₀ p c₀ c o =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | deadShrBorrow a τ₀ τ o =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | _ => simp [Value.strictView] at he
        | cons e P =>
            obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
            have hc'' := hc'
            rw [hch e] at hc'
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
            have hlt := Value.sizeOf_childAt hc
            rcases hf c with hfc | hfc
            · rw [hfc] at hr
              obtain ⟨Q, w, hrQ, hto, hH⟩ := ih (sizeOf c) hlt hr rfl
              refine ⟨e :: Q, w, Read.cons_iff.mpr ⟨c, hc, hrQ⟩, hto, fun b hb => ?_⟩
              rcases (hiding_cons hc).mp hb with hb | hb
              · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
              · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hH b hb))
            · rw [hfc] at hr
              refine ⟨e :: P, w', Read.cons_iff.mpr ⟨c, hc, hr⟩, rfl, fun b hb => ?_⟩
              rcases (hiding_cons hc).mp hb with hb | hb
              · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
              · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hb))

open MbOrigin InvisibleBorrowsAt in
/-- A mutable borrow of `v'` inside a folded value hiding a lifetime is, by
    `Value.FoldFieldsKept`, a mutable borrow of `v` with the same signature, at a path whose
    folded ancestors hiding a lifetime are ancestors of its path. -/
theorem Value.FoldFieldsKept.origin {v v' : Value} (hff : v.FoldFieldsKept v')
    {P' : PathElems} {a : Lifetime} (hh : v'.InsideFoldedHidingAlong P' a) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hr : Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ P w, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      ∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b := by
  obtain ⟨Q', e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrQ', ha⟩ := hh
  obtain ⟨F', hF', hS⟩ := Read.split hr
  cases Read.det hF' hrQ'
  obtain ⟨Q, αs₀, τs₀, υs₀, ζ₀, φ₀, hrQ, hυs, hHQ⟩ :=
    hff Q' T n αs τs υs ηs ζ φ hrQ' (List.ne_nil_of_mem ha)
  obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
  have hfold : ∀ {c₀ : Value} {R : PathElems},
      (Value.adt T n false αs₀ τs₀ υs₀ ηs ζ₀ φ₀).childAt e = some c₀ →
      (∀ b, c₀.InsideFoldedHidingAlong R b → c.InsideFoldedHidingAlong S b) →
      ∀ b, v.InsideFoldedHidingAlong (Q ++ e :: R) b →
        v'.InsideFoldedHidingAlong (Q' ++ e :: S) b := by
    intro c₀ R hc₀ hR b hb
    rcases hiding_append hrQ hb with h | h
    · exact hiding_mono (hHQ b h)
    · rcases (hiding_cons hc₀).mp h with ⟨_, _, _, _, _, _, _, _, he, hb'⟩ | h
      · cases he
        exact ⟨Q', e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrQ', hb'⟩
      · exact hiding_of_read hrQ' ((hiding_cons hc).mpr (.inr (hR b h)))
  rcases hυs with rfl | rfl
  · have hch : (Value.adt T n false αs₀ τs₀ υs ηs ζ₀ φ₀).childAt e =
        (Value.adt T n false αs τs υs ηs ζ φ).childAt e := by
      cases e with
      | _ => rfl
    exact ⟨Q ++ e :: S, w', Read.append hrQ (Read.cons_iff.mpr ⟨c, hch.trans hc, hcS⟩), rfl,
      hfold (hch.trans hc) fun _ h => h⟩
  · obtain ⟨f, hf, hch, -⟩ := Value.strictView_children (.adt T n false αs₀ τs₀ υs₀ ηs ζ₀ φ₀)
      (fun _ _ h => by cases h)
    have hc' : (Value.adt T n false αs₀ τs₀ υs₀ ηs ζ₀ φ₀).strictView.childAt e = some c := by
      rw [← hc]
      simp only [Value.strictView]
      cases e with
      | _ => rfl
    rw [hch e] at hc'
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc'
    rcases hf c₀ with hfc | hfc
    · rw [hfc] at hcS hfold
      obtain ⟨R, w, hrR, hto, hH⟩ := Value.strictView_mutBorrow_hiding hcS
      exact ⟨Q ++ e :: R, w, Read.append hrQ (Read.cons_iff.mpr ⟨c₀, hc₀, hrR⟩), hto,
        hfold hc₀ hH⟩
    · rw [hfc] at hcS hfold
      exact ⟨Q ++ e :: S, w', Read.append hrQ (Read.cons_iff.mpr ⟨c₀, hc₀, hcS⟩), rfl,
        hfold hc₀ fun _ h => h⟩

/-- `Value.FoldFieldsKept` with the fields kept verbatim: what the transport
    (`transportLiveSubtypeSequenceBackward`) keeps, before the final strict view
    (`reports/bc3-hcs-design-v17.md` R19.1). -/
def Value.FoldFieldsKeptV (v v' : Value) : Prop :=
  ∀ (Q' : PathElems) (T : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v' Q' (.adt T n false αs τs υs ηs ζ φ) → ηs ≠ [] →
    ∃ (Q : PathElems) (αs₀ : Option AdtHeader) (τs₀ : List BC.Ty) (ζ₀ : Option Lifetime)
      (φ₀ : Bool), Read v Q (.adt T n false αs₀ τs₀ υs ηs ζ₀ φ₀) ∧
      ∀ a, v.InsideFoldedHidingAlong Q a → v'.InsideFoldedHidingAlong Q' a

theorem Value.FoldFieldsKeptV.refl (v : Value) : v.FoldFieldsKeptV v :=
  fun Q' _ _ _ _ _ _ _ _ hr _ => ⟨Q', _, _, _, _, hr, fun _ h => h⟩

theorem Value.FoldFieldsKeptV.trans {v₀ v₁ v₂ : Value} (h₁ : v₀.FoldFieldsKeptV v₁)
    (h₂ : v₁.FoldFieldsKeptV v₂) : v₀.FoldFieldsKeptV v₂ := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  obtain ⟨Q₁, αs₁, τs₁, ζ₁, φ₁, hr₁, hH₁⟩ := h₂ Q' T n αs τs υs ηs ζ φ hr hη
  obtain ⟨Q₀, αs₀, τs₀, ζ₀, φ₀, hr₀, hH₀⟩ := h₁ Q₁ T n αs₁ τs₁ υs ηs ζ₁ φ₁ hr₁ hη
  exact ⟨Q₀, αs₀, τs₀, ζ₀, φ₀, hr₀, fun a h => hH₁ a (hH₀ a h)⟩

theorem Value.FoldFieldsKeptV.toFoldFieldsKept {v v' : Value} (h : v.FoldFieldsKeptV v') :
    v.FoldFieldsKept v' := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  obtain ⟨Q, αs₀, τs₀, ζ₀, φ₀, hr₀, hH⟩ := h Q' T n αs τs υs ηs ζ φ hr hη
  exact ⟨Q, αs₀, τs₀, υs, ζ₀, φ₀, hr₀, .inl rfl, hH⟩

open InvisibleBorrowsAt in
/-- **What the strict view reads** (`Value.strictView`): a value read in `v.strictView` is a value
    of `v`, or the strict view of a value of `v` that is not a hidden empty shared wrapper, at a
    path whose folded ancestors hiding a lifetime are kept. -/
theorem Value.strictView_read_back {v : Value} {P : PathElems} {x' : Value}
    (h : Read v.strictView P x') :
    ∃ Q x, Read v Q x ∧ (x' = x ∨ (x' = x.strictView ∧ ∀ ℓ u, x ≠ .shrLoan false ℓ none u)) ∧
      ∀ b, v.InsideFoldedHidingAlong Q b → v.strictView.InsideFoldedHidingAlong P b := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v P with
  | h n ih =>
      subst hsize
      by_cases hsl : ∃ ℓ' u, v = .shrLoan false ℓ' none u
      · obtain ⟨ℓ', u, rfl⟩ := hsl
        have hu : Read u.strictView P x' := by simpa only [Value.strictView] using h
        obtain ⟨Q, x, hr, hx, hH⟩ := ih (sizeOf u) (by simp) hu rfl
        refine ⟨.loan :: Q, x, Read.cons_iff.mpr ⟨u, rfl, hr⟩, hx, fun b hb => ?_⟩
        simp only [Value.strictView]
        rcases (hiding_cons (c := u) rfl).mp hb with ⟨_, _, _, _, _, _, _, _, he, -⟩ | hb
        · cases he
        · exact hH b hb
      · have hv : ∀ ℓ' u, v ≠ .shrLoan false ℓ' none u := fun ℓ' u he => hsl ⟨ℓ', u, he⟩
        obtain ⟨f, hf, hch, -⟩ := Value.strictView_children v hv
        have hfold : ∀ b, FoldedHiding v b → FoldedHiding v.strictView b := by
          rintro b ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hb⟩
          exact ⟨T, n, αs, τs, Values.strictView υs, ηs, ζ, φ, by simp only [Value.strictView],
            hb⟩
        cases P with
        | nil =>
            refine ⟨[], v, .base rfl rfl, .inr ⟨h.det (.base rfl rfl), hv⟩,
              fun b hb => ?_⟩
            obtain ⟨Q, e, S, _, _, _, _, _, _, _, _, hP, -⟩ := hb
            simp at hP
        | cons e P =>
            obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
            have hc'' := hc'
            rw [hch e] at hc'
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
            have hlt := Value.sizeOf_childAt hc
            rcases hf c with hfc | hfc
            · rw [hfc] at hr
              obtain ⟨Q, x, hrQ, hx, hH⟩ := ih (sizeOf c) hlt hr rfl
              refine ⟨e :: Q, x, Read.cons_iff.mpr ⟨c, hc, hrQ⟩, hx, fun b hb => ?_⟩
              rcases (hiding_cons hc).mp hb with hb | hb
              · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
              · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hH b hb))
            · rw [hfc] at hr
              refine ⟨e :: P, x', Read.cons_iff.mpr ⟨c, hc, hr⟩, .inl rfl, fun b hb => ?_⟩
              rcases (hiding_cons hc).mp hb with hb | hb
              · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
              · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hb))

/-- The strict view of a value keeping `v`'s fold fields verbatim keeps them up to their strict
    view (`reports/bc3-hcs-design-v17.md` R19.1, the final `Value.strictify` of
    `BC.Subtype.retargetValueRes`). -/
theorem Value.FoldFieldsKeptV.strictView {v w : Value} (h : v.FoldFieldsKeptV w) :
    v.FoldFieldsKept w.strictView := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  obtain ⟨Q, x, hrQ, hx, hH⟩ := Value.strictView_read_back hr
  have hadt : ∃ υs₀, Read w Q (.adt T n false αs τs υs₀ ηs ζ φ) ∧
      (υs = υs₀ ∨ υs = Values.strictView υs₀) := by
    rcases hx with rfl | ⟨hx, hns⟩
    · exact ⟨υs, hrQ, .inl rfl⟩
    · cases x with
      | adt T₁ n₁ cons₁ αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ =>
          simp only [Value.strictView, Value.adt.injEq] at hx
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
          exact ⟨υs₁, hrQ, .inr rfl⟩
      | shrLoan vis ℓ a u =>
          cases vis with
          | true => simp [Value.strictView] at hx
          | false =>
              cases a with
              | none => exact absurd rfl (hns ℓ u)
              | some a => simp [Value.strictView] at hx
      | bot o τ =>
          cases o with
          | none => simp [Value.strictView] at hx
          | some u => simp [Value.strictView] at hx
      | deadMutBorrow a p₀ p c₀ c o =>
          cases o with
          | none => simp [Value.strictView] at hx
          | some u => simp [Value.strictView] at hx
      | deadShrBorrow a τ₀ τ o =>
          cases o with
          | none => simp [Value.strictView] at hx
          | some u => simp [Value.strictView] at hx
      | _ => simp [Value.strictView] at hx
  obtain ⟨υs₀, hrQ₀, hυs⟩ := hadt
  obtain ⟨Q₀, αs₀, τs₀, ζ₀, φ₀, hr₀, hH₀⟩ := h Q T n αs τs υs₀ ηs ζ φ hrQ₀ hη
  exact ⟨Q₀, αs₀, τs₀, υs₀, ζ₀, φ₀, hr₀, hυs, fun a ha => hH a (hH₀ a ha)⟩

open InvisibleBorrowsAt in
/-- **`Value.FoldFieldsKeptV` node by node**: every child of `y'` keeps the fold fields of a child
    of `y`, the folded values of `y` hiding a lifetime stay so in `y'`, and `y'`, if it is a folded
    value with hidden lifetimes, is `y` up to its header. -/
theorem Value.FoldFieldsKeptV.of_children {y y' : Value}
    (hroot : ∀ T n αs τs υs ηs ζ φ, y' = .adt T n false αs τs υs ηs ζ φ → ηs ≠ [] →
      ∃ αs₀ τs₀ ζ₀ φ₀, y = .adt T n false αs₀ τs₀ υs ηs ζ₀ φ₀)
    (hfh : ∀ a, FoldedHiding y a → FoldedHiding y' a)
    (hch : ∀ e d', y'.childAt e = some d' → ∃ e₀ d, y.childAt e₀ = some d ∧ d.FoldFieldsKeptV d') :
    y.FoldFieldsKeptV y' := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  cases Q' with
  | nil =>
      obtain ⟨αs₀, τs₀, ζ₀, φ₀, rfl⟩ := hroot T n αs τs υs ηs ζ φ (hr.det (.base rfl rfl)).symm hη
      refine ⟨[], αs₀, τs₀, ζ₀, φ₀, .base rfl rfl, fun a ha => ?_⟩
      obtain ⟨Q, e, S, _, _, _, _, _, _, _, _, hP, -⟩ := ha
      simp at hP
  | cons e R =>
      obtain ⟨d', hd', hR⟩ := Read.cons_iff.mp hr
      obtain ⟨e₀, d, hd, hk⟩ := hch e d' hd'
      obtain ⟨R₀, αs₀, τs₀, ζ₀, φ₀, hr₀, hH⟩ := hk R T n αs τs υs ηs ζ φ hR hη
      refine ⟨e₀ :: R₀, αs₀, τs₀, ζ₀, φ₀, Read.cons_iff.mpr ⟨d, hd, hr₀⟩, fun a ha => ?_⟩
      rcases (hiding_cons hd).mp ha with h | h
      · exact (hiding_cons hd').mpr (.inl (hfh a h))
      · exact (hiding_cons hd').mpr (.inr (hH a h))

open InvisibleBorrowsAt in
/-- `Value.FoldFieldsKeptV` into a new node `y'` around `v` (no folded value with hidden
    lifetimes at `y'`). -/
theorem Value.FoldFieldsKeptV.of_wrap {v y' : Value}
    (hroot : ∀ T n αs τs υs ηs ζ φ, y' = .adt T n false αs τs υs ηs ζ φ → ηs = [])
    (hch : ∀ e d', y'.childAt e = some d' → v.FoldFieldsKeptV d') :
    v.FoldFieldsKeptV y' := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  cases Q' with
  | nil => exact absurd (hroot T n αs τs υs ηs ζ φ (hr.det (.base rfl rfl)).symm) hη
  | cons e R =>
      obtain ⟨d', hd', hR⟩ := Read.cons_iff.mp hr
      obtain ⟨R₀, αs₀, τs₀, ζ₀, φ₀, hr₀, hH⟩ := hch e d' hd' R T n αs τs υs ηs ζ φ hR hη
      exact ⟨R₀, αs₀, τs₀, ζ₀, φ₀, hr₀, fun a ha => (hiding_cons hd').mpr (.inr (hH a ha))⟩

open InvisibleBorrowsAt in
/-- `Value.FoldFieldsKeptV` out of a node `y` that is not a folded value hiding a lifetime. -/
theorem Value.FoldFieldsKeptV.of_unwrap {y c v' : Value} {e : PathElem}
    (hc : y.childAt e = some c) (hnf : ∀ a, ¬ FoldedHiding y a) (hk : c.FoldFieldsKeptV v') :
    y.FoldFieldsKeptV v' := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  obtain ⟨R₀, αs₀, τs₀, ζ₀, φ₀, hr₀, hH⟩ := hk Q' T n αs τs υs ηs ζ φ hr hη
  refine ⟨e :: R₀, αs₀, τs₀, ζ₀, φ₀, Read.cons_iff.mpr ⟨c, hc, hr₀⟩, fun a ha => ?_⟩
  rcases (hiding_cons hc).mp ha with h | h
  · exact absurd h (hnf a)
  · exact hH a h

/-- The only child of a node with exactly one child position (`none` for leaves, tuples and
    ADT values). -/
def Value.soleChild : Value → Option Value
  | .var _ v | .box v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .shrLoan _ _ _ v | .ifThenElse _ _ v _ _ => some v
  | _ => none

theorem Value.childAt_eq_soleChild {y c d : Value} {e : PathElem} (hs : y.soleChild = some c)
    (h : y.childAt e = some d) : d = c := by
  cases y with
  | var => cases e with
    | var => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | box => cases e with
    | deref => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | mutBorrow => cases e with
    | deref => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | pinnedMutBorrow => cases e with
    | deref => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | cyclicMutBorrow => cases e with
    | cycle => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | virtualMutLoan => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | fakeMutLoan => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | resLoan => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | activatedResLoan => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | activatedResBorrow => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | cyclicResLoan => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | bot o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => cases e with
      | bot => simp_all [Value.childAt, Value.soleChild]
      | _ => simp [Value.childAt] at h
  | deadMutBorrow _ _ _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => cases e with
      | bot => simp_all [Value.childAt, Value.soleChild]
      | _ => simp [Value.childAt] at h
  | deadShrBorrow _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => cases e with
      | bot => simp_all [Value.childAt, Value.soleChild]
      | _ => simp [Value.childAt] at h
  | shrLoan => cases e with
    | loan => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | ifThenElse => cases e with
    | ifThenElse => simp_all [Value.childAt, Value.soleChild]
    | _ => simp [Value.childAt] at h
  | _ => simp [Value.soleChild] at hs

theorem Value.soleChild_childAt {y c : Value} (hs : y.soleChild = some c) :
    ∃ e, y.childAt e = some c := by
  cases y with
  | var => exact ⟨.var, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | box => exact ⟨.deref, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | mutBorrow => exact ⟨.deref, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | pinnedMutBorrow => exact ⟨.deref, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | cyclicMutBorrow => exact ⟨.cycle, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | virtualMutLoan => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | fakeMutLoan => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | resLoan => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | activatedResLoan => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | activatedResBorrow => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | cyclicResLoan => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | bot o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => exact ⟨.bot, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | deadMutBorrow _ _ _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => exact ⟨.bot, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | deadShrBorrow _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => exact ⟨.bot, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | shrLoan => exact ⟨.loan, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | ifThenElse => exact ⟨.ifThenElse, by simpa [Value.soleChild, Value.childAt] using hs⟩
  | _ => simp [Value.soleChild] at hs

theorem Value.not_foldedHiding_of_soleChild {y c : Value} (hs : y.soleChild = some c)
    (a : Lifetime) : ¬ InvisibleBorrowsAt.FoldedHiding y a := by
  rintro ⟨_, _, _, _, _, _, _, _, rfl, -⟩
  simp [Value.soleChild] at hs

/-- `Value.FoldFieldsKeptV` into a node with a single child. -/
theorem Value.FoldFieldsKeptV.of_wrapSole {v y' w' : Value} (hs : y'.soleChild = some w')
    (hk : v.FoldFieldsKeptV w') : v.FoldFieldsKeptV y' :=
  Value.FoldFieldsKeptV.of_wrap
    (fun _ _ _ _ _ _ _ _ he => by subst he; simp [Value.soleChild] at hs)
    (fun _ _ hd' => by rw [Value.childAt_eq_soleChild hs hd']; exact hk)

/-- `Value.FoldFieldsKeptV` out of a node with a single child. -/
theorem Value.FoldFieldsKeptV.of_unwrapSole {y w v' : Value} (hs : y.soleChild = some w)
    (hk : w.FoldFieldsKeptV v') : y.FoldFieldsKeptV v' := by
  obtain ⟨_, hc⟩ := Value.soleChild_childAt hs
  exact Value.FoldFieldsKeptV.of_unwrap hc (Value.not_foldedHiding_of_soleChild hs) hk

/-- `Value.FoldFieldsKeptV` between two nodes with a single child. -/
theorem Value.FoldFieldsKeptV.of_sole {y y' w w' : Value} (hs : y.soleChild = some w)
    (hs' : y'.soleChild = some w') (hk : w.FoldFieldsKeptV w') : y.FoldFieldsKeptV y' :=
  .of_wrapSole hs' (.of_unwrapSole hs hk)

/-- A node without children: a leaf, an empty tuple or a ⊥ (or dead borrow) without content. -/
def Value.isLeaf : Value → Bool
  | .lit .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr ..
  | .tuple [] => true
  | _ => false

theorem Value.childAt_of_isLeaf {y : Value} (h : y.isLeaf = true) (e : PathElem) :
    y.childAt e = none := by
  cases y with
  | lit => simp [Value.childAt]
  | mutLoan => simp [Value.childAt]
  | deadMutBorrow _ _ _ _ _ o => cases o with
    | none => simp [Value.childAt]
    | some => simp [Value.isLeaf] at h
  | cyclicMutLoan => simp [Value.childAt]
  | shrBorrow => simp [Value.childAt]
  | deadShrBorrow _ _ _ o => cases o with
    | none => simp [Value.childAt]
    | some => simp [Value.isLeaf] at h
  | resBorrow => simp [Value.childAt]
  | cyclicResBorrow => simp [Value.childAt]
  | fnPtr => simp [Value.childAt]
  | bot o => cases o with
    | none => simp [Value.childAt]
    | some => simp [Value.isLeaf] at h
  | tuple vs => cases vs with
    | nil => cases e with
      | field => simp [Value.childAt]
      | _ => simp [Value.childAt]
    | cons => simp [Value.isLeaf] at h
  | _ => simp [Value.isLeaf] at h

/-- `Value.FoldFieldsKeptV` into a node without children. -/
theorem Value.FoldFieldsKeptV.of_leaf {v y' : Value} (h : y'.isLeaf = true) :
    v.FoldFieldsKeptV y' :=
  Value.FoldFieldsKeptV.of_wrap
    (fun _ _ _ _ _ _ _ _ he => by subst he; simp [Value.isLeaf] at h)
    (fun e _ hd' => by simp [Value.childAt_of_isLeaf h e] at hd')

/-- The children of a node with a list of fields. -/
def Value.fieldList : Value → Option (List Value)
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ => some vs
  | _ => none

theorem Value.childAt_of_fieldList {y d : Value} {vs : List Value} (hy : y.fieldList = some vs)
    {e : PathElem} (h : y.childAt e = some d) : ∃ i, e = .field i ∧ vs[i]? = some d := by
  cases y with
  | tuple => cases e with
    | field i => simp only [Value.fieldList, Option.some.injEq] at hy; subst hy; exact ⟨i, rfl, h⟩
    | _ => simp [Value.childAt] at h
  | adt => cases e with
    | field i => simp only [Value.fieldList, Option.some.injEq] at hy; subst hy; exact ⟨i, rfl, h⟩
    | _ => simp [Value.childAt] at h
  | _ => simp [Value.fieldList] at hy

theorem Value.childAt_field_of_fieldList {y : Value} {vs : List Value}
    (hy : y.fieldList = some vs) (i : Nat) : y.childAt (.field i) = vs[i]? := by
  cases y with
  | tuple => simp only [Value.fieldList, Option.some.injEq] at hy; subst hy; rfl
  | adt => simp only [Value.fieldList, Option.some.injEq] at hy; subst hy; rfl
  | _ => simp [Value.fieldList] at hy

/-- `Value.FoldFieldsKeptV` fieldwise, between two nodes with lists of fields, where the target
    is a folded value with hidden lifetimes only if the source is the same up to its header. -/
theorem Value.FoldFieldsKeptV.of_fields {y y' : Value} {vs outs : List Value}
    (hy : y.fieldList = some vs) (hy' : y'.fieldList = some outs)
    (hroot : ∀ T n αs τs υs ηs ζ φ, y' = .adt T n false αs τs υs ηs ζ φ → ηs ≠ [] →
      ∃ αs₀ τs₀ ζ₀ φ₀, y = .adt T n false αs₀ τs₀ υs ηs ζ₀ φ₀)
    (hfh : ∀ a, InvisibleBorrowsAt.FoldedHiding y a → InvisibleBorrowsAt.FoldedHiding y' a)
    (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hj' : j < outs.length), vs[j].FoldFieldsKeptV outs[j]) :
    y.FoldFieldsKeptV y' := by
  refine Value.FoldFieldsKeptV.of_children hroot hfh fun e d' hd' => ?_
  obtain ⟨i, rfl, hi⟩ := Value.childAt_of_fieldList hy' hd'
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨.field i, vs[i]'(by omega), ?_, h i (by omega) hi'⟩
  rw [Value.childAt_field_of_fieldList hy i]
  exact List.getElem?_eq_getElem _

/-- `Value.FoldFieldsKeptV` fieldwise, into a node with a list of fields which is not a folded
    value with hidden lifetimes, from one which is not a folded value hiding a lifetime. -/
theorem Value.FoldFieldsKeptV.of_fields_plain {y y' : Value} {vs outs : List Value}
    (hy : y.fieldList = some vs) (hy' : y'.fieldList = some outs)
    (hroot : ∀ T n αs τs υs ηs ζ φ, y' = .adt T n false αs τs υs ηs ζ φ → ηs = [])
    (hnf : ∀ T n αs τs υs ηs ζ φ, y = .adt T n false αs τs υs ηs ζ φ → ηs = [])
    (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hj' : j < outs.length), vs[j].FoldFieldsKeptV outs[j]) :
    y.FoldFieldsKeptV y' :=
  Value.FoldFieldsKeptV.of_fields hy hy'
    (fun T n αs τs υs ηs ζ φ he hη => absurd (hroot T n αs τs υs ηs ζ φ he) hη)
    (fun _ ⟨T, n, αs, τs, υs, ηs, ζ, φ, he, ha⟩ => by
      rw [hnf T n αs τs υs ηs ζ φ he] at ha
      simp at ha)
    hlen h

/-- `Value.FoldFieldsKeptV` out of a node without children. -/
theorem Value.FoldFieldsKeptV.of_leafSource {y₀ y v' : Value} (h : y₀.isLeaf = true)
    (hk : y₀.FoldFieldsKeptV v') : y.FoldFieldsKeptV v' := by
  intro Q' T n αs τs υs ηs ζ φ hr hη
  obtain ⟨Q, αs₀, τs₀, ζ₀, φ₀, hr₀, -⟩ := hk Q' T n αs τs υs ηs ζ φ hr hη
  cases Q with
  | nil =>
      cases hr₀.det (.base rfl rfl)
      simp [Value.isLeaf] at h
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr₀
      simp [Value.childAt_of_isLeaf h e] at hd

/-- `Value.FoldFieldsKeptV` between two ADT values with the same fields and hidden lifetimes. -/
theorem Value.FoldFieldsKeptV.of_adt_header {T : String} {n : Nat} {c : Bool}
    {αs αs' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ ζ' : Option Lifetime} {φ φ' : Bool} :
    (Value.adt T n c αs τs vs ηs ζ φ).FoldFieldsKeptV (.adt T n c αs' τs' vs ηs ζ' φ') :=
  Value.FoldFieldsKeptV.of_fields rfl rfl
    (fun _ _ _ _ _ _ _ _ he _ => by
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, -, -⟩ := he
      exact ⟨_, _, _, _, rfl⟩)
    (fun _ ⟨_, _, _, _, _, _, _, _, he, ha⟩ => by
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, -, -⟩ := he
      exact ⟨_, _, _, _, _, _, _, _, rfl, ha⟩)
    rfl (fun _ _ _ => .refl _)

/-- `Value.FoldFieldsKeptV` between two ADT values with the same fields, neither a folded value
    with hidden lifetimes. -/
theorem Value.FoldFieldsKeptV.of_adt_plain {T T' : String} {n n' : Nat} {c c' : Bool}
    {αs αs' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hc : c = true ∨ ηs = []) (hc' : c' = true ∨ ηs' = []) :
    (Value.adt T n c αs τs vs ηs ζ φ).FoldFieldsKeptV (.adt T' n' c' αs' τs' vs ηs' ζ' φ') :=
  Value.FoldFieldsKeptV.of_fields_plain rfl rfl
    (fun _ _ _ _ _ _ _ _ he => by
      simp only [Value.adt.injEq] at he
      obtain ⟨-, -, rfl, -, -, -, rfl, -, -⟩ := he
      simpa using hc')
    (fun _ _ _ _ _ _ _ _ he => by
      simp only [Value.adt.injEq] at he
      obtain ⟨-, -, rfl, -, -, -, rfl, -, -⟩ := he
      simpa using hc)
    rfl (fun _ _ _ => .refl _)

end BorrowCheck.LLBCA

end
