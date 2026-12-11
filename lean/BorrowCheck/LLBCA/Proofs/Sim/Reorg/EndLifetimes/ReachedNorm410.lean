module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins

/-!
# REACHED-NORM: the reached outcome of the field descent at a mutable borrow (round m413B)

`reports/bc3-wB-m413.md`, round 2 of `reports/bc3-wI-m410.md` (investigator m410I's E2,
kernel-checked in `w4/.../Tests/M410INormScratch.lean`).

The field descent `Value.fieldDesc_of_wf_fwv` of a folded field along the subject's `SLPathFP`
path reaches the subject `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` (BC view `&α mut (τ_p | w)`) below a
target node `t` of the field type with a trans-free judgement `&α mut (τ_p | w) ≤ t` at some index
`Α'` and the rebuild (`BC.SubtypeTF.FieldDescRes_fwv`'s first outcome). At `M` itself the descent
does not peel the target (`P = []` returns the whole remaining field type), so `t` may still be a
loan type over the borrow type.

* `BC.SubtypeTF.ReachedMB_m413B` / `BC.SubtypeTF.reachedMB_m413B` — **the target peels at `M`**:
  by induction on the target, Subtype-MutableLoan-Right, -SharedLoan-Right (index `+ρ`),
  -ReservedLoan-Right, -ReservedBorrow-Right and -MutableLoan-RightForget at a DEAD region
  (`BC.LftCtx.kill_eq_of_dead`) are undone with the rebuild composed through the same rule; what is
  left is `M` reached at a `⊥` (Subtype-Bot), at a live-region RightForget, at a dead shared-borrow
  type (SharedBorrow-Dead-Right), or at a mutable-borrow type (Refl, the congruence, or
  MutableBorrow-Dead-Right).
* `BC.SubtypeTF.normCongr_m410I` (m410I, ported): at a mutable-borrow target with a dead region and
  an empty filter, the NORMED source `&∅ mut (τ_p | τ_c)` is below the same target, unless the
  judgement is Dead-Right.
* `BC.SubtypeTF.reachedCongr_m413B` — **the trichotomy at a mutable-borrow target**: given that
  every live lifetime below the view is "hidden" (`Hd`), the judgement is HID-BELOW-VIEW (a hidden
  `γ ≤ α` equal to the target's region or below a member of the index), Dead-Right, or has a normed
  twin.
* `Env.filterLe_view_m410I` (m410I, ported): at an unprotected hidden view, every member of the
  filter is a hidden lifetime below the view and below a member of the index.
* `Env.HidBelowView_m413B` — the HID-BELOW-VIEW outcome, as a reached outcome of the descent.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Proof-only (round m413B): **the normal forms of a reached outcome at a mutable-borrow source
    once the target peels at the source are undone** (`BC.SubtypeTF.reachedMB_m413B`): `u` reached
    at a `⊥` (Subtype-Bot); at a mutable-loan type of a region not dead by RightForget (the content
    in `kill(Γ, ρ)`, `u` forgettable inside); at a dead shared-borrow type by
    SharedBorrow-Dead-Right; or at a mutable-borrow type `t` (any judgement). Each with the rebuild
    of the subtyping `σ ≤ τ` (index `Α`) for any replacement of `u` at `P`; the borrow-type targets
    are target nodes of the descent (`BC.SubtypeTF.DescTgt_m186B`). -/
def BC.SubtypeTF.ReachedMB_m413B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty) : Prop :=
  (∃ (A : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ Γ Α' u (.bot A) ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w (.bot A) →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty) (Α' : BC.LftSet), ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α' u τ' ∧ BC.Forgettable D Δ Γ Α' true u ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w t →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∧
    (((∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧ BC.LftDead Γ β) ∧
        BC.Forgettable D Δ Γ Α' false u ∧ BC.Compat D u t) ∨
      ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c ∧
        BC.SubtypeTF D Δ Γ Α' u t))

/-- **The target peels at a reached mutable borrow** (round m413B; the "mechanical extension" of
    m410I's E2 to MutableLoan-Right / SharedLoan-Right / ReservedLoan-Right / ReservedBorrow-Right
    targets at `M`): by induction on the target's size, a reached outcome `&a mut (p | c) ≤ t`
    (index `Α'`, a target node of the descent, with its rebuild) is one of the normal forms
    `BC.SubtypeTF.ReachedMB_m413B`. The peels keep the source and compose the rebuild through the
    same rule (as `BC.SubtypeTF.FieldDescRes_fwv.peel`); a RightForget at a dead region is a
    MutableLoan-Right (`BC.LftCtx.kill_eq_of_dead`). No other rule has a mutable-borrow source. -/
theorem BC.SubtypeTF.reachedMB_m413B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {a : Option Lifetime} {p c : BC.Ty} :
    ∀ (m : Nat) {Α' : BC.LftSet} {t : BC.Ty}, t.size < m →
      BC.SubtypeTF D Δ Γ Α' (.mutBorrow a p c) t → BC.SubtypeTF.DescTgt_m186B D Δ τ t →
      (∀ w σ', BC.Ty.LoanReplaceFP σ P (.mutBorrow a p c) w σ' →
        BC.SubtypeTF D Δ Γ Α' w t → BC.SubtypeTF D Δ Γ Α σ' τ) →
      BC.SubtypeTF.ReachedMB_m413B D Δ Γ Α σ τ P (.mutBorrow a p c) := by
  intro m
  induction m with
  | zero =>
      intro Α' t ht
      exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
  intro Α' t ht h htg hrb
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      exact .inr (.inr ⟨_, Α', htg, hrb, .inr ⟨a, p, c, rfl, h₀⟩⟩)
  | mutBorrow _ h1 =>
      subst h1
      exact .inr (.inr ⟨_, Α', htg, hrb, .inr ⟨_, _, _, rfl, h₀⟩⟩)
  | mutBorrowDeadRight h1 =>
      subst h1
      exact .inr (.inr ⟨_, Α', htg, hrb, .inr ⟨_, _, _, rfl, h₀⟩⟩)
  | shrBorrowDeadRight h1 hd hf hcomp =>
      subst h1
      exact .inr (.inr ⟨_, Α', htg, hrb, .inl ⟨⟨_, _, rfl, hd⟩, hf, hcomp⟩⟩)
  | bot h0 h1 =>
      subst h0 h1
      exact .inl ⟨_, Α', h₀, hrb⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : BC.LftDead Γ ρ
      · rw [BC.LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [BC.Ty.size] at ht
          omega
        exact ih hlt hsub (htg.trans .mutLoan) fun w σ' hr hw =>
          hrb w σ' hr (.mutLoanRight rfl rfl hw)
      · exact .inr (.inl ⟨ρ, τ', Α', hρ, hsub, hf, fun w σ' hr hw => hrb w σ' hr
          (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hw)⟩)
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .mutLoan) fun w σ' hr hw =>
        hrb w σ' hr (.mutLoanRight rfl rfl hw)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .shrLoan) fun w σ' hr hw =>
        hrb w σ' hr (.shrLoanRight rfl rfl hw)
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : BC.Ty.size (.mutLoan (β >>= fun b => pure (BC.LftVar.free b)) τ_f) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resLoan) fun w σ' hr hw => hrb w σ' hr
        (.resLoanRight rfl hd hc₁ hc₂ hw hw₁ hw₂)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : BC.Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resBorrow) fun w σ' hr hw => hrb w σ' hr
        (.resBorrowRight rfl hw hwτ)
  | _ => simp only [reduceCtorEq] at *

/-- **NORM congruence** (investigator m410I, `BC.SubtypeTF.normCongr_m410I`, ported round m413B):
    a trans-free `&α mut (τ_p | τ_c) ≤ &β mut (P | C)` with `β` dead and an EMPTY filter
    `filterLe α Α` gives the normed `&∅ mut (τ_p | τ_c) ≤ &β mut (P | C)` at the same index, unless
    it is Subtype-MutableBorrow-Dead-Right (then the source is forgettable and compatible). -/
theorem BC.SubtypeTF.normCongr_m410I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α : Lifetime} {β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C))
    (hβ : BC.LftDead Γ β) (hF : BC.LftSet.filterLe Γ (some α) Α = ∅) (hPwf : P.WellFormed D Δ) :
    BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β P C) ∨
      (BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c) ∧
        BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .inl (.mutBorrow rfl rfl (.deadLe hβ) (.refl rfl)
        (by rw [show BC.LftSet.filterLe Γ none Α = ∅ from rfl]; exact .refl rfl) hPwf)
  | mutBorrow h0 h1 _ hp hc hwf =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨hα, rfl, rfl⟩ := h0
      obtain ⟨hβ', rfl, rfl⟩ := h1
      rename_i α' β'
      have hα'' := congrArg BC.LftVar.toFree? hα
      have hβ'' := congrArg BC.LftVar.toFree? hβ'
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'' hβ''
      subst hα'' hβ''
      refine .inl (.mutBorrow rfl rfl (.deadLe hβ) hp ?_ hwf)
      rw [show BC.LftSet.filterLe Γ none Α = ∅ from rfl, ← hF]
      exact hc
  | mutBorrowDeadRight h1 _ hf _ hcomp =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨hβ', rfl, rfl⟩ := h1
      have hβ'' := congrArg BC.LftVar.toFree? hβ'
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hβ''
      subst hβ''
      exact .inr ⟨hf, hcomp⟩
  | _ => simp only [reduceCtorEq] at *

/-- The region of a mutable-borrow target below a mutable-borrow source (round m413B): by Refl or
    the congruence it is below the source's view; otherwise the judgement is
    MutableBorrow-Dead-Right (dead region, source forgettable and compatible). -/
theorem BC.SubtypeTF.mbTarget_le_m413B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α : Lifetime} {β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) :
    BC.LftLe Γ β (some α) ∨
      (BC.LftDead Γ β ∧
        BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c) ∧
        BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨he', -, -⟩ := he
      have he'' := congrArg BC.LftVar.toFree? he'
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at he''
      rw [← he'']
      exact .inl .refl
  | mutBorrow h0 h1 hge =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨hα, rfl, rfl⟩ := h0
      obtain ⟨hβ', rfl, rfl⟩ := h1
      have hα'' := congrArg BC.LftVar.toFree? hα
      have hβ'' := congrArg BC.LftVar.toFree? hβ'
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'' hβ''
      subst hα'' hβ''
      exact .inl hge
  | mutBorrowDeadRight h1 hd hf _ hcomp =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨hβ', rfl, rfl⟩ := h1
      have hβ'' := congrArg BC.LftVar.toFree? hβ'
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hβ''
      subst hβ''
      exact .inr ⟨hd, hf, hcomp⟩
  | _ => simp only [reduceCtorEq] at *

/-- **The trichotomy at a mutable-borrow target** (round m413B; m410I's E2 argument, stated for any
    notion `Hd` of "hidden" that every live lifetime below the view satisfies): a trans-free
    `&α mut (τ_p | τ_c) ≤ &β mut (P | C)` (index `Α`) is
    * HID-BELOW-VIEW — a lifetime `γ ≤ α` with `Hd γ` that is the target's region `β` (live, so
      not dead: Refl gives `β = α`), or a member of the filter `filterLe α Α` (below a member of
      `Α`); or
    * Subtype-MutableBorrow-Dead-Right (`β` dead, the source forgettable and compatible); or
    * has a NORMED twin `&∅ mut (τ_p | τ_c) ≤ &β mut (P | C)` at the same index
      (`BC.SubtypeTF.normCongr_m410I`: `β` dead and the filter empty). -/
theorem BC.SubtypeTF.reachedCongr_m413B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α : Lifetime} {β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    {Hd : Lifetime → Prop}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C))
    (hPwf : P.WellFormed D Δ)
    (hlive : ∀ γ ∈ Γ.live, BC.LftLe Γ (some γ) (some α) → Hd γ) :
    (∃ γ, Hd γ ∧ BC.LftLe Γ (some γ) (some α) ∧
      (β = some γ ∨ ∃ b ∈ Α, BC.LftLe Γ (some γ) b)) ∨
    (BC.LftDead Γ β ∧
      BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c) ∧
      BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) ∨
    BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β P C) := by
  rcases BC.SubtypeTF.mbTarget_le_m413B h with hle | hdr
  · by_cases hβ : BC.LftDead Γ β
    · by_cases hF : BC.LftSet.filterLe Γ (some α) Α = ∅
      · rcases BC.SubtypeTF.normCongr_m410I h hβ hF hPwf with hN | ⟨hf, hc⟩
        · exact .inr (.inr hN)
        · exact .inr (.inl ⟨hβ, hf, hc⟩)
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hF
        obtain ⟨hxl, hxα, b, hb, hxb⟩ := BC.LftSet.mem_filterLe.mp hx
        cases x with
        | none => exact absurd hxl id
        | some γ => exact .inl ⟨γ, hlive γ hxl hxα, hxα, .inr ⟨b, hb, hxb⟩⟩
    · cases β with
      | none => exact absurd (.emptyDead rfl) hβ
      | some b =>
          have hb : b ∈ Γ.live := by
            by_contra hn
            exact hβ (.dead rfl hn)
          exact .inl ⟨b, hlive b hb hle, hle, .inl rfl⟩
  · exact .inr (.inl hdr)

/-- **A filter member at an unprotected hidden view is hidden** (investigator m410I,
    `Env.filterLe_view_m410I`, ported round m413B): at a view `α` hidden and not protected, every
    member of `filterLe α Α` (in `Γ^Ω`) is a HIDDEN lifetime `γ ≤ α` below a member of `Α` — a
    `Γ.live` one would protect `α` (`Env.prot_of_liveLe`). -/
theorem Env.filterLe_view_m410I {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {α : Lifetime}
    (hα : α ∈ Ω.hidden) (hnp : α ∉ Env.prot Γ Ω) {Α : BC.LftSet} {x : Option Lifetime}
    (hx : x ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some α) Α) :
    ∃ γ, x = some γ ∧ γ ∈ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) (some α) ∧
      ∃ b ∈ Α, BC.LftLe (Env.hctx Γ Ω) (some γ) b := by
  obtain ⟨hlive, hle, b, hb, hγb⟩ := BC.LftSet.mem_filterLe.mp hx
  cases x with
  | none => exact absurd hlive id
  | some γ =>
      rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hlive with hΓ | hh
      · exact absurd (Env.prot_of_liveLe hhw hΓ hα hle) hnp
      · exact ⟨γ, rfl, hh, hle, b, hb, hγb⟩

/-- **Every live lifetime below an unprotected hidden view is hidden** (round m413B; the
    `hlive` premise of `BC.SubtypeTF.reachedCongr_m413B` at the End exit's walk,
    `Hd = (· ∈ hidden)`):
    a `Γ.live` one would protect the view (`Env.prot_of_liveLe`). -/
theorem Env.liveBelowView_hidden_m413B {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {α : Lifetime} (hα : α ∈ Ω.hidden) (hnp : α ∉ Env.prot Γ Ω) :
    ∀ γ ∈ (Env.hctx Γ Ω).live, BC.LftLe (Env.hctx Γ Ω) (some γ) (some α) → γ ∈ Ω.hidden := by
  intro γ hγ hle
  rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hγ with hΓ | hh
  · exact absurd (Env.prot_of_liveLe hhw hΓ hα hle) hnp
  · exact hh

/-- Proof-only (round m413B): **HID-BELOW-VIEW** (m410I's E2 crux) — the reached outcome of the
    field descent (`σ ≤ τ` at index `Α`, along `P` to the subject's view `u`) at a MUTABLE-BORROW
    target node `&β mut (τ'_p | τ'_c)` (index `Α'`, with the rebuild), where a lifetime `γ` with
    `Hd γ` ("hidden": `Ω.hidden` at the End exit, the pass's `Env.FoldHidden`) lies below the view
    `a` and is the target's region or below a member of `Α'`. Then NORM's re-check (view `∅`,
    filter `∅`) cannot be read off the judgement. -/
def Env.HidBelowView_m413B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx)
    (Hd : Lifetime → Prop) (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty)
    (a : Lifetime) : Prop :=
  ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γh Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γh Α' w (.mutBorrow β τ'_p τ'_c) → BC.SubtypeTF D Δ Γh Α σ' τ) ∧
    ∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ (β = some γ ∨ ∃ b ∈ Α', BC.LftLe Γh (some γ) b)

end BorrowCheck.LLBCA

end
