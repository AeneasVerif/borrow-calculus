/-
  BorrowCheck.BC.Proofs.SubtypeLower — lowering the current lifetime of mutable borrows
  below a subtyping.

  `Value.LowerCur g L deep τ τ'`: `τ'` is `τ` with the current lifetime `g` of some of the mutable
  borrows BC sees through tuples, boxes, constructor fields, borrow currents and loans lowered
  to `∅`. When `g` is live and occurs in no constraint of `Γ` and the target `σ` does not
  mention it, Subtype-MutableBorrow relates a lowered borrow only to borrows of `σ` whose
  current lifetime `δ` satisfies `Γ ⊢ g ≥ δ` with `δ ≠ g`, hence `δ` dead: lowering the source
  keeps the subtyping (`Subtype.lowerCur`), provided lowering keeps forgettable values
  forgettable (the premises of Subtype-Bot and Subtype-MutableLoan-RightForget).
  The proof is by induction on the trans-free normal form (`Subtype.toTransFree`), whose
  rules decompose the target along the source.
-/
module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

namespace BorrowCheck.BC

/-! ### Unconstrained lifetimes -/

/-- `g` occurs in no lifetime constraint of `Γ`. -/
def LftCtx.Unconstrained (Γ : LftCtx) (g : Lifetime) : Prop :=
  ∀ c ∈ Γ.constraints, c.shorter ≠ g ∧ c.longer ≠ g

private theorem LftLe.of_le_unconstrained_aux {Γ : LftCtx} {g : Lifetime}
    (hu : Γ.Unconstrained g) {β γ : Option Lifetime} (h : LftLe Γ β γ) :
    γ = some g → β = some g ∨ LftDead Γ β := by
  induction h with
  | refl he => exact fun hγ => .inl (he.trans hγ)
  | assum hc =>
      intro hγ
      cases hγ
      exact ((hu _ hc).2 rfl).elim
  | trans h₁ _ ih₁ ih₂ =>
      intro hγ
      rcases ih₂ hγ with hm | hd
      · exact ih₁ hm
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact fun _ => .inr hd

/-- Below an unconstrained lifetime there are only itself and the dead lifetimes. -/
theorem LftLe.of_le_unconstrained {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    {β : Option Lifetime} (h : LftLe Γ β (some g)) : β = some g ∨ LftDead Γ β :=
  LftLe.of_le_unconstrained_aux hu h rfl

private theorem LftLe.of_unconstrained_le_aux {Γ : LftCtx} {g : Lifetime}
    (hu : Γ.Unconstrained g) (hg : g ∈ Γ.live) {β γ : Option Lifetime} (h : LftLe Γ β γ) :
    β = some g → γ = some g := by
  induction h with
  | refl he => exact fun hβ => he.symm.trans hβ
  | assum hc =>
      intro hβ
      cases hβ
      exact ((hu _ hc).1 rfl).elim
  | trans _ _ ih₁ ih₂ => exact fun hβ => ih₂ (ih₁ hβ)
  | deadLe hd =>
      intro hβ
      subst hβ
      cases hd with
      | mem hn => exact absurd hg hn

/-- Above a live unconstrained lifetime there is only itself. -/
theorem LftLe.of_unconstrained_le {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (hg : g ∈ Γ.live) {γ : Option Lifetime} (h : LftLe Γ (some g) γ) : γ = some g :=
  LftLe.of_unconstrained_le_aux hu hg h rfl

theorem LftCtx.Unconstrained.kill {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (α : Option Lifetime) : (Γ.kill α).Unconstrained g := by
  cases α with
  | none => exact hu
  | some a =>
      classical
      intro c hc
      exact hu c (Finset.mem_filter.mp hc).1

theorem LftCtx.Unconstrained.live_kill {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (hg : g ∈ Γ.live) {α : Option Lifetime} (hα : α ≠ some g) : g ∈ (Γ.kill α).live := by
  cases α with
  | none => exact hg
  | some a =>
      classical
      refine Finset.mem_filter.mpr ⟨hg, ?_⟩
      rintro ⟨b, hb, hle⟩
      rw [Finset.mem_singleton] at hb
      subst hb
      exact hα (LftLe.of_unconstrained_le hu hg hle)

/-- A live unconstrained lifetime absent from `Α` is absent from its filters. -/
theorem LftCtx.Unconstrained.not_mem_filterLe {Γ : LftCtx} {g : Lifetime}
    (hu : Γ.Unconstrained g) (hg : g ∈ Γ.live) {Α : LftSet} (hΑ : some g ∉ Α)
    (μ : Option Lifetime) : some g ∉ LftSet.filterLe Γ μ Α := by
  intro h
  obtain ⟨-, -, γ, hγ, hle⟩ := LftSet.mem_filterLe.mp h
  exact hΑ (LftLe.of_unconstrained_le hu hg hle ▸ hγ)

/-- The filter below a live unconstrained lifetime absent from `Α` has only dead members. -/
theorem LftCtx.Unconstrained.alphaRetarget_filterLe {Γ : LftCtx} {g : Lifetime}
    (hu : Γ.Unconstrained g) (hg : g ∈ Γ.live) {Α : LftSet} (hΑ : some g ∉ Α)
    (Α' : LftSet) : AlphaRetarget Γ (LftSet.filterLe Γ (some g) Α) Α' := by
  intro β hβ
  obtain ⟨-, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases LftLe.of_le_unconstrained hu hle with rfl | hd
  · exact absurd (LftLe.of_unconstrained_le hu hg hβγ ▸ hγ) hΑ
  · exact .inl hd

/-! ### Lowering current lifetimes -/

/-- `τ'` is `τ` with the current lifetime `g` of some of the mutable borrows BC sees through
    tuples, boxes, constructor fields, loans, conditionals and (when `deep`) borrow currents
    lowered to `∅`; a lowered borrow `&∅ mut (τ_p | τ'_c)` satisfies `L τ_p τ'_c`.
    Proof-only. -/
inductive Value.LowerCur (g : Lifetime) (L : Value → Value → Prop) (deep : Bool) :
    Value → Value → Prop where
  | refl : ∀ {τ τ' : Value}, τ = τ' → LowerCur g L deep τ τ'
  | lower : ∀ {τ τ' p c c' : Value} {α : Option Lifetime},
      τ = .mutBorrow α p c → α = some g →
      τ' = .mutBorrow (none : Option Lifetime) p c' → L p c' → LowerCur g L deep c c' →
      LowerCur g L deep τ τ'
  | mutBorrow : ∀ {τ τ' p c c' : Value} {α : Option LftVar},
      τ = .mutBorrow α p c → τ' = .mutBorrow α p c' → deep = true → LowerCur g L deep c c' →
      LowerCur g L deep τ τ'
  | mutLoan : ∀ {τ τ' c c' : Value} {α : Option Lifetime},
      τ = .mutLoan α c → τ' = .mutLoan α c' → LowerCur g L deep c c' → LowerCur g L deep τ τ'
  | shrLoan : ∀ {τ τ' c c' : Value} {α : Option Lifetime},
      τ = .shrLoan α c → τ' = .shrLoan α c' → LowerCur g L deep c c' → LowerCur g L deep τ τ'
  | box : ∀ {τ τ' c c' : Value},
      τ = .box c → τ' = .box c' → LowerCur g L deep c c' → LowerCur g L deep τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs → τ' = .tuple τs' → (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), LowerCur g L deep τs[i] τs'[i]) → LowerCur g L deep τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat} {τs υs υs' : List Value},
      τ = .cons T n τs υs → τ' = .cons T n τs υs' → (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), LowerCur g L deep υs[k] υs'[k]) → LowerCur g L deep τ τ'
  | ifThenElse : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ → τ' = .ifThenElse s τ'₀ τ'₁ → LowerCur g L deep τ₀ τ'₀ →
      LowerCur g L deep τ₁ τ'₁ → LowerCur g L deep τ τ'

/-- The heads `Value.LowerCur` may descend into. -/
def Value.LowerShape : Value → Bool
  | .mutBorrow .. | .mutLoan .. | .shrLoan .. | .box .. | .tuple .. | .cons ..
  | .ifThenElse .. => true
  | _ => false

theorem Value.LowerCur.eq_self {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {τ τ' : Value} (h : LowerCur g L deep τ τ')
    (hτ : τ.LowerShape = false) : τ' = τ := by
  cases h with
  | refl he => exact he.symm
  | lower he => subst he; simp [Value.LowerShape] at hτ
  | mutBorrow he => subst he; simp [Value.LowerShape] at hτ
  | mutLoan he => subst he; simp [Value.LowerShape] at hτ
  | shrLoan he => subst he; simp [Value.LowerShape] at hτ
  | box he => subst he; simp [Value.LowerShape] at hτ
  | tuple he => subst he; simp [Value.LowerShape] at hτ
  | cons he => subst he; simp [Value.LowerShape] at hτ
  | ifThenElse he => subst he; simp [Value.LowerShape] at hτ

private theorem monadLift_inj {α β : Option Lifetime}
    (h : (α >>= fun a => pure (LftVar.free a)) = (β >>= fun a => pure (LftVar.free a))) :
    α = β := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
  exact h

theorem Value.LowerCur.inv_mutBorrow {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {α : Option Lifetime} {p c τ' : Value}
    (h : LowerCur g L deep (.mutBorrow α p c) τ') :
    ∃ c', LowerCur g L deep c c' ∧
      (τ' = .mutBorrow α p c' ∨ (α = some g ∧ τ' = .mutBorrow (none : Option Lifetime) p c')) := by
  cases h with
  | refl he => exact ⟨c, .refl rfl, .inl he.symm⟩
  | lower he hα ho _ hc =>
      injection he with hα' hp hc'
      subst hp hc' ho hα
      exact ⟨_, hc, .inr ⟨monadLift_inj hα', rfl⟩⟩
  | mutBorrow he ho _ hc =>
      injection he with hα' hp hc'
      subst hp hc' ho
      exact ⟨_, hc, .inl (by rw [hα'])⟩
  | mutLoan he | shrLoan he | box he | tuple he | cons he | ifThenElse he => cases he

theorem Value.LowerCur.inv_mutLoan {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {α : Option Lifetime} {c τ' : Value} (h : LowerCur g L deep (.mutLoan α c) τ') :
    ∃ c', LowerCur g L deep c c' ∧ τ' = .mutLoan α c' := by
  cases h with
  | refl he => exact ⟨c, .refl rfl, he.symm⟩
  | mutLoan he ho hc =>
      injection he with hα' hc'
      rw [← monadLift_inj hα'] at ho
      subst hc' ho
      exact ⟨_, hc, rfl⟩
  | lower he | mutBorrow he | shrLoan he | box he | tuple he | cons he | ifThenElse he =>
      cases he

theorem Value.LowerCur.inv_shrLoan {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {α : Option Lifetime} {c τ' : Value} (h : LowerCur g L deep (.shrLoan α c) τ') :
    ∃ c', LowerCur g L deep c c' ∧ τ' = .shrLoan α c' := by
  cases h with
  | refl he => exact ⟨c, .refl rfl, he.symm⟩
  | shrLoan he ho hc =>
      injection he with hα' hc'
      rw [← monadLift_inj hα'] at ho
      subst hc' ho
      exact ⟨_, hc, rfl⟩
  | lower he | mutBorrow he | mutLoan he | box he | tuple he | cons he | ifThenElse he =>
      cases he

theorem Value.LowerCur.inv_box {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {c τ' : Value}
    (h : LowerCur g L deep (.box c) τ') : ∃ c', LowerCur g L deep c c' ∧ τ' = .box c' := by
  cases h with
  | refl he => exact ⟨c, .refl rfl, he.symm⟩
  | box he ho hc =>
      injection he with hc'
      subst hc' ho
      exact ⟨_, hc, rfl⟩
  | lower he | mutBorrow he | mutLoan he | shrLoan he | tuple he | cons he | ifThenElse he =>
      cases he

theorem Value.LowerCur.inv_tuple {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {τs : List Value} {τ' : Value}
    (h : LowerCur g L deep (.tuple τs) τ') :
    ∃ τs', ∃ hlen : τs.length = τs'.length,
      (∀ i (hi : i < τs.length), LowerCur g L deep τs[i] τs'[i]) ∧ τ' = .tuple τs' := by
  cases h with
  | refl he => exact ⟨τs, rfl, fun i hi => .refl rfl, he.symm⟩
  | tuple he ho hlen hs =>
      injection he with hτs
      subst hτs ho
      exact ⟨_, hlen, hs, rfl⟩
  | lower he | mutBorrow he | mutLoan he | shrLoan he | box he | cons he | ifThenElse he =>
      cases he

theorem Value.LowerCur.inv_cons {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {T : String} {n : Nat} {τs υs : List Value}
    {τ' : Value} (h : LowerCur g L deep (.cons T n τs υs) τ') :
    ∃ υs', ∃ hlen : υs.length = υs'.length,
      (∀ k (hk : k < υs.length), LowerCur g L deep υs[k] υs'[k]) ∧ τ' = .cons T n τs υs' := by
  cases h with
  | refl he => exact ⟨υs, rfl, fun k hk => .refl rfl, he.symm⟩
  | cons he ho hlen hs =>
      injection he with hT hn hτs hυs
      subst hT hn hτs hυs ho
      exact ⟨_, hlen, hs, rfl⟩
  | lower he | mutBorrow he | mutLoan he | shrLoan he | box he | tuple he | ifThenElse he =>
      cases he

theorem Value.LowerCur.inv_ifThenElse {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {s : SymbolId} {τ₀ τ₁ τ' : Value}
    (h : LowerCur g L deep (.ifThenElse s τ₀ τ₁) τ') :
    ∃ τ'₀ τ'₁, LowerCur g L deep τ₀ τ'₀ ∧ LowerCur g L deep τ₁ τ'₁ ∧ τ' = .ifThenElse s τ'₀ τ'₁ := by
  cases h with
  | refl he => exact ⟨τ₀, τ₁, .refl rfl, .refl rfl, he.symm⟩
  | ifThenElse he ho h₀ h₁ =>
      injection he with hs h₀' h₁'
      subst hs h₀' h₁' ho
      exact ⟨_, _, h₀, h₁, rfl⟩
  | lower he | mutBorrow he | mutLoan he | shrLoan he | box he | tuple he | cons he => cases he

/-- A value whose lifetimes are valid in a context where `g` is not live has no borrow of
    current lifetime `g` to lower. -/
theorem Value.LowerCur.eq_of_allValid {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {Γ₀ : LftCtx} (hg₀ : g ∉ Γ₀.live)
    {τ τ' : Value} (h : LowerCur g L deep τ τ') (hv : τ.AllValidLifetimes Γ₀) : τ' = τ := by
  induction h with
  | refl he => exact he.symm
  | lower he hα _ _ _ =>
      subst he hα
      obtain ⟨⟨a, ha, hl⟩, -, -⟩ := Value.AllValidLifetimes_mutBorrow.mp hv
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at ha
      subst ha
      exact absurd hl hg₀
  | mutBorrow he ho _ _ ih =>
      subst he ho
      rw [ih (Value.AllValidLifetimes_mutBorrow.mp hv).2.2]
  | mutLoan he ho _ ih =>
      subst he ho
      rw [ih (Value.AllValidLifetimes_mutLoan.mp hv).2]
  | shrLoan he ho _ ih =>
      subst he ho
      rw [ih (Value.AllValidLifetimes_shrLoan.mp hv).2]
  | box he ho _ ih =>
      subst he ho
      rw [ih (Value.AllValidLifetimes_box.mp hv)]
  | tuple he ho hlen _ ih =>
      subst he ho
      have hv' := Value.AllValidLifetimes_tuple.mp hv
      congr 1
      exact List.ext_getElem hlen.symm fun i _ hi => ih i hi (hv' _ (List.getElem_mem hi))
  | cons he ho hlen _ ih =>
      subst he ho
      have hv' := Value.AllValidLifetimes_cons.mp hv
      congr 1
      exact List.ext_getElem hlen.symm fun k _ hk => ih k hk (hv' _ (List.getElem_mem hk))
  | ifThenElse he ho _ _ ih₀ ih₁ =>
      subst he ho
      obtain ⟨h₀, h₁⟩ := Value.AllValidLifetimes_ifThenElse.mp hv
      rw [ih₀ h₀, ih₁ h₁]

theorem Value.LowerCur.shape_eq {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {τ τ' : Value} (h : LowerCur g L deep τ τ') :
    τ'.shape = τ.shape := by
  induction h with
  | refl he => rw [he]
  | lower he _ ho _ _ ih => subst he ho; simp only [Value.shape, ih]
  | mutBorrow he ho _ _ ih => subst he ho; simp only [Value.shape, ih]
  | mutLoan he ho _ ih => subst he ho; simp only [Value.shape, ih]
  | shrLoan he ho _ ih => subst he ho; simp only [Value.shape, ih]
  | box he ho _ ih => subst he ho; simp only [Value.shape, ih]
  | tuple he ho hlen _ ih =>
      subst he ho
      simp only [Value.shape]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map]
      exact ih i (by simpa using h₂)
  | cons he ho => subst he ho; simp only [Value.shape]
  | ifThenElse he ho _ _ ih => subst he ho; simp only [Value.shape, ih]

/-- Lowering keeps well-formedness: a lowered current has the shape of the original one. -/
theorem Value.LowerCur.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {τ τ' : Value}
    (h : LowerCur g L deep τ τ') (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ := by
  induction h with
  | refl he => exact he ▸ hw
  | lower he _ ho _ hc ih =>
      subst he ho
      obtain ⟨hpc, hp, hcw, -⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      have hc' := ih hcw
      exact Value.WellFormed.mutBorrow_iff.mpr
        ⟨hpc.trans (Compat.ofShape hcw hc' hc.shape_eq.symm), hp, hc', trivial⟩
  | mutBorrow he ho _ hc ih =>
      subst he ho
      obtain ⟨hpc, hp, hcw, hα⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      have hc' := ih hcw
      exact Value.WellFormed.mutBorrow_iff.mpr
        ⟨hpc.trans (Compat.ofShape hcw hc' hc.shape_eq.symm), hp, hc', hα⟩
  | mutLoan he ho _ ih =>
      subst he ho
      obtain ⟨hcw, hα⟩ := Value.WellFormed.mutLoan_iff.mp hw
      exact Value.WellFormed.mutLoan_iff.mpr ⟨ih hcw, hα⟩
  | shrLoan he ho _ ih =>
      subst he ho
      obtain ⟨hcw, hα⟩ := Value.WellFormed.shrLoan_iff.mp hw
      exact Value.WellFormed.shrLoan_iff.mpr ⟨ih hcw, hα⟩
  | box he ho _ ih =>
      subst he ho
      exact Value.WellFormed.box_iff.mpr (ih (Value.WellFormed.box_iff.mp hw))
  | tuple he ho hlen _ ih =>
      subst he ho
      have hws := Value.WellFormed.tuple_iff.mp hw
      refine Value.WellFormed.tuple_iff.mpr fun τ hτ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      have hi₀ : i < _ := hlen ▸ hi
      exact ih i hi₀ (hws _ (List.getElem_mem hi₀))
  | @cons τ₀ τ₁ T n τs υs υs' he ho hlen hs ih =>
      subst he ho
      obtain ⟨hτs, ⟨T_d, hd, hτ, hn, hl, hc⟩, hυs⟩ := Value.WellFormed.cons_iff.mp hw
      have hw' : ∀ k (hk : k < υs.length), (υs'[k]'(hlen ▸ hk)).WellFormed D Δ := fun k hk =>
        ih k hk (hυs _ (List.getElem_mem hk))
      refine Value.WellFormed.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hτ, hn, hl.trans hlen,
        fun k hk hk' => ?_⟩, fun υ hυ => ?_⟩
      · have hk₀ : k < _ := hlen ▸ hk'
        exact (hc k hk hk₀).trans
          (Compat.ofShape (hυs _ (List.getElem_mem hk₀)) (hw' k hk₀) (hs k hk₀).shape_eq.symm)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact hw' k (hlen ▸ hk)
  | ifThenElse he ho h₀ h₁ ih₀ ih₁ =>
      subst he ho
      obtain ⟨hc, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      have hw₀' := ih₀ hw₀
      have hw₁' := ih₁ hw₁
      exact Value.WellFormed.ifThenElse_iff.mpr
        ⟨((Compat.ofShape hw₀ hw₀' h₀.shape_eq.symm).symm.trans hc).trans
          (Compat.ofShape hw₁ hw₁' h₁.shape_eq.symm), hw₀', hw₁'⟩

/-! ### Lowering below a subtyping -/

/-- **Lowering the current lifetime `g` of borrows of the source of a trans-free subtyping**
    whose target does not mention `g` (its lifetimes are valid in `Γ₀`, where `g` is not
    live), when `g` is live and unconstrained in `Γ` and is not an enclosing target shared
    loan: Subtype-MutableBorrow relates a lowered borrow `&g mut` only to a borrow `&δ mut`
    with `Γ ⊢ g ≥ δ` and `δ ≠ g`, hence `δ` dead. `hfg` keeps the forgettable values of
    Subtype-Bot and Subtype-MutableLoan-RightForget forgettable. -/
theorem SubtypeTF.lowerCur {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {Γ₀ : LftCtx} (hg₀ : g ∉ Γ₀.live)
    {Γs : LftCtx}
    (hfg : ∀ (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ τ' : Value), Ctx.Le Γs Γ →
      g ∈ Γ.live → Γ.Unconstrained g → Value.LowerCur g L deep τ τ' → τ.WellFormed D Δ →
      Forgettable D Δ Γ Α inside τ → Forgettable D Δ Γ Α inside τ')
    {Γ : LftCtx} {Α : LftSet} {τ σ : Value} (h : SubtypeTF D Δ Γ Α τ σ) :
    g ∈ Γ.live → Γ.Unconstrained g → some g ∉ Α → σ.AllValidLifetimes Γ₀ → Ctx.Le Γs Γ →
      τ.WellFormed D Δ →
      ∀ τ', Value.LowerCur g L deep τ τ' → τ' ≠ τ → SubtypeTF D Δ Γ Α τ' σ := by
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he =>
      intro _ _ _ hσ _ _ τ' hl hne
      subst he
      exact absurd (hl.eq_of_allValid hg₀ hσ) hne
  | literalValue hs =>
      intro _ _ _ _ _ _ τ' hl hne
      subst hs
      exact absurd (hl.eq_self rfl) hne
  | symbolicElim hs | symbolicSubtype hs | symbolicLeft hs =>
      intro _ _ _ _ _ _ τ' hl hne
      subst hs
      exact absurd (hl.eq_self rfl) hne
  | shrBorrow hs | resLoan hs | resBorrow hs | resLoanLeft hs
  | resBorrowLeft hs | adt hs | adtStruct hs | adtStructAdt hs | fnPtr hs =>
      intro _ _ _ _ _ _ τ' hl hne
      subst hs
      exact absurd (hl.eq_self rfl) hne
  | @mutBorrow Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c hs ho hl hp hc hwf _ ihc =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨⟨b, hb, hβ⟩, -, hσc⟩ := Value.AllValidLifetimes_mutBorrow.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      obtain ⟨c', hlc, hτ'⟩ := hlow.inv_mutBorrow
      have hcc : SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) c' τ'_c := by
        by_cases hce : c' = τ_c
        · exact hce ▸ hc
        · exact ihc hg hu (hu.not_mem_filterLe hg hΑ _) hσc hle
            (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 c' hlc hce
      rcases hτ' with rfl | ⟨rfl, rfl⟩
      · exact .mutBorrow rfl rfl hl hp hcc hwf
      · rcases LftLe.of_le_unconstrained hu hl with rfl | hd
        · exact absurd hβ hg₀
        · exact .mutBorrow rfl rfl (.deadLe hd) hp
            (hcc.retarget_alpha (hu.alphaRetarget_filterLe hg hΑ _)) hwf
  | @mutLoan Γ Α v₀ v₁ α β τ₀ τ₁ hs ho hl hc ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_mutLoan
      have hc' : SubtypeTF D Δ Γ Α c' τ₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hc
        · exact ih hg hu hΑ (Value.AllValidLifetimes_mutLoan.mp hσ).2 hle
            (Value.WellFormed.mutLoan_iff.mp hw).1 c' hlc hce
      exact .mutLoan rfl rfl hl hc'
  | @shrLoan Γ Α v₀ v₁ α β τ₀ τ₁ hs ho hl hc ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨⟨b, hb, hβ⟩, hσc⟩ := Value.AllValidLifetimes_shrLoan.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_shrLoan
      have hΑ' : some g ∉ insert β Α := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun he => hg₀ (he ▸ hβ : LftLiveOpt Γ₀ (some g)), hΑ⟩
      have hc' : SubtypeTF D Δ Γ (insert β Α) c' τ₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hc
        · exact ih hg hu hΑ' hσc hle (Value.WellFormed.shrLoan_iff.mp hw).1 c' hlc hce
      exact .shrLoan rfl rfl hl hc'
  | @resLoanRight Γ Α v₀ v₁ α β τ_p τ_c τ_f ho hd hpc hcf hi hwp hwc ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst ho
      obtain ⟨-, hβ, -, -, hf⟩ := Value.AllValidLifetimes_resLoan.mp hσ
      exact .resLoanRight rfl hd hpc hcf
        (ih hg hu hΑ (Value.AllValidLifetimes_mutLoan.mpr ⟨hβ, hf⟩) hle hw τ' hlow hne) hwp hwc
  | @resBorrowRight Γ Α v₀ v₁ α β τ_p τ_f ho hi hwf ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst ho
      obtain ⟨-, hβ, hp, hf⟩ := Value.AllValidLifetimes_resBorrow.mp hσ
      exact .resBorrowRight rfl
        (ih hg hu hΑ (Value.AllValidLifetimes_mutBorrow.mpr ⟨hβ, hf, hp⟩) hle hw τ' hlow
          hne) hwf
  | @shrLoanSubsumed Γ Α v₀ v₁ α β τ₀ τ₁ hs ho hm hl hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_shrLoan
      have hc' : SubtypeTF D Δ Γ Α c' v₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ hσ hle (Value.WellFormed.shrLoan_iff.mp hw).1 c' hlc hce
      exact .shrLoanSubsumed rfl rfl hm hl hc'
  | @mutLoanDeadLeft Γ Α v₀ v₁ α τ₀ τ₁ hs ho hd hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_mutLoan
      have hc' : SubtypeTF D Δ Γ Α c' v₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ hσ hle (Value.WellFormed.mutLoan_iff.mp hw).1 c' hlc hce
      exact .mutLoanDeadLeft rfl rfl hd hc'
  | @shrLoanDeadLeft Γ Α v₀ v₁ α τ₀ τ₁ hs ho hd hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_shrLoan
      have hc' : SubtypeTF D Δ Γ Α c' v₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ hσ hle (Value.WellFormed.shrLoan_iff.mp hw).1 c' hlc hce
      exact .shrLoanDeadLeft rfl rfl hd hc'
  | @box Γ Α v₀ v₁ τ₀ τ₁ hs ho hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_box
      have hc' : SubtypeTF D Δ Γ Α c' τ₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ (Value.AllValidLifetimes_box.mp hσ) hle
            (Value.WellFormed.box_iff.mp hw) c' hlc hce
      exact .box rfl rfl hc'
  | @tuple Γ Α v₀ v₁ τs τs₁ hs ho hlen hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨τs', hlen', hls, rfl⟩ := hlow.inv_tuple
      have hσs := Value.AllValidLifetimes_tuple.mp hσ
      refine .tuple rfl rfl (hlen'.symm.trans hlen) fun i hi' => ?_
      have hi₀ : i < τs.length := hlen' ▸ hi'
      by_cases hce : τs'[i] = τs[i]
      · rw [hce]
        exact hi i hi₀
      · exact ih i hi₀ hg hu hΑ (hσs _ (List.getElem_mem _)) hle
          (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem _)) _ (hls i hi₀) hce
  | @bot Γ Α v₀ v₁ τ₀ τ_b hs ho hf hcpt hwf =>
      intro hg hu _ _ hle _ τ' hlow _
      subst hs ho
      have hw₀ : v₀.WellFormed D Δ := hcpt.wf_fwd hD hwf
      exact .bot rfl rfl (hfg Γ Α false v₀ τ' hle hg hu hlow hw₀ hf)
        (hcpt.trans (Compat.ofShape hw₀ (hlow.wellFormed hw₀) hlow.shape_eq.symm)) hwf
  | @mutLoanRightForget Γ Α v₀ v₁ α τ₀ τ₁ hs ho hi hf ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨⟨a, ha, hα⟩, hσc⟩ := Value.AllValidLifetimes_mutLoan.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at ha
      subst ha
      have hαg : α ≠ some g := fun he => hg₀ (he ▸ hα : LftLiveOpt Γ₀ (some g))
      exact .mutLoanRightForget rfl rfl
        (ih (hu.live_kill hg hαg) (hu.kill α) hΑ hσc (hle.trans (Ctx.Le.kill_self Γ α)) hw τ'
          hlow hne)
        (hfg Γ Α true v₀ τ' hle hg hu hlow hw hf)
  | @mutLoanRight Γ Α v₀ v₁ α τ₀ τ₁ hs ho hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      exact .mutLoanRight rfl rfl
        (ih hg hu hΑ (Value.AllValidLifetimes_mutLoan.mp hσ).2 hle hw τ' hlow hne)
  | @shrLoanRight Γ Α v₀ v₁ α τ₀ τ₁ hs ho hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨⟨a, ha, hα⟩, hσc⟩ := Value.AllValidLifetimes_shrLoan.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at ha
      subst ha
      have hΑ' : some g ∉ insert α Α := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun he => hg₀ (he ▸ hα : LftLiveOpt Γ₀ (some g)), hΑ⟩
      exact .shrLoanRight rfl rfl (ih hg hu hΑ' hσc hle hw τ' hlow hne)
  | @cons Γ Α v₀ v₁ T n τs τs' υs υs₁ hs ho hlenτ hcomp hlenυ hυ hwf ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨υs', hlen', hls, rfl⟩ := hlow.inv_cons
      have hσs := Value.AllValidLifetimes_cons.mp hσ
      refine .cons rfl rfl hlenτ hcomp (hlen'.symm.trans hlenυ) (fun k hk' => ?_) hwf
      have hk₀ : k < υs.length := hlen' ▸ hk'
      by_cases hce : υs'[k] = υs[k]
      · rw [hce]
        exact hυ k hk₀
      · exact ih k hk₀ hg hu hΑ (hσs _ (List.getElem_mem _)) hle
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem _)) _ (hls k hk₀) hce
  | @consAdt Γ Α v₀ v₁ T T_d n αs' τs τs' υs τf hs ho hd hlenα hlenτ hcomp hwf hn hex hf
      hlenυ hυ ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨υs', hlen', hls, rfl⟩ := hlow.inv_cons
      obtain ⟨hαs, hτs⟩ := Value.AllValidLifetimes_adt.mp hσ
      have hσf : ∀ τ ∈ τf, τ.AllValidLifetimes Γ₀ := by
        subst hf
        refine fun τ hτ => TypeDecl.fieldTypes_allLive hD hd (fun α hα => ?_) hτs n
          (fun γ hγ => absurd hγ (List.not_mem_nil)) hτ
        exact LftLiveOptV_ofOpt.mp (hαs _ (List.mem_map_of_mem hα))
      refine .consAdt rfl rfl hd hlenα hlenτ hcomp hwf hn hex hf (hlen'.symm.trans hlenυ)
        fun k hk' => ?_
      have hk₀ : k < υs.length := hlen' ▸ hk'
      by_cases hce : υs'[k] = υs[k]
      · rw [hce]
        exact hυ k hk₀
      · exact ih k hk₀ hg hu hΑ (hσf _ (List.getElem_mem _)) hle
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem _)) _ (hls k hk₀) hce
  | @ifThenElse Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hs ho h₀ h₁ ih₀ ih₁ =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c₀, c₁, hl₀, hl₁, rfl⟩ := hlow.inv_ifThenElse
      obtain ⟨hσ₀, hσ₁⟩ := Value.AllValidLifetimes_ifThenElse.mp hσ
      have h₀' : SubtypeTF D Δ Γ Α c₀ τ'₀ := by
        by_cases hce : c₀ = τ₀
        · exact hce ▸ h₀
        · exact ih₀ hg hu hΑ hσ₀ hle (Value.WellFormed.ifThenElse_iff.mp hw).2.1 c₀ hl₀ hce
      have h₁' : SubtypeTF D Δ Γ Α c₁ τ'₁ := by
        by_cases hce : c₁ = τ₁
        · exact hce ▸ h₁
        · exact ih₁ hg hu hΑ hσ₁ hle (Value.WellFormed.ifThenElse_iff.mp hw).2.2 c₁ hl₁ hce
      exact .ifThenElse rfl rfl h₀' h₁'
  | covariant | contravariant | invariant => trivial

/-- **Lowering the current lifetime `g` of borrows of the source of a subtyping**
    (`SubtypeTF.lowerCur` on the trans-free normal form of a well-formed source). -/
theorem Subtype.lowerCur {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime} {L : Value → Value → Prop} {deep : Bool}
    {Γ₀ : LftCtx} (hg₀ : g ∉ Γ₀.live)
    {Γs : LftCtx}
    (hfg : ∀ (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ τ' : Value), Ctx.Le Γs Γ →
      g ∈ Γ.live → Γ.Unconstrained g → Value.LowerCur g L deep τ τ' → τ.WellFormed D Δ →
      Forgettable D Δ Γ Α inside τ → Forgettable D Δ Γ Α inside τ')
    {Γ : LftCtx} {Α : LftSet} {τ σ τ' : Value} (h : Subtype D Δ Γ Α τ σ)
    (hw : τ.WellFormed D Δ) (hg : g ∈ Γ.live) (hu : Γ.Unconstrained g) (hΑ : some g ∉ Α)
    (hσ : σ.AllValidLifetimes Γ₀) (hle : Ctx.Le Γs Γ) (hlow : Value.LowerCur g L deep τ τ') :
    Subtype D Δ Γ Α τ' σ := by
  by_cases hne : τ' = τ
  · exact hne ▸ h
  · exact ((h.toTransFree hD hw).lowerCur hD hg₀ hfg hg hu hΑ hσ hle hw τ' hlow hne).toSubtype

/-! ### Forgettability of a lowered value -/

/-- **Lowering keeps a well-formed value forgettable**, when no lowered borrow is below the
    current of another borrow and every lowered borrow `&∅ mut (τ_p | τ'_c)` has its content
    below its promise in a context `Γs` below the current one (the *live* form, which
    Forgettable-MutableBorrow asks of a borrow whose current lifetime is `∅`). The proof
    inverts forgettability structurally (`Forgettable.forgetHead`). -/
theorem Forgettable.lowerCur {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime}
    {Γs : LftCtx} {τ τ' : Value}
    (hlow : Value.LowerCur g (fun p c => Subtype D Δ Γs ∅ c p) false τ τ')
    (hw : τ.WellFormed D Δ) :
    ∀ {Ξ : LftCtx} {Α : LftSet} {inside : Bool}, Ctx.Le Γs Ξ →
      Forgettable D Δ Ξ Α inside τ → Forgettable D Δ Ξ Α inside τ' := by
  induction hlow with
  | refl he => exact fun _ h => he ▸ h
  | lower he hα ho hL _ ih =>
      intro Ξ Α inside hle h
      subst he hα ho
      obtain ⟨-, -, hcw, -⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨-, hfc⟩ := h.mutBorrow_inv hD hw
      exact .mutBorrow rfl (Subtype.mono hle hL) (ih hcw hle hfc).change_alpha_inside
  | mutBorrow _ _ hd => cases hd
  | mutLoan he ho _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hf, -⟩ := hh
      exact .mutLoan rfl (ih (Value.WellFormed.mutLoan_iff.mp hw).1 hle hf) hside
  | shrLoan he ho _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hf, -⟩ := hh
      exact .shrLoan rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1 hle hf) hside
  | box he ho _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact .box rfl (ih (Value.WellFormed.box_iff.mp hw) hle hh)
  | tuple he ho hlen _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hws := Value.WellFormed.tuple_iff.mp hw
      refine .tuple rfl fun i hi => ?_
      have hi₀ : i < _ := hlen ▸ hi
      exact ih i hi₀ (hws _ (List.getElem_mem hi₀)) hle (hh _ (List.getElem_mem hi₀))
  | @cons τ₀ τ₁ T n τs υs υs' he ho hlen _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hd, hτ, hn, hl, -⟩, hυs⟩ := Value.WellFormed.cons_iff.mp hw
      refine .cons rfl hd hτ hn ?_ fun k hk => ?_
      · rw [← hlen, ← hl]
        simp [TypeDecl.length_fieldTypes, Constructor.types]
      · have hk₀ : k < υs.length := hlen ▸ hk
        exact ih k hk₀ (hυs _ (List.getElem_mem hk₀)) hle (hh _ (List.getElem_mem hk₀))
  | ifThenElse he ho _ _ ih₀ ih₁ =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hw₀ hle hh.1) (ih₁ hw₁ hle hh.2)

/-- **Lowering the current lifetime of borrows BC sees outside any borrow current**, below a
    subtyping whose target does not mention `g`: `Subtype.lowerCur`, its forgettability
    premise discharged by `Forgettable.lowerCur` from the live form of the lowered borrows. -/
theorem Subtype.lowerCur_top {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime}
    {Γ₀ Γ : LftCtx} (hg₀ : g ∉ Γ₀.live) {Α : LftSet} {τ σ τ' : Value}
    (h : Subtype D Δ Γ Α τ σ) (hw : τ.WellFormed D Δ) (hg : g ∈ Γ.live)
    (hu : Γ.Unconstrained g) (hΑ : some g ∉ Α) (hσ : σ.AllValidLifetimes Γ₀)
    (hlow : Value.LowerCur g (fun p c => Subtype D Δ Γ ∅ c p) false τ τ') :
    Subtype D Δ Γ Α τ' σ :=
  h.lowerCur hD hg₀ (fun _ _ _ _ _ hle _ _ hl hw' hf => Forgettable.lowerCur hD hl hw' hle hf)
    hw hg hu hΑ hσ (Ctx.Le.refl Γ) hlow

end BorrowCheck.BC

end
