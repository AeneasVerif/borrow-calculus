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
public import BorrowCheck.BC.Proofs.VariantsPointwise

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
      | dead hdeq hn => cases hdeq; exact absurd hg hn
      | emptyDead hdeq => cases hdeq

/-- Above a live unconstrained lifetime there is only itself. -/
theorem LftLe.of_unconstrained_le {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (hg : g ∈ Γ.live) {γ : Option Lifetime} (h : LftLe Γ (some g) γ) : γ = some g :=
  LftLe.of_unconstrained_le_aux hu hg h rfl

theorem LftCtx.Unconstrained.kill {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (α : Option Lifetime) : (Γ.killOpt α).Unconstrained g := by
  cases α with
  | none => exact hu
  | some a =>
      classical
      intro c hc
      exact hu c (Finset.mem_filter.mp hc).1

theorem LftCtx.Unconstrained.live_kill {Γ : LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (hg : g ∈ Γ.live) {α : Option Lifetime} (hα : α ≠ some g) : g ∈ (Γ.killOpt α).live := by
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
inductive Ty.LowerCur (g : Lifetime) (L : Ty → Ty → Prop) (deep : Bool) :
    Ty → Ty → Prop where
  | refl : ∀ {τ τ' : Ty}, τ = τ' → LowerCur g L deep τ τ'
  | lower : ∀ {τ τ' p c c' : Ty} {α : Option Lifetime},
      τ = .mutBorrow α p c → α = some g →
      τ' = .mutBorrow (none : Option Lifetime) p c' → L p c' → LowerCur g L deep c c' →
      LowerCur g L deep τ τ'
  | mutBorrow : ∀ {τ τ' p c c' : Ty} {α : Option LftVar},
      τ = .mutBorrow α p c → τ' = .mutBorrow α p c' → deep = true → LowerCur g L deep c c' →
      LowerCur g L deep τ τ'
  | mutLoan : ∀ {τ τ' c c' : Ty} {α : Option Lifetime},
      τ = .mutLoan α c → τ' = .mutLoan α c' → LowerCur g L deep c c' → LowerCur g L deep τ τ'
  | shrLoan : ∀ {τ τ' c c' : Ty} {α : Option Lifetime},
      τ = .shrLoan α c → τ' = .shrLoan α c' → LowerCur g L deep c c' → LowerCur g L deep τ τ'
  | box : ∀ {τ τ' c c' : Ty},
      τ = .box c → τ' = .box c' → LowerCur g L deep c c' → LowerCur g L deep τ τ'
  | tuple : ∀ {τ τ' : Ty} {τs τs' : List Ty},
      τ = .tuple τs → τ' = .tuple τs' → (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), LowerCur g L deep τs[i] τs'[i]) → LowerCur g L deep τ τ'
  | cons : ∀ {τ τ' : Ty} {T : String} {n : Nat} {τs υs υs' : List Ty},
      τ = .cons T n τs υs → τ' = .cons T n τs υs' → (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), LowerCur g L deep υs[k] υs'[k]) → LowerCur g L deep τ τ'
  | ifThenElse : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId},
      τ = .ifThenElse s τ₀ τ₁ → τ' = .ifThenElse s τ'₀ τ'₁ → LowerCur g L deep τ₀ τ'₀ →
      LowerCur g L deep τ₁ τ'₁ → LowerCur g L deep τ τ'

/-- The heads `Value.LowerCur` may descend into. -/
def Ty.LowerShape : Ty → Bool
  | .mutBorrow .. | .mutLoan .. | .shrLoan .. | .box .. | .tuple .. | .cons ..
  | .ifThenElse .. => true
  | _ => false

theorem Ty.LowerCur.eq_self {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {τ τ' : Ty} (h : LowerCur g L deep τ τ')
    (hτ : τ.LowerShape = false) : τ' = τ := by
  cases h with
  | refl he => exact he.symm
  | lower he => subst he; simp [Ty.LowerShape] at hτ
  | mutBorrow he => subst he; simp [Ty.LowerShape] at hτ
  | mutLoan he => subst he; simp [Ty.LowerShape] at hτ
  | shrLoan he => subst he; simp [Ty.LowerShape] at hτ
  | box he => subst he; simp [Ty.LowerShape] at hτ
  | tuple he => subst he; simp [Ty.LowerShape] at hτ
  | cons he => subst he; simp [Ty.LowerShape] at hτ
  | ifThenElse he => subst he; simp [Ty.LowerShape] at hτ

private theorem monadLift_inj {α β : Option Lifetime}
    (h : (α >>= fun a => pure (LftVar.free a)) = (β >>= fun a => pure (LftVar.free a))) :
    α = β := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
  exact h

theorem Ty.LowerCur.inv_mutBorrow {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {α : Option Lifetime} {p c τ' : Ty}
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

theorem Ty.LowerCur.inv_mutLoan {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {α : Option Lifetime} {c τ' : Ty} (h : LowerCur g L deep (.mutLoan α c) τ') :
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

theorem Ty.LowerCur.inv_shrLoan {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {α : Option Lifetime} {c τ' : Ty} (h : LowerCur g L deep (.shrLoan α c) τ') :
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

theorem Ty.LowerCur.inv_box {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {c τ' : Ty}
    (h : LowerCur g L deep (.box c) τ') : ∃ c', LowerCur g L deep c c' ∧ τ' = .box c' := by
  cases h with
  | refl he => exact ⟨c, .refl rfl, he.symm⟩
  | box he ho hc =>
      injection he with hc'
      subst hc' ho
      exact ⟨_, hc, rfl⟩
  | lower he | mutBorrow he | mutLoan he | shrLoan he | tuple he | cons he | ifThenElse he =>
      cases he

theorem Ty.LowerCur.inv_tuple {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {τs : List Ty} {τ' : Ty}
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

theorem Ty.LowerCur.inv_cons {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {T : String} {n : Nat} {τs υs : List Ty}
    {τ' : Ty} (h : LowerCur g L deep (.cons T n τs υs) τ') :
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

theorem Ty.LowerCur.inv_ifThenElse {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {s : SymbolicId} {τ₀ τ₁ τ' : Ty}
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
theorem Ty.LowerCur.eq_of_allValid {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {Γ₀ : LftCtx} (hg₀ : g ∉ Γ₀.live)
    {τ τ' : Ty} (h : LowerCur g L deep τ τ') (hv : τ.ValidLifetimes Γ₀) : τ' = τ := by
  induction h with
  | refl he => exact he.symm
  | lower he hα _ _ _ =>
      subst he hα
      exact absurd (LftValidV_free.mp (Ty.ValidLifetimes_mutBorrow.mp hv).1) hg₀
  | mutBorrow he ho _ _ ih =>
      subst he ho
      rw [ih (Ty.ValidLifetimes_mutBorrow.mp hv).2.2]
  | mutLoan he ho _ ih =>
      subst he ho
      rw [ih (Ty.ValidLifetimes_mutLoan.mp hv).2]
  | shrLoan he ho _ ih =>
      subst he ho
      rw [ih (Ty.ValidLifetimes_shrLoan.mp hv).2]
  | box he ho _ ih =>
      subst he ho
      rw [ih (Ty.ValidLifetimes_box.mp hv)]
  | tuple he ho hlen _ ih =>
      subst he ho
      have hv' := Ty.ValidLifetimes_tuple.mp hv
      congr 1
      exact List.ext_getElem hlen.symm fun i _ hi => ih i hi (hv' _ (List.getElem_mem hi))
  | cons he ho hlen _ ih =>
      subst he ho
      have hv' := Ty.ValidLifetimes_cons.mp hv
      congr 1
      exact List.ext_getElem hlen.symm fun k _ hk => ih k hk (hv' _ (List.getElem_mem hk))
  | ifThenElse he ho _ _ ih₀ ih₁ =>
      subst he ho
      obtain ⟨h₀, h₁⟩ := Ty.ValidLifetimes_ifThenElse.mp hv
      rw [ih₀ h₀, ih₁ h₁]

theorem Ty.LowerCur.shape_eq {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {τ τ' : Ty} (h : LowerCur g L deep τ τ') :
    τ'.shape = τ.shape := by
  induction h with
  | refl he => rw [he]
  | lower he _ ho _ _ ih => subst he ho; simp only [Ty.shape, ih]
  | mutBorrow he ho _ _ ih => subst he ho; simp only [Ty.shape, ih]
  | mutLoan he ho _ ih => subst he ho; simp only [Ty.shape, ih]
  | shrLoan he ho _ ih => subst he ho; simp only [Ty.shape, ih]
  | box he ho _ ih => subst he ho; simp only [Ty.shape, ih]
  | tuple he ho hlen _ ih =>
      subst he ho
      simp only [Ty.shape]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map]
      exact ih i (by simpa using h₂)
  | cons he ho => subst he ho; simp only [Ty.shape]
  | ifThenElse he ho _ _ ih => subst he ho; simp only [Ty.shape, ih]

/-- Lowering keeps well-formedness: a lowered current has the shape of the original one. -/
theorem Ty.LowerCur.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {τ τ' : Ty}
    (h : LowerCur g L deep τ τ') (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ := by
  induction h with
  | refl he => exact he ▸ hw
  | lower he _ ho _ hc ih =>
      subst he ho
      obtain ⟨hpc, hp, hcw, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      have hc' := ih hcw
      exact Ty.WellFormed.mutBorrow_iff.mpr
        ⟨hpc.trans (Compat.ofShape hcw hc' hc.shape_eq.symm), hp, hc', trivial⟩
  | mutBorrow he ho _ hc ih =>
      subst he ho
      obtain ⟨hpc, hp, hcw, hα⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      have hc' := ih hcw
      exact Ty.WellFormed.mutBorrow_iff.mpr
        ⟨hpc.trans (Compat.ofShape hcw hc' hc.shape_eq.symm), hp, hc', hα⟩
  | mutLoan he ho _ ih =>
      subst he ho
      obtain ⟨hcw, hα⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      exact Ty.WellFormed.mutLoan_iff.mpr ⟨ih hcw, hα⟩
  | shrLoan he ho _ ih =>
      subst he ho
      obtain ⟨hcw, hα⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      exact Ty.WellFormed.shrLoan_iff.mpr ⟨ih hcw, hα⟩
  | box he ho _ ih =>
      subst he ho
      exact Ty.WellFormed.box_iff.mpr (ih (Ty.WellFormed.box_iff.mp hw))
  | tuple he ho hlen _ ih =>
      subst he ho
      have hws := Ty.WellFormed.tuple_iff.mp hw
      refine Ty.WellFormed.tuple_iff.mpr fun τ hτ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      have hi₀ : i < _ := hlen ▸ hi
      exact ih i hi₀ (hws _ (List.getElem_mem hi₀))
  | @cons τ₀ τ₁ T n τs υs υs' he ho hlen hs ih =>
      subst he ho
      obtain ⟨hτs, ⟨T_d, hd, hτ, hn, hl, hc⟩, hυs⟩ := Ty.WellFormed.cons_iff.mp hw
      have hw' : ∀ k (hk : k < υs.length), (υs'[k]'(hlen ▸ hk)).WellFormed D Δ := fun k hk =>
        ih k hk (hυs _ (List.getElem_mem hk))
      refine Ty.WellFormed.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hτ, hn, hl.trans hlen,
        fun k hk hk' => ?_⟩, fun υ hυ => ?_⟩
      · have hk₀ : k < _ := hlen ▸ hk'
        exact (hc k hk hk₀).trans
          (Compat.ofShape (hυs _ (List.getElem_mem hk₀)) (hw' k hk₀) (hs k hk₀).shape_eq.symm)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact hw' k (hlen ▸ hk)
  | ifThenElse he ho h₀ h₁ ih₀ ih₁ =>
      subst he ho
      obtain ⟨hc, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      have hw₀' := ih₀ hw₀
      have hw₁' := ih₁ hw₁
      exact Ty.WellFormed.ifThenElse_iff.mpr
        ⟨((Compat.ofShape hw₀ hw₀' h₀.shape_eq.symm).symm.trans hc).trans
          (Compat.ofShape hw₁ hw₁' h₁.shape_eq.symm), hw₀', hw₁'⟩

/-! ### Lowering below a subtyping -/

/-- A constructor application below a set of variants containing its constructor stays below it
    after its fields are replaced by fields below that variant (Subtype-Cons-Variants into the
    singleton set, then Subtype-Variants). -/
theorem Subtype.cons_variants_fields {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {T : String} {n : Nat} {τs τs' υs υs' υs₁ : List Ty}
    {V' : List (Option (List Ty))}
    (h : Subtype D Δ Γ Α (.cons T n τs υs) (.variants T τs' V'))
    (hw : (Ty.cons T n τs υs).WellFormed D Δ)
    (hlk : Variants.lookup V' n = some υs₁) (hlen : υs'.length = υs₁.length)
    (hf : ∀ k (hk : k < υs'.length) (hk' : k < υs₁.length), Subtype D Δ Γ Α υs'[k] υs₁[k]) :
    Subtype D Δ Γ Α (.cons T n τs υs') (.variants T τs' V') := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen, hflen, hfcompat⟩, -⟩ :=
    Ty.WellFormedL.variants_iff.mp hw'.toL
  obtain ⟨hτs', -⟩ := Ty.WellFormed.variants_inv hw'
  obtain ⟨hτs, -, -⟩ := Ty.WellFormed.cons_iff.mp hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [Ty.shape, Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  have hn : n < V'.length := by
    by_contra hge
    simp [Variants.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlk
  let W : List (Option (List Ty)) := (V'.map fun _ => none).set n (some υs')
  have hWlen : W.length = V'.length := by simp [W]
  have hWn : Variants.lookup W n = some υs' := Variants.lookup_set_self (by simpa using hn)
  have hWne : ∀ m, m ≠ n → Variants.lookup W m = none := by
    intro m hm
    rw [Variants.lookup_set_ne hm]
    simp only [Variants.lookup, List.getElem?_map]
    cases V'[m]? with
    | none => rfl
    | some _ => rfl
  have h₁ : Subtype D Δ Γ Α (.cons T n τs υs') (.variants T τs W) :=
    .consVariants rfl rfl hd (hWlen.trans hVlen.symm) hWn hWne
  have h₂ : Subtype D Δ Γ Α (.variants T τs W) (.variants T τs' V') := by
    refine .variants rfl rfl hd hlenτ hτlen.symm (fun j hj => ?_) hWlen hVlen.symm
      (fun m hm => ?_) (fun m μs μs' hm => ?_) (fun m μs μs' hm k hk hk' => ?_) rfl
      (fun m μs' hm => ?_) (fun m μs' hm k hk hk' => ?_)
    · refine Compat.ofShape (hτs _ (List.getElem_mem hj))
        (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
      have := congrArg (fun l => l[j]?) hshape
      simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (hlenτ ▸ hj)] using this
    · by_cases hmn : m = n
      · subst hmn
        rw [hlk]
        simp
      · exact absurd (hWne m hmn) hm
    · obtain ⟨hW, hV⟩ := hm
      by_cases hmn : m = n
      · subst hmn
        rw [hWn] at hW
        rw [hlk] at hV
        cases hW
        cases hV
        exact hlen
      · rw [hWne m hmn] at hW
        cases hW
    · obtain ⟨hW, hV⟩ := hm
      by_cases hmn : m = n
      · subst hmn
        rw [hWn] at hW
        rw [hlk] at hV
        cases hW
        cases hV
        exact hf k hk hk'
      · rw [hWne m hmn] at hW
        cases hW
    · exact (hflen m μs' hm.2).symm
    · exact hfcompat m μs' hm.2 k hk hk'
  exact .trans h₁ h₂

/-- **Lowering the current lifetime `g` of borrows of the source of a trans-free subtyping**
    whose target does not mention `g` (its lifetimes are valid in `Γ₀`, where `g` is not
    live), when `g` is live and unconstrained in `Γ` and is not an enclosing target shared
    loan: Subtype-MutableBorrow relates a lowered borrow `&g mut` only to a borrow `&δ mut`
    with `Γ ⊢ g ≥ δ` and `δ ≠ g`, hence `δ` dead. `hfg` keeps the forgettable values of
    Subtype-Bot and Subtype-MutableLoan-RightForget forgettable. -/
theorem SubtypeTF.lowerCur {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {Γ₀ : LftCtx} (hg₀ : g ∉ Γ₀.live)
    {Γs : LftCtx}
    (hfg : ∀ (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ τ' : Ty), Ctx.Le Γs Γ →
      g ∈ Γ.live → Γ.Unconstrained g → Ty.LowerCur g L deep τ τ' → τ.WellFormed D Δ →
      Forgettable D Δ Γ Α inside τ → Forgettable D Δ Γ Α inside τ')
    {Γ : LftCtx} {Α : LftSet} {τ σ : Ty} (h : SubtypeTF D Δ Γ Α τ σ) :
    g ∈ Γ.live → Γ.Unconstrained g → some g ∉ Α → σ.ValidLifetimes Γ₀ → Ctx.Le Γs Γ →
      τ.WellFormed D Δ →
      ∀ τ', Ty.LowerCur g L deep τ τ' → τ' ≠ τ → SubtypeTF D Δ Γ Α τ' σ := by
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
  | resBorrowLeft hs | adt hs | adtStruct _ hs | adtStructAdt _ hs | fnPtr hs =>
      intro _ _ _ _ _ _ τ' hl hne
      subst hs
      exact absurd (hl.eq_self rfl) hne
  | variants hs | variantsAdt hs | variantsStruct hs | variantsCons hs | adtVariants hs =>
      intro _ _ _ _ _ _ τ' hl hne
      subst hs
      exact absurd (hl.eq_self rfl) hne
  | @consVariants Γ Α v₀ v₁ T n τs τs' υs υs₁ V' hs ho hsub hlk hlenυ hυ ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨υs', hlen', hls, rfl⟩ := hlow.inv_cons
      have hσs : ∀ τ ∈ υs₁, τ.ValidLifetimes Γ₀ := fun τ hτ =>
        Ty.ValidLifetimes_variants.mp hσ υs₁ (Variants.lookup_mem hlk) τ hτ
      have hfields : ∀ k (hk' : k < υs'.length), SubtypeTF D Δ Γ Α υs'[k] (υs₁[k]'(by omega)) := by
        intro k hk'
        have hk₀ : k < υs.length := hlen' ▸ hk'
        by_cases hce : υs'[k] = υs[k]
        · rw [hce]
          exact hυ k hk₀
        · exact ih k hk₀ hg hu hΑ (hσs _ (List.getElem_mem _)) hle
            ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem _)) _ (hls k hk₀) hce
      refine .consVariants rfl rfl ?_ hlk (hlen'.symm.trans hlenυ) hfields
      exact hsub.cons_variants_fields hD hw hlk (hlen'.symm.trans hlenυ)
        fun k hk _ => (hfields k hk).toSubtype
  | @mutBorrow Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c hs ho hl hp hc hwf _ ihc =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨hβ, -, hσc⟩ := Ty.ValidLifetimes_mutBorrow.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftValidV_ofOpt] at hβ
      obtain ⟨c', hlc, hτ'⟩ := hlow.inv_mutBorrow
      have hcc : SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) c' τ'_c := by
        by_cases hce : c' = τ_c
        · exact hce ▸ hc
        · exact ihc hg hu (hu.not_mem_filterLe hg hΑ _) hσc hle
            (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 c' hlc hce
      rcases hτ' with rfl | ⟨rfl, rfl⟩
      · exact .mutBorrow rfl rfl hl hp hcc hwf
      · rcases LftLe.of_le_unconstrained hu hl with rfl | hd
        · exact absurd (LftValid_some.mp hβ) hg₀
        · exact .mutBorrow rfl rfl (.deadLe hd) hp
            (hcc.retarget_alpha (hu.alphaRetarget_filterLe hg hΑ _)) hwf
  | @mutLoan Γ Α v₀ v₁ α β τ₀ τ₁ hs ho hl hc ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_mutLoan
      have hc' : SubtypeTF D Δ Γ Α c' τ₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hc
        · exact ih hg hu hΑ (Ty.ValidLifetimes_mutLoan.mp hσ).2 hle
            (Ty.WellFormed.mutLoan_iff.mp hw).1 c' hlc hce
      exact .mutLoan rfl rfl hl hc'
  | @shrLoan Γ Α v₀ v₁ α β τ₀ τ₁ hs ho hl hc ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨hβ, hσc⟩ := Ty.ValidLifetimes_shrLoan.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftValidV_ofOpt] at hβ
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_shrLoan
      have hΑ' : some g ∉ insert β Α := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun he => hg₀ (LftValid_some.mp (he ▸ hβ : LftValid Γ₀ (some g))), hΑ⟩
      have hc' : SubtypeTF D Δ Γ (insert β Α) c' τ₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hc
        · exact ih hg hu hΑ' hσc hle (Ty.WellFormed.shrLoan_iff.mp hw).1 c' hlc hce
      exact .shrLoan rfl rfl hl hc'
  | @resLoanRight Γ Α v₀ v₁ α β τ_p τ_c τ_f ho hd hpc hcf hi hwp hwc ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst ho
      obtain ⟨-, hβ, -, -, hf⟩ := Ty.ValidLifetimes_resLoan.mp hσ
      exact .resLoanRight rfl hd hpc hcf
        (ih hg hu hΑ (Ty.ValidLifetimes_mutLoan.mpr ⟨hβ, hf⟩) hle hw τ' hlow hne) hwp hwc
  | @resBorrowRight Γ Α v₀ v₁ α β τ_p τ_f ho hi hwf ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst ho
      obtain ⟨-, hβ, hp, hf⟩ := Ty.ValidLifetimes_resBorrow.mp hσ
      exact .resBorrowRight rfl
        (ih hg hu hΑ (Ty.ValidLifetimes_mutBorrow.mpr ⟨hβ, hf, hp⟩) hle hw τ' hlow
          hne) hwf
  | @shrLoanSubsumed Γ Α v₀ v₁ α β τ₀ τ₁ hs ho hm hl hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_shrLoan
      have hc' : SubtypeTF D Δ Γ Α c' v₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ hσ hle (Ty.WellFormed.shrLoan_iff.mp hw).1 c' hlc hce
      exact .shrLoanSubsumed rfl rfl hm hl hc'
  | @mutLoanDeadLeft Γ Α v₀ v₁ α τ₀ τ₁ hs ho hd hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_mutLoan
      have hc' : SubtypeTF D Δ Γ Α c' v₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ hσ hle (Ty.WellFormed.mutLoan_iff.mp hw).1 c' hlc hce
      exact .mutLoanDeadLeft rfl rfl hd hc'
  | @shrLoanDeadLeft Γ Α v₀ v₁ α τ₀ τ₁ hs ho hd hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_shrLoan
      have hc' : SubtypeTF D Δ Γ Α c' v₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ hσ hle (Ty.WellFormed.shrLoan_iff.mp hw).1 c' hlc hce
      exact .shrLoanDeadLeft rfl rfl hd hc'
  | @box Γ Α v₀ v₁ τ₀ τ₁ hs ho hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c', hlc, rfl⟩ := hlow.inv_box
      have hc' : SubtypeTF D Δ Γ Α c' τ₁ := by
        by_cases hce : c' = τ₀
        · exact hce ▸ hi
        · exact ih hg hu hΑ (Ty.ValidLifetimes_box.mp hσ) hle
            (Ty.WellFormed.box_iff.mp hw) c' hlc hce
      exact .box rfl rfl hc'
  | @tuple Γ Α v₀ v₁ τs τs₁ hs ho hlen hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨τs', hlen', hls, rfl⟩ := hlow.inv_tuple
      have hσs := Ty.ValidLifetimes_tuple.mp hσ
      refine .tuple rfl rfl (hlen'.symm.trans hlen) fun i hi' => ?_
      have hi₀ : i < τs.length := hlen' ▸ hi'
      by_cases hce : τs'[i] = τs[i]
      · rw [hce]
        exact hi i hi₀
      · exact ih i hi₀ hg hu hΑ (hσs _ (List.getElem_mem _)) hle
          (Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem _)) _ (hls i hi₀) hce
  | @bot Γ Α v₀ v₁ τ₀ τ_b hs ho hf hcpt hwf =>
      intro hg hu _ _ hle _ τ' hlow _
      subst hs ho
      have hw₀ : v₀.WellFormed D Δ := hcpt.wf_fwd hD hwf
      exact .bot rfl rfl (hfg Γ Α false v₀ τ' hle hg hu hlow hw₀ hf)
        (hcpt.trans (Compat.ofShape hw₀ (hlow.wellFormed hw₀) hlow.shape_eq.symm)) hwf
  | @mutBorrowDeadRight Γ Α v₀ v₁ α τ_p τ_c ho hd hf hpc hc =>
      intro hg hu _ _ hle hw τ' hlow _
      subst ho
      exact .mutBorrowDeadRight rfl hd (hfg Γ Α false v₀ τ' hle hg hu hlow hw hf) hpc
        ((Compat.ofShape (hlow.wellFormed hw) hw hlow.shape_eq).trans hc)
  | @shrBorrowDeadRight Γ Α v₀ v₁ α τ₁ ho hd hf hc =>
      intro hg hu _ _ hle hw τ' hlow _
      subst ho
      exact .shrBorrowDeadRight rfl hd (hfg Γ Α false v₀ τ' hle hg hu hlow hw hf)
        ((Compat.ofShape (hlow.wellFormed hw) hw hlow.shape_eq).trans hc)
  | @mutLoanRightForget Γ Α v₀ v₁ α τ₀ τ₁ hs ho hi hf ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨hα, hσc⟩ := Ty.ValidLifetimes_mutLoan.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftValidV_ofOpt] at hα
      have hαg : α ≠ some g := fun he => hg₀ (LftValid_some.mp (he ▸ hα : LftValid Γ₀ (some g)))
      exact .mutLoanRightForget rfl rfl
        (ih (hu.live_kill hg hαg) (hu.kill α) hΑ hσc (hle.trans (Ctx.Le.kill_self Γ α)) hw τ'
          hlow hne)
        (hfg Γ Α true v₀ τ' hle hg hu hlow hw hf)
  | @mutLoanRight Γ Α v₀ v₁ α τ₀ τ₁ hs ho hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      exact .mutLoanRight rfl rfl
        (ih hg hu hΑ (Ty.ValidLifetimes_mutLoan.mp hσ).2 hle hw τ' hlow hne)
  | @shrLoanRight Γ Α v₀ v₁ α τ₀ τ₁ hs ho hi ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨hα, hσc⟩ := Ty.ValidLifetimes_shrLoan.mp hσ
      rw [LftVar.monadLift_eq_ofOpt, LftValidV_ofOpt] at hα
      have hΑ' : some g ∉ insert α Α := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun he => hg₀ (LftValid_some.mp (he ▸ hα : LftValid Γ₀ (some g))), hΑ⟩
      exact .shrLoanRight rfl rfl (ih hg hu hΑ' hσc hle hw τ' hlow hne)
  | @cons Γ Α v₀ v₁ T n τs τs' υs υs₁ hs ho hlenτ hcomp hlenυ hυ hwf ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨υs', hlen', hls, rfl⟩ := hlow.inv_cons
      have hσs := Ty.ValidLifetimes_cons.mp hσ
      refine .cons rfl rfl hlenτ hcomp (hlen'.symm.trans hlenυ) (fun k hk' => ?_) hwf
      have hk₀ : k < υs.length := hlen' ▸ hk'
      by_cases hce : υs'[k] = υs[k]
      · rw [hce]
        exact hυ k hk₀
      · exact ih k hk₀ hg hu hΑ (hσs _ (List.getElem_mem _)) hle
          ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem _)) _ (hls k hk₀) hce
  | @consAdt Γ Α v₀ v₁ T T_d n αs' τs τs' υs τf harity hs ho hd hlenα hlenτ hcomp hwf hn hex hf
      hlenυ hυ ih =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨υs', hlen', hls, rfl⟩ := hlow.inv_cons
      obtain ⟨hαs, hτs⟩ := Ty.ValidLifetimes_adt.mp hσ
      have hσf : ∀ τ ∈ τf, τ.ValidLifetimes Γ₀ := by
        subst hf
        refine fun τ hτ => TypeDecl.fieldTypes_allLive (fun α hα => ?_) hτs n hτ
        exact LftValidV_ofOpt.mp (hαs _ (List.mem_map_of_mem hα))
      refine .consAdt harity rfl rfl hd hlenα hlenτ hcomp hwf hn hex hf (hlen'.symm.trans hlenυ)
        fun k hk' => ?_
      have hk₀ : k < υs.length := hlen' ▸ hk'
      by_cases hce : υs'[k] = υs[k]
      · rw [hce]
        exact hυ k hk₀
      · exact ih k hk₀ hg hu hΑ (hσf _ (List.getElem_mem _)) hle
          ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem _)) _ (hls k hk₀) hce
  | @ifThenElse Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hs ho h₀ h₁ ih₀ ih₁ =>
      intro hg hu hΑ hσ hle hw τ' hlow hne
      subst hs ho
      obtain ⟨c₀, c₁, hl₀, hl₁, rfl⟩ := hlow.inv_ifThenElse
      obtain ⟨hσ₀, hσ₁⟩ := Ty.ValidLifetimes_ifThenElse.mp hσ
      have h₀' : SubtypeTF D Δ Γ Α c₀ τ'₀ := by
        by_cases hce : c₀ = τ₀
        · exact hce ▸ h₀
        · exact ih₀ hg hu hΑ hσ₀ hle (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 c₀ hl₀ hce
      have h₁' : SubtypeTF D Δ Γ Α c₁ τ'₁ := by
        by_cases hce : c₁ = τ₁
        · exact hce ▸ h₁
        · exact ih₁ hg hu hΑ hσ₁ hle (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 c₁ hl₁ hce
      exact .ifThenElse rfl rfl h₀' h₁'
  | covariant | contravariant | invariant => trivial

/-- **Lowering the current lifetime `g` of borrows of the source of a subtyping**
    (`SubtypeTF.lowerCur` on the trans-free normal form of a well-formed source). -/
theorem Subtype.lowerCur {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime} {L : Ty → Ty → Prop} {deep : Bool}
    {Γ₀ : LftCtx} (hg₀ : g ∉ Γ₀.live)
    {Γs : LftCtx}
    (hfg : ∀ (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ τ' : Ty), Ctx.Le Γs Γ →
      g ∈ Γ.live → Γ.Unconstrained g → Ty.LowerCur g L deep τ τ' → τ.WellFormed D Δ →
      Forgettable D Δ Γ Α inside τ → Forgettable D Δ Γ Α inside τ')
    {Γ : LftCtx} {Α : LftSet} {τ σ τ' : Ty} (h : Subtype D Δ Γ Α τ σ)
    (hw : τ.WellFormed D Δ) (hg : g ∈ Γ.live) (hu : Γ.Unconstrained g) (hΑ : some g ∉ Α)
    (hσ : σ.ValidLifetimes Γ₀) (hle : Ctx.Le Γs Γ) (hlow : Ty.LowerCur g L deep τ τ') :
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
    {Γs : LftCtx} {τ τ' : Ty}
    (hlow : Ty.LowerCur g (fun p c => Subtype D Δ Γs ∅ c p) false τ τ')
    (hw : τ.WellFormed D Δ) :
    ∀ {Ξ : LftCtx} {Α : LftSet} {inside : Bool}, Ctx.Le Γs Ξ →
      Forgettable D Δ Ξ Α inside τ → Forgettable D Δ Ξ Α inside τ' := by
  induction hlow with
  | refl he => exact fun _ h => he ▸ h
  | lower he hα ho hL _ ih =>
      intro Ξ Α inside hle h
      subst he hα ho
      obtain ⟨-, -, hcw, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨-, hfc⟩ := h.mutBorrow_inv hD hw
      exact .mutBorrow rfl (Subtype.mono hle hL) (ih hcw hle hfc).change_alpha_inside
  | mutBorrow _ _ hd => cases hd
  | mutLoan he ho _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hf, -⟩ := hh
      exact .mutLoan rfl (ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hle hf) hside
  | shrLoan he ho _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hf, -⟩ := hh
      exact .shrLoanOld rfl (ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hle hf) hside
  | box he ho _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact .box rfl (ih (Ty.WellFormed.box_iff.mp hw) hle hh)
  | tuple he ho hlen _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hws := Ty.WellFormed.tuple_iff.mp hw
      refine .tuple rfl fun i hi => ?_
      have hi₀ : i < _ := hlen ▸ hi
      exact ih i hi₀ (hws _ (List.getElem_mem hi₀)) hle (hh _ (List.getElem_mem hi₀))
  | @cons τ₀ τ₁ T n τs υs υs' he ho hlen _ ih =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hd, hτ, hn, hl, -⟩, hυs⟩ := Ty.WellFormed.cons_iff.mp hw
      refine .cons rfl hd hτ hn ?_ fun k hk => ?_
      · rw [← hlen, ← hl]
        simp [TypeDecl.length_fieldTypes]
      · have hk₀ : k < υs.length := hlen ▸ hk
        exact ih k hk₀ (hυs _ (List.getElem_mem hk₀)) hle (hh _ (List.getElem_mem hk₀))
  | ifThenElse he ho _ _ ih₀ ih₁ =>
      intro Ξ Α inside hle h
      subst he ho
      have hh := h.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hw₀ hle hh.1) (ih₁ hw₁ hle hh.2)

/-- **Lowering the current lifetime of borrows BC sees outside any borrow current**, below a
    subtyping whose target does not mention `g`: `Subtype.lowerCur`, its forgettability
    premise discharged by `Forgettable.lowerCur` from the live form of the lowered borrows. -/
theorem Subtype.lowerCur_top {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {g : Lifetime}
    {Γ₀ Γ : LftCtx} (hg₀ : g ∉ Γ₀.live) {Α : LftSet} {τ σ τ' : Ty}
    (h : Subtype D Δ Γ Α τ σ) (hw : τ.WellFormed D Δ) (hg : g ∈ Γ.live)
    (hu : Γ.Unconstrained g) (hΑ : some g ∉ Α) (hσ : σ.ValidLifetimes Γ₀)
    (hlow : Ty.LowerCur g (fun p c => Subtype D Δ Γ ∅ c p) false τ τ') :
    Subtype D Δ Γ Α τ' σ :=
  h.lowerCur hD hg₀ (fun _ _ _ _ _ hle _ _ hl hw' hf => Forgettable.lowerCur hD hl hw' hle hf)
    hw hg hu hΑ hσ (Ctx.Le.refl Γ) hlow

end BorrowCheck.BC

end
