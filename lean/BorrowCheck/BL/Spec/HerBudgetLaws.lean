module

public import BorrowCheck.BL.Spec.HerBudget
public import BorrowCheck.BL.Spec.HerLift

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The rule lemmas of the budgeted judgements at `LeHf`: heads as the flat ones over the base order `LeHf`, dues
    positional, frozen halves by the table of `frozen-mode-on-paper.md` §3.2. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

/-- No due at any world. -/
def Share.NoDue (σ : Share A K B) : Prop := ∀ d o, ¬ σ.Due d o

/-- A leaf code: a value, an absurd variant or a function node. -/
def Share.Leafy (τ : Share A K B) : Prop :=
  (∃ k, τ = .val k) ∨ (∃ t, τ = .variant t []) ∨ (∃ n as b, τ = .fn n as b)

section Leaf
variable {w : W} {σ τ : Share A K B}

theorem Share.NoDue.payN {R : Share A K B → Share A K B → Prop} {d : A → Bool} {n : Nat} (h : σ.NoDue) :
    PayN R d n σ := fun o ho => absurd (Share.DueN.toDue ho) (h _ _)

theorem Share.NoDue.fundedH (h : σ.NoDue) : σ.FundedH w :=
  fun _ _ _ _ _ _ hm => absurd (Share.DueP.due hm) (h _ _)

theorem Share.NoDue.droppableH (h : σ.NoDue) (hd : σ.Droppable w) : σ.DroppableH w :=
  Share.droppableH_iff.2 fun v hv => ⟨complete_of_le (le_mono hd hv) Share.complete_empty, h.fundedH v hv⟩

theorem Share.Leafy.noDue (h : σ.Leafy) : σ.NoDue := by
  intro d o hd
  rcases h with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨n, as, b, rfl⟩ <;> cases hd <;> simp_all

theorem editFreeCl_leafy : EditFreeCl (W := W) (fun (_ : W) (τ : Share A K B) => τ.Leafy) := by
  rintro w τ (⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨n, as, b, rfl⟩) v hv <;>
    simp [Head.IsEdit, Head.Comp, Share.hd, Share.hdR]

theorem leHf_of_le_leafy (h : w ⊩ σ ≤ τ) (hσ : σ.Leafy) (hτ : τ.Leafy) : w ⊩ σ ≤ₕ τ :=
  leHf_of_le_of_fundedH _ editFreeCl_leafy h hσ.noDue.fundedH hτ

theorem leHf_read {T T' : Share A K B} {a b : A} {L : Layout B} (h : w ⊩ T ≤ʳ T')
    (hab : ∀ v, w ≤ v → dead v a → dead v b) :
    w ⊩ .life (.read T) a (.none L) ≤ₕ .life (.read T') b (.none L) := by
  refine leHf_iff.2 ⟨fun v hv => ⟨?_, ?_⟩, fun v hv π k C P hm => ?_⟩
  · cases hb : dead v b
    · have ha : dead v a = false := by
        cases ha : dead v a
        · rfl
        · simpa [hb] using hab v hv ha
      rw [Share.hd_alive ha, Share.hd_alive hb]
      exact (Head.match_read' rfl).2 ⟨T, rfl, leR_mono h hv⟩
    · rw [Share.hd_dead hb, show (Share.none L : Share A K B).hd (dead v) = .none L by simp [Share.hd],
        Head.match_none, Share.layout_hd]; rfl
  · rw [Share.hdR_life (by simp), Share.hdR_life (by simp)]
    cases hb : dead v b
    · have ha : dead v a = false := by
        cases ha : dead v a
        · rfl
        · simpa [hb] using hab v hv ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head]
      exact .inr ⟨rfl, leR_mono h hv⟩
    · simp only [↓reduceIte]
      exact .inl ⟨by simp [Share.hdR, Head.hollow], by split_ifs <;> simp [Share.hdR, Head.layout]⟩
  · change Share.DueP _ _ _ at hm
    cases hm with | cont hm => cases hm

end Leaf

end BorrowCheck.BL

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Laws
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G GF : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem upS_of_GH {v : W} {x y : Sh A} (g : G v x y) (s : HeadSO LeHf (CandH D G) v x y) :
    UpSO LeHf (CandH D G) v x y := ⟨uptoH_of_G le_rfl g, s.summ le_rfl⟩

theorem upF_prem (hmonoF : ∀ w v x y, w ≤ v → GF w x y → GF v x y) {w : W} {x y : Sh A} (r : w ⊩ x ≤ʳ y)
    (f : GF w x y ∧ FrH D G GF n w x y) : ∀ v, w ≤ v → UpF D G GF v x y :=
  fun v hv => upF_of_GF (leR_mono r hv) (hmonoF _ _ _ _ hv f.1)

theorem ArgsH.future {ι : Interp A} {w v : W} (h : ArgsH W A D G n Δ ι w) (hv : w ≤ v) : ArgsH W A D G n Δ ι v :=
  ⟨fun a ha => ⟨.future (h.1 a ha).1 hv, fun u hu => (h.1 a ha).2 u (hv.trans hu)⟩, h.2⟩

/-- Rules whose conclusion is in the owner's order at every later world. -/
theorem subGH_of_leHf {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty}
    (hle : ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w → ∀ v, w ≤ v →
      v ⊩ shareIn ι τ ≤ₕ shareIn ι τ')
    (hin : InGH W A D G n Δ Γ Α τ τ') (hinF : InFH W A D G GF n Δ Γ Α τ τ') : SubGH W A D G GF n Δ Γ Α τ τ' :=
  fun ι w ha hm =>
    ⟨leHf_leR (hle ι w ha hm w le_rfl), fun k _ v hv => ((leHf_iff.1 (hle ι w ha hm w le_rfl)).2.paysN hv k).mono_rel
      fun _ _ g => .single (.inr g), ⟨hinF ι w ha hm, frH_of_leHf (hle ι w ha hm w le_rfl)⟩,
      fun v hv hΑ => ⟨hin ι w ha hm v hv hΑ, headSO_leHf (hle ι w ha hm v hv)⟩⟩

theorem subGH_refl {Γ : LftCtx} {Α : LftSet} {τ : Ty} (hin : InGH W A D G n Δ Γ Α τ τ)
    (hinF : InFH W A D G GF n Δ Γ Α τ τ) : SubGH W A D G GF n Δ Γ Α τ τ :=
  subGH_of_leHf (fun _ _ _ _ _ _ => leHf_refl _ _) hin hinF

theorem subGH_trans {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ τ₂ : Ty} (h₁ : SubGH W A D G GF n Δ Γ Α τ₀ τ₁)
    (h₂ : SubGH W A D G GF n Δ Γ Α τ₁ τ₂) (hin : InGH W A D G n Δ Γ Α τ₀ τ₂) (hinF : InFH W A D G GF n Δ Γ Α τ₀ τ₂) :
    SubGH W A D G GF n Δ Γ Α τ₀ τ₂ := by
  intro ι w ha hm
  obtain ⟨r₁, s₁, f₁, h₁⟩ := h₁ ι w ha hm
  obtain ⟨r₂, s₂, f₂, h₂⟩ := h₂ ι w ha hm
  exact ⟨leR_trans r₁ r₂, fun k hk v hv => (s₁ k hk v hv).trans (fun _ _ _ => uptoH_trans) (s₂ k hk v hv),
    ⟨hinF ι w ha hm, frH_trans f₁.2 f₂.2⟩, fun v hv hΑ => ⟨hin ι w ha hm v hv hΑ, (h₁ v hv hΑ).2.trans (h₂ v hv hΑ).2⟩⟩

variable (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) (hmonoF : ∀ w v x y, w ≤ v → GF w x y → GF v x y)

include hmono hmonoF in
theorem subGH_box {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : SubGH W A D G GF n Δ Γ Α τ τ')
    (hin : InGH W A D G n Δ Γ Α (.box τ) (.box τ')) (hinF : InFH W A D G GF n Δ Γ Α (.box τ) (.box τ')) :
    SubGH W A D G GF n Δ Γ Α (.box τ) (.box τ') := by
  intro ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have e := shapeOf_of_leR r
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_box, e] at hin' hinF' ⊢
  refine ⟨leR_ptr r (.inl (pinOf_shareIn ι τ')), fun k hk v hv => paysN_ptr (s k hk v hv),
    ⟨hinF', stepF_ptr (upF_prem hmonoF r f) (.inl (pinOf_shareIn ι τ'))⟩, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  obtain ⟨g, st⟩ := h v hv hΑ
  exact headS_ptr (headSInH_of hmono g st) (.inl (pinOf_shareIn ι τ'))

include hmono hmonoF in
theorem subGH_tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {τs τs' : List Ty}, v₀ = .tuple τs → v₁ = .tuple τs' → (hlen : τs.length = τs'.length) →
    (∀ i (hi : i < τs.length), SubGH W A D G GF n Δ Γ Α τs[i] τs'[i]) → InGH W A D G n Δ Γ Α v₀ v₁ →
    InFH W A D G GF n Δ Γ Α v₀ v₁ → SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  rintro Γ Α v₀ v₁ τs τs' rfl rfl hlen h hin hinF ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_tuple] at hin' hinF' ⊢
  have hl : (τs.map (shareIn ι)).length = (τs'.map (shareIn ι)).length := by simpa using hlen
  refine ⟨leR_tuple (forall₂_of_getElem hl fun i h₁ _ => by simpa using (h i (by simpa using h₁) ι w ha hm).1),
    fun k hk v hv => paysN_tuple (forall₂_of_getElem hl fun i h₁ _ => by
      simpa using (h i (by simpa using h₁) ι w ha hm).2.1 k hk v hv),
    ⟨hinF', stepF_tuple (forall₂_of_getElem hl fun i h₁ _ => by
      simpa using upF_prem hmonoF (h i (by simpa using h₁) ι w ha hm).1 (h i (by simpa using h₁) ι w ha hm).2.2.1)⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_tuple (forall₂_of_getElem hl fun i h₁ _ => ?_)⟩⟩
  obtain ⟨g, st⟩ := (h i (by simpa using h₁) ι w ha hm).2.2.2 v hv hΑ
  simpa using headSInH_of hmono g st

include hmono in
theorem subGH_mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {α β : Option Lifetime} {τ τ' : Ty}, v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' → LftLe Γ α β →
    SubGH W A D G GF n Δ Γ Α τ τ' → InGH W A D G n Δ Γ Α v₀ v₁ → InFH W A D G GF n Δ Γ Α v₀ v₁ →
    SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  rintro Γ Α v₀ v₁ α β τ τ' rfl rfl hαβ h hin hinF ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do] at hin' hinF' ⊢
  refine ⟨leR_loan r fun v hv hb => hm.le hαβ v hv hb, fun k hk v hv => paysN_loan (fun _ _ e => by cases e)
    (s k hk v hv), ⟨hinF', stepF_loan (fun v hv hb => hm.le hαβ v hv hb) (layout_eq_of_leR r) f.2⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  obtain ⟨g, st⟩ := h v hv hΑ
  exact headS_loan (headSInH_of hmono g st) fun u hu hb => hm.le hαβ u (hv.trans hu) hb

theorem subGH_mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty},
    v₀ = .mutLoan α τ → LftDead Γ α → SubGH W A D G GF n Δ Γ Α τ τ' → InGH W A D G n Δ Γ Α v₀ τ' →
    InFH W A D G GF n Δ Γ Α v₀ τ' → SubGH W A D G GF n Δ Γ Α v₀ τ' := by
  rintro Γ Α v₀ α τ τ' rfl hd h hin hinF ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  have hα := hm.dead hd
  simp only [shareIn_mutLoan, toFree?_do] at hin' hinF' hα ⊢
  exact ⟨leR_trans (life_dead_leR hα) r, fun k hk v hv => paysN_cont_left (fun _ _ e => by cases e) (s k hk v hv),
    ⟨hinF', stepF_life_dead_left hα f.2⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_loan_dead_left (Worlds.dead_mono hv hα) (h v hv hΑ).2⟩⟩

theorem subGH_mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty},
    v₁ = .mutLoan α τ' → SubGH W A D G GF n Δ Γ Α τ τ' → InGH W A D G n Δ Γ Α τ v₁ →
    InFH W A D G GF n Δ Γ Α τ v₁ → SubGH W A D G GF n Δ Γ Α τ v₁ := by
  rintro Γ Α v₁ α τ τ' rfl h hin hinF ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do] at hin' hinF' ⊢
  exact ⟨leR_loan_right (fun v hv _ => leR_mono r hv) (layout_eq_of_leR r), fun k hk v hv => paysN_cont_right
    (s k hk v hv), ⟨hinF', stepF_loan_right (layout_eq_of_leR r) fun v hv _ => f.2.future hv⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_loan_right (h v hv hΑ).2⟩⟩

include hmono hmonoF in
/-- `Subtype-MutableBorrow`: the frozen pointee carries the link — the promise from the premise at `∅`, the content
    from the premise at `filterLe Γ α Α` where the witness's key has ended. -/
theorem subGH_mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty}, v₀ = .mutBorrow α τ_p τ_c →
    v₁ = .mutBorrow β τ'_p τ'_c → LftGe Γ α β → SubGH W A D G GF n Δ Γ ∅ τ'_p τ_p →
    SubGH W A D G GF n Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c → InGH W A D G n Δ Γ Α v₀ v₁ →
    InFH W A D G GF n Δ Γ Α v₀ v₁ → SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  rintro Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c rfl rfl hl hp hc hin hinF ι w ha hm
  obtain ⟨pr, psim, -, ps⟩ := hp ι w ha hm
  obtain ⟨cr, csim, cf, cs⟩ := hc ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  have ep := shapeOf_of_leR pr
  have ec := shapeOf_of_leR cr
  simp only [shareIn_mutBorrow, toFree?_do, Interp.layoutOf, ep, ec] at hin' hinF' ⊢
  have hab : ∀ v, w ≤ v → dead v (ι.lft α) → dead v (ι.lft β) := fun v hv => hm.le hl v hv
  have hcd : ∀ v, w ≤ v → dead v (ι.lft α) → ∀ γ ∈ LftSet.filterLe Γ α Α, dead v (ι.lft γ) :=
    fun v hv hd γ hγ => hm.le (LftSet.le_of_mem_filterLe hγ) v hv hd
  have pR := leR_edit_none (L := Layout.ofShape (ι.shapeOf τ'_c)) cr (layout_eq_of_leR pr).symm hab
  refine ⟨leR_ptr pR (.inl rfl),
    fun k hk v hv => paysN_ptr (paysN_edit (csim k hk v hv) (fun hd => uptoH_of_G le_rfl (cs v hv (hcd v hv hd)).1)
      (fun _ => uptoH_of_G le_rfl (ps v hv (by simp)).1) (PaysN.refl fun _ => uptoH_refl) (hab v hv) id
      (fun _ h => by simp at h)),
    ⟨hinF', stepF_ptr (fun v hv => upF_of_candF (leR_mono pR hv)
      (Fc.edit (fun u hu => hab u (hv.trans hu)) (Fc.base (.inl (hmonoF _ _ _ _ hv cf.1)))
        (layout_eq_of_leR pr).symm (fun u hu => upS_of_GH (ps u (hv.trans hu) (by simp)).1 (ps u (hv.trans hu) (by simp)).2)
        (fun u hu hd => upS_of_GH (cs u (hv.trans hu) (hcd u (hv.trans hu) hd)).1 (cs u (hv.trans hu) (hcd u (hv.trans hu) hd)).2)
        Fc.eq (fun _ _ _ _ _ _ _ _ hm => by simp at hm))) (.inl rfl)⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  have hcΑ : ∀ u, v ≤ u → ∀ γ ∈ LftSet.filterLe Γ α Α, dead u (ι.lft γ) :=
    fun u hu => dead_filterLe hm (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)
  refine headS_ptr ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (Cg.edit (fun u' hu' => hab u' (hv.trans (hu.trans hu')))
    (.base (candLeafH_of_headS (cs u (hv.trans hu) (hcΑ u hu)).1 (cs u (hv.trans hu) (hcΑ u hu)).2))
    (.base (candLeafH_of_headS (ps u (hv.trans hu) (by simp)).1 (ps u (hv.trans hu) (by simp)).2)))⟩), ?_⟩
  obtain ⟨gc, sc⟩ := cs v hv (hcΑ v le_rfl)
  obtain ⟨gp, sp⟩ := ps v hv (by simp)
  exact headS_edit (headSInH_of hmono gc sc) (headSInH_of hmono gp sp) HeadSInO.refl rfl
    fun u hu => hab u (hv.trans hu)

end Laws

section Laws2
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G GF : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem symLeaf_leafy (c : Literal.Val) (l : Literal.Ty) : (symLeaf c l : Sh A).Leafy := by
  unfold symLeaf; split
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)

theorem hollow_ptr_dead {π : Access A BCLeaf Shape} {t : Shape} {a : A} {L : Layout Shape} {d : A → Bool}
    (hk : Leaf.isRef (K := BCLeaf) t = true) (ha : d a = true) : (Share.ptr t (.life π a (.none L)) : Sh A).hollow d := by
  cases π <;> simp [Share.hollow, hk, ha, Share.pinOf]

theorem subGH_literalValue {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {lit : Literal.Val} (e₀ : v₀ = .lit (.val lit))
    (e₁ : v₁ = lit.toType) (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) :
    SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGH_of_leHf (fun ι w _ _ v _ => ?_) hin hinF
  have := leHf_of_le_leafy (val_le_val_iff.2 (.inr ⟨lit, rfl, rfl⟩) :
    v ⊩ (Share.val (.lit (Literal.Ty.val lit)) : Share A BCLeaf Shape) ≤ .val (.lit lit.ty)) (.inl ⟨_, rfl⟩)
    (.inl ⟨_, rfl⟩)
  simpa [Literal.Val.toType] using this

theorem subGH_symbolicElim {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {s : SymbolicId} {l : Literal.Ty}
    (e₀ : v₀ = .symbolic s l) (e₁ : v₁ = .lit l) (hin : InGH W A D G n Δ Γ Α v₀ v₁)
    (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGH_of_leHf (fun ι w _ _ v _ => ?_) hin hinF
  have := leHf_of_le_leafy (symLeaf_le_val (w := v) (ι.sym s l.shape) l) (symLeaf_leafy _ _) (.inl ⟨_, rfl⟩)
  simpa using this

theorem subGH_symbolicSubtype {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {s : SymbolicId} {l l' : Literal.Ty}
    (e₀ : v₀ = .symbolic s l) (e₁ : v₁ = .symbolic s l') (h : SubGH W A D G GF n Δ Γ Α (.lit l) (.lit l'))
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  have hk : ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w →
      LeafLe.le w (BCLeaf.lit l) (.lit l') :=
    fun ι w ha hm => leafLe_of_leR (by simpa using (h ι w ha hm).1)
  have hs : ∀ (ι : Interp A) (w : W), ArgsH W A D G n Δ ι w → Models ι.lft Γ w → l.shape = l'.shape :=
    fun ι w ha hm => by
      have := LeafLe.lay_eq (hk ι w ha hm)
      simpa [Leaf.lay, FromBC.layoutOf, Ty.shape, Layout.ofShape] using this
  refine subGH_of_leHf (fun ι w ha hm v hv => ?_) hin hinF
  simp only [shareIn_symbolic, hs ι w ha hm]
  exact leHf_of_le_leafy (symLeaf_mono _ (LeafLe.mono hv (hk ι w ha hm))) (symLeaf_leafy _ _) (symLeaf_leafy _ _)

theorem subGH_resBorrowActivate {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (e₀ : v₀ = .resBorrow α τ_p β τ_f) (e₁ : v₁ = .mutBorrow β τ_f τ_p) (hd : LftDead Γ α)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGH_of_leHf (fun ι w _ hm v hv => ?_) hin hinF
  simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]
  exact leHf_ptr ((loan_leHf_dead (Worlds.dead_mono hv (hm.dead hd))).2 (leHf_refl _ _))

theorem subGH_resBorrowRight {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (e₀ : v₀ = .mutBorrow β τ_f τ_p) (e₁ : v₁ = .resBorrow α τ_p β τ_f)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGH_of_leHf (fun ι w _ hm v hv => ?_) hin hinF
  simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]
  exact leHf_ptr (leHf_loan_of_leHf (leHf_refl _ _))

theorem subGH_resLoanDeadRight {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (e₀ : v₀ = .mutLoan β τ_f) (e₁ : v₁ = .resLoan α τ_p τ_c β τ_f) (hd : LftDead Γ α) (c : Compat D τ_c τ_f)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGH_of_leHf (fun ι w _ hm v hv => ?_) hin hinF
  rw [shareIn_resLoan c.toShape]
  simp only [shareIn_mutLoan, toFree?_do]
  exact leHf_edit_dead (Worlds.dead_mono hv (hm.dead hd)) (leHf_refl _ _)

theorem subGH_shrBorrow {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
    (e₀ : v₀ = .shrBorrow α τ) (e₁ : v₁ = .shrBorrow β τ') (hl : LftGe Γ α β) (hR : SubR W A Γ τ τ')
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGH_of_leHf (fun ι w ha hm v hv => ?_) hin hinF
  have h' := hR ι w ha.2.2 hm
  have e := shapeOf_of_leR h'
  rw [shareIn_shrBorrow', shareIn_shrBorrow']
  simp only [toFree?_do, Interp.layoutOf, e]
  exact leHf_ptr (leHf_read (leR_mono h' hv) fun u hu => hm.le hl u (hv.trans hu))

theorem subGH_fnPtr [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {τ_fn τ'_fn : Ty}
    (hf : ∃ m C τs τ, τ_fn = .fnPtr m C τs τ) (hf' : ∃ m C τs τ, τ'_fn = .fnPtr m C τs τ)
    (hder : SubtypeM D Δ Γ ∅ .fnptr τ_fn τ'_fn) (hwf : τ_fn.WellFormed D Δ) (hin : InGH W A D G n Δ Γ Α τ_fn τ'_fn)
    (hinF : InFH W A D G GF n Δ Γ Α τ_fn τ'_fn) : SubGH W A D G GF n Δ Γ Α τ_fn τ'_fn := by
  obtain ⟨m, C, τs, τ, rfl⟩ := hf
  obtain ⟨m', C', τs', τ', rfl⟩ := hf'
  refine subGH_of_leHf (fun ι w ha hm v hv => ?_) hin hinF
  have h := fnNode_le hD hder hwf ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ ha.2.1 ha.2.2 hm v hv
  rw [shareIn_fnPtr', shareIn_fnPtr'] at h ⊢
  exact leHf_of_le_leafy h (.inr (.inr ⟨_, _, _, rfl⟩)) (.inr (.inr ⟨_, _, _, rfl⟩))

theorem subGH_bot {Γ : LftCtx} {Α : LftSet} {v₁ τ τ_b : Ty} (e : v₁ = .bot τ_b) (hf : ForgGH W A D G n Δ Γ Α false τ)
    (c : Compat D τ_b τ) (hin : InGH W A D G n Δ Γ Α τ v₁) (hinF : InFH W A D G GF n Δ Γ Α τ v₁) :
    SubGH W A D G GF n Δ Γ Α τ v₁ := by
  subst e
  intro ι w ha hm
  obtain ⟨hp, hc⟩ := hf ι w ha hm
  have hl : (shareIn ι τ).layout = ι.layoutOf τ_b := by rw [layout_shareIn]; exact layoutOf_eq c.toShape.symm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_bot] at hin' hinF' ⊢
  refine ⟨leR_empty hl, fun k hk v hv => paysN_of_payN (PayN.down (hp v hv) hk),
    ⟨hinF', stepF_hollow hl fun _ _ => by simp [Share.hollow]⟩, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  rw [← hl]
  exact headS_empty_of fun u hu => hc rfl u (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)

theorem subGH_resLoanActivate {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .mutLoan β τ_f) (hd : LftDead Γ α) (c : Compat D τ_c τ_f)
    (hb : ForgGH W A D G n Δ Γ ∅ false (.mutBorrow α τ_p τ_c)) (ht : TopGH W A D G n Δ Γ τ_c)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hα := hm.dead hd
  have H := (hb ι w ha hm).1
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_resLoan c.toShape] at hin' hinF' ⊢
  simp only [shareIn_mutLoan, toFree?_do] at hin' hinF' hα ⊢
  simp only [shareIn_mutBorrow, toFree?_do] at H
  have hCP : ∀ v, w ≤ v → UptoO LeHf (CandH D G) v (shareIn ι τ_c) (shareIn ι τ_p) := fun v hv =>
    H v hv _ (.ptr (Share.DueN.mono (.here (Worlds.dead_mono hv hα)) (Nat.zero_le n)))
  have hC : ∀ k, k ≤ n → ∀ v, w ≤ v → PayN (UptoO LeHf (CandH D G) v) (dead v) k (shareIn ι τ_c) :=
    fun k hk v hv o ho => H v hv o (.ptr (.content (Share.DueN.mono ho hk)))
  exact ⟨life_dead_leR hα, fun k hk v hv => paysN_edit_dead (hCP v hv) (uptoH_of_G le_rfl (ht ι w ha hm v hv))
    (hC k hk v hv) (PaysN.refl fun _ => uptoH_refl), ⟨hinF', stepF_life_dead_left hα frH_refl⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_edit_dead (Worlds.dead_mono hv hα) headS_refl⟩⟩

theorem subGH_mutLoanRightForget [Kill W A] {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}
    (e : v₁ = .mutLoan α τ') (h : SubGH W A D G GF n Δ (Γ.killOpt α) Α τ τ') (hf : ForgGH W A D G n Δ Γ Α true τ)
    (hin : InGH W A D G n Δ Γ Α τ v₁) (hinF : InFH W A D G GF n Δ Γ Α τ v₁) : SubGH W A D G GF n Δ Γ Α τ v₁ := by
  subst e
  intro ι w ha hm
  have hl : (shareIn ι τ).layout = (shareIn ι τ').layout := layout_eq_of_leR
    (h ι _ (ha.future Kill.le_kill) (hm.killOpt Kill.le_kill Kill.dead_kill)).1
  have hp := (hf ι w ha hm).1
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do] at hin' hinF' ⊢
  refine ⟨leR_loan_right (fun u hu hu' => (h ι u (ha.future hu) (hm.killOpt hu hu')).1) hl,
    fun k hk v hv => paysN_of_payN (PayN.down (hp v hv) hk),
    ⟨hinF', stepF_loan_right hl fun u hu hd => (h ι u (ha.future hu) (hm.killOpt hu hd)).2.2.1.2⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, fun u hu => ⟨?_, ?_⟩⟩⟩
  · cases hdu : dead u (ι.lft α)
    · rw [Share.hd_alive hdu]
      exact Head.match_none.2 (by rw [Share.layout_hd]; simpa using hl)
    · rw [Share.hd_dead hdu]
      exact ((h ι u (ha.future (hv.trans hu)) (hm.killOpt (hv.trans hu) hdu)).2.2.2 u le_rfl
        fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)).2 u le_rfl |>.1
  · exact leR_iff.1 (leR_loan_right (w := v) (fun u' hu' hu'' =>
      (h ι u' (ha.future (hv.trans hu')) (hm.killOpt (hv.trans hu') hu'')).1) hl) u hu

theorem subGH_mutBorrowDeadRight {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty}
    (e : v₁ = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α) (hf : ForgGH W A D G n Δ Γ Α false τ₀)
    (c : Compat D τ₀ (.mutBorrow α τ_p τ_c)) (hin : InGH W A D G n Δ Γ Α τ₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α τ₀ v₁) :
    SubGH W A D G GF n Δ Γ Α τ₀ v₁ := by
  subst e
  intro ι w ha hm
  have hα := hm.dead hd
  have hl : (shareIn ι τ₀).layout = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c) := by
    rw [layout_shareIn, layoutOf_eq c.toShape]
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
  obtain ⟨fp, fc⟩ := hf ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_mutBorrow, toFree?_do] at hin' hinF' hα ⊢
  exact ⟨leR_ptr_dead rfl hα hl, fun k hk v hv => paysN_of_payN (PayN.down (fp v hv) hk),
    ⟨hinF', stepF_hollow hl fun v hv => hollow_ptr_dead rfl (Worlds.dead_mono hv hα)⟩, fun v hv hΑ => ⟨hin' v hv hΑ,
    headS_ptr_of_dead rfl (Worlds.dead_mono hv hα) (fun u hu => fc rfl u (hv.trans hu)
      fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hl⟩⟩

theorem subGH_shrBorrowDeadRight {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty}
    (e : v₁ = .shrBorrow α τ) (hd : LftDead Γ α) (hf : ForgGH W A D G n Δ Γ Α false τ₀)
    (c : Compat D τ₀ (.shrBorrow α τ)) (hin : InGH W A D G n Δ Γ Α τ₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α τ₀ v₁) :
    SubGH W A D G GF n Δ Γ Α τ₀ v₁ := by
  subst e
  intro ι w ha hm
  have hα := hm.dead hd
  have hl : (shareIn ι τ₀).layout = .ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ) := by
    rw [layout_shareIn, layoutOf_eq c.toShape]
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
  obtain ⟨fp, fc⟩ := hf ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_shrBorrow'] at hin' hinF' ⊢
  simp only [toFree?_do] at hin' hinF' hα ⊢
  exact ⟨leR_ptr_dead rfl hα hl, fun k hk v hv => paysN_of_payN (PayN.down (fp v hv) hk),
    ⟨hinF', stepF_hollow hl fun v hv => hollow_ptr_dead rfl (Worlds.dead_mono hv hα)⟩, fun v hv hΑ => ⟨hin' v hv hΑ,
    headS_ptr_of_dead rfl (Worlds.dead_mono hv hα) (fun u hu => fc rfl u (hv.trans hu)
      fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hl⟩⟩

theorem subGH_shrLoan {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
    (e₀ : v₀ = .shrLoan α τ) (e₁ : v₁ = .shrLoan β τ') (hl : LftLe Γ α β)
    (h : SubGH W A D G GF n Δ Γ (Α ∪ {β}) τ τ') (hin : InGH W A D G n Δ Γ Α v₀ v₁)
    (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_shrLoan', shareIn_shrLoan'] at hin' hinF' ⊢
  simp only [toFree?_do] at hin' hinF' ⊢
  exact ⟨leR_trans show_leR (leR_trans r leR_show), fun k hk v hv => paysN_loan (fun _ _ e => by cases e)
    (s k hk v hv), ⟨hinF', stepF_showL (stepF_showR f.2)⟩, fun v hv hΑ => ⟨hin' v hv hΑ,
    headS_show (leR_mono r hv) (fun u hu hb => (h u (hv.trans hu)
      (dead_union (fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hb)).2) fun u hu => hm.le hl u (hv.trans hu)⟩⟩

theorem subGH_shrLoanRight {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}
    (e : v₁ = .shrLoan α τ') (h : SubGH W A D G GF n Δ Γ (Α ∪ {α}) τ τ') (hin : InGH W A D G n Δ Γ Α τ v₁)
    (hinF : InFH W A D G GF n Δ Γ Α τ v₁) : SubGH W A D G GF n Δ Γ Α τ v₁ := by
  subst e
  intro ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_shrLoan'] at hin' hinF' ⊢
  simp only [toFree?_do] at hin' hinF' ⊢
  exact ⟨leR_trans r leR_show, fun k hk v hv => paysN_cont_right (s k hk v hv), ⟨hinF', stepF_showR f.2⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_show_right (leR_mono r hv) fun u hu hb => (h u (hv.trans hu)
      (dead_union (fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hb)).2⟩⟩

theorem subGH_shrLoanDeadLeft {Γ : LftCtx} {Α : LftSet} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty}
    (e : v₀ = .shrLoan α τ) (hd : LftDead Γ α) (h : SubGH W A D G GF n Δ Γ Α τ τ') (hin : InGH W A D G n Δ Γ Α v₀ τ')
    (hinF : InFH W A D G GF n Δ Γ Α v₀ τ') : SubGH W A D G GF n Δ Γ Α v₀ τ' := by
  subst e
  intro ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  have hα := hm.dead hd
  rw [shareIn_shrLoan'] at hin' hinF' ⊢
  simp only [toFree?_do] at hin' hinF' hα ⊢
  exact ⟨leR_trans show_leR r, fun k hk v hv => paysN_cont_left (fun _ _ e => by cases e) (s k hk v hv),
    ⟨hinF', stepF_showL f.2⟩, fun v hv hΑ => ⟨hin' v hv hΑ, headS_show_dead_left (Worlds.dead_mono hv hα) (h v hv hΑ).2⟩⟩

theorem subGH_shrLoanSubsumed {Γ : LftCtx} {Α : LftSet} {v₀ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
    (e : v₀ = .shrLoan α τ) (hβ : β ∈ Α) (hαβ : LftLe Γ α β) (h : SubGH W A D G GF n Δ Γ Α τ τ')
    (hin : InGH W A D G n Δ Γ Α v₀ τ') (hinF : InFH W A D G GF n Δ Γ Α v₀ τ') : SubGH W A D G GF n Δ Γ Α v₀ τ' := by
  subst e
  intro ι w ha hm
  obtain ⟨r, s, f, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_shrLoan'] at hin' hinF' ⊢
  simp only [toFree?_do] at hin' hinF' ⊢
  exact ⟨leR_trans show_leR r, fun k hk v hv => paysN_cont_left (fun _ _ e => by cases e) (s k hk v hv),
    ⟨hinF', stepF_showL f.2⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_show_dead_left (hm.le hαβ v hv (hΑ β hβ)) (h v hv hΑ).2⟩⟩

end Laws2


section Laws3
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G GF : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem shareIn_adt_leHf_inst [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
    (hz : ∀ C ∈ T_d.constructors, C.exists = []) {w : W} {ι : Interp A} :
    w ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤ₕ .variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs) := by
  have hallz : NomAlt.allZero (Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι))) = true := by
    rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz
  have := nom_leHf_unfold (w := w) (t := Shape.adt T (τs.map ι.shapeOf)) (kc := BCLeaf.args (ι.argSks τs))
    (ats := ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (σs := τs.map (shareIn ι)) hallz
  rwa [unfold_shareIn_adt hd αs τs hz, declAlts_eq hD hd hlen, ← shareIn_adt'] at this

theorem inst_leHf_shareIn_adt [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
    (hz : ∀ C ∈ T_d.constructors, C.exists = []) {w : W} {ι : Interp A} :
    w ⊩ .variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs) ≤ₕ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  have hallz : NomAlt.allZero (Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι))) = true := by
    rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz
  have := unfold_leHf_nom (w := w) (t := Shape.adt T (τs.map ι.shapeOf)) (kc := BCLeaf.args (ι.argSks τs))
    (ats := ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (σs := τs.map (shareIn ι)) hallz
  rwa [unfold_shareIn_adt hd αs τs hz, declAlts_eq hD hd hlen, ← shareIn_adt'] at this

variable (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) (hmonoF : ∀ w v x y, w ≤ v → GF w x y → GF v x y)

include hmono hmonoF in
theorem subGH_cons {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {T : String} {k : Nat} {τs τs' υs υs' : List Ty} (e₀ : v₀ = .cons T k τs υs) (e₁ : v₁ = .cons T k τs' υs')
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length) (h : ∀ i (hi : i < υs.length), SubGH W A D G GF n Δ Γ Α υs[i] υs'[i])
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_cons, hs'] at hin' hinF' ⊢
  have hl : (υs.map (shareIn ι)).length = (υs'.map (shareIn ι)).length := by simpa using hlenυ
  refine ⟨leR_con (forall₂_of_getElem hl fun i h₁ _ => by simpa using (h i (by simpa using h₁) ι w ha hm).1),
    fun m hmn v hv => ?_, ⟨hinF', ?_⟩, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · simp only [Share.con]
    refine paysN_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl fun i h₁ _ k hk => by
      simpa using (h i (by simpa using h₁) ι w ha hm).2.1 k (by omega) v hv⟩
  · simp only [Share.con]
    refine stepF_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl fun i h₁ _ => by
      simpa using upF_prem hmonoF (h i (by simpa using h₁) ι w ha hm).1 (h i (by simpa using h₁) ι w ha hm).2.2.1⟩
  · simp only [Share.con]
    refine headS_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    refine ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl fun i h₁ _ => ?_⟩
    obtain ⟨g, st⟩ := (h i (by simpa using h₁) ι w ha hm).2.2.2 v hv hΑ
    simpa using headSInH_of hmono g st

include hmono hmonoF in
theorem subGH_consAdt [AdtsDecls D] (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {k : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst} (e₀ : v₀ = .cons T k τs υs)
    (e₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hd : D.HasTypeDecl T T_d) (hlenτ : τs.length = τs'.length)
    (hτd : τs'.length = T_d.typeVars.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hk : k < T_d.constructors.length) (hex0 : T_d.ctorExists k = []) (hσ : σ = T_d.substParams αs' τs')
    (hlenυ : υs.length = (T_d.ctor k).fields.length)
    (h : ∀ i (hi : i < υs.length), SubGH W A D G GF n Δ Γ Α υs[i] (Ty.subst σ (T_d.ctor k).fields[i]))
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w ha hm
  have hsim : ∀ m, m ≤ n → ∀ v, w ≤ v → PaysN (UptoO LeHf (CandH D G) v) (dead v) m
      (shareIn ι (.cons T k τs υs)) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) :=
    fun m hmn v hv => paysN_consAdt hD hd hτd hk hex0 hlenυ fun i hi j hj => (h i hi ι w ha hm).2.1 j (by omega) v hv
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hup : ∀ u : W, u ⊩ _ ≤ₕ _ := fun u => con_leHf_shareIn_adt0 (ι := ι) (w := u) hD hd (αs := αs') hk hτd hex0
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  refine ⟨?_, hsim, ⟨hinF', ?_⟩, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · rw [shareIn_cons, hs']
    exact leR_trans (leR_con (forall₂_fields hlenυ fun i hi => (h i hi ι w ha hm).1)) (leHf_leR (hup w))
  · rw [shareIn_cons, hs']
    refine frH_trans (stepF_variant fun x hx => ?_) (frH_of_leHf (hup w))
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) hlenυ
      fun i hi => upF_prem hmonoF (h i hi ι w ha hm).1 (h i hi ι w ha hm).2.2.1⟩
  · rw [shareIn_cons, hs']
    refine HeadSO.trans (headS_variant fun x hx => ?_) (headSO_leHf (hup v))
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) hlenυ
      fun i hi => headSInH_of hmono ((h i hi ι w ha hm).2.2.2 v hv hΑ).1 ((h i hi ι w ha hm).2.2.2 v hv hΑ).2⟩

include hmono hmonoF in
theorem subGH_variants {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))} (e₀ : v₀ = .variants T τs V)
    (e₁ : v₁ = .variants T τs' V') (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hsub : ∀ m, Variants.lookup V m ≠ Option.none → Variants.lookup V' m ≠ Option.none)
    (hlenυ : ∀ m υs υs', Variants.lookup V m = some υs ∧ Variants.lookup V' m = some υs' → υs.length = υs'.length)
    (h : ∀ m υs υs', Variants.lookup V m = some υs ∧ Variants.lookup V' m = some υs' →
      ∀ i (hi : i < υs.length) (hi' : i < υs'.length), SubGH W A D G GF n Δ Γ Α υs[i] υs'[i])
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  simp only [shareIn_variants, hs'] at hin' hinF' ⊢
  have hmatch : ∀ x ∈ shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V,
      ∃ υs υs', Variants.lookup V x.1 = some υs ∧ Variants.lookup V' x.1 = some υs' ∧
        x.2 = υs.map (shareIn ι) ∧
        (x.1, υs'.map (shareIn ι)) ∈
          shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V' := by
    intro x hx
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    have hne : Variants.lookup V' x.1 ≠ Option.none := hsub x.1 (by rw [hlu]; exact Option.some_ne_none _)
    obtain ⟨υs', hlu'⟩ := Option.ne_none_iff_exists'.mp hne
    exact ⟨υs, υs', hlu, hlu', heq, mem_shareVariants_iff.mpr ⟨υs', hlu', rfl⟩⟩
  refine ⟨variant_leR_variant fun x hx => ?_, fun m hmn v hv => paysN_variant fun x hx => ?_,
    ⟨hinF', stepF_variant fun x hx => ?_⟩, fun v hv hΑ => ⟨hin' v hv hΑ, headS_variant fun x hx => ?_⟩⟩
  · obtain ⟨υs, υs', hlu, hlu', heq, hx'⟩ := hmatch x hx
    refine ⟨_, hx', rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using hlenυ x.1 υs υs' ⟨hlu, hlu'⟩) fun i h₁ h₂ => ?_
    have hi : i < υs.length := by simpa using h₁
    have hi' : i < υs'.length := by simpa using h₂
    simp only [List.getElem_map]
    exact (h x.1 υs υs' ⟨hlu, hlu'⟩ i hi hi' ι w ha hm).1
  · obtain ⟨υs, υs', hlu, hlu', heq, hx'⟩ := hmatch x hx
    refine ⟨_, hx', rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using hlenυ x.1 υs υs' ⟨hlu, hlu'⟩) fun i h₁ h₂ k hk => ?_
    have hi : i < υs.length := by simpa using h₁
    have hi' : i < υs'.length := by simpa using h₂
    simp only [List.getElem_map]
    exact (h x.1 υs υs' ⟨hlu, hlu'⟩ i hi hi' ι w ha hm).2.1 k (by omega) v hv
  · obtain ⟨υs, υs', hlu, hlu', heq, hx'⟩ := hmatch x hx
    refine ⟨_, hx', rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using hlenυ x.1 υs υs' ⟨hlu, hlu'⟩) fun i h₁ h₂ => ?_
    have hi : i < υs.length := by simpa using h₁
    have hi' : i < υs'.length := by simpa using h₂
    simp only [List.getElem_map]
    exact upF_prem hmonoF (h x.1 υs υs' ⟨hlu, hlu'⟩ i hi hi' ι w ha hm).1
      (h x.1 υs υs' ⟨hlu, hlu'⟩ i hi hi' ι w ha hm).2.2.1
  · obtain ⟨υs, υs', hlu, hlu', heq, hx'⟩ := hmatch x hx
    refine ⟨_, hx', rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using hlenυ x.1 υs υs' ⟨hlu, hlu'⟩) fun i h₁ h₂ => ?_
    have hi : i < υs.length := by simpa using h₁
    have hi' : i < υs'.length := by simpa using h₂
    obtain ⟨g, st⟩ := (h x.1 υs υs' ⟨hlu, hlu'⟩ i hi hi' ι w ha hm).2.2.2 v hv hΑ
    simp only [List.getElem_map]
    exact headSInH_of hmono g st

theorem subGH_consVariants {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {k : Nat} {τs υs : List Ty}
    {V : List (Option (List Ty))} (e₀ : v₀ = .cons T k τs υs) (e₁ : v₁ = .variants T τs V)
    (hk : Variants.lookup V k = some υs) (hnone : ∀ k', k' ≠ k → Variants.lookup V k' = Option.none)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  exact subGH_of_leHf (fun _ _ _ _ _ _ => by rw [shareIn_variants_singleton hk hnone]; exact leHf_refl _ _) hin hinF

include hmono hmonoF in
theorem subGH_variantsCons {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {T : String} {k : Nat} {τs τs' υs υs' : List Ty} {V : List (Option (List Ty))}
    (e₀ : v₀ = .variants T τs V) (e₁ : v₁ = .cons T k τs' υs') (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hk : Variants.lookup V k = some υs) (hnone : ∀ k', k' ≠ k → Variants.lookup V k' = Option.none)
    (hlenυ : υs.length = υs'.length) (h : ∀ i (hi : i < υs.length), SubGH W A D G GF n Δ Γ Α υs[i] υs'[i])
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  rw [shareIn_variants_singleton hk hnone]
  exact subGH_cons hmono hmonoF rfl rfl hlenτ hc hlenυ h
    (fun ι' w' ha' hm' => by have := hin ι' w' ha' hm'; rwa [shareIn_variants_singleton hk hnone] at this)
    (fun ι' w' ha' hm' => by have := hinF ι' w' ha' hm'; rwa [shareIn_variants_singleton hk hnone] at this)
    ι w ha hm

include hmono hmonoF in
theorem subGH_variantsAdt [AdtsDecls D] (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))} {σ : Subst}
    (e₀ : v₀ = .variants T τs V) (e₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenτ : τs.length = τs'.length) (hτd : τs'.length = T_d.typeVars.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hVlen : V.length = T_d.constructors.length)
    (hex0 : ∀ m υs, Variants.lookup V m = some υs → T_d.ctorExists m = [])
    (hσ : σ = T_d.substParams αs' τs')
    (hlenυ : ∀ m υs, Variants.lookup V m = some υs → υs.length = (T_d.ctor m).fields.length)
    (h : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length) (hi' : i < (T_d.ctor m).fields.length),
      SubGH W A D G GF n Δ Γ Α υs[i] (Ty.subst σ (T_d.ctor m).fields[i]))
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w ha hm
  have hsim : ∀ m, m ≤ n → ∀ v, w ≤ v → PaysN (UptoO LeHf (CandH D G) v) (dead v) m
      (shareIn ι (.variants T τs V)) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) :=
    fun m hmn v hv => paysN_variantsAdt hD hd hτd hVlen hex0 hlenυ fun k υs hlu i hi hi' j hj =>
      (h k υs hlu i hi hi' ι w ha hm).2.1 j (by omega) v hv
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hup : ∀ u : W, u ⊩ _ ≤ₕ _ := fun u => instAltsOf_leHf_shareIn_adt0 (ι := ι) (w := u) hD hd (αs := αs') hτd hex0
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  refine ⟨?_, hsim, ⟨hinF', ?_⟩, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · rw [shareIn_variants, hs']
    refine leR_trans (variant_leR_variant fun x hx => ?_) (leHf_leR (hup w))
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    change x.2 = υs.map (shareIn ι) at heq
    have hmlt : x.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
    refine ⟨_, mem_instAltsOf hmlt hlu, rfl, ?_⟩
    rw [heq]
    exact forall₂_fields (hlenυ x.1 υs hlu) fun i hi =>
      (h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).1
  · rw [shareIn_variants, hs']
    refine frH_trans (stepF_variant fun x hx => ?_) (frH_of_leHf (hup w))
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    change x.2 = υs.map (shareIn ι) at heq
    have hmlt : x.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
    refine ⟨_, mem_instAltsOf hmlt hlu, rfl, ?_⟩
    rw [heq]
    exact forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) (hlenυ x.1 υs hlu)
      fun i hi => upF_prem hmonoF (h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).1
        (h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).2.2.1
  · rw [shareIn_variants, hs']
    refine HeadSO.trans (headS_variant fun x hx => ?_) (headSO_leHf (hup v))
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    change x.2 = υs.map (shareIn ι) at heq
    have hmlt : x.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
    refine ⟨_, mem_instAltsOf hmlt hlu, rfl, ?_⟩
    rw [heq]
    exact forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) (hlenυ x.1 υs hlu)
      fun i hi => headSInH_of hmono ((h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).2.2.2 v hv hΑ).1
        ((h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).2.2.2 v hv hΑ).2

include hmono hmonoF in
theorem subGH_adtStruct [AdtsDecls D] (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs τs' υs : List Ty} {σ : Subst} (e₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs) (e₁ : v₁ = .cons T 0 τs' υs)
    (hd : D.HasTypeDecl T T_d) (h1 : T_d.constructors.length = 1) (hex0 : T_d.ctorExists 0 = [])
    (hlenτ : τs.length = τs'.length)
    (hτd : τs'.length = T_d.typeVars.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hσ : σ = T_d.substParams αs τs) (hlenυ : υs.length = (T_d.ctor 0).fields.length)
    (h : ∀ i (hi : i < υs.length), SubGH W A D G GF n Δ Γ Α (Ty.subst σ (T_d.ctor 0).fields[i]) υs[i])
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w ha hm
  have hτd' : τs.length = T_d.typeVars.length := hlenτ.trans hτd
  have hz := allZero_of_struct h1 hex0
  have hsim : ∀ m, m ≤ n → ∀ v, w ≤ v → PaysN (UptoO LeHf (CandH D G) v) (dead v) m
      (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (.cons T 0 τs' υs)) :=
    fun m hmn v hv => paysN_adtStruct hD hd hτd' h1 hex0 hlenυ fun i hi j hj => (h i hi ι w ha hm).2.1 j (by omega) v hv
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hdown : ∀ u : W, u ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤ₕ .con (.adt T (τs.map ι.shapeOf)) 0
      ((T_d.ctor 0).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) := fun u => by
    have := shareIn_adt_leHf_inst (ι := ι) (w := u) hD hd (αs := αs) hτd' hz
    rwa [instAlts_struct h1] at this
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  refine ⟨?_, hsim, ⟨hinF', ?_⟩, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · rw [shareIn_cons, ← hs']
    exact leR_trans (leHf_leR (hdown w)) (leR_con (forall₂_fields' hlenυ fun i hi => (h i hi ι w ha hm).1))
  · rw [shareIn_cons, ← hs']
    refine frH_trans (frH_of_leHf (hdown w)) ?_
    simp only [Share.con]
    refine stepF_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields' (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))
      hlenυ fun i hi => upF_prem hmonoF (h i hi ι w ha hm).1 (h i hi ι w ha hm).2.2.1⟩
  · rw [shareIn_cons, ← hs']
    refine HeadSO.trans (headSO_leHf (hdown v)) ?_
    simp only [Share.con]
    refine headS_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields' (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))
      hlenυ fun i hi => headSInH_of hmono ((h i hi ι w ha hm).2.2.2 v hv hΑ).1 ((h i hi ι w ha hm).2.2.2 v hv hΑ).2⟩

theorem subGH_ifThenElse {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}
    (e₀ : v₀ = .ifThenElse s τ₀ τ₁) (e₁ : v₁ = .ifThenElse s τ'₀ τ'₁) (h₀ : SubGH W A D G GF n Δ Γ Α τ₀ τ'₀)
    (h₁ : SubGH W A D G GF n Δ Γ Α τ₁ τ'₁) (hs₀ : τ₀.shape = τ'₀.shape) (hs₁ : τ₁.shape = τ'₁.shape)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  rw [shareIn_ifThenElse, shareIn_ifThenElse] at hin' hinF' ⊢
  by_cases he : τ₀.shape = τ₁.shape
  · rw [if_pos he, if_pos (hs₀.symm.trans (he.trans hs₁))] at hin' hinF' ⊢
    split
    · rename_i hc; simp only [hc, ↓reduceIte] at hin' hinF'
      obtain ⟨r, s, f, st⟩ := h₀ ι w ha hm
      exact ⟨r, s, ⟨hinF', f.2⟩, fun v hv hΑ => ⟨hin' v hv hΑ, (st v hv hΑ).2⟩⟩
    · rename_i hc; simp only [hc, ↓reduceIte] at hin' hinF'
      obtain ⟨r, s, f, st⟩ := h₁ ι w ha hm
      exact ⟨r, s, ⟨hinF', f.2⟩, fun v hv hΑ => ⟨hin' v hv hΑ, (st v hv hΑ).2⟩⟩
  · rw [if_neg he, if_neg fun e => he (hs₀.trans (e.trans hs₁.symm)), layoutOf_eq hs₀] at hin' hinF' ⊢
    exact ⟨leR_refl _ _, fun _ _ _ _ => PaysN.refl fun _ => uptoH_refl, ⟨hinF', frH_refl⟩,
      fun v hv hΑ => ⟨hin' v hv hΑ, headS_refl⟩⟩

include hmono hmonoF in
theorem subGH_resBorrow {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty}
    (e₀ : v₀ = .resBorrow α τ_p β τ_f) (e₁ : v₁ = .resBorrow α' τ'_p β' τ'_f) (hα : LftLe Γ α α') (hβ : LftGe Γ β β')
    (hp : SubGH W A D G GF n Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p) (hf : SubGH W A D G GF n Δ Γ ∅ τ'_f τ_f)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  obtain ⟨pr, psim, pf, ps⟩ := hp ι w ha hm
  obtain ⟨fr, fsim, -, fs⟩ := hf ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  have ep := shapeOf_of_leR pr
  have ef := shapeOf_of_leR fr
  simp only [shareIn_resBorrow, toFree?_do, Interp.layoutOf, ep, ef] at hin' hinF' ⊢
  have hb : ∀ v, w ≤ v → dead v (ι.lft β) → dead v (ι.lft β') := fun v hv => hm.le hβ v hv
  have ha' : ∀ v, w ≤ v → dead v (ι.lft α') → dead v (ι.lft α) := fun v hv => hm.le hα v hv
  have hpd : ∀ v, w ≤ v → dead v (ι.lft β) → ∀ γ ∈ LftSet.filterLe Γ β Α, dead v (ι.lft γ) :=
    fun v hv hd γ hγ => hm.le (LftSet.le_of_mem_filterLe hγ) v hv hd
  have pR := leR_loan (leR_edit_none (L := Layout.ofShape (ι.shapeOf τ'_p)) pr (layout_eq_of_leR fr).symm hb) ha'
  refine ⟨leR_ptr pR (.inl rfl),
    fun k hk v hv => paysN_ptr (paysN_loan (fun _ _ e => by cases e) (paysN_edit (psim k hk v hv)
      (fun hd => uptoH_of_G le_rfl (ps v hv (hpd v hv hd)).1) (fun _ => uptoH_of_G le_rfl (fs v hv (by simp)).1)
      (PaysN.refl fun _ => uptoH_refl) (hb v hv) id (fun _ h => by simp at h))),
    ⟨hinF', stepF_ptr (fun v hv => upF_of_candF (leR_mono pR hv)
      (Fc.loan (fun u hu => ha' u (hv.trans hu)) (Fc.edit (fun u hu => hb u (hv.trans hu))
        (Fc.base (.inl (hmonoF _ _ _ _ hv pf.1))) (layout_eq_of_leR fr).symm
        (fun u hu => upS_of_GH (fs u (hv.trans hu) (by simp)).1 (fs u (hv.trans hu) (by simp)).2)
        (fun u hu hd => upS_of_GH (ps u (hv.trans hu) (hpd u (hv.trans hu) hd)).1
          (ps u (hv.trans hu) (hpd u (hv.trans hu) hd)).2) Fc.eq (fun _ _ _ _ _ _ _ _ hm => by simp at hm)))) (.inl rfl)⟩,
    fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  have hpΑ : ∀ u, v ≤ u → ∀ γ ∈ LftSet.filterLe Γ β Α, dead u (ι.lft γ) :=
    fun u hu => dead_filterLe hm (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)
  have cell : ∀ u, v ≤ u → Cg D (CandLeafH G) u
      (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f)) (ι.lft β) (.none (Layout.ofShape (ι.shapeOf τ'_p))))
      (.life (.edit (shareIn ι τ'_p) (shareIn ι τ'_f)) (ι.lft β') (.none (Layout.ofShape (ι.shapeOf τ'_p)))) :=
    fun u hu => Cg.edit (fun u' hu' => hb u' (hv.trans (hu.trans hu')))
      (.base (candLeafH_of_headS (ps u (hv.trans hu) (hpΑ u hu)).1 (ps u (hv.trans hu) (hpΑ u hu)).2))
      (.base (candLeafH_of_headS (fs u (hv.trans hu) (by simp)).1 (fs u (hv.trans hu) (by simp)).2))
  obtain ⟨gp, sp⟩ := ps v hv (hpΑ v le_rfl)
  obtain ⟨gf, sf⟩ := fs v hv (by simp)
  have sc : HeadSInO LeHf (CandH D G) v _ _ := ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (cell u hu)⟩),
    headS_edit (headSInH_of hmono gp sp) (headSInH_of hmono gf sf) HeadSInO.refl rfl
      fun u hu => hb u (hv.trans hu)⟩
  exact headS_ptr ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (Cg.loan (fun u' hu' => ha' u' (hv.trans (hu.trans hu')))
    (cell u hu))⟩), headS_loan sc fun u hu => ha' u (hv.trans hu)⟩

include hmono hmonoF in
theorem subGH_resLoan {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f) (hα : LftGe Γ α α')
    (hβ : LftLe Γ β β') (hp : SubGH W A D G GF n Δ Γ ∅ τ'_p τ_p)
    (hc : SubGH W A D G GF n Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c) (hf : SubGH W A D G GF n Δ Γ Α τ_f τ'_f)
    (ec : τ_c.shape = τ'_c.shape) (ef : τ_f.shape = τ'_f.shape)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hin' := hin ι w ha hm
  have hinF' := hinF ι w ha hm
  by_cases he : τ_c.shape = τ_f.shape
  · rw [shareIn_resLoan he, shareIn_resLoan (ec.symm.trans (he.trans ef))] at hin' hinF' ⊢
    simp only [toFree?_do] at hin' hinF' ⊢
    obtain ⟨pr, psim, -, ps⟩ := hp ι w ha hm
    obtain ⟨cr, csim, cf, cs⟩ := hc ι w ha hm
    obtain ⟨fr, fsim, ff, fs⟩ := hf ι w ha hm
    have hab : ∀ v, w ≤ v → dead v (ι.lft α) → dead v (ι.lft α') := fun v hv => hm.le hα v hv
    have hbb : ∀ v, w ≤ v → dead v (ι.lft β') → dead v (ι.lft β) := fun v hv => hm.le hβ v hv
    refine ⟨leR_edit cr (layout_eq_of_leR pr).symm (leR_loan fr hbb) hab, fun k hk v hv => paysN_edit (csim k hk v hv)
      (fun hd => uptoH_of_G le_rfl (cs v hv (filterLe_dead_of_lft hm hv hd)).1)
      (fun _ => uptoH_of_G le_rfl (ps v hv (by simp)).1)
      (paysN_loan (fun _ _ e => by cases e) (fsim k hk v hv)) (hab v hv) id
      (fun _ _ => by rw [layout_eq_of_leR cr]; exact uptoH_refl),
      ⟨hinF', stepF_edit hab (upF_prem hmonoF cr cf) (layout_eq_of_leR pr).symm
        (fun v hv => upS_of_GH (ps v hv (by simp)).1 (ps v hv (by simp)).2)
        (fun v hv hd => upS_of_GH (cs v hv (filterLe_dead_of_lft hm hv hd)).1 (cs v hv (filterLe_dead_of_lft hm hv hd)).2)
        (fun v hv => upF_of_candF (leR_mono (leR_loan fr hbb) hv)
          (Fc.loan (fun u hu => hbb u (hv.trans hu)) (Fc.base (.inl (hmonoF _ _ _ _ hv ff.1)))))
        (stepF_loan hbb (layout_eq_of_leR fr) ff.2) (leR_loan fr hbb)
        (fun v hv k hk u hu => paysN_loan (fun _ _ e => by cases e) (fsim k hk u (hv.trans hu)))⟩,
      fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
    obtain ⟨gc, sc⟩ := cs v hv (filterLe_dead_of_set hm hv hΑ)
    obtain ⟨gp, sp⟩ := ps v hv (by simp)
    obtain ⟨gf, sf⟩ := fs v hv hΑ
    refine headS_edit (headSInH_of hmono gc sc) (headSInH_of hmono gp sp)
      ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (Cg.loan (fun u' hu' => hbb u' (hv.trans (hu.trans hu')))
        (.base (candLeafH_of_headS (hmono _ _ _ _ hu gf) (sf.mono hu))))⟩), headS_loan (headSInH_of hmono gf sf)
          fun u hu => hbb u (hv.trans hu)⟩
      (by simpa using layout_eq_of_leR fr) fun u hu => hab u (hv.trans hu)
  · rw [shareIn_resLoan_ne he, shareIn_resLoan_ne fun e => he (ec.trans (e.trans ef.symm)), layoutOf_eq ec] at hin' hinF' ⊢
    exact ⟨leR_refl _ _, fun _ _ _ _ => PaysN.refl fun _ => uptoH_refl, ⟨hinF', frH_refl⟩,
      fun v hv hΑ => ⟨hin' v hv hΑ, headS_refl⟩⟩

end Laws3


section Forg
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G GF : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem noDue_absurdOf (L : Layout Shape) : (Share.absurdOf L : Sh A).NoDue :=
  fun d _ h => Share.not_mem_dues_absurdOf d L h

theorem noDue_empty (L : Layout Shape) : (Share.empty L : Sh A).NoDue := fun _ _ h => by cases h

theorem droppableH_absurdOf {w : W} (L : Layout Shape) : (Share.absurdOf L : Sh A).DroppableH w :=
  (noDue_absurdOf L).droppableH (Share.droppable_absurdOf L)

theorem forgGH_of_noDue {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
    (h : ∀ (ι : Interp A) (v : W), (shareIn ι τ).Droppable v) (hn : ∀ ι : Interp A, (shareIn ι τ).NoDue) :
    ForgGH W A D G n Δ Γ Α inside τ := fun ι w _ _ =>
  ⟨fun _ _ => (hn ι).payN, fun _ v _ _ => complete_of_le (h ι v) Share.complete_empty⟩

theorem forgGH_subtype {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ τ' : Ty} (h : SubGH W A D G GF n Δ Γ Α τ τ')
    (hf : ForgGH W A D G n Δ Γ Α inside τ') : ForgGH W A D G n Δ Γ Α inside τ := by
  intro ι w ha hm
  obtain ⟨-, s, -, hh⟩ := h ι w ha hm
  obtain ⟨fp, fc⟩ := hf ι w ha hm
  exact ⟨fun v hv => PayN.of_paysN (fun _ _ _ => uptoH_trans) (s n le_rfl v hv) (fp v hv),
    fun hi v hv hΑ => ((hh v hv hΑ).2.summ le_rfl).2.2 (fc hi v hv hΑ)⟩

theorem forgGH_var {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {a : String} (e : v = .var a)
    (hf : TyVarForget Δ a) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha _
  rw [shareIn_var]
  exact ⟨fun v hv => ((ha.1 a hf).2 v hv).2, fun _ v hv _ => ((ha.1 a hf).2 v hv).1⟩

theorem forgGH_lit {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {l : Literal.Ty} (e : v = .lit l) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  exact forgGH_of_noDue (fun ι v => by simp) fun ι => by simp only [shareIn]; exact Share.Leafy.noDue (.inl ⟨_, rfl⟩)

theorem forgGH_bot {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (e : v = .bot τ) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  exact forgGH_of_noDue (fun ι v => by rw [shareIn_bot]; exact le_refl _ _) fun ι => by
    rw [shareIn_bot]; exact noDue_empty _

theorem forgGH_fnPtr {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {m : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} (e : v = .fnPtr m C τs τ) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  exact forgGH_of_noDue (fun ι v => by rw [shareIn_fnPtr']; exact droppable_fn) fun ι => by
    rw [shareIn_fnPtr']; exact Share.Leafy.noDue (.inr (.inr ⟨_, _, _, rfl⟩))

theorem forgGH_symbolic {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {s : SymbolicId} {l : Literal.Ty}
    (e : v = .symbolic s l) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  exact forgGH_of_noDue (fun ι v => by simp only [shareIn_symbolic]; exact droppable_symLeaf _ _) fun ι => by
    simp only [shareIn_symbolic]; exact (symLeaf_leafy _ _).noDue

theorem forgGH_shrBorrow {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}
    (e : v = .shrBorrow β τ) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w _ _
  rw [shareIn_shrBorrow']
  refine ⟨fun v _ o ho => ?_, fun _ _ _ _ => Share.complete_ptr⟩
  cases ho with
  | ptr hd => cases hd with | cont hd => cases hd

theorem forgGH_box {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (e : v = .box τ)
    (h : ForgGH W A D G n Δ Γ Α true τ) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_box]
  exact ⟨fun v hv => payN_ptr ((h ι w ha hm).1 v hv), fun _ _ _ _ => Share.complete_ptr⟩

theorem forgGH_tuple {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τs : List Ty} (e : v = .tuple τs)
    (h : ∀ i (hi : i < τs.length), ForgGH W A D G n Δ Γ Α inside τs[i]) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_tuple]
  refine ⟨fun v hv => payN_tuple fun σ hσ => ?_, fun hin v hv hΑ => ?_⟩
  · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact (h i hi ι w ha hm).1 v hv
  · simp only [Share.complete_tuple, List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact (h i hi ι w ha hm).2 hin v hv hΑ

theorem forgGH_mutLoan {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}
    (e : v = .mutLoan β τ) (h : ForgGH W A D G n Δ Γ Α inside τ) (hi : inside = true ∨ LftDead Γ β) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do]
  refine ⟨fun v hv => payN_cont (fun _ _ e => by cases e) ((h ι w ha hm).1 v hv), fun hi' v hv hΑ => ?_⟩
  rcases hi with hi | hd
  · simp [hi] at hi'
  · rw [Share.complete_life_iff]
    exact ⟨Worlds.dead_mono hv (hm.dead hd), (h ι w ha hm).2 hi' v hv hΑ⟩

theorem forgGH_shrLoan {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}
    (e : v = .shrLoan β τ) (h : ForgGH W A D G n Δ Γ (Α ∪ {β}) inside τ)
    (hi : inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  rw [shareIn_shrLoan']
  simp only [toFree?_do]
  refine ⟨fun v hv => payN_cont (fun _ _ e => by cases e) ((h ι w ha hm).1 v hv), fun hi' v hv hΑ => ?_⟩
  have hb : dead v (ι.lft β) := by
    rcases hi with hi | hd | ⟨γ, hγ, hl⟩
    · simp [hi] at hi'
    · exact Worlds.dead_mono hv (hm.dead hd)
    · exact hm.le hl v hv (hΑ γ hγ)
  rw [Share.complete_life_iff]
  exact ⟨hb, (h ι w ha hm).2 hi' v hv (dead_union hΑ hb)⟩

theorem forgGH_mutBorrow {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ_p τ_c : Ty}
    (e : v = .mutBorrow β τ_p τ_c) (h : SubGH W A D G GF n Δ (Γ.killOpt β) ∅ τ_c τ_p)
    (hf : ForgGH W A D G n Δ Γ (LftSet.filterLe Γ β Α) true τ_c) : ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_mutBorrow, toFree?_do]
  refine ⟨fun v hv => payN_ptr (payN_edit (fun hd => uptoH_of_G le_rfl
    ((h ι v (ha.future hv) (hm.killOpt hv hd)).2.2.2 v le_rfl (by simp)).1) (fun _ h => by simp at h)
    ((hf ι w ha hm).1 v hv) (fun o ho => by cases ho)), fun _ _ _ _ => Share.complete_ptr⟩

theorem forgGH_resBorrow {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (e : v = .resBorrow α τ_p β τ_f) (h : ForgGH W A D G n Δ Γ Α inside (.mutBorrow β τ_f τ_p)) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  have H := (h ι w ha hm).1
  simp only [shareIn_mutBorrow, shareIn_resBorrow, toFree?_do] at H ⊢
  refine ⟨fun v hv o ho => H v hv o ?_, fun _ _ _ _ => Share.complete_ptr⟩
  cases ho with | ptr hd => cases hd with | cont hd => exact .ptr hd

theorem forgGH_cons {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {k : Nat} {τs υs : List Ty}
    (e : v = .cons T k τs υs) (h : ∀ i (hi : i < υs.length), ForgGH W A D G n Δ Γ Α inside υs[i]) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_cons, Share.con]
  refine ⟨fun v hv o ho => ?_, fun hin v hv hΑ => ?_⟩
  · cases ho with
    | @variant m _ _ x σ _ hx hσ hd =>
      rw [List.mem_singleton] at hx; subst hx
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
      exact PayN.down ((h i hi ι w ha hm).1 v hv) (by omega) o hd
  · simp only [Share.complete_variant, List.mem_singleton, forall_eq, List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
    exact (h i hi ι w ha hm).2 hin v hv hΑ

theorem forgGH_variants {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (e : v = .variants T τs V)
    (h : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length), ForgGH W A D G n Δ Γ Α inside υs[i]) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_variants]
  refine ⟨fun v hv o ho => ?_, fun hin v hv hΑ => ?_⟩
  · cases ho with
    | @variant m _ _ x σ _ hx hσ hd =>
      obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
      change x.2 = υs.map (shareIn ι) at heq
      rw [heq] at hσ
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
      exact PayN.down ((h x.1 υs hlu i hi ι w ha hm).1 v hv) (by omega) o hd
  · simp only [Share.complete_variant]
    intro x hx σ hσ
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    change x.2 = υs.map (shareIn ι) at heq
    rw [heq] at hσ
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
    exact (h x.1 υs hlu i hi ι w ha hm).2 hin v hv hΑ

theorem forgGH_ifThenElse {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : Ty} {s : SymbolicId}
    (e : v = .ifThenElse s τ₀ τ₁) (h₀ : ForgGH W A D G n Δ Γ Α inside τ₀) (h₁ : ForgGH W A D G n Δ Γ Α inside τ₁) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  rw [shareIn_ifThenElse]
  split
  · split
    · exact h₀ ι w ha hm
    · exact h₁ ι w ha hm
  · exact ⟨fun v _ => (noDue_empty _).payN, fun _ v _ _ => by simp⟩

theorem forgGH_struct [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {σ : Subst}
    (e : v = .adt T (αs.map LftVar.ofOpt) τs) (hd : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (h1 : T_d.constructors.length = 1) (hex0 : T_d.ctorExists 0 = []) (hσ : σ = T_d.substParams αs τs)
    (h : ∀ k (hk : k < (T_d.ctor 0).fields.length), ForgGH W A D G n Δ Γ Α inside (Ty.subst σ (T_d.ctor 0).fields[k])) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e hσ
  intro ι w ha hm
  have hz := allZero_of_struct h1 hex0
  have hdown : ∀ u : W, u ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤
      .con (.adt T (τs.map ι.shapeOf)) 0 ((T_d.ctor 0).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) :=
    fun u => by
      have := shareIn_adt_le_inst (ι := ι) (w := u) hD hd (αs := αs) hlenτ.symm hz
      rwa [instAlts_struct h1] at this
  have hf : ∀ υ ∈ (T_d.ctor 0).types, ForgGH W A D G n Δ Γ Α inside (Ty.subst (T_d.substParams αs τs) υ) :=
    fun υ hυ => by
      simp only [Constructor.types, List.mem_map] at hυ
      obtain ⟨f, hf, rfl⟩ := hυ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
      exact h k hk
  refine ⟨fun v hv o ho => ?_, fun hi v hv hΑ => complete_of_le (hdown v) ?_⟩
  · cases n with
    | zero => exact absurd ho not_dueN_zero_adt
    | succ m =>
      obtain ⟨x, hx, σ', hσ', hd'⟩ := (dueN_adt_succ hD hd hlenτ.symm hz).1 ho
      rw [instAlts_struct h1, List.mem_singleton] at hx; subst hx
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ'
      exact PayN.down ((hf υ hυ ι w ha hm).1 v hv) (Nat.le_succ m) o hd'
  · simp only [Share.con, Share.complete_variant, List.mem_singleton, forall_eq, List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact (hf υ hυ ι w ha hm).2 hi v hv hΑ

theorem forgGH_resLoan {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Ty} (e : v = .resLoan α τ_p τ_c β τ_f) (hb : ForgGH W A D G n Δ Γ Α inside (.mutBorrow α τ_p τ_c))
    (hl : ForgGH W A D G n Δ Γ Α inside (.mutLoan β τ_f)) (ht : TopGH W A D G n Δ Γ τ_c) :
    ForgGH W A D G n Δ Γ Α inside v := by
  subst e
  by_cases he : τ_c.shape = τ_f.shape
  · intro ι w ha hm
    rw [shareIn_resLoan he]
    obtain ⟨Hb, -⟩ := hb ι w ha hm
    obtain ⟨Hl, Hc⟩ := hl ι w ha hm
    simp only [shareIn_mutBorrow, shareIn_mutLoan, toFree?_do] at Hb Hl Hc ⊢
    refine ⟨fun v hv o ho => ?_, fun hi v hv hΑ => ?_⟩
    · cases ho with
      | here hd => exact Hb v hv _ (.ptr (.here hd))
      | hereTop _ _ => exact uptoH_of_G le_rfl (ht ι w ha hm v hv)
      | content hd => exact Hb v hv o (.ptr (.content hd))
      | cont hd => exact Hl v hv o hd
    · have h₂ := Hc hi v hv hΑ
      have hs := Share.silent_eq_false_of_complete h₂
      rw [Share.complete_life_iff]
      exact (Bool.eq_false_or_eq_true _).elim (fun h => .inl ⟨h, h₂⟩) (fun h => .inr ⟨h, hs⟩)
  · intro ι w _ _
    rw [shareIn_resLoan_ne he]
    exact ⟨fun v _ => (noDue_absurdOf _).payN, fun _ v _ _ =>
      complete_of_le (Share.droppable_absurdOf (w := v) _) Share.complete_empty⟩

/-- The raw interpretation reads every variable as an absurd share: its arguments are at every budget. -/
theorem argsH_raw (hfin : Δ.names.Finite) (ι : Interp A) (w : W) : ArgsH W A D G n Δ ι.raw w :=
  ⟨fun a _ => ⟨.actual (droppableH_absurdOf _), fun v _ =>
    ⟨complete_of_le (Share.droppable_absurdOf (w := v) _) Share.complete_empty, (noDue_absurdOf _).payN⟩⟩,
    hfin, fun a => .inr fun h => h a .var⟩

theorem shape_eq_of_subGH {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : SubGH W A D G GF n Δ Γ Α τ τ') {ι : Interp A}
    {w : W} (hfin : Δ.names.Finite) (hm : Models ι.lft Γ w) : τ.shape = τ'.shape := by
  have := shapeOf_of_leR (h ι.raw w (argsH_raw hfin ι w) hm).1
  rwa [Interp.shapeOf_raw, Interp.shapeOf_raw] at this

theorem subGH_ifThenElse' {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}
    (e₀ : v₀ = .ifThenElse s τ₀ τ₁) (e₁ : v₁ = .ifThenElse s τ'₀ τ'₁) (h₀ : SubGH W A D G GF n Δ Γ Α τ₀ τ'₀)
    (h₁ : SubGH W A D G GF n Δ Γ Α τ₁ τ'₁) (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) :
    SubGH W A D G GF n Δ Γ Α v₀ v₁ :=
  fun ι w ha hm => subGH_ifThenElse e₀ e₁ h₀ h₁ (shape_eq_of_subGH h₀ ha.2.1 hm) (shape_eq_of_subGH h₁ ha.2.1 hm)
    hin hinF ι w ha hm

theorem subGH_resLoan' (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y)
    (hmonoF : ∀ w v x y, w ≤ v → GF w x y → GF v x y) {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f) (hα : LftGe Γ α α')
    (hβ : LftLe Γ β β') (hp : SubGH W A D G GF n Δ Γ ∅ τ'_p τ_p)
    (hc : SubGH W A D G GF n Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c) (hf : SubGH W A D G GF n Δ Γ Α τ_f τ'_f)
    (hin : InGH W A D G n Δ Γ Α v₀ v₁) (hinF : InFH W A D G GF n Δ Γ Α v₀ v₁) : SubGH W A D G GF n Δ Γ Α v₀ v₁ :=
  fun ι w ha hm => subGH_resLoan hmono hmonoF e₀ e₁ hα hβ hp hc hf (shape_eq_of_subGH hc ha.2.1 hm)
    (shape_eq_of_subGH hf ha.2.1 hm) hin hinF ι w ha hm

end Forg

end BorrowCheck.BL.Sound
