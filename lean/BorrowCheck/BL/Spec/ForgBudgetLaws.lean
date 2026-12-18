module

public import BorrowCheck.BL.Spec.ForgBudgetCert
public import BorrowCheck.BL.Spec.ForgSteps
public import BorrowCheck.BL.Spec.SoundSub
public import BorrowCheck.BL.Spec.SoundAdt
public import BorrowCheck.BL.Spec.ForgCoind
public import BorrowCheck.BL.Spec.ForgReader
public import BorrowCheck.BL.Spec.ForgBudgetPay

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The judgements up to a candidate with budgets. The interpretation's forget-marked variables are arguments at
    budget `n` (`ArgsN`: certified, complete, paid at `n`). Subtyping (`SubGN`): the reader's order, the dues paid at
    their positions at every budget `k ≤ n`, and where the enclosing shared loans are dead membership in `G` and heads that
    compose. Forgetting (`ForgGN`): the dues at budget `n` paid in the closure, and completeness outside an
    indirection where the enclosing shared loans are dead. One lemma per rule. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Defs
variable (W A : Type) [Worlds W A] (D : DeclCtx) (G : Rel W A BCLeaf Shape)

/-- The forget-marked variables of `Δ` read by `ι` are arguments at budget `n`. -/
def ArgsN (n : Nat) (Δ : TyVarCtx) (ι : Interp A) (w : W) : Prop :=
  (∀ a, TyVarForget Δ a → ArgN D (fun v => Upto (CandOf D G) v) n w (ι.args.ty a)) ∧ Δ.names.Finite ∧ ReadsOn ι.args

def SubGN (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧
      (∀ k, k ≤ n → ∀ v, w ≤ v → PaysN (Upto (CandOf D G) v) (dead v) k (shareIn ι τ) (shareIn ι τ')) ∧
      ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) →
        G v (shareIn ι τ) (shareIn ι τ') ∧ HeadS (CandOf D G) v (shareIn ι τ) (shareIn ι τ')

def ForgGN (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w →
    (∀ v, w ≤ v → PayN (Upto (CandOf D G) v) (dead v) n (shareIn ι τ)) ∧
      (inside = false → ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → (shareIn ι τ).complete (dead v))

def InGN (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w →
    ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → G v (shareIn ι τ) (shareIn ι τ')

/-- The content `τ` below the top of its layout, in `G`. -/
def TopGN (n : Nat) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w →
    ∀ v, w ≤ v → G v (shareIn ι τ) (.none (shareIn ι τ).layout)

end Defs

section Laws
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem upto_of_G {w v : W} {x y : Sh A} (hv : w ≤ v) (g : G w x y) : Upto (CandOf D G) v x y :=
  .single (.inl ⟨w, hv, .inl g⟩)

theorem ArgsN.future {ι : Interp A} {w v : W} (h : ArgsN W A D G n Δ ι w) (hv : w ≤ v) : ArgsN W A D G n Δ ι v :=
  ⟨fun a ha => ⟨.future (h.1 a ha).1 hv, fun u hu => (h.1 a ha).2 u (hv.trans hu)⟩, h.2⟩

theorem headSIn_of (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {v : W} {x y : Sh A} (g : G v x y)
    (s : HeadS (CandOf D G) v x y) : HeadSIn (CandOf D G) v x y :=
  ⟨fun _ hu => upto_of_G le_rfl (hmono _ _ _ _ hu g), s⟩

theorem candLeaf_of_headS {v : W} {x y : Sh A} (g : G v x y) (s : HeadS (CandOf D G) v x y) : CandLeaf G v x y :=
  .inl ⟨g, fun u hu => ⟨(s.summ hu).2.1, fun hh => hollow_of_leR (leR_mono s.leR hu) hh⟩⟩

theorem uptoRefl {v : W} : ∀ x : Sh A, Upto (CandOf D G) v x x := fun _ => .single (.inr (le_refl _ _))

theorem uptoTrans {v : W} : ∀ x y z : Sh A, Upto (CandOf D G) v x y → Upto (CandOf D G) v y z →
    Upto (CandOf D G) v x z := fun _ _ _ a b => Relation.TransGen.trans a b

theorem subGN_refl {Γ : LftCtx} {Α : LftSet} {τ : Ty} (hin : InGN W A D G n Δ Γ Α τ τ) :
    SubGN W A D G n Δ Γ Α τ τ := fun ι w ha hm =>
  ⟨leR_refl _ _, fun _ _ _ _ => PaysN.refl uptoRefl, fun v hv hΑ => ⟨hin ι w ha hm v hv hΑ, headS_of_le (le_refl _ _)⟩⟩

theorem subGN_trans {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ τ₂ : Ty} (h₁ : SubGN W A D G n Δ Γ Α τ₀ τ₁)
    (h₂ : SubGN W A D G n Δ Γ Α τ₁ τ₂) (hin : InGN W A D G n Δ Γ Α τ₀ τ₂) : SubGN W A D G n Δ Γ Α τ₀ τ₂ := by
  intro ι w ha hm
  obtain ⟨r₁, s₁, h₁⟩ := h₁ ι w ha hm
  obtain ⟨r₂, s₂, h₂⟩ := h₂ ι w ha hm
  exact ⟨leR_trans r₁ r₂, fun k hk v hv => (s₁ k hk v hv).trans uptoTrans (s₂ k hk v hv), fun v hv hΑ =>
    ⟨hin ι w ha hm v hv hΑ, (h₁ v hv hΑ).2.trans (h₂ v hv hΑ).2⟩⟩

theorem subGN_box (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty}
    (h : SubGN W A D G n Δ Γ Α τ τ') (hin : InGN W A D G n Δ Γ Α (.box τ) (.box τ')) :
    SubGN W A D G n Δ Γ Α (.box τ) (.box τ') := by
  intro ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have e := shapeOf_of_leR r
  have hin' := hin ι w ha hm
  simp only [shareIn_box, e] at hin' ⊢
  refine ⟨leR_ptr r (.inl (pinOf_shareIn ι τ')), fun k hk v hv => paysN_ptr (s k hk v hv),
    fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  obtain ⟨g, st⟩ := h v hv hΑ
  exact headS_ptr (headSIn_of hmono g st) (.inl (pinOf_shareIn ι τ'))

theorem subGN_tuple (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {τs τs' : List Ty}, v₀ = .tuple τs → v₁ = .tuple τs' → (hlen : τs.length = τs'.length) →
    (∀ i (hi : i < τs.length), SubGN W A D G n Δ Γ Α τs[i] τs'[i]) → InGN W A D G n Δ Γ Α v₀ v₁ →
    SubGN W A D G n Δ Γ Α v₀ v₁ := by
  rintro Γ Α v₀ v₁ τs τs' rfl rfl hlen h hin ι w ha hm
  have hin' := hin ι w ha hm
  simp only [shareIn_tuple] at hin' ⊢
  have hl : (τs.map (shareIn ι)).length = (τs'.map (shareIn ι)).length := by simpa using hlen
  refine ⟨leR_tuple (forall₂_of_getElem hl fun i h₁ _ => by simpa using (h i (by simpa using h₁) ι w ha hm).1),
    fun k hk v hv => paysN_tuple (forall₂_of_getElem hl fun i h₁ _ => by
      simpa using (h i (by simpa using h₁) ι w ha hm).2.1 k hk v hv),
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_tuple (forall₂_of_getElem hl fun i h₁ _ => ?_)⟩⟩
  obtain ⟨g, st⟩ := (h i (by simpa using h₁) ι w ha hm).2.2 v hv hΑ
  simpa using headSIn_of hmono g st

theorem subGN_mutLoan (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {α β : Option Lifetime} {τ τ' : Ty}, v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' → LftLe Γ α β →
    SubGN W A D G n Δ Γ Α τ τ' → InGN W A D G n Δ Γ Α v₀ v₁ → SubGN W A D G n Δ Γ Α v₀ v₁ := by
  rintro Γ Α v₀ v₁ α β τ τ' rfl rfl hαβ h hin ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do] at hin' ⊢
  refine ⟨leR_loan r fun v hv hb => hm.le hαβ v hv hb, fun k hk v hv => paysN_loan (fun _ _ e => by cases e)
    (s k hk v hv), fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  obtain ⟨g, st⟩ := h v hv hΑ
  exact headS_loan (headSIn_of hmono g st) fun u hu hb => hm.le hαβ u (hv.trans hu) hb

theorem subGN_mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty},
    v₀ = .mutLoan α τ → LftDead Γ α → SubGN W A D G n Δ Γ Α τ τ' → InGN W A D G n Δ Γ Α v₀ τ' →
    SubGN W A D G n Δ Γ Α v₀ τ' := by
  rintro Γ Α v₀ α τ τ' rfl hd h hin ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hα := hm.dead hd
  simp only [shareIn_mutLoan, toFree?_do] at hin' hα ⊢
  exact ⟨leR_trans (life_dead_leR hα) r, fun k hk v hv => paysN_cont_left (fun _ _ e => by cases e) (s k hk v hv),
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_loan_dead_left (Worlds.dead_mono hv hα) (h v hv hΑ).2⟩⟩

theorem subGN_mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty},
    v₁ = .mutLoan α τ' → SubGN W A D G n Δ Γ Α τ τ' → InGN W A D G n Δ Γ Α τ v₁ → SubGN W A D G n Δ Γ Α τ v₁ := by
  rintro Γ Α v₁ α τ τ' rfl h hin ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do] at hin' ⊢
  exact ⟨leR_loan_right (fun v hv _ => leR_mono r hv) (layout_eq_of_leR r), fun k hk v hv => paysN_cont_right
    (s k hk v hv), fun v hv hΑ => ⟨hin' v hv hΑ, headS_loan_right (h v hv hΑ).2⟩⟩

theorem subGN_mutBorrow (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) : ∀ {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty}, v₀ = .mutBorrow α τ_p τ_c →
    v₁ = .mutBorrow β τ'_p τ'_c → LftGe Γ α β → SubGN W A D G n Δ Γ ∅ τ'_p τ_p →
    SubGN W A D G n Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c → InGN W A D G n Δ Γ Α v₀ v₁ →
    SubGN W A D G n Δ Γ Α v₀ v₁ := by
  rintro Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c rfl rfl hl hp hc hin ι w ha hm
  obtain ⟨pr, psim, ps⟩ := hp ι w ha hm
  obtain ⟨cr, csim, cs⟩ := hc ι w ha hm
  have hin' := hin ι w ha hm
  have ep := shapeOf_of_leR pr
  have ec := shapeOf_of_leR cr
  simp only [shareIn_mutBorrow, toFree?_do, Interp.layoutOf, ep, ec] at hin' ⊢
  have hab : ∀ v, w ≤ v → dead v (ι.lft α) → dead v (ι.lft β) := fun v hv => hm.le hl v hv
  have hcd : ∀ v, w ≤ v → dead v (ι.lft α) → ∀ γ ∈ LftSet.filterLe Γ α Α, dead v (ι.lft γ) :=
    fun v hv hd γ hγ => hm.le (LftSet.le_of_mem_filterLe hγ) v hv hd
  refine ⟨leR_ptr (leR_edit_none cr (layout_eq_of_leR pr).symm hab) (.inl rfl),
    fun k hk v hv => paysN_ptr (paysN_edit (csim k hk v hv) (fun hd => upto_of_G le_rfl (cs v hv (hcd v hv hd)).1)
      (fun _ => upto_of_G le_rfl (ps v hv (by simp)).1) (PaysN.refl uptoRefl) (hab v hv) id
      (fun _ h => by simp at h)),
    fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  have hcΑ : ∀ u, v ≤ u → ∀ γ ∈ LftSet.filterLe Γ α Α, dead u (ι.lft γ) :=
    fun u hu => dead_filterLe hm (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)
  refine headS_ptr ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (Cg.edit (fun u' hu' => hab u' (hv.trans (hu.trans hu')))
    (.base (candLeaf_of_headS (cs u (hv.trans hu) (hcΑ u hu)).1 (cs u (hv.trans hu) (hcΑ u hu)).2))
    (.base (candLeaf_of_headS (ps u (hv.trans hu) (by simp)).1 (ps u (hv.trans hu) (by simp)).2)))⟩), ?_⟩
  obtain ⟨gc, sc⟩ := cs v hv (hcΑ v le_rfl)
  obtain ⟨gp, sp⟩ := ps v hv (by simp)
  exact headS_edit (headSIn_of hmono gc sc) (headSIn_of hmono gp sp) (.of_le (le_refl _ _)) rfl
    fun u hu => hab u (hv.trans hu)

end Laws

section Laws2
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem payN_of_droppable {v : W} {x : Sh A} (h : x.Droppable v) {k : Nat} :
    PayN (Upto (CandOf D G) v) (dead v) k x := fun o ho => by
  have c := le_dues h le_rfl ho.toDue
  cases c with
  | base r => exact .single (.inr r)
  | step _ hm _ => simp at hm

theorem forgGN_of_droppable {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
    (h : ∀ (ι : Interp A) (v : W), (shareIn ι τ).Droppable v) : ForgGN W A D G n Δ Γ Α inside τ := fun ι w _ _ =>
  ⟨fun v _ => payN_of_droppable (h ι v), fun _ v _ _ => complete_of_le (h ι v) Share.complete_empty⟩

theorem payN_cont {R : Sh A → Sh A → Prop} {d : A → Bool} {π : Access A BCLeaf Shape} {a : A} {σ : Sh A}
    (hπ : ∀ C P, π ≠ .edit C P) (h : PayN R d n σ) : PayN R d n (.life π a σ) := by
  intro o ho
  cases ho with
  | cont hd => exact h o hd
  | here => exact absurd rfl (hπ _ _)
  | hereTop => exact absurd rfl (hπ _ _)
  | content => exact absurd rfl (hπ _ _)

theorem forgGN_subtype {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ τ' : Ty} (h : SubGN W A D G n Δ Γ Α τ τ')
    (hf : ForgGN W A D G n Δ Γ Α inside τ') : ForgGN W A D G n Δ Γ Α inside τ := by
  intro ι w ha hm
  obtain ⟨-, s, hh⟩ := h ι w ha hm
  obtain ⟨fp, fc⟩ := hf ι w ha hm
  exact ⟨fun v hv => PayN.of_paysN uptoTrans (s n le_rfl v hv) (fp v hv),
    fun hi v hv hΑ => ((hh v hv hΑ).2.summ le_rfl).2.2 (fc hi v hv hΑ)⟩

theorem forgGN_var {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {a : String} (e : v = .var a)
    (hf : TyVarForget Δ a) : ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha _
  rw [shareIn_var]
  exact ⟨fun v hv => ((ha.1 a hf).2 v hv).2, fun _ v hv _ => ((ha.1 a hf).2 v hv).1⟩

theorem forgGN_lit {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {l : Literal.Ty} (e : v = .lit l) :
    ForgGN W A D G n Δ Γ Α inside v := by
  subst e; exact forgGN_of_droppable fun ι v => by simp

theorem forgGN_bot {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (e : v = .bot τ) :
    ForgGN W A D G n Δ Γ Α inside v := by
  subst e; exact forgGN_of_droppable fun ι v => by rw [shareIn_bot]; exact le_refl _ _

theorem forgGN_fnPtr {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {m : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} (e : v = .fnPtr m C τs τ) : ForgGN W A D G n Δ Γ Α inside v := by
  subst e; exact forgGN_of_droppable fun ι v => by rw [shareIn_fnPtr']; exact droppable_fn

theorem forgGN_symbolic {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {s : SymbolicId} {l : Literal.Ty}
    (e : v = .symbolic s l) : ForgGN W A D G n Δ Γ Α inside v := by
  subst e; exact forgGN_of_droppable fun ι v => by simp only [shareIn_symbolic]; exact droppable_symLeaf _ _

theorem forgGN_shrBorrow {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}
    (e : v = .shrBorrow β τ) : ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w _ _
  rw [shareIn_shrBorrow']
  refine ⟨fun v _ o ho => ?_, fun _ _ _ _ => Share.complete_ptr⟩
  cases ho with
  | ptr hd => cases hd with | cont hd => cases hd

theorem forgGN_box {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (e : v = .box τ)
    (h : ForgGN W A D G n Δ Γ Α true τ) : ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_box]
  exact ⟨fun v hv => payN_ptr ((h ι w ha hm).1 v hv), fun _ _ _ _ => Share.complete_ptr⟩

theorem forgGN_tuple {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τs : List Ty} (e : v = .tuple τs)
    (h : ∀ i (hi : i < τs.length), ForgGN W A D G n Δ Γ Α inside τs[i]) : ForgGN W A D G n Δ Γ Α inside v := by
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

theorem forgGN_mutLoan {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}
    (e : v = .mutLoan β τ) (h : ForgGN W A D G n Δ Γ Α inside τ) (hi : inside = true ∨ LftDead Γ β) :
    ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do]
  refine ⟨fun v hv => payN_cont (fun _ _ e => by cases e) ((h ι w ha hm).1 v hv), fun hi' v hv hΑ => ?_⟩
  rcases hi with hi | hd
  · simp [hi] at hi'
  · rw [Share.complete_life_iff]
    exact ⟨Worlds.dead_mono hv (hm.dead hd), (h ι w ha hm).2 hi' v hv hΑ⟩

theorem forgGN_shrLoan {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}
    (e : v = .shrLoan β τ) (h : ForgGN W A D G n Δ Γ (Α ∪ {β}) inside τ)
    (hi : inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) : ForgGN W A D G n Δ Γ Α inside v := by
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

theorem forgGN_mutBorrow {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ_p τ_c : Ty}
    (e : v = .mutBorrow β τ_p τ_c) (h : SubGN W A D G n Δ (Γ.killOpt β) ∅ τ_c τ_p)
    (hf : ForgGN W A D G n Δ Γ (LftSet.filterLe Γ β Α) true τ_c) : ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  simp only [shareIn_mutBorrow, toFree?_do]
  refine ⟨fun v hv => payN_ptr (payN_edit (fun hd => upto_of_G le_rfl
    ((h ι v (ha.future hv) (hm.killOpt hv hd)).2.2 v le_rfl (by simp)).1) (fun _ h => by simp at h)
    ((hf ι w ha hm).1 v hv) (fun o ho => by cases ho)), fun _ _ _ _ => Share.complete_ptr⟩

theorem forgGN_resBorrow {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (e : v = .resBorrow α τ_p β τ_f) (h : ForgGN W A D G n Δ Γ Α inside (.mutBorrow β τ_f τ_p)) :
    ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  have H := (h ι w ha hm).1
  simp only [shareIn_mutBorrow, shareIn_resBorrow, toFree?_do] at H ⊢
  refine ⟨fun v hv o ho => H v hv o ?_, fun _ _ _ _ => Share.complete_ptr⟩
  cases ho with | ptr hd => cases hd with | cont hd => exact .ptr hd

theorem forgGN_cons {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {k : Nat} {τs υs : List Ty}
    (e : v = .cons T k τs υs) (h : ∀ i (hi : i < υs.length), ForgGN W A D G n Δ Γ Α inside υs[i]) :
    ForgGN W A D G n Δ Γ Α inside v := by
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

theorem forgGN_variants {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (e : v = .variants T τs V)
    (h : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length), ForgGN W A D G n Δ Γ Α inside υs[i]) :
    ForgGN W A D G n Δ Γ Α inside v := by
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

theorem forgGN_ifThenElse {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : Ty} {s : SymbolicId}
    (e : v = .ifThenElse s τ₀ τ₁) (h₀ : ForgGN W A D G n Δ Γ Α inside τ₀) (h₁ : ForgGN W A D G n Δ Γ Α inside τ₁) :
    ForgGN W A D G n Δ Γ Α inside v := by
  subst e
  intro ι w ha hm
  rw [shareIn_ifThenElse]
  split
  · split
    · exact h₀ ι w ha hm
    · exact h₁ ι w ha hm
  · exact ⟨fun v _ => payN_of_droppable (by simp [Share.Droppable]; exact le_refl _ _), fun _ v _ _ => by simp⟩

end Laws2

section Laws3
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

/-- Rules whose conclusion is in the order: the heads from the order, the simulation given. -/
theorem subGN_of_le {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty}
    (hle : ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w → ∀ v, w ≤ v → v ⊩ shareIn ι τ ≤ shareIn ι τ')
    (hs : ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w → ∀ k, k ≤ n → ∀ v, w ≤ v →
      PaysN (Upto (CandOf D G) v) (dead v) k (shareIn ι τ) (shareIn ι τ'))
    (hin : InGN W A D G n Δ Γ Α τ τ') : SubGN W A D G n Δ Γ Α τ τ' := fun ι w ha hm =>
  ⟨leR_of_le (hle ι w ha hm w le_rfl), hs ι w ha hm, fun v hv hΑ =>
    ⟨hin ι w ha hm v hv hΑ, headS_of_le (hle ι w ha hm v hv)⟩⟩

theorem paysN_val {R : Sh A → Sh A → Prop} {d : A → Bool} {k : Nat} {c : BCLeaf} {y : Sh A} :
    PaysN R d k (.val c) y := fun _ _ _ _ ho => by cases ho

theorem subGN_literalValue {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {lit : Literal.Val} (e₀ : v₀ = .lit (.val lit))
    (e₁ : v₁ = lit.toType) (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w _ _ v _ => by simpa [Literal.Val.toType] using (val_le_val_iff.2
    (.inr ⟨lit, rfl, rfl⟩) : v ⊩ (Share.val (.lit (Literal.Ty.val lit)) : Share A BCLeaf Shape) ≤ .val (.lit lit.ty)))
    (fun ι w _ _ k _ v _ => ?_) hin
  simp only [shareIn]; exact paysN_val

theorem subGN_symbolicElim {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {s : SymbolicId} {l : Literal.Ty}
    (e₀ : v₀ = .symbolic s l) (e₁ : v₁ = .lit l) (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w _ _ v _ => by simpa using symLeaf_le_val (w := v) (ι.sym s l.shape) l)
    (fun ι w _ _ k _ v _ _ _ _ _ ho => ?_) hin
  simp only [shareIn_symbolic, symLeaf] at ho
  split at ho <;> cases ho <;> simp_all

theorem subGN_resBorrowActivate {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (e₀ : v₀ = .resBorrow α τ_p β τ_f) (e₁ : v₁ = .mutBorrow β τ_f τ_p) (hd : LftDead Γ α)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w _ hm v hv => ?_) (fun ι w _ hm k _ v hv => ?_) hin
  · simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]
    exact le_ptr ((loan_le_dead (Worlds.dead_mono hv (hm.dead hd))).2 (le_refl _ _))
  · simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]
    exact paysN_ptr (paysN_cont_left (fun _ _ e => by cases e) (PaysN.refl uptoRefl))

theorem subGN_resBorrowRight {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (e₀ : v₀ = .mutBorrow β τ_f τ_p) (e₁ : v₁ = .resBorrow α τ_p β τ_f)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w _ hm v hv => ?_) (fun ι w _ hm k _ v hv => ?_) hin
  · simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]
    exact le_ptr (le_loan_iff.2 ⟨rfl, fun _ _ _ => le_refl _ _, fun _ _ _ _ ho => Chain.of_mem (le_refl _) (Share.duesUnder_self ho)⟩)
  · simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]
    exact paysN_ptr (paysN_cont_right (PaysN.refl uptoRefl))

theorem subGN_resLoanDeadRight {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (e₀ : v₀ = .mutLoan β τ_f) (e₁ : v₁ = .resLoan α τ_p τ_c β τ_f) (hd : LftDead Γ α) (c : Compat D τ_c τ_f)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w _ hm v hv => ?_) (fun ι w _ hm k _ v hv => ?_) hin
  · rw [shareIn_resLoan c.toShape]
    simp only [shareIn_mutLoan, toFree?_do]
    exact le_edit_dead (Worlds.dead_mono hv (hm.dead hd)) (le_refl _ _)
  · rw [shareIn_resLoan c.toShape]
    exact paysN_cont_right (PaysN.refl uptoRefl)

theorem subGN_symbolicSubtype {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {s : SymbolicId} {l l' : Literal.Ty}
    (e₀ : v₀ = .symbolic s l) (e₁ : v₁ = .symbolic s l') (h : SubGN W A D G n Δ Γ Α (.lit l) (.lit l'))
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  have hk : ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w → LeafLe.le w (BCLeaf.lit l) (.lit l') :=
    fun ι w ha hm => leafLe_of_leR (by simpa using (h ι w ha hm).1)
  have hs : ∀ (ι : Interp A) (w : W), ArgsN W A D G n Δ ι w → Models ι.lft Γ w → l.shape = l'.shape :=
    fun ι w ha hm => by
      have := LeafLe.lay_eq (hk ι w ha hm)
      simpa [Leaf.lay, FromBC.layoutOf, Ty.shape, Layout.ofShape] using this
  refine subGN_of_le (fun ι w ha hm v hv => ?_) (fun ι w ha hm k _ v _ _ _ _ _ ho => ?_) hin
  · simp only [shareIn_symbolic, hs ι w ha hm]
    exact symLeaf_mono _ (LeafLe.mono hv (hk ι w ha hm))
  · simp only [shareIn_symbolic, symLeaf] at ho
    split at ho <;> cases ho <;> simp_all

theorem subGN_bot {Γ : LftCtx} {Α : LftSet} {v₁ τ τ_b : Ty} (e : v₁ = .bot τ_b) (hf : ForgGN W A D G n Δ Γ Α false τ)
    (c : Compat D τ_b τ) (hin : InGN W A D G n Δ Γ Α τ v₁) : SubGN W A D G n Δ Γ Α τ v₁ := by
  subst e
  intro ι w ha hm
  obtain ⟨hp, hc⟩ := hf ι w ha hm
  have hl : (shareIn ι τ).layout = ι.layoutOf τ_b := by rw [layout_shareIn]; exact layoutOf_eq c.toShape.symm
  have hin' := hin ι w ha hm
  rw [shareIn_bot] at hin' ⊢
  refine ⟨leR_empty hl, fun k hk v hv => paysN_of_payN (PayN.down (hp v hv) hk), fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  rw [← hl]
  exact headS_empty_of fun u hu => hc rfl u (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)

theorem subGN_resLoanActivate {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .mutLoan β τ_f) (hd : LftDead Γ α) (c : Compat D τ_c τ_f)
    (hb : ForgGN W A D G n Δ Γ ∅ false (.mutBorrow α τ_p τ_c)) (ht : TopGN W A D G n Δ Γ τ_c)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hα := hm.dead hd
  have H := (hb ι w ha hm).1
  have hin' := hin ι w ha hm
  rw [shareIn_resLoan c.toShape] at hin' ⊢
  simp only [shareIn_mutLoan, toFree?_do] at hin' hα ⊢
  simp only [shareIn_mutBorrow, toFree?_do] at H
  have hCP : ∀ v, w ≤ v → Upto (CandOf D G) v (shareIn ι τ_c) (shareIn ι τ_p) := fun v hv =>
    H v hv _ (.ptr (Share.DueN.mono (.here (Worlds.dead_mono hv hα)) (Nat.zero_le n)))
  have hC : ∀ k, k ≤ n → ∀ v, w ≤ v → PayN (Upto (CandOf D G) v) (dead v) k (shareIn ι τ_c) :=
    fun k hk v hv o ho => H v hv o (.ptr (.content (Share.DueN.mono ho hk)))
  exact ⟨life_dead_leR hα, fun k hk v hv => paysN_edit_dead (hCP v hv) (upto_of_G le_rfl (ht ι w ha hm v hv))
    (hC k hk v hv) (PaysN.refl uptoRefl),
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_edit_dead (Worlds.dead_mono hv hα) (headS_of_le (le_refl _ _))⟩⟩

theorem subGN_mutLoanRightForget [Kill W A] {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}
    (e : v₁ = .mutLoan α τ') (h : SubGN W A D G n Δ (Γ.killOpt α) Α τ τ') (hf : ForgGN W A D G n Δ Γ Α true τ)
    (hin : InGN W A D G n Δ Γ Α τ v₁) : SubGN W A D G n Δ Γ Α τ v₁ := by
  subst e
  intro ι w ha hm
  have hl : (shareIn ι τ).layout = (shareIn ι τ').layout := layout_eq_of_leR
    (h ι _ (ha.future Kill.le_kill) (hm.killOpt Kill.le_kill Kill.dead_kill)).1
  have hp := (hf ι w ha hm).1
  have hin' := hin ι w ha hm
  simp only [shareIn_mutLoan, toFree?_do] at hin' ⊢
  refine ⟨leR_loan_right (fun u hu hu' => (h ι u (ha.future hu) (hm.killOpt hu hu')).1) hl,
    fun k hk v hv => paysN_of_payN (PayN.down (hp v hv) hk), fun v hv hΑ => ⟨hin' v hv hΑ, fun u hu => ⟨?_, ?_⟩⟩⟩
  · cases hdu : dead u (ι.lft α)
    · rw [Share.hd_alive hdu]
      exact Head.match_none.2 (by rw [Share.layout_hd]; simpa using hl)
    · rw [Share.hd_dead hdu]
      exact ((h ι u (ha.future (hv.trans hu)) (hm.killOpt (hv.trans hu) hdu)).2.2 u le_rfl
        fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)).2 u le_rfl |>.1
  · exact leR_iff.1 (leR_loan_right (w := v) (fun u' hu' hu'' =>
      (h ι u' (ha.future (hv.trans hu')) (hm.killOpt (hv.trans hu') hu'')).1) hl) u hu

theorem subGN_mutBorrowDeadRight {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty}
    (e : v₁ = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α) (hf : ForgGN W A D G n Δ Γ Α false τ₀)
    (c : Compat D τ₀ (.mutBorrow α τ_p τ_c)) (hin : InGN W A D G n Δ Γ Α τ₀ v₁) : SubGN W A D G n Δ Γ Α τ₀ v₁ := by
  subst e
  intro ι w ha hm
  have hα := hm.dead hd
  have hl : (shareIn ι τ₀).layout = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c) := by
    rw [layout_shareIn, layoutOf_eq c.toShape]
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
  obtain ⟨fp, fc⟩ := hf ι w ha hm
  have hin' := hin ι w ha hm
  simp only [shareIn_mutBorrow, toFree?_do] at hin' hα ⊢
  exact ⟨leR_ptr_dead rfl hα hl, fun k hk v hv => paysN_of_payN (PayN.down (fp v hv) hk), fun v hv hΑ => ⟨hin' v hv hΑ,
    headS_ptr_of_dead rfl (Worlds.dead_mono hv hα) (fun u hu => fc rfl u (hv.trans hu)
      fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hl⟩⟩

theorem subGN_shrBorrowDeadRight {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty}
    (e : v₁ = .shrBorrow α τ) (hd : LftDead Γ α) (hf : ForgGN W A D G n Δ Γ Α false τ₀)
    (c : Compat D τ₀ (.shrBorrow α τ)) (hin : InGN W A D G n Δ Γ Α τ₀ v₁) : SubGN W A D G n Δ Γ Α τ₀ v₁ := by
  subst e
  intro ι w ha hm
  have hα := hm.dead hd
  have hl : (shareIn ι τ₀).layout = .ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ) := by
    rw [layout_shareIn, layoutOf_eq c.toShape]
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
  obtain ⟨fp, fc⟩ := hf ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_shrBorrow'] at hin' ⊢
  simp only [toFree?_do] at hin' hα ⊢
  exact ⟨leR_ptr_dead rfl hα hl, fun k hk v hv => paysN_of_payN (PayN.down (fp v hv) hk), fun v hv hΑ => ⟨hin' v hv hΑ,
    headS_ptr_of_dead rfl (Worlds.dead_mono hv hα) (fun u hu => fc rfl u (hv.trans hu)
      fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hl⟩⟩

theorem subGN_shrLoan {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
    (e₀ : v₀ = .shrLoan α τ) (e₁ : v₁ = .shrLoan β τ') (hl : LftLe Γ α β) (h : SubGN W A D G n Δ Γ (Α ∪ {β}) τ τ')
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_shrLoan', shareIn_shrLoan'] at hin' ⊢
  simp only [toFree?_do] at hin' ⊢
  exact ⟨leR_trans show_leR (leR_trans r leR_show), fun k hk v hv => paysN_loan (fun _ _ e => by cases e)
    (s k hk v hv), fun v hv hΑ => ⟨hin' v hv hΑ, headS_show (leR_mono r hv) (fun u hu hb => (h u (hv.trans hu)
      (dead_union (fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hb)).2) fun u hu => hm.le hl u (hv.trans hu)⟩⟩

theorem subGN_shrLoanRight {Γ : LftCtx} {Α : LftSet} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}
    (e : v₁ = .shrLoan α τ') (h : SubGN W A D G n Δ Γ (Α ∪ {α}) τ τ') (hin : InGN W A D G n Δ Γ Α τ v₁) :
    SubGN W A D G n Δ Γ Α τ v₁ := by
  subst e
  intro ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_shrLoan'] at hin' ⊢
  simp only [toFree?_do] at hin' ⊢
  exact ⟨leR_trans r leR_show, fun k hk v hv => paysN_cont_right (s k hk v hv), fun v hv hΑ => ⟨hin' v hv hΑ,
    headS_show_right (leR_mono r hv) fun u hu hb => (h u (hv.trans hu)
      (dead_union (fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)) hb)).2⟩⟩

theorem subGN_shrLoanDeadLeft {Γ : LftCtx} {Α : LftSet} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty}
    (e : v₀ = .shrLoan α τ) (hd : LftDead Γ α) (h : SubGN W A D G n Δ Γ Α τ τ') (hin : InGN W A D G n Δ Γ Α v₀ τ') :
    SubGN W A D G n Δ Γ Α v₀ τ' := by
  subst e
  intro ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  have hα := hm.dead hd
  rw [shareIn_shrLoan'] at hin' ⊢
  simp only [toFree?_do] at hin' hα ⊢
  exact ⟨leR_trans show_leR r, fun k hk v hv => paysN_cont_left (fun _ _ e => by cases e) (s k hk v hv),
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_show_dead_left (Worlds.dead_mono hv hα) (h v hv hΑ).2⟩⟩

theorem subGN_shrLoanSubsumed {Γ : LftCtx} {Α : LftSet} {v₀ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
    (e : v₀ = .shrLoan α τ) (hβ : β ∈ Α) (hαβ : LftLe Γ α β) (h : SubGN W A D G n Δ Γ Α τ τ')
    (hin : InGN W A D G n Δ Γ Α v₀ τ') : SubGN W A D G n Δ Γ Α v₀ τ' := by
  subst e
  intro ι w ha hm
  obtain ⟨r, s, h⟩ := h ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_shrLoan'] at hin' ⊢
  simp only [toFree?_do] at hin' ⊢
  exact ⟨leR_trans show_leR r, fun k hk v hv => paysN_cont_left (fun _ _ e => by cases e) (s k hk v hv),
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_show_dead_left (hm.le hαβ v hv (hΑ β hβ)) (h v hv hΑ).2⟩⟩

end Laws3

section Laws4
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem subGN_cons (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {T : String} {k : Nat} {τs τs' υs υs' : List Ty} (e₀ : v₀ = .cons T k τs υs) (e₁ : v₁ = .cons T k τs' υs')
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length) (h : ∀ i (hi : i < υs.length), SubGN W A D G n Δ Γ Α υs[i] υs'[i])
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hin' := hin ι w ha hm
  simp only [shareIn_cons, hs'] at hin' ⊢
  have hl : (υs.map (shareIn ι)).length = (υs'.map (shareIn ι)).length := by simpa using hlenυ
  refine ⟨leR_con (forall₂_of_getElem hl fun i h₁ _ => by simpa using (h i (by simpa using h₁) ι w ha hm).1),
    fun m hmn v hv => ?_, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · simp only [Share.con]
    refine paysN_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl fun i h₁ _ k hk => by
      simpa using (h i (by simpa using h₁) ι w ha hm).2.1 k (by omega) v hv⟩
  · simp only [Share.con]
    refine headS_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    refine ⟨_, List.mem_singleton_self _, rfl, forall₂_of_getElem hl fun i h₁ _ => ?_⟩
    obtain ⟨g, st⟩ := (h i (by simpa using h₁) ι w ha hm).2.2 v hv hΑ
    simpa using headSIn_of hmono g st

theorem subGN_consAdt [AdtsDecls D] (hD : D.WellFormed) (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {k : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst} (e₀ : v₀ = .cons T k τs υs)
    (e₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hd : D.HasTypeDecl T T_d) (hlenτ : τs.length = τs'.length)
    (hτd : τs'.length = T_d.typeVars.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hk : k < T_d.constructors.length) (hex0 : T_d.ctorExists k = []) (hσ : σ = T_d.substParams αs' τs')
    (hlenυ : υs.length = (T_d.ctor k).fields.length)
    (h : ∀ i (hi : i < υs.length), SubGN W A D G n Δ Γ Α υs[i] (Ty.subst σ (T_d.ctor k).fields[i]))
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w ha hm
  have hsim : ∀ m, m ≤ n → ∀ v, w ≤ v →
      PaysN (Upto (CandOf D G) v) (dead v) m (shareIn ι (.cons T k τs υs)) (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) :=
    fun m hmn v hv => paysN_consAdt hD hd hτd hk hex0 hlenυ fun i hi j hj =>
      (h i hi ι w ha hm).2.1 j (by omega) v hv
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hup : ∀ u : W, u ⊩ _ ≤ _ := fun u => con_le_shareIn_adt0 (ι := ι) (w := u) hD hd (αs := αs') hk hτd hex0
  have hin' := hin ι w ha hm
  refine ⟨?_, hsim, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · rw [shareIn_cons, hs']
    exact leR_trans (leR_con (forall₂_fields hlenυ fun i hi => (h i hi ι w ha hm).1)) (leR_of_le (hup w))
  · rw [shareIn_cons, hs']
    refine HeadS.trans (headS_variant fun x hx => ?_) (headS_of_le (hup v))
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) hlenυ
      fun i hi => headSIn_of hmono ((h i hi ι w ha hm).2.2 v hv hΑ).1 ((h i hi ι w ha hm).2.2 v hv hΑ).2⟩

theorem subGN_variants (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))} (e₀ : v₀ = .variants T τs V)
    (e₁ : v₁ = .variants T τs' V') (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hsub : ∀ m, Variants.lookup V m ≠ Option.none → Variants.lookup V' m ≠ Option.none)
    (hlenυ : ∀ m υs υs', Variants.lookup V m = some υs ∧ Variants.lookup V' m = some υs' → υs.length = υs'.length)
    (h : ∀ m υs υs', Variants.lookup V m = some υs ∧ Variants.lookup V' m = some υs' →
      ∀ i (hi : i < υs.length) (hi' : i < υs'.length), SubGN W A D G n Δ Γ Α υs[i] υs'[i])
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hin' := hin ι w ha hm
  simp only [shareIn_variants, hs'] at hin' ⊢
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
    fun v hv hΑ => ⟨hin' v hv hΑ, headS_variant fun x hx => ?_⟩⟩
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
    obtain ⟨g, st⟩ := (h x.1 υs υs' ⟨hlu, hlu'⟩ i hi hi' ι w ha hm).2.2 v hv hΑ
    simp only [List.getElem_map]
    exact headSIn_of hmono g st

theorem subGN_consVariants {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {k : Nat} {τs υs : List Ty}
    {V : List (Option (List Ty))} (e₀ : v₀ = .cons T k τs υs) (e₁ : v₁ = .variants T τs V)
    (hk : Variants.lookup V k = some υs) (hnone : ∀ k', k' ≠ k → Variants.lookup V k' = Option.none)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_variants_singleton hk hnone] at hin' ⊢
  exact ⟨leR_refl _ _, fun _ _ _ _ => PaysN.refl uptoRefl, fun v hv hΑ => ⟨hin' v hv hΑ, headS_of_le (le_refl _ _)⟩⟩

theorem subGN_variantsCons (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    {T : String} {k : Nat} {τs τs' υs υs' : List Ty} {V : List (Option (List Ty))}
    (e₀ : v₀ = .variants T τs V) (e₁ : v₁ = .cons T k τs' υs') (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hk : Variants.lookup V k = some υs) (hnone : ∀ k', k' ≠ k → Variants.lookup V k' = Option.none)
    (hlenυ : υs.length = υs'.length) (h : ∀ i (hi : i < υs.length), SubGN W A D G n Δ Γ Α υs[i] υs'[i])
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_variants_singleton hk hnone] at hin' ⊢
  exact subGN_cons hmono rfl rfl hlenτ hc hlenυ h (fun ι' w' ha' hm' => by
    have := hin ι' w' ha' hm'
    rwa [shareIn_variants_singleton hk hnone] at this) ι w ha hm

theorem subGN_variantsAdt [AdtsDecls D] (hD : D.WellFormed) (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))} {σ : Subst}
    (e₀ : v₀ = .variants T τs V) (e₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenτ : τs.length = τs'.length) (hτd : τs'.length = T_d.typeVars.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hVlen : V.length = T_d.constructors.length)
    (hex0 : ∀ m υs, Variants.lookup V m = some υs → T_d.ctorExists m = [])
    (hσ : σ = T_d.substParams αs' τs')
    (hlenυ : ∀ m υs, Variants.lookup V m = some υs → υs.length = (T_d.ctor m).fields.length)
    (h : ∀ m υs, Variants.lookup V m = some υs → ∀ i (hi : i < υs.length) (hi' : i < (T_d.ctor m).fields.length),
      SubGN W A D G n Δ Γ Α υs[i] (Ty.subst σ (T_d.ctor m).fields[i]))
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w ha hm
  have hsim : ∀ m, m ≤ n → ∀ v, w ≤ v →
      PaysN (Upto (CandOf D G) v) (dead v) m (shareIn ι (.variants T τs V))
        (shareIn ι (.adt T (αs'.map LftVar.ofOpt) τs')) :=
    fun m hmn v hv => paysN_variantsAdt hD hd hτd hVlen hex0 hlenυ fun k υs hlu i hi hi' j hj =>
      (h k υs hlu i hi hi' ι w ha hm).2.1 j (by omega) v hv
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hup : ∀ u : W, u ⊩ _ ≤ _ := fun u => instAltsOf_le_shareIn_adt0 (ι := ι) (w := u) hD hd (αs := αs') hτd hex0
  have hin' := hin ι w ha hm
  refine ⟨?_, hsim, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · rw [shareIn_variants, hs']
    refine leR_trans (variant_leR_variant fun x hx => ?_) (leR_of_le (hup w))
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    change x.2 = υs.map (shareIn ι) at heq
    have hmlt : x.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
    refine ⟨_, mem_instAltsOf hmlt hlu, rfl, ?_⟩
    rw [heq]
    exact forall₂_fields (hlenυ x.1 υs hlu) fun i hi =>
      (h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).1
  · rw [shareIn_variants, hs']
    refine HeadS.trans (headS_variant fun x hx => ?_) (headS_of_le (hup v))
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp hx
    change x.2 = υs.map (shareIn ι) at heq
    have hmlt : x.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
    refine ⟨_, mem_instAltsOf hmlt hlu, rfl, ?_⟩
    rw [heq]
    exact forall₂_fields (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs' τs'))) (hlenυ x.1 υs hlu)
      fun i hi => headSIn_of hmono ((h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).2.2 v hv hΑ).1
        ((h x.1 υs hlu i hi ((hlenυ x.1 υs hlu) ▸ hi) ι w ha hm).2.2 v hv hΑ).2

theorem subGN_adtStruct [AdtsDecls D] (hD : D.WellFormed) (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs τs' υs : List Ty} {σ : Subst} (e₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs) (e₁ : v₁ = .cons T 0 τs' υs)
    (hd : D.HasTypeDecl T T_d) (h1 : T_d.constructors.length = 1) (hex0 : T_d.ctorExists 0 = [])
    (hlenτ : τs.length = τs'.length)
    (hτd : τs'.length = T_d.typeVars.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hσ : σ = T_d.substParams αs τs) (hlenυ : υs.length = (T_d.ctor 0).fields.length)
    (h : ∀ i (hi : i < υs.length), SubGN W A D G n Δ Γ Α (Ty.subst σ (T_d.ctor 0).fields[i]) υs[i])
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w ha hm
  have hτd' : τs.length = T_d.typeVars.length := hlenτ.trans hτd
  have hz := allZero_of_struct h1 hex0
  have hsim : ∀ m, m ≤ n → ∀ v, w ≤ v →
      PaysN (Upto (CandOf D G) v) (dead v) m (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (.cons T 0 τs' υs)) :=
    fun m hmn v hv => paysN_adtStruct hD hd hτd' h1 hex0 hlenυ fun i hi j hj => (h i hi ι w ha hm).2.1 j (by omega) v hv
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hdown : ∀ u : W, u ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤ .con (.adt T (τs.map ι.shapeOf)) 0
      ((T_d.ctor 0).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) := fun u => by
    have := shareIn_adt_le_inst (ι := ι) (w := u) hD hd (αs := αs) hτd' hz
    rwa [instAlts_struct h1] at this
  have hin' := hin ι w ha hm
  refine ⟨?_, hsim, fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  · rw [shareIn_cons, ← hs']
    exact leR_trans (leR_of_le (hdown w)) (leR_con (forall₂_fields' hlenυ fun i hi => (h i hi ι w ha hm).1))
  · rw [shareIn_cons, ← hs']
    refine HeadS.trans (headS_of_le (hdown v)) ?_
    simp only [Share.con]
    refine headS_variant fun x hx => ?_
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨_, List.mem_singleton_self _, rfl, forall₂_fields' (g := fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))
      hlenυ fun i hi => headSIn_of hmono ((h i hi ι w ha hm).2.2 v hv hΑ).1 ((h i hi ι w ha hm).2.2 v hv hΑ).2⟩

theorem forgGN_struct [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {σ : Subst}
    (e : v = .adt T (αs.map LftVar.ofOpt) τs) (hd : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (h1 : T_d.constructors.length = 1) (hex0 : T_d.ctorExists 0 = []) (hσ : σ = T_d.substParams αs τs)
    (h : ∀ k (hk : k < (T_d.ctor 0).fields.length), ForgGN W A D G n Δ Γ Α inside (Ty.subst σ (T_d.ctor 0).fields[k])) :
    ForgGN W A D G n Δ Γ Α inside v := by
  subst e hσ
  intro ι w ha hm
  have hz := allZero_of_struct h1 hex0
  have hdown : ∀ u : W, u ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤
      .con (.adt T (τs.map ι.shapeOf)) 0 ((T_d.ctor 0).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) :=
    fun u => by
      have := shareIn_adt_le_inst (ι := ι) (w := u) hD hd (αs := αs) hlenτ.symm hz
      rwa [instAlts_struct h1] at this
  have hf : ∀ υ ∈ (T_d.ctor 0).types, ForgGN W A D G n Δ Γ Α inside (Ty.subst (T_d.substParams αs τs) υ) :=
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

theorem subGN_ifThenElse {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}
    (e₀ : v₀ = .ifThenElse s τ₀ τ₁) (e₁ : v₁ = .ifThenElse s τ'₀ τ'₁) (h₀ : SubGN W A D G n Δ Γ Α τ₀ τ'₀)
    (h₁ : SubGN W A D G n Δ Γ Α τ₁ τ'₁) (hs₀ : τ₀.shape = τ'₀.shape) (hs₁ : τ₁.shape = τ'₁.shape)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hin' := hin ι w ha hm
  rw [shareIn_ifThenElse, shareIn_ifThenElse] at hin' ⊢
  by_cases he : τ₀.shape = τ₁.shape
  · rw [if_pos he, if_pos (hs₀.symm.trans (he.trans hs₁))] at hin' ⊢
    split
    · rename_i hc; simp only [hc, ↓reduceIte] at hin'
      obtain ⟨r, s, st⟩ := h₀ ι w ha hm
      exact ⟨r, s, fun v hv hΑ => ⟨hin' v hv hΑ, (st v hv hΑ).2⟩⟩
    · rename_i hc; simp only [hc, ↓reduceIte] at hin'
      obtain ⟨r, s, st⟩ := h₁ ι w ha hm
      exact ⟨r, s, fun v hv hΑ => ⟨hin' v hv hΑ, (st v hv hΑ).2⟩⟩
  · rw [if_neg he, if_neg fun e => he (hs₀.trans (e.trans hs₁.symm)), layoutOf_eq hs₀] at hin' ⊢
    exact ⟨leR_refl _ _, fun _ _ _ _ => PaysN.refl uptoRefl, fun v hv hΑ => ⟨hin' v hv hΑ, headS_of_le (le_refl _ _)⟩⟩

end Laws4

section Laws5
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

theorem subGN_resBorrow (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty}
    (e₀ : v₀ = .resBorrow α τ_p β τ_f) (e₁ : v₁ = .resBorrow α' τ'_p β' τ'_f) (hα : LftLe Γ α α') (hβ : LftGe Γ β β')
    (hp : SubGN W A D G n Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p) (hf : SubGN W A D G n Δ Γ ∅ τ'_f τ_f)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  obtain ⟨pr, psim, ps⟩ := hp ι w ha hm
  obtain ⟨fr, fsim, fs⟩ := hf ι w ha hm
  have hin' := hin ι w ha hm
  have ep := shapeOf_of_leR pr
  have ef := shapeOf_of_leR fr
  simp only [shareIn_resBorrow, toFree?_do, Interp.layoutOf, ep, ef] at hin' ⊢
  have hb : ∀ v, w ≤ v → dead v (ι.lft β) → dead v (ι.lft β') := fun v hv => hm.le hβ v hv
  have ha' : ∀ v, w ≤ v → dead v (ι.lft α') → dead v (ι.lft α) := fun v hv => hm.le hα v hv
  have hpd : ∀ v, w ≤ v → dead v (ι.lft β) → ∀ γ ∈ LftSet.filterLe Γ β Α, dead v (ι.lft γ) :=
    fun v hv hd γ hγ => hm.le (LftSet.le_of_mem_filterLe hγ) v hv hd
  refine ⟨leR_ptr (leR_loan (leR_edit_none pr (layout_eq_of_leR fr).symm hb) ha') (.inl rfl),
    fun k hk v hv => paysN_ptr (paysN_loan (fun _ _ e => by cases e) (paysN_edit (psim k hk v hv)
      (fun hd => upto_of_G le_rfl (ps v hv (hpd v hv hd)).1) (fun _ => upto_of_G le_rfl (fs v hv (by simp)).1)
      (PaysN.refl uptoRefl) (hb v hv) id (fun _ h => by simp at h))), fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
  have hpΑ : ∀ u, v ≤ u → ∀ γ ∈ LftSet.filterLe Γ β Α, dead u (ι.lft γ) :=
    fun u hu => dead_filterLe hm (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)
  have cell : ∀ u, v ≤ u → Cg D (CandLeaf G) u
      (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f)) (ι.lft β) (.none (Layout.ofShape (ι.shapeOf τ'_p))))
      (.life (.edit (shareIn ι τ'_p) (shareIn ι τ'_f)) (ι.lft β') (.none (Layout.ofShape (ι.shapeOf τ'_p)))) :=
    fun u hu => Cg.edit (fun u' hu' => hb u' (hv.trans (hu.trans hu')))
      (.base (candLeaf_of_headS (ps u (hv.trans hu) (hpΑ u hu)).1 (ps u (hv.trans hu) (hpΑ u hu)).2))
      (.base (candLeaf_of_headS (fs u (hv.trans hu) (by simp)).1 (fs u (hv.trans hu) (by simp)).2))
  obtain ⟨gp, sp⟩ := ps v hv (hpΑ v le_rfl)
  obtain ⟨gf, sf⟩ := fs v hv (by simp)
  have sc : HeadSIn (CandOf D G) v _ _ := ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (cell u hu)⟩),
    headS_edit (headSIn_of hmono gp sp) (headSIn_of hmono gf sf) (.of_le (le_refl _ _)) rfl
      fun u hu => hb u (hv.trans hu)⟩
  exact headS_ptr ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (Cg.loan (fun u' hu' => ha' u' (hv.trans (hu.trans hu')))
    (cell u hu))⟩), headS_loan sc fun u hu => ha' u (hv.trans hu)⟩

theorem subGN_resLoan (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f) (hα : LftGe Γ α α')
    (hβ : LftLe Γ β β') (hp : SubGN W A D G n Δ Γ ∅ τ'_p τ_p)
    (hc : SubGN W A D G n Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c) (hf : SubGN W A D G n Δ Γ Α τ_f τ'_f)
    (ec : τ_c.shape = τ'_c.shape) (ef : τ_f.shape = τ'_f.shape)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  intro ι w ha hm
  have hin' := hin ι w ha hm
  by_cases he : τ_c.shape = τ_f.shape
  · rw [shareIn_resLoan he, shareIn_resLoan (ec.symm.trans (he.trans ef))] at hin' ⊢
    simp only [toFree?_do] at hin' ⊢
    obtain ⟨pr, psim, ps⟩ := hp ι w ha hm
    obtain ⟨cr, csim, cs⟩ := hc ι w ha hm
    obtain ⟨fr, fsim, fs⟩ := hf ι w ha hm
    have hab : ∀ v, w ≤ v → dead v (ι.lft α) → dead v (ι.lft α') := fun v hv => hm.le hα v hv
    have hbb : ∀ v, w ≤ v → dead v (ι.lft β') → dead v (ι.lft β) := fun v hv => hm.le hβ v hv
    refine ⟨leR_edit cr (layout_eq_of_leR pr).symm (leR_loan fr hbb) hab, fun k hk v hv => paysN_edit (csim k hk v hv)
      (fun hd => upto_of_G le_rfl (cs v hv (filterLe_dead_of_lft hm hv hd)).1)
      (fun _ => upto_of_G le_rfl (ps v hv (by simp)).1)
      (paysN_loan (fun _ _ e => by cases e) (fsim k hk v hv)) (hab v hv) id
      (fun _ _ => by rw [layout_eq_of_leR cr]; exact uptoRefl _), fun v hv hΑ => ⟨hin' v hv hΑ, ?_⟩⟩
    obtain ⟨gc, sc⟩ := cs v hv (filterLe_dead_of_set hm hv hΑ)
    obtain ⟨gp, sp⟩ := ps v hv (by simp)
    obtain ⟨gf, sf⟩ := fs v hv hΑ
    refine headS_edit (headSIn_of hmono gc sc) (headSIn_of hmono gp sp)
      ⟨fun u hu => .single (.inl ⟨u, le_rfl, .inr (Cg.loan (fun u' hu' => hbb u' (hv.trans (hu.trans hu')))
        (.base (candLeaf_of_headS (hmono _ _ _ _ hu gf) (sf.mono hu))))⟩), headS_loan (headSIn_of hmono gf sf)
          fun u hu => hbb u (hv.trans hu)⟩
      (by simpa using layout_eq_of_leR fr) fun u hu => hab u (hv.trans hu)
  · rw [shareIn_resLoan_ne he, shareIn_resLoan_ne fun e => he (ec.trans (e.trans ef.symm)), layoutOf_eq ec] at hin' ⊢
    exact ⟨leR_refl _ _, fun _ _ _ _ => PaysN.refl uptoRefl, fun v hv hΑ => ⟨hin' v hv hΑ, headS_of_le (le_refl _ _)⟩⟩

theorem forgGN_resLoan {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Ty} (e : v = .resLoan α τ_p τ_c β τ_f) (hb : ForgGN W A D G n Δ Γ Α inside (.mutBorrow α τ_p τ_c))
    (hl : ForgGN W A D G n Δ Γ Α inside (.mutLoan β τ_f)) (ht : TopGN W A D G n Δ Γ τ_c) :
    ForgGN W A D G n Δ Γ Α inside v := by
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
      | hereTop _ _ => exact upto_of_G le_rfl (ht ι w ha hm v hv)
      | content hd => exact Hb v hv o (.ptr (.content hd))
      | cont hd => exact Hl v hv o hd
    · have h₂ := Hc hi v hv hΑ
      have hs := Share.silent_eq_false_of_complete h₂
      rw [Share.complete_life_iff]
      exact (Bool.eq_false_or_eq_true _).elim (fun h => .inl ⟨h, h₂⟩) (fun h => .inr ⟨h, hs⟩)
  · intro ι w _ _
    rw [shareIn_resLoan_ne he]
    exact ⟨fun v _ => payN_of_droppable (Share.droppable_absurdOf _), fun _ v _ _ =>
      complete_of_le (Share.droppable_absurdOf (w := v) _) Share.complete_empty⟩

theorem subGN_fnPtr [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {τ_fn τ'_fn : Ty} {m m' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} (e₀ : τ_fn = .fnPtr m C τs τ)
    (e₁ : τ'_fn = .fnPtr m' C' τs' τ') (hder : SubtypeM D Δ Γ ∅ .fnptr τ_fn τ'_fn) (hwf : τ_fn.WellFormed D Δ)
    (hin : InGN W A D G n Δ Γ Α τ_fn τ'_fn) : SubGN W A D G n Δ Γ Α τ_fn τ'_fn := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w ha hm v hv =>
    fnNode_le hD hder hwf ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ ha.2.1 ha.2.2 hm v hv) (fun ι w _ _ k _ v _ => ?_) hin
  simp only [shareIn_fnPtr']; exact fun _ _ _ _ ho => by cases ho

end Laws5

section Raw
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

/-- The raw interpretation reads every variable as an absurd share: its arguments are at every budget. -/
theorem argsN_raw (hfin : Δ.names.Finite) (ι : Interp A) (w : W) : ArgsN W A D G n Δ ι.raw w :=
  ⟨fun a _ => ⟨.actual (Share.droppable_absurdOf _), fun v _ =>
    ⟨complete_of_le (Share.droppable_absurdOf (w := v) _) Share.complete_empty,
      payN_of_droppable (Share.droppable_absurdOf _)⟩⟩, hfin, fun a => .inr fun h => h a .var⟩

theorem shape_eq_of_subGN {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : SubGN W A D G n Δ Γ Α τ τ') {ι : Interp A} {w : W}
    (hfin : Δ.names.Finite) (hm : Models ι.lft Γ w) : τ.shape = τ'.shape := by
  have := shapeOf_of_leR (h ι.raw w (argsN_raw hfin ι w) hm).1
  rwa [Interp.shapeOf_raw, Interp.shapeOf_raw] at this

theorem subGN_ifThenElse' {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}
    (e₀ : v₀ = .ifThenElse s τ₀ τ₁) (e₁ : v₁ = .ifThenElse s τ'₀ τ'₁) (h₀ : SubGN W A D G n Δ Γ Α τ₀ τ'₀)
    (h₁ : SubGN W A D G n Δ Γ Α τ₁ τ'₁) (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ :=
  fun ι w ha hm => subGN_ifThenElse e₀ e₁ h₀ h₁ (shape_eq_of_subGN h₀ ha.2.1 hm) (shape_eq_of_subGN h₁ ha.2.1 hm) hin ι w ha hm

theorem subGN_resLoan' (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f) (hα : LftGe Γ α α')
    (hβ : LftLe Γ β β') (hp : SubGN W A D G n Δ Γ ∅ τ'_p τ_p)
    (hc : SubGN W A D G n Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c) (hf : SubGN W A D G n Δ Γ Α τ_f τ'_f)
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ :=
  fun ι w ha hm => subGN_resLoan hmono e₀ e₁ hα hβ hp hc hf (shape_eq_of_subGN hc ha.2.1 hm) (shape_eq_of_subGN hf ha.2.1 hm)
    hin ι w ha hm

theorem subGN_fnPtr' [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {τ_fn τ'_fn : Ty}
    (hf : ∃ m C τs τ, τ_fn = .fnPtr m C τs τ) (hf' : ∃ m C τs τ, τ'_fn = .fnPtr m C τs τ)
    (hder : SubtypeM D Δ Γ ∅ .fnptr τ_fn τ'_fn) (hwf : τ_fn.WellFormed D Δ) (hin : InGN W A D G n Δ Γ Α τ_fn τ'_fn) :
    SubGN W A D G n Δ Γ Α τ_fn τ'_fn := by
  obtain ⟨m, C, τs, τ, e₀⟩ := hf
  obtain ⟨m', C', τs', τ', e₁⟩ := hf'
  exact subGN_fnPtr hD e₀ e₁ hder hwf hin

end Raw

section Shr
variable {W A : Type} [Worlds W A] {D : DeclCtx} {G : Rel W A BCLeaf Shape} {Δ : TyVarCtx} {n : Nat}

/-- `Subtype-SharedBorrow`: the premise in the reader's order only (`subtype_subR`), no due on the left. -/
theorem subGN_shrBorrow {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
    (e₀ : v₀ = .shrBorrow α τ) (e₁ : v₁ = .shrBorrow β τ') (hl : LftGe Γ α β) (hR : SubR W A Γ τ τ')
    (hin : InGN W A D G n Δ Γ Α v₀ v₁) : SubGN W A D G n Δ Γ Α v₀ v₁ := by
  subst e₀ e₁
  refine subGN_of_le (fun ι w ha hm v hv => ?_) (fun ι w _ hm k _ v _ _ _ _ _ ho => ?_) hin
  · have h' := hR ι w ha.2.2 hm
    have e := shapeOf_of_leR h'
    rw [shareIn_shrBorrow', shareIn_shrBorrow']
    simp only [toFree?_do, Interp.layoutOf, e]
    exact le_reader (leR_mono h' hv) fun u hu => hm.le hl u (hv.trans hu)
  · rw [shareIn_shrBorrow'] at ho
    cases ho with | ptr hd => cases hd with | cont hd => cases hd

end Shr

end BorrowCheck.BL.Sound
