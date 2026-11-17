module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesActLift121

@[expose] public section

/-! # VGE: the value-level guided erasure (round m123D)

Proof-only (`reports/bc3-wD-m123.md`, design `reports/bc3-wC-m117.md` §5 (b), §6). A value-level
counterpart of `BC.SnapErasure`: a value is rewritten by

* **hides** — a visible shared loan whose lifetime is subsumed (live) at the index becomes hidden
  (Subtype-SharedLoan with `vis' = false`);
* **stored-type extensions** — the stored future sequence of a loan / the promise sequence of a
  reserved borrow is extended by one erased view (Subtype-MutableLoan, -ReservedBorrow, …), and the
  stored single views of dead / pinned / cyclic / activated borrows and loans and of the inactive
  branch of a conditional are moved to an erased view (their own rules);
* **in-place unfolds** — a folded ADT with no hidden lifetime becomes a constructor value with the
  same fields (Subtype-Adt with `cons = false`, `cons' = true`);

closed under the congruences of the loan spine. Every constructor is ONE LLBCα rule instance (its
side premises are carried by the constructor), so `Value.VGE_m123D.subtype` is immediate.

The relation is indexed by the LLBCα index (the index of well-formedness and of the LLBCα rules:
`filterLe (some α₀)` below a live mutable borrow and a reserved loan's content, `filterLe (some β₀)`
for a reserved borrow's promise, `insert δ` below a visible shared loan). BC's erasure flows at the
CURRENT lifetimes (`filterLe α`, `filterLe β`), which are below the initial ones, so an erasure
guiding a VGE always sits at an index contained in VGE's.

What VGE never does (and what makes the counts and the rider work): it creates or removes no
borrow, loan, bottom or variable node; it never changes a borrow's header (loan id, lifetimes,
promise); it never re-reserves a loan; it never releases the content of a virtual mutable loan.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m123D): a stored future / promise sequence `τs` extended by at most one view
    that is a BC shared-loan erasure (at some index) of the latest one. -/
def StoredErase_m123D (D : BC.DeclCtx) (Γ : BC.LftCtx) (τ₀ : BC.Ty) (τs τs' : List BC.Ty) :
    Prop :=
  τs' = τs ∨ ∃ τ' X, τs' = τs ++ [τ'] ∧ BC.SnapErasure D Γ X (latestFuture τ₀ τs) τ'

theorem Values.hidden_mem_m123D {η : Lifetime} :
    ∀ {vs : List Value} {i : Nat} (hi : i < vs.length), η ∈ vs[i].hidden → η ∈ Values.hidden vs
  | _ :: _, 0, _, h => by simp only [Values.hidden, List.mem_append]; exact .inl h
  | _ :: vs, i + 1, hi, h => by
      simp only [Values.hidden, List.mem_append]
      exact .inr (Values.hidden_mem_m123D (vs := vs) (by simp at hi; omega) h)

theorem latestFuture_append_m123D : ∀ (τ₀ τ' : BC.Ty) (τs : List BC.Ty),
    latestFuture τ₀ (τs ++ [τ']) = τ'
  | _, _, [] => rfl
  | _, τ', τ :: τs => by
      simp only [List.cons_append, latestFuture]
      exact latestFuture_append_m123D τ τ' τs

theorem StoredErase_m123D.prefix_m123D {Γ : BC.LftCtx} {τ₀ : BC.Ty} {τs τs' : List BC.Ty}
    (h : StoredErase_m123D D Γ τ₀ τs τs') : List.IsPrefix τs τs' := by
  rcases h with rfl | ⟨τ', X, rfl, -⟩
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

/-- Proof-only (round m123D): a stored single view moved to a BC shared-loan erasure of it (at
    some index). -/
def TyErase_m123D (D : BC.DeclCtx) (Γ : BC.LftCtx) (τ τ' : BC.Ty) : Prop :=
  ∃ X, BC.SnapErasure D Γ X τ τ'

/-- Proof-only (round m123D): **the value-level guided erasure** `Γ, A ⊢ v ⇝ v'` (see the module
    docstring). Each constructor is one LLBCα subtyping rule instance at the index `A`; the side
    premises of the rule are carried. -/
inductive Value.VGE_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → Value → Prop where
  | refl {A : BC.LftSet} {v : Value} : Value.VGE_m123D D Δ Γ A v v
  /-- A hide: Subtype-SharedLoan with `vis = true`, `vis' = false`. -/
  | hide {A : BC.LftSet} {ℓ : LoanId} {δ : Option Lifetime} {w w' : Value} :
      (∃ γ ∈ A, BC.LftLe Γ δ γ ∧ ¬ BC.LftDead Γ γ) →
      Value.VGE_m123D D Δ Γ A w w' →
      Value.VGE_m123D D Δ Γ A (.shrLoan true ℓ δ w) (.shrLoan false ℓ δ w')
  /-- Subtype-SharedLoan, visibility kept. -/
  | shrLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {δ : Option Lifetime} {w w' : Value} :
      (vis = false → BC.LftDead Γ δ ∨ ∃ γ ∈ A, BC.LftLe Γ δ γ) →
      Value.VGE_m123D D Δ Γ (if vis then insert δ A else A) w w' →
      Value.VGE_m123D D Δ Γ A (.shrLoan vis ℓ δ w) (.shrLoan vis ℓ δ w')
  | box {A : BC.LftSet} {w w' : Value} :
      Value.VGE_m123D D Δ Γ A w w' → Value.VGE_m123D D Δ Γ A (.box w) (.box w')
  | fakeMutLoan {A : BC.LftSet} {α : Option Lifetime} {w w' : Value} :
      Value.VGE_m123D D Δ Γ A w w' →
      Value.VGE_m123D D Δ Γ A (.fakeMutLoan α w) (.fakeMutLoan α w')
  | tuple {A : BC.LftSet} {vs vs' : List Value} (hlen : vs.length = vs'.length) :
      (∀ i (hi : i < vs.length), Value.VGE_m123D D Δ Γ A vs[i] vs'[i]) →
      Value.VGE_m123D D Δ Γ A (.tuple vs) (.tuple vs')
  /-- Subtype-MutableBorrow, header kept, content rewritten at the filtered index. -/
  | mutBorrow {A : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w w' : Value} :
      Value.VGE_m123D D Δ Γ (BC.LftSet.filterLe Γ (some α₀) A) w w' →
      Value.VGE_m123D D Δ Γ A (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')
  /-- Subtype-MutableLoan: the stored future sequence extended. -/
  | mutLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
      {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (vis = false → BC.LftDead Γ (some α)) →
      Value.VGE_m123D D Δ Γ A (.mutLoan vis ℓ α₀ α τ_f τs) (.mutLoan vis ℓ α₀ α τ_f τs')
  /-- Subtype-CyclicMutableLoan: the stored future sequence extended. -/
  | cyclicMutLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (vis = false → BC.LftDead Γ α) →
      Value.VGE_m123D D Δ Γ A (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
        (.cyclicMutLoan vis ℓ Α_c α τ_f τs')
  /-- Subtype-VirtualMutableLoan: the stored future sequence extended, the content kept (so no
      content is released). -/
  | virtualMutLoan {A : BC.LftSet} {α₀ α : Lifetime} {w : Value} {τ_f : BC.Ty}
      {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      BC.Subtype D Δ.toBC (Γ.killOpt (some α₀)) A w.toBC τ_f →
      Forgettable D Δ Γ A true w →
      Value.VGE_m123D D Δ Γ A (.virtualMutLoan α₀ α w τ_f τs) (.virtualMutLoan α₀ α w τ_f τs')
  /-- Subtype-DeadMutableBorrow: the stored current view moved. -/
  | deadMutBorrow {A : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_c' : BC.Ty}
      {v? : Option Value} :
      TyErase_m123D D Γ τ_c τ_c' → BC.Subtype D Δ.toBC Γ ∅ τ_c τ_c' →
      Value.VGE_m123D D Δ Γ A (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?)
        (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c' v?)
  /-- Subtype-CyclicMutableBorrow: the stored current view moved. -/
  | cyclicMutBorrow {A : BC.LftSet} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_c' : BC.Ty} {w : Value} :
      TyErase_m123D D Γ τ_c τ_c' → BC.Subtype D Δ.toBC Γ ∅ τ_c τ_c' →
      Value.VGE_m123D D Δ Γ A (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w)
        (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c' w)
  /-- Subtype-PinnedMutableBorrow: the stored current view moved. -/
  | pinnedMutBorrow {A : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c τ_c' : BC.Ty} {w : Value} :
      TyErase_m123D D Γ τ_c τ_c' → BC.Subtype D Δ.toBC Γ ∅ τ_c τ_c' →
      Value.VGE_m123D D Δ Γ A (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c w)
        (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c' w)
  /-- Subtype-ReservedBorrow: the stored promise sequence extended. -/
  | resBorrow {A : BC.LftSet} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_p τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) A) τ_p τs' →
      (res = false → BC.LftDead Γ (some α)) →
      Value.VGE_m123D D Δ Γ A (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
        (.resBorrow res ℓ α₀ α τ_p τs' β₀ β τ_f_0 τ_f)
  /-- Subtype-CyclicReservedBorrow: the stored promise sequence extended. -/
  | cyclicResBorrow {A : BC.LftSet} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_p τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) A) τ_p τs' →
      Value.VGE_m123D D Δ Γ A (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
        (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs')
  /-- Subtype-ActivatedReservedBorrow: the stored promise moved, the borrow kept. -/
  | activatedResBorrow {A : BC.LftSet} {α β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty}
      {w : Value} :
      TyErase_m123D D Γ τ_p τ_p' →
      BC.Subtype D Δ.toBC Γ A (.resBorrow α τ_p β τ_f) (.resBorrow α τ_p' β τ_f) →
      BC.Subtype D Δ.toBC Γ A w.toBC (.mutBorrow β τ_f τ_p') →
      Value.VGE_m123D D Δ Γ A (.activatedResBorrow α τ_p β τ_f w)
        (.activatedResBorrow α τ_p' β τ_f w)
  /-- Subtype-ReservedLoan, reservation kept: the content rewritten at the filtered index and
      the stored future sequence extended. -/
  | resLoan {A : BC.LftSet} {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {w w' : Value} {vis : Bool}
      {τs τs' : List BC.Ty} :
      Value.VGE_m123D D Δ Γ (BC.LftSet.filterLe Γ (some α₀) A) w w' →
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (res = false → BC.LftDead Γ α) →
      (res = false → Forgettable D Δ Γ ∅ true w') →
      (res = false → BC.Subtype D Δ.toBC Γ ∅ w'.toBC τ_p) →
      (vis = false → BC.LftDead Γ β) →
      Value.VGE_m123D D Δ Γ A (.resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs)
        (.resLoan res ℓ α₀ α τ_p w' vis β₀ β τ_f τs')
  /-- Subtype-CyclicReservedLoan: the stored future sequence extended. -/
  | cyclicResLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f : BC.Ty} {τs τs' : List BC.Ty} {w : Value} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (vis = false → BC.LftDead Γ (some β)) →
      Value.VGE_m123D D Δ Γ A (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w)
        (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs' w)
  /-- Subtype-ActivatedReservedLoan: the stored current and future views moved, the loan
      kept. -/
  | activatedResLoan {A : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c τ_c' τ_f τ_f' : BC.Ty}
      {w : Value} :
      TyErase_m123D D Γ τ_c τ_c' → TyErase_m123D D Γ τ_f τ_f' →
      BC.Subtype D Δ.toBC Γ A (.resLoan α τ_p τ_c β τ_f) (.resLoan α τ_p τ_c' β τ_f') →
      BC.LftDead Γ α →
      BC.Subtype D Δ.toBC Γ A w.toBC (.mutLoan β τ_f') →
      Value.VGE_m123D D Δ Γ A (.activatedResLoan α τ_p τ_c β τ_f w)
        (.activatedResLoan α τ_p τ_c' β τ_f' w)
  /-- Subtype-If-Then-Else: the active branch rewritten, the inactive (stored) one moved. -/
  | ifThenElse {A : BC.LftSet} {s : SymbolicId} {b : Bool} {w w' : Value} {τ_i_0 τ τ' : BC.Ty} :
      Value.VGE_m123D D Δ Γ A w w' → TyErase_m123D D Γ τ τ' → BC.Subtype D Δ.toBC Γ A τ τ' →
      Value.VGE_m123D D Δ Γ A (.ifThenElse s b w τ_i_0 τ) (.ifThenElse s b w' τ_i_0 τ')
  /-- Subtype-Adt between constructor values: the fields rewritten (no anchor, no flag on the
      target, as the rule asks of a constructor value). -/
  | cons {A : BC.LftSet} {T : String} {n : Nat} {τs : List BC.Ty} {vs vs' : List Value}
      {ζ : Option Lifetime} {φ : Bool} (hlen : vs.length = vs'.length) :
      (∀ k (hk : k < vs.length), Value.VGE_m123D D Δ Γ A vs[k] vs'[k]) →
      Value.VGE_m123D D Δ Γ A (.adt T n true none τs vs [] ζ φ)
        (.adt T n true none τs vs' [] none false)
  /-- **The in-place unfold**: Subtype-Adt from a folded value with no hidden lifetime to a
      constructor value, the fields rewritten. -/
  | unfold {A : BC.LftSet} {T : String} {n : Nat} {h : AdtHeader} {τs : List BC.Ty}
      {vs vs' : List Value} {ζ : Option Lifetime} {φ : Bool} (hlen : vs.length = vs'.length) :
      (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.ctorExists n = []) →
      (∀ k (hk : k < vs.length), Value.VGE_m123D D Δ Γ A vs[k] vs'[k]) →
      /- round m126D: the unfolded view is below the folded one at `∅` (the realization's
         fields are below the declared field types; without this an unfold may leave a field
         whose view is typed only at the index, `Tests/M126DRiderCrateScratch.lean`) -/
      BC.Subtype D Δ.toBC Γ ∅ (Value.adt T n true none τs vs' [] none false).toBC
        (Value.adt T n false (some h) τs vs [] ζ φ).toBC →
      Value.VGE_m123D D Δ Γ A (.adt T n false (some h) τs vs [] ζ φ)
        (.adt T n true none τs vs' [] none false)

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **Every VGE is an LLBCα subtyping at its index, for every loan set** (round m123D). -/
theorem subtype {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    ∀ Λ : Finset LoanId, Subtype D Δ Γ A Λ v v' := by
  induction h with
  | refl => exact fun _ => .refl rfl
  | hide hs _ ih =>
      obtain ⟨γ, hγ, hle, -⟩ := hs
      exact fun Λ => .shrLoan rfl rfl .refl (fun _ => .inr ⟨γ, hγ, hle⟩) (ih _)
  | shrLoan hvis _ ih => exact fun Λ => .shrLoan rfl rfl .refl hvis (ih _)
  | box _ ih => exact fun Λ => .box rfl rfl (ih Λ)
  | fakeMutLoan _ ih => exact fun Λ => .fakeMutLoan rfl rfl .refl (ih Λ)
  | tuple hlen _ ih => exact fun Λ => .tuple rfl rfl hlen (fun i hi => ih i hi _)
  | mutBorrow _ ih => exact fun Λ => .mutBorrow rfl rfl .refl .refl (ih _)
  | mutLoan hse hseq hvis =>
      exact fun Λ => .mutLoan rfl rfl .refl hse.prefix_m123D hseq hvis
  | cyclicMutLoan hse hseq hvis =>
      exact fun Λ => .cyclicMutLoan rfl rfl .refl hse.prefix_m123D hseq hvis
  | virtualMutLoan hse hseq hty hfg =>
      exact fun Λ => .virtualMutLoan rfl rfl .refl hse.prefix_m123D (.refl rfl) hseq hty hfg
  | deadMutBorrow _ hc => exact fun Λ => .deadMutBorrow rfl rfl .refl .refl hc
  | cyclicMutBorrow _ hc => exact fun Λ => .cyclicMutBorrow rfl rfl .refl .refl hc
  | pinnedMutBorrow _ hc => exact fun Λ => .pinnedMutBorrow rfl rfl .refl .refl hc
  | resBorrow hse hseq hres =>
      exact fun Λ => .resBorrow rfl rfl .refl .refl hse.prefix_m123D hseq .refl hres
  | cyclicResBorrow hse hseq =>
      exact fun Λ => .cyclicResBorrow rfl rfl .refl hse.prefix_m123D .refl hseq
  | activatedResBorrow _ hrb hb => exact fun Λ => .activatedResBorrow rfl rfl hrb (.refl rfl) hb
  | resLoan _ hse hseq hd hfg hg hvis ih =>
      exact fun Λ => .resLoan rfl rfl .refl .refl .refl (ih _) hse.prefix_m123D hseq hd hfg hg hvis
  | cyclicResLoan hse hseq hvis =>
      exact fun Λ => .cyclicResLoan rfl rfl .refl hse.prefix_m123D hseq hvis
  | activatedResLoan _ _ hrl hd hl => exact fun Λ => .activatedResLoan rfl rfl hrl hd (.refl rfl) hl
  | ifThenElse _ _ hτ ih => exact fun Λ => .ifThenElse rfl rfl (ih Λ) hτ
  | cons hlen _ ih =>
      exact fun Λ => .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => BC.Compat.reflOld rfl)
        (fun _ _ _ _ h => by cases h) (fun h => absurd rfl h) (by simp) (by simp)
        (fun h => absurd rfl h) hlen (fun k hk => ih k hk _) (fun h => by cases h)
  | unfold hlen hT _ _ ih =>
      exact fun Λ => .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => BC.Compat.reflOld rfl)
        (fun _ _ _ _ _ h => by cases h) (fun h => absurd rfl h) (by simp) (by simp)
        (fun _ => hT) hlen (fun k hk => ih k hk _) (fun h => by cases h)

end Value.VGE_m123D

/-! ## Counts, unreserved loans, anchors -/

/-- A list functional built by a binary operation from its head. -/
theorem Values.fold_eq_m123D {β : Type} (F : List Value → β) (f : Value → β) (op : β → β → β)
    (hcons : ∀ v vs, F (v :: vs) = op (f v) (F vs)) :
    ∀ (vs vs' : List Value), vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), f vs'[i] = f vs[i]) → F vs' = F vs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, v' :: vs', hlen, hp => by
      have h0 := hp 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [hcons, hcons, h0]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [Values.fold_eq_m123D F f op hcons vs vs' hlen fun i hi hi' =>
        hp (i + 1) (by simp; omega) (by simp; omega)]

/-- A sum over a list is lowered by a pointwise lowering. -/
theorem Values.sum_le_m123D (F : List Value → Nat) (f : Value → Nat)
    (hcons : ∀ v vs, F (v :: vs) = f v + F vs) :
    ∀ (vs vs' : List Value), vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), f vs'[i] ≤ f vs[i]) → F vs' ≤ F vs
  | [], [], _, _ => le_refl _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, v' :: vs', hlen, hp => by
      rw [hcons, hcons]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := hp 0 (by simp) (by simp)
      have h1 := Values.sum_le_m123D F f hcons vs vs' hlen fun i hi hi' =>
        hp (i + 1) (by simp; omega) (by simp; omega)
      simp only [List.getElem_cons_zero] at h0
      omega

/-- A conjunction over a list is transported by a pointwise implication. -/
theorem Values.all_imp_m123D (P : List Value → Prop) (p q : Value → Prop) (Q : List Value → Prop)
    (hP : ∀ v vs, P (v :: vs) ↔ p v ∧ P vs) (hQ : ∀ v vs, Q (v :: vs) ↔ q v ∧ Q vs)
    (hnil : Q []) :
    ∀ (vs vs' : List Value), vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), p vs[i] → q vs'[i]) → P vs → Q vs'
  | [], [], _, _, _ => hnil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | v :: vs, v' :: vs', hlen, hp, h => by
      rw [hP] at h
      rw [hQ]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact ⟨hp 0 (by simp) (by simp) h.1, Values.all_imp_m123D P p q Q hP hQ hnil vs vs' hlen
        (fun i hi hi' => hp (i + 1) (by simp; omega) (by simp; omega)) h.2⟩

/-- Proof-only (round m123D): **the six components of `Env.lt6_m97D` at a node** — the first four
    equal, the last two (folded nodes, visible shared loans) not raised. -/
structure Value.SixLe_m123D (v' v : Value) : Prop where
  openMb : v'.openMbCount = v.openMbCount
  rlTrue : v'.rlTrueCount = v.rlTrueCount
  openP : v'.openNodesP_m79C = v.openNodesP_m79C
  open72 : v'.openNodes_m72D = v.openNodes_m72D
  folded : v'.foldedCnt_m81D ≤ v.foldedCnt_m81D
  visShr : v'.visShr_m81D ≤ v.visShr_m81D

theorem Values.sixLe_m123D {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length) (hi' : i < vs'.length), Value.SixLe_m123D vs'[i] vs[i]) :
    Values.openMbCount vs' = Values.openMbCount vs ∧
      Values.rlTrueCount vs' = Values.rlTrueCount vs ∧
      Values.openNodesP_m79C vs' = Values.openNodesP_m79C vs ∧
      Values.openNodes_m72D vs' = Values.openNodes_m72D vs ∧
      Values.foldedCnt_m81D vs' ≤ Values.foldedCnt_m81D vs ∧
      Values.visShr_m81D vs' ≤ Values.visShr_m81D vs :=
  ⟨Values.fold_eq_m123D Values.openMbCount Value.openMbCount (· + ·)
      (fun _ _ => by simp [Values.openMbCount]) vs vs' hlen fun i hi hi' => (h i hi hi').openMb,
    Values.fold_eq_m123D Values.rlTrueCount Value.rlTrueCount (· + ·)
      (fun _ _ => by simp [Values.rlTrueCount]) vs vs' hlen fun i hi hi' => (h i hi hi').rlTrue,
    Values.fold_eq_m123D Values.openNodesP_m79C Value.openNodesP_m79C (· + ·)
      (fun _ _ => by simp [Values.openNodesP_m79C]) vs vs' hlen fun i hi hi' => (h i hi hi').openP,
    Values.fold_eq_m123D Values.openNodes_m72D Value.openNodes_m72D (· + ·)
      (fun _ _ => by simp [Values.openNodes_m72D]) vs vs' hlen fun i hi hi' => (h i hi hi').open72,
    Values.sum_le_m123D Values.foldedCnt_m81D Value.foldedCnt_m81D
      (fun _ _ => by simp [Values.foldedCnt_m81D]) vs vs' hlen fun i hi hi' => (h i hi hi').folded,
    Values.sum_le_m123D Values.visShr_m81D Value.visShr_m81D
      (fun _ _ => by simp [Values.visShr_m81D]) vs vs' hlen fun i hi hi' => (h i hi hi').visShr⟩

theorem Value.SixLe_m123D.rfl_m123D {v : Value} : Value.SixLe_m123D v v :=
  ⟨rfl, rfl, rfl, rfl, le_refl _, le_refl _⟩

/-- A node whose six counts are those of its only child, plus a constant. -/
theorem Value.SixLe_m123D.unary_m123D {w w' v v' : Value} (h : Value.SixLe_m123D w' w)
    (h1 : v'.openMbCount + w.openMbCount = v.openMbCount + w'.openMbCount)
    (h2 : v'.rlTrueCount + w.rlTrueCount = v.rlTrueCount + w'.rlTrueCount)
    (h3 : v'.openNodesP_m79C + w.openNodesP_m79C = v.openNodesP_m79C + w'.openNodesP_m79C)
    (h4 : v'.openNodes_m72D + w.openNodes_m72D = v.openNodes_m72D + w'.openNodes_m72D)
    (h5 : v'.foldedCnt_m81D + w.foldedCnt_m81D = v.foldedCnt_m81D + w'.foldedCnt_m81D)
    (h6 : v'.visShr_m81D + w.visShr_m81D ≤ v.visShr_m81D + w'.visShr_m81D) :
    Value.SixLe_m123D v' v := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **Count control** (round m123D): a VGE keeps `openMbCount`, `rlTrueCount` and the two open-node
    counts, and does not raise the number of folded nodes (an unfold lowers it) nor the number of
    visible shared loans (a hide lowers it): no component of `Env.lt6_m97D` rises. -/
theorem sixLe {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    Value.SixLe_m123D v' v := by
  induction h with
  | refl => exact .rfl_m123D
  | hide _ _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega)
        (by simp only [Value.visShr_m81D, ↓reduceIte, Bool.false_eq_true]; omega)
  | shrLoan _ _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | box _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | fakeMutLoan _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | mutBorrow _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | ifThenElse _ _ _ ih =>
      exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
        (by simp only [Value.rlTrueCount]; omega)
        (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
        (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ _ _ _ _ _ _ ih =>
      cases res with
      | true =>
          exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
            (by simp only [Value.rlTrueCount]; omega)
            (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
            (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
      | false =>
          exact ih.unary_m123D (by simp only [Value.openMbCount]; omega)
            (by simp only [Value.rlTrueCount]; omega)
            (by simp only [Value.openNodesP_m79C]; omega) (by simp only [Value.openNodes_m72D]; omega)
            (by simp only [Value.foldedCnt_m81D]; omega) (by simp only [Value.visShr_m81D]; omega)
  | tuple hlen _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | cons hlen _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | unfold hlen _ _ _ ih =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Values.sixLe_m123D hlen fun i hi _ => ih i hi
      exact ⟨by simp [Value.openMbCount, e1], by simp [Value.rlTrueCount, e2],
        by simp [Value.openNodesP_m79C, e3], by simp [Value.openNodes_m72D, e4],
        by simp [Value.foldedCnt_m81D]; omega, by simp [Value.visShr_m81D]; omega⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none =>
          exact ⟨by simp [Value.openMbCount], by simp [Value.rlTrueCount],
            by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
            by simp [Value.foldedCnt_m81D], by simp [Value.visShr_m81D]⟩
      | some w =>
          exact ⟨by simp [Value.openMbCount], by simp [Value.rlTrueCount],
            by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
            by simp [Value.foldedCnt_m81D], by simp [Value.visShr_m81D]⟩
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      exact ⟨by simp [Value.openMbCount], by simp [Value.rlTrueCount],
        by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
        by simp [Value.foldedCnt_m81D], by simp [Value.visShr_m81D]⟩

/-- **The unreserved loans are those of the source** (round m123D): VGE never changes a
    reservation flag. -/
theorem resFalseLoans_eq {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.resFalseLoans = v.resFalseLoans := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.resFalseLoans, ih]
  | resLoan _ _ _ _ _ _ _ ih => simp only [Value.resFalseLoans, ih]
  | tuple hlen _ ih | cons hlen _ ih | unfold hlen _ _ _ ih =>
      simp only [Value.resFalseLoans]
      exact Values.fold_eq_m123D Values.resFalseLoans Value.resFalseLoans (· ++ ·)
        (fun _ _ => by simp [Values.resFalseLoans]) _ _ hlen fun i hi _ => ih i hi
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.resFalseLoans]
      | some w => simp [Value.resFalseLoans]
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.resFalseLoans]

theorem resKept {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v.ResKept v' := fun r hr => by rw [h.resFalseLoans_eq]; exact hr

/-- **The fold anchors** (round m123D): dead and contained anchors are kept (an unfold drops the
    node's anchor, which only helps). -/
theorem anchors {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    ∀ Γa : BC.LftCtx, (v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
      (v.AnchorsContained Γa → v'.AnchorsContained Γa) := by
  induction h with
  | refl => exact fun _ => ⟨id, id⟩
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | ifThenElse _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ih Γa
  | mutBorrow _ ih | resLoan _ _ _ _ _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨(ih Γa).1, fun hc => ⟨(ih _).1 hc.1, (ih Γa).2 hc.2⟩⟩
  | tuple hlen _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨Values.all_imp_m123D _ _ _ _ (fun _ _ => by simp [Values.AnchorsDead])
          (fun _ _ => by simp [Values.AnchorsDead]) trivial _ _ hlen
          (fun i hi _ => (ih i hi Γa).1),
        Values.all_imp_m123D _ _ _ _ (fun _ _ => by simp [Values.AnchorsContained])
          (fun _ _ => by simp [Values.AnchorsContained]) trivial _ _ hlen
          (fun i hi _ => (ih i hi Γa).2)⟩
  | cons hlen _ ih | unfold hlen _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨fun hd => ⟨.emptyDead rfl, Values.all_imp_m123D _ _ _ _
          (fun _ _ => by simp [Values.AnchorsDead]) (fun _ _ => by simp [Values.AnchorsDead])
          trivial _ _ hlen (fun i hi _ => (ih i hi Γa).1) hd.2⟩,
        Values.all_imp_m123D _ _ _ _ (fun _ _ => by simp [Values.AnchorsContained])
          (fun _ _ => by simp [Values.AnchorsContained]) trivial _ _ hlen
          (fun i hi _ => (ih i hi Γa).2)⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      intro Γa
      cases v? with
      | none => exact ⟨fun _ => by simp [Value.AnchorsDead], fun _ => by simp [Value.AnchorsContained]⟩
      | some w =>
          simp only [Value.AnchorsDead, Value.AnchorsContained]
          exact ⟨id, id⟩
  | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow =>
      exact fun _ => ⟨fun _ => by simp [Value.AnchorsDead], fun _ => by simp [Value.AnchorsContained]⟩
  | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | activatedResBorrow | cyclicResLoan
  | activatedResLoan =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨id, id⟩

end Value.VGE_m123D

end BorrowCheck.LLBCA

end
