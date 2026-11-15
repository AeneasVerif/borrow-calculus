/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Factor — extended subtyping factors as unfolds, then
  plain subtyping, then folds (route R2 of `reports/report-reveal.md`, Checkpoint 22).

  A derivation of `𝒟, Δ, Γ, Α, m ⊢^∃_μ τ ≤ τ'` only folds (ExtSubtype-Cons-Adt), unfolds
  (ExtSubtype-Adt-Struct) or forgets in an extended way (the ExtForgettable premises of
  ExtSubtype-Bot, -MutableLoan-Right and -ReservedLoan-Activate) on its unsealed spine: every
  other premise is sealed and erases to plain subtyping (`LLBCA.ExtSubtype.erase`). Along the
  spine, unfold nodes have a constructor on the right and fold nodes one on the left, so the
  derivation splits into
  - `SpineUnfolds`: Adt-Struct unfolds at binders of `Γ.reveal`, under congruences;
  - plain subtyping in `Γ.ctx`;
  - `SpineFolds`: Cons-Adt folds at binders of `Γ.hide` and the three forget nodes, which keep
    their extended forgettability premise verbatim, under congruences.
  The binders of sibling nodes are pairwise disjoint (`PoolSplit`), as in the splits of the
  derivation. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Erase

@[expose] public section

namespace BorrowCheck.LLBCA

open BC

/-- `Ps` distributes pairwise disjoint parts of the pool `P`. -/
def PoolSplit (P : Finset Lifetime) (Ps : List (Finset Lifetime)) : Prop :=
  (∀ k (hk : k < Ps.length), Ps[k] ⊆ P) ∧
  ∀ k j (hk : k < Ps.length) (hj : j < Ps.length), k ≠ j → Disjoint Ps[k] Ps[j]

/-- The unfold stage: `u` is `τ` with Adt-Struct unfolds at spine positions, whose binders are
    pairwise disjoint lifetimes of the pool `R`. -/
inductive SpineUnfolds (D : DeclCtx) : Finset Lifetime → BC.Value → BC.Value → Prop where
  | refl : ∀ {R : Finset Lifetime} {τ u : BC.Value},
      u = τ →
      SpineUnfolds D R τ u
  | box : ∀ {R : Finset Lifetime} {τ u a b : BC.Value},
      τ = .box a →
      u = .box b →
      SpineUnfolds D R a b →
      SpineUnfolds D R τ u
  | mutBorrow : ∀ {R : Finset Lifetime} {τ u a b τ_p : BC.Value} {α : Option Lifetime},
      τ = .mutBorrow α τ_p a →
      u = .mutBorrow α τ_p b →
      SpineUnfolds D R a b →
      SpineUnfolds D R τ u
  | mutLoan : ∀ {R : Finset Lifetime} {τ u a b : BC.Value} {α : Option Lifetime},
      τ = .mutLoan α a →
      u = .mutLoan α b →
      SpineUnfolds D R a b →
      SpineUnfolds D R τ u
  | resLoan : ∀ {R : Finset Lifetime} {τ u a b τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p a β τ_f →
      u = .resLoan α τ_p b β τ_f →
      SpineUnfolds D R a b →
      SpineUnfolds D R τ u
  | ifThenElse : ∀ {R : Finset Lifetime} {τ u a₀ a₁ b₀ b₁ : BC.Value} {s : SymbolId},
      τ = .ifThenElse s a₀ a₁ →
      u = .ifThenElse s b₀ b₁ →
      SpineUnfolds D R a₀ b₀ →
      SpineUnfolds D R a₁ b₁ →
      SpineUnfolds D R τ u
  | tuple : ∀ {R : Finset Lifetime} {τ u : BC.Value} {as bs : List BC.Value}
      {Rs : List (Finset Lifetime)},
      τ = .tuple as →
      u = .tuple bs →
      (hlen : as.length = bs.length) →
      PoolSplit R Rs →
      (hlenR : Rs.length = as.length) →
      (∀ i (hi : i < as.length), SpineUnfolds D Rs[i] as[i] bs[i]) →
      SpineUnfolds D R τ u
  | cons : ∀ {R : Finset Lifetime} {τ u : BC.Value} {T : String} {n : Nat}
      {τs as bs : List BC.Value} {Rs : List (Finset Lifetime)},
      τ = .cons T n τs as →
      u = .cons T n τs bs →
      (hlen : as.length = bs.length) →
      PoolSplit R Rs →
      (hlenR : Rs.length = as.length) →
      (∀ k (hk : k < as.length), SpineUnfolds D Rs[k] as[k] bs[k]) →
      SpineUnfolds D R τ u
  /-- An Adt-Struct unfold at the binders `γ⃗` of the pool. -/
  | adtStruct : ∀ {R : Finset Lifetime} {τ u : BC.Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs us τf : List BC.Value} {γs : List Lifetime}
      {Rs : List (Finset Lifetime)},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      u = .cons T 0 τs us →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      γs.length = (T_d.ctorExists 0).length →
      γs.toFinset ⊆ R →
      γs.Nodup →
      T_d.fieldTypes 0 αs τs (γs.map some) = τf →
      us.length = (T_d.ctor 0).fields.length →
      PoolSplit (R \ γs.toFinset) Rs →
      (hlenR : Rs.length = us.length) →
      (∀ k (hk : k < us.length) (hk' : k < τf.length), SpineUnfolds D Rs[k] τf[k] us[k]) →
      SpineUnfolds D R τ u

/-- The fold stage: `τ'` is `τ` with Cons-Adt folds at spine positions, whose binders are
    pairwise disjoint lifetimes of the pool `H`, and with the forget nodes of ExtSubtype-Bot,
    -MutableLoan-Right and -ReservedLoan-Activate, each keeping its extended forgettability
    premise in a context `Γ'` with `Γ'.ctx = Γ₀` and `Γ'.hide ⊆ H`. With `W = false`, every
    forget node's context neither hides nor reveals (route R1: the forget erases to plain
    forgettability, `LLBCA.ExtForgettable.erase`). -/
inductive SpineFolds (μ : ExtMode) (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (W : Bool) :
    Finset Lifetime → LftSet → SubtypeMode → BC.Value → BC.Value → Prop where
  | refl : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value},
      τ' = τ →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  | box : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' a b : BC.Value},
      τ = .box a →
      τ' = .box b →
      SpineFolds μ D Δ Γ₀ W H Α m a b →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  /-- The current of a mutable borrow, folded under the shared-loan set that the original
      borrow `α` (`α ≥ β`) gave it. -/
  | mutBorrow : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode}
      {τ τ' a b τ_p : BC.Value} {α β : Option Lifetime},
      τ = .mutBorrow β τ_p a →
      τ' = .mutBorrow β τ_p b →
      LftGe Γ₀ α β →
      SpineFolds μ D Δ Γ₀ W H (LftSet.filterLe Γ₀ α Α) m a b →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  | resLoan : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode}
      {τ τ' a b τ_p τ_f : BC.Value} {α α' β : Option Lifetime},
      τ = .resLoan α' τ_p a β τ_f →
      τ' = .resLoan α' τ_p b β τ_f →
      LftGe Γ₀ α α' →
      SpineFolds μ D Δ Γ₀ W H (LftSet.filterLe Γ₀ α Α) m a b →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  | ifThenElse : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode}
      {τ τ' a₀ a₁ b₀ b₁ : BC.Value} {s : SymbolId},
      τ = .ifThenElse s a₀ a₁ →
      τ' = .ifThenElse s b₀ b₁ →
      SpineFolds μ D Δ Γ₀ W H Α m a₀ b₀ →
      SpineFolds μ D Δ Γ₀ W H Α m a₁ b₁ →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  | tuple : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value}
      {as bs : List BC.Value} {Hs : List (Finset Lifetime)},
      τ = .tuple as →
      τ' = .tuple bs →
      (hlen : as.length = bs.length) →
      PoolSplit H Hs →
      (hlenH : Hs.length = as.length) →
      (∀ i (hi : i < as.length), SpineFolds μ D Δ Γ₀ W Hs[i] Α m as[i] bs[i]) →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  | cons : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value}
      {T : String} {n : Nat} {τs as bs : List BC.Value} {Hs : List (Finset Lifetime)},
      τ = .cons T n τs as →
      τ' = .cons T n τs bs →
      (hlen : as.length = bs.length) →
      PoolSplit H Hs →
      (hlenH : Hs.length = as.length) →
      (∀ k (hk : k < as.length), SpineFolds μ D Δ Γ₀ W Hs[k] Α m as[k] bs[k]) →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  /-- A Cons-Adt fold at the binders `γ⃗` of the pool. -/
  | consAdt : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value}
      {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
      {τs τs' υs τf : List BC.Value} {γs : List Lifetime} {Hs : List (Finset Lifetime)},
      τ = .cons T n τs υs →
      τ' = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      γs.length = (T_d.ctorExists n).length →
      γs.toFinset ⊆ H →
      γs.Nodup →
      T_d.fieldTypes n αs' τs' (γs.map some) = τf →
      υs.length = (T_d.ctor n).fields.length →
      PoolSplit (H \ γs.toFinset) Hs →
      (hlenH : Hs.length = υs.length) →
      (∀ k (hk : k < υs.length) (hk' : k < τf.length),
        SpineFolds μ D Δ Γ₀ W Hs[k] Α m υs[k] τf[k]) →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  /-- The forget node of ExtSubtype-Bot. -/
  | bot : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' τ_b : BC.Value}
      {Γ' : ExtLftCtx},
      τ' = .bot τ_b →
      Γ'.ctx = Γ₀ →
      Γ'.hide ⊆ H →
      (W = true ∨ Γ'.hide = ∅ ∧ Γ'.reveal = ∅) →
      ExtForgettable μ D Δ Γ' none Α false τ →
      BC.Compat D τ_b τ →
      (m = .fnptr → ∃ τ'', τ = .bot τ'') →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  /-- The forget node of ExtSubtype-MutableLoan-Right; its sealed premise is erased. -/
  | mutLoanRight : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' τ'' : BC.Value}
      {α : Option Lifetime} {Γ' : ExtLftCtx},
      τ' = .mutLoan α τ'' →
      m ≠ .fnptr →
      SubtypeM D Δ (Γ₀.kill α) Α m τ τ'' →
      Γ'.ctx = Γ₀ →
      Γ'.hide ⊆ H →
      (W = true ∨ Γ'.hide = ∅ ∧ Γ'.reveal = ∅) →
      ExtForgettable μ D Δ Γ' none Α true τ →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'
  /-- The forget node of ExtSubtype-ReservedLoan-Activate; its sealed premise is erased. -/
  | resLoanActivate : ∀ {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value}
      {α β β' : Option Lifetime} {τ_p τ_c τ_f τ'_f : BC.Value} {Γ' : ExtLftCtx},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .mutLoan β' τ'_f →
      m ≠ .fnptr →
      LftDead Γ₀ α →
      LftLe Γ₀ β β' →
      BC.Compat D τ_c τ_f →
      Γ'.ctx = Γ₀ →
      Γ'.hide ⊆ H →
      (W = true ∨ Γ'.hide = ∅ ∧ Γ'.reveal = ∅) →
      ExtForgettable μ D Δ Γ' none ∅ false (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ₀ Α m τ_f τ'_f →
      SpineFolds μ D Δ Γ₀ W H Α m τ τ'

/-! ### Pools -/

theorem PoolSplit.mono {P P' : Finset Lifetime} {Ps : List (Finset Lifetime)}
    (h : PoolSplit P Ps) (hP : P ⊆ P') : PoolSplit P' Ps :=
  ⟨fun k hk => (h.1 k hk).trans hP, h.2⟩

private theorem Split.exists_disjoint {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (h : Γ.Split Γs)
    {k j : Nat} (hk : k < Γs.length) (hj : j < Γs.length) (hkj : k ≠ j) :
    Γs[k].exists ∩ Γs[j].exists = ∅ :=
  h.2.2.2.1 ⟨k, hk⟩ ⟨j, hj⟩ (fun he => hkj (congrArg Fin.val he))

/-- The hide parts of a split distribute its hide pool. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Split.poolHide {Γ : ExtLftCtx} {Γs : List ExtLftCtx}
    (h : Γ.Split Γs) :
    PoolSplit Γ.hide (Γs.map (·.hide)) := by
  refine ⟨fun k hk x hx => ?_, fun k j hk hj hkj => ?_⟩
  · simp only [List.length_map] at hk
    simp only [List.getElem_map] at hx
    exact h.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hx⟩)
  · simp only [List.length_map] at hk hj
    simp only [List.getElem_map]
    rw [Finset.disjoint_iff_inter_eq_empty]
    refine Finset.subset_empty.mp fun x hx => ?_
    rw [← Split.exists_disjoint h hk hj hkj]
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h₁, Finset.mem_union_left _ h₂⟩

/-- The reveal parts of a split distribute its reveal pool. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Split.poolReveal {Γ : ExtLftCtx} {Γs : List ExtLftCtx}
    (h : Γ.Split Γs) :
    PoolSplit Γ.reveal (Γs.map (·.reveal)) := by
  refine ⟨fun k hk x hx => ?_, fun k j hk hj hkj => ?_⟩
  · simp only [List.length_map] at hk
    simp only [List.getElem_map] at hx
    exact h.2.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hx⟩)
  · simp only [List.length_map] at hk hj
    simp only [List.getElem_map]
    rw [Finset.disjoint_iff_inter_eq_empty]
    refine Finset.subset_empty.mp fun x hx => ?_
    rw [← Split.exists_disjoint h hk hj hkj]
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h₁, Finset.mem_union_right _ h₂⟩

theorem SpineUnfolds.mono {D : DeclCtx} {R : Finset Lifetime} {τ u : BC.Value}
    (h : SpineUnfolds D R τ u) : ∀ {R'}, R ⊆ R' → SpineUnfolds D R' τ u := by
  induction h with
  | refl hu => exact fun _ => .refl hu
  | box h₀ h₁ _ ih => exact fun hR => .box h₀ h₁ (ih hR)
  | mutBorrow h₀ h₁ _ ih => exact fun hR => .mutBorrow h₀ h₁ (ih hR)
  | mutLoan h₀ h₁ _ ih => exact fun hR => .mutLoan h₀ h₁ (ih hR)
  | resLoan h₀ h₁ _ ih => exact fun hR => .resLoan h₀ h₁ (ih hR)
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ => exact fun hR => .ifThenElse h₀ h₁ (ih₀ hR) (ih₁ hR)
  | tuple h₀ h₁ hlen hP hlenR hall =>
      exact fun hR => .tuple h₀ h₁ hlen (hP.mono hR) hlenR hall
  | cons h₀ h₁ hlen hP hlenR hall =>
      exact fun hR => .cons h₀ h₁ hlen (hP.mono hR) hlenR hall
  | adtStruct h₀ h₁ hT hlenα hone hlenγ hγ hnd hτf hlenu hP hlenR hall =>
      exact fun hR => .adtStruct h₀ h₁ hT hlenα hone hlenγ (hγ.trans hR) hnd hτf hlenu
        (hP.mono (Finset.sdiff_subset_sdiff hR (subset_refl _))) hlenR hall

theorem SpineFolds.mono {μ : ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {W : Bool}
    {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value}
    (h : SpineFolds μ D Δ Γ₀ W H Α m τ τ') : ∀ {H'}, H ⊆ H' → SpineFolds μ D Δ Γ₀ W H' Α m τ τ' := by
  induction h with
  | refl hu => exact fun _ => .refl hu
  | box h₀ h₁ _ ih => exact fun hH => .box h₀ h₁ (ih hH)
  | mutBorrow h₀ h₁ hge _ ih => exact fun hH => .mutBorrow h₀ h₁ hge (ih hH)
  | resLoan h₀ h₁ hge _ ih => exact fun hH => .resLoan h₀ h₁ hge (ih hH)
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ => exact fun hH => .ifThenElse h₀ h₁ (ih₀ hH) (ih₁ hH)
  | tuple h₀ h₁ hlen hP hlenH hall =>
      exact fun hH => .tuple h₀ h₁ hlen (hP.mono hH) hlenH hall
  | cons h₀ h₁ hlen hP hlenH hall =>
      exact fun hH => .cons h₀ h₁ hlen (hP.mono hH) hlenH hall
  | consAdt h₀ h₁ hT hlenα hlenτ hc hn hlenγ hγ hnd hτf hlenυ hP hlenH hall =>
      exact fun hH => .consAdt h₀ h₁ hT hlenα hlenτ hc hn hlenγ (hγ.trans hH) hnd hτf hlenυ
        (hP.mono (Finset.sdiff_subset_sdiff hH (subset_refl _))) hlenH hall
  | bot h₀ hctx hsub hW hf hc hm => exact fun hH => .bot h₀ hctx (hsub.trans hH) hW hf hc hm
  | mutLoanRight h₀ hm hs hctx hsub hW hf =>
      exact fun hH => .mutLoanRight h₀ hm hs hctx (hsub.trans hH) hW hf
  | resLoanActivate h₀ h₁ hm hd hle hc hctx hsub hW hf hs =>
      exact fun hH => .resLoanActivate h₀ h₁ hm hd hle hc hctx (hsub.trans hH) hW hf hs

/-! ### Inversions and contexts -/

theorem SpineUnfolds.lit_left {D : DeclCtx} {R : Finset Lifetime} {t : Literal.Ty} {u : BC.Value}
    (h : SpineUnfolds D R (.lit t) u) : u = .lit t := by
  cases h with
  | refl hu => exact hu
  | box h₀ => cases h₀
  | mutBorrow h₀ => cases h₀
  | mutLoan h₀ => cases h₀
  | resLoan h₀ => cases h₀
  | ifThenElse h₀ => cases h₀
  | tuple h₀ => cases h₀
  | cons h₀ => cases h₀
  | adtStruct h₀ => cases h₀

theorem SpineFolds.lit_right {μ : ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {W : Bool} {H : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {t : Literal.Ty} {τ : BC.Value}
    (h : SpineFolds μ D Δ Γ₀ W H Α m τ (.lit t)) : τ = .lit t := by
  cases h with
  | refl hu => exact hu.symm
  | box _ h₁ => cases h₁
  | mutBorrow _ h₁ => cases h₁
  | resLoan _ h₁ => cases h₁
  | ifThenElse _ h₁ => cases h₁
  | tuple _ h₁ => cases h₁
  | cons _ h₁ => cases h₁
  | consAdt _ h₁ => cases h₁
  | bot h₁ => cases h₁
  | mutLoanRight h₁ => cases h₁
  | resLoanActivate _ h₁ => cases h₁

theorem ExtMode.sealIfDead_hide_subset (μ : ExtMode) (Γ : ExtLftCtx) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).hide ⊆ Γ.hide := by
  rcases μ.sealIfDead_eq_or Γ α β with he | he
  · rw [he]
  · rw [he]
    exact Finset.empty_subset _

theorem ExtMode.sealIfDead_reveal_subset (μ : ExtMode) (Γ : ExtLftCtx) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).reveal ⊆ Γ.reveal := by
  rcases μ.sealIfDead_eq_or Γ α β with he | he
  · rw [he]
  · rw [he]
    exact Finset.empty_subset _

/-- Choosing the two intermediate lists of a congruence node. -/
private theorem exists_lists {n : Nat} {P : (i : Nat) → i < n → BC.Value → BC.Value → Prop}
    (h : ∀ i (hi : i < n), ∃ u u', P i hi u u') :
    ∃ us us' : List BC.Value, us.length = n ∧ us'.length = n ∧
      ∀ i (hi : i < n) (h₁ : i < us.length) (h₂ : i < us'.length), P i hi us[i] us'[i] := by
  classical
  refine ⟨List.ofFn fun i : Fin n => Classical.choose (h i i.2),
    List.ofFn fun i : Fin n => Classical.choose (Classical.choose_spec (h i i.2)),
    by simp, by simp, fun i hi _ _ => ?_⟩
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (Classical.choose_spec (h i hi))

private theorem fieldTypes_length' (T_d : TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Value) (γs : List (Option Lifetime)) :
    (T_d.fieldTypes n αs τs γs).length = (T_d.ctor n).fields.length := by
  simp [TypeDecl.fieldTypes, Constructor.types]

/-! ### Factorization -/

/-- The factorization of a step whose plain part is given. -/
private theorem factor_of_plain {μ : ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value} (h : SubtypeM D Δ Γ.ctx Α m τ τ') :
    ∃ u u', SpineUnfolds D Γ.reveal τ u ∧ SubtypeM D Δ Γ.ctx Α m u u' ∧
      SpineFolds μ D Δ Γ.ctx true Γ.hide Α m u' τ' :=
  ⟨τ, τ', .refl rfl, h, .refl rfl⟩

/-- **Factorization (route R2).** An extended subtyping step is a sequence of spine unfolds at
    binders of `Γ.reveal`, plain subtyping in `Γ.ctx`, and spine folds and forget nodes at
    binders of `Γ.hide`. -/
theorem ExtSubtype.factor {μ : ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : SubtypeMode} {τ τ' : BC.Value} (h : ExtSubtype μ D Δ Γ Α m τ τ') :
    ∃ u u', SpineUnfolds D Γ.reveal τ u ∧ SubtypeM D Δ Γ.ctx Α m u u' ∧
      SpineFolds μ D Δ Γ.ctx true Γ.hide Α m u' τ' := by
  match h with
  | .refl h₀ h₁ _ => exact factor_of_plain (.refl (h₀.trans h₁.symm))
  | .literalValue h₀ h₁ => exact factor_of_plain (.literalValue h₀ h₁)
  | .transRule h₀ h₁ => exact factor_of_plain (.transRule (h₀.erase rfl rfl) (h₁.erase rfl rfl))
  | .mutBorrow h₀ h₁ hle _ hp hc =>
      obtain ⟨a, b, ha, hab, hb⟩ := hc.factor
      rw [ExtMode.sealIfDead_ctx] at hab hb
      exact ⟨_, _, .mutBorrow h₀ rfl (ha.mono (μ.sealIfDead_reveal_subset _ _ _)),
        .mutBorrow rfl rfl hle (hp.erase rfl rfl) hab,
        .mutBorrow rfl h₁ hle (hb.mono (μ.sealIfDead_hide_subset _ _ _))⟩
  | .shrBorrow h₀ h₁ hle _ hs => exact factor_of_plain (.shrBorrow h₀ h₁ hle (hs.erase rfl rfl))
  | .mutLoan h₀ h₁ hle _ hs => exact factor_of_plain (.mutLoan h₀ h₁ hle (hs.erase rfl rfl))
  | .resBorrow h₀ h₁ ha hb _ hp hf =>
      exact factor_of_plain (.resBorrow h₀ h₁ ha hb (hp.erase rfl rfl) (hf.erase rfl rfl))
  | .resBorrowActivate h₀ h₁ hm hd _ => exact factor_of_plain (.resBorrowActivate h₀ h₁ hm hd)
  | .resBorrowRight h₀ h₁ _ => exact factor_of_plain (.resBorrowRight h₀ h₁)
  | .resLoan h₀ h₁ ha hb _ hp hc hf =>
      obtain ⟨a, b, hua, hab, hbf⟩ := hc.factor
      rw [ExtMode.sealIfDead_ctx] at hab hbf
      exact ⟨_, _, .resLoan h₀ rfl (hua.mono (μ.sealIfDead_reveal_subset _ _ _)),
        .resLoan rfl rfl ha hb (hp.erase rfl rfl) hab (hf.erase rfl rfl),
        .resLoan rfl h₁ ha (hbf.mono (μ.sealIfDead_hide_subset _ _ _))⟩
  | .resLoanActivate h₀ h₁ hm hd hle _ hcf hfg hf =>
      exact ⟨_, _, .refl rfl, .refl rfl,
        .resLoanActivate h₀ h₁ hm hd hle hcf rfl (subset_refl _) (.inl rfl) hfg
          (hf.erase rfl rfl)⟩
  | .resLoanDeadRight h₀ h₁ hm hd _ _ _ hpc hcf =>
      exact factor_of_plain (.resLoanDeadRight h₀ h₁ hm hd hpc hcf)
  | .shrLoan h₀ h₁ hle _ hs => exact factor_of_plain (.shrLoan h₀ h₁ hle (hs.erase rfl rfl))
  | .shrLoanSubsumed h₀ h₁ hm hβ hle _ hs =>
      exact factor_of_plain (.shrLoanSubsumed h₀ h₁ hm hβ hle (hs.erase rfl rfl))
  | .box h₀ h₁ hs =>
      obtain ⟨a, b, ha, hab, hb⟩ := hs.factor
      exact ⟨_, _, .box h₀ rfl ha, .box rfl rfl hab, .box rfl h₁ hb⟩
  | .bot h₀ h₁ hf hc hm =>
      exact ⟨_, _, .refl rfl, .refl rfl, .bot h₁ rfl (subset_refl _) (.inl rfl) (h₀ ▸ hf) (h₀ ▸ hc)
        (fun hfn => h₀ ▸ hm hfn)⟩
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      obtain ⟨a, b, ha, hab, hb⟩ := hs.factor
      exact ⟨_, _, .mutLoan h₀ rfl ha, .mutLoanDeadLeft rfl rfl hm hd hab, h₁ ▸ hb⟩
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      exact factor_of_plain (.shrLoanDeadLeft h₀ h₁ hm hd (hs.erase rfl rfl))
  | .mutLoanRight h₀ h₁ hm _ hs hf =>
      exact ⟨_, _, .refl rfl, .refl rfl,
        .mutLoanRight h₁ hm (h₀ ▸ hs.erase (by simp [ExtLftCtx.kill, ExtLftCtx.seal])
          (by simp [ExtLftCtx.kill, ExtLftCtx.seal])) rfl (subset_refl _) (.inl rfl)
          (h₀ ▸ hf)⟩
  | .mutLoanSame h₀ h₁ _ hs => exact factor_of_plain (.mutLoanSame h₀ h₁ (hs.erase rfl rfl))
  | .shrLoanRight h₀ h₁ _ hs => exact factor_of_plain (.shrLoanRight h₀ h₁ (hs.erase rfl rfl))
  | .tuple (τs := τs) (τs' := τs') (Γs := Γs) h₀ h₁ hlen hsplit hlenΓ hall =>
      have hIH : ∀ i (hi : i < τs.length), ∃ a b,
          SpineUnfolds D (Γs[i]'(hlenΓ ▸ hi)).reveal τs[i] a ∧ SubtypeM D Δ Γ.ctx Α m a b ∧
            SpineFolds μ D Δ Γ.ctx true (Γs[i]'(hlenΓ ▸ hi)).hide Α m b (τs'[i]'(hlen ▸ hi)) := by
        intro i hi
        obtain ⟨a, b, ha, hab, hb⟩ := (hall i hi).factor
        rw [hsplit.ctx_eq i (hlenΓ ▸ hi)] at hab hb
        exact ⟨a, b, ha, hab, hb⟩
      obtain ⟨as, bs, hlas, hlbs, hP⟩ := exists_lists hIH
      refine ⟨.tuple as, .tuple bs,
        .tuple h₀ rfl hlas.symm hsplit.poolReveal (by simp [hlenΓ]) fun i hi => ?_,
        .tuple rfl rfl (by omega) fun i hi => (hP i (by omega) hi (by omega)).2.1,
        .tuple rfl h₁ (by omega) hsplit.poolHide (by simp [hlenΓ, hlbs]) fun i hi => ?_⟩
      · simp only [List.getElem_map]
        exact (hP i hi (by omega) (by omega)).1
      · simp only [List.getElem_map]
        exact (hP i (by omega) (by omega) hi).2.2
  | .adt h₀ h₁ hd hlenα hlenτ hα _ _ hτ =>
      exact factor_of_plain (.adt h₀ h₁ hd hlenα hα hlenτ fun j hj => (hτ j hj).erase rfl rfl)
  | .cons (τs := τs) (υs := υs) (υs' := υs') (Γs := Γs) h₀ h₁ hlenτ hc hlenυ hsplit hlenΓ
      hall =>
      have hIH : ∀ k (hk : k < υs.length), ∃ a b,
          SpineUnfolds D (Γs[k]'(hlenΓ ▸ hk)).reveal υs[k] a ∧ SubtypeM D Δ Γ.ctx Α m a b ∧
            SpineFolds μ D Δ Γ.ctx true (Γs[k]'(hlenΓ ▸ hk)).hide Α m b (υs'[k]'(hlenυ ▸ hk)) := by
        intro k hk
        obtain ⟨a, b, ha, hab, hb⟩ := (hall k hk).factor
        rw [hsplit.ctx_eq k (hlenΓ ▸ hk)] at hab hb
        exact ⟨a, b, ha, hab, hb⟩
      obtain ⟨as, bs, hlas, hlbs, hP⟩ := exists_lists hIH
      refine ⟨.cons _ _ τs as, .cons _ _ _ bs,
        .cons h₀ rfl hlas.symm hsplit.poolReveal (by simp [hlenΓ]) fun k hk => ?_,
        .cons rfl rfl hlenτ hc (by omega) fun k hk => (hP k (by omega) hk (by omega)).2.1,
        .cons rfl h₁ (by omega) hsplit.poolHide (by simp [hlenΓ, hlbs]) fun k hk => ?_⟩
      · simp only [List.getElem_map]
        exact (hP k hk (by omega) (by omega)).1
      · simp only [List.getElem_map]
        exact (hP k (by omega) (by omega) hk).2.2
  | .consAdt (τs := τs) (υs := υs) (τf := τf) (Γs := Γs) h₀ h₁ hd hlenα hlenτ hc hn hlenγ hγ
      hnd _ _ hτf hlenυ hsplit hlenΓ hall =>
      have hlenf : τf.length = υs.length := by rw [← hτf, fieldTypes_length', hlenυ]
      have hIH : ∀ k (hk : k < υs.length), ∃ a b,
          SpineUnfolds D (Γs[k]'(hlenΓ ▸ hk)).reveal υs[k] a ∧ SubtypeM D Δ Γ.ctx Α m a b ∧
            SpineFolds μ D Δ Γ.ctx true (Γs[k]'(hlenΓ ▸ hk)).hide Α m b (τf[k]'(hlenf ▸ hk)) := by
        intro k hk
        obtain ⟨a, b, ha, hab, hb⟩ := (hall k hk (hlenf ▸ hk)).factor
        have hctx : (Γs[k]'(hlenΓ ▸ hk)).ctx = Γ.ctx := hsplit.ctx_eq k (hlenΓ ▸ hk)
        rw [hctx] at hab hb
        exact ⟨a, b, ha, hab, hb⟩
      obtain ⟨as, bs, hlas, hlbs, hP⟩ := exists_lists hIH
      refine ⟨.cons _ _ τs as, .cons _ _ τs bs,
        .cons h₀ rfl hlas.symm hsplit.poolReveal (by simp [hlenΓ]) fun k hk => ?_,
        .cons rfl rfl rfl (fun j _ => .refl rfl) (by omega)
          fun k hk => (hP k (by omega) hk (by omega)).2.1,
        .consAdt rfl h₁ hd hlenα hlenτ hc hn hlenγ hγ hnd hτf (by omega) hsplit.poolHide
          (by simp [hlenΓ, hlbs]) fun k hk _ => ?_⟩
      · simp only [List.getElem_map]
        exact (hP k hk (by omega) (by omega)).1
      · simp only [List.getElem_map]
        exact (hP k (by omega) (by omega) hk).2.2
  | .adtStruct (τs := τs) (υs := υs) (τf := τf) (Γs := Γs) h₀ h₁ hd hlenα hone hlenτ hc
      hlenγ hγ hnd _ _ hτf hlenυ hsplit hlenΓ hall =>
      have hlenf : τf.length = υs.length := by rw [← hτf, fieldTypes_length', hlenυ]
      have hIH : ∀ k (hk : k < υs.length), ∃ a b,
          SpineUnfolds D (Γs[k]'(hlenΓ ▸ hk)).reveal (τf[k]'(hlenf ▸ hk)) a ∧
            SubtypeM D Δ Γ.ctx Α m a b ∧
            SpineFolds μ D Δ Γ.ctx true (Γs[k]'(hlenΓ ▸ hk)).hide Α m b υs[k] := by
        intro k hk
        obtain ⟨a, b, ha, hab, hb⟩ := (hall k hk (hlenf ▸ hk)).factor
        have hctx : (Γs[k]'(hlenΓ ▸ hk)).ctx = Γ.ctx := hsplit.ctx_eq k (hlenΓ ▸ hk)
        rw [hctx] at hab hb
        exact ⟨a, b, ha, hab, hb⟩
      obtain ⟨as, bs, hlas, hlbs, hP⟩ := exists_lists hIH
      refine ⟨.cons _ 0 τs as, .cons _ 0 _ bs,
        .adtStruct h₀ rfl hd hlenα hone hlenγ hγ hnd hτf (by omega) hsplit.poolReveal
          (by simp [hlenΓ, hlas]) fun k hk _ => ?_,
        .cons rfl rfl hlenτ hc (by omega) fun k hk => (hP k (by omega) hk (by omega)).2.1,
        .cons rfl h₁ (by omega) hsplit.poolHide (by simp [hlenΓ, hlbs]) fun k hk => ?_⟩
      · simp only [List.getElem_map]
        exact (hP k (by omega) hk (by omega)).1
      · simp only [List.getElem_map]
        exact (hP k (by omega) (by omega) hk).2.2
  | .fnPtr _ _ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret =>
      have hsub : ∀ (Θ : ExtLftCtx) (X : Finset Lifetime), Θ.ctx.lifetimes ∪ X ⊆ Θ.lifetimes ∪ X :=
        fun Θ X => Finset.union_subset_union_left Finset.subset_union_left
      have hsub' : ∀ (Θ : ExtLftCtx) (X Y : Finset Lifetime),
          Θ.ctx.lifetimes ∪ X ∪ Y ⊆ Θ.lifetimes ∪ X ∪ Y :=
        fun Θ X Y => Finset.union_subset_union_left (hsub Θ X)
      have hH₃ : _ := hΓ₃ ▸ hΓ₂ ▸ hΓ₁ ▸
        (show ((((Γ.seal.freshBelow _).extend _ _).freshBelow _).hide = ∅) by
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      have hR₃ : _ := hΓ₃ ▸ hΓ₂ ▸ hΓ₁ ▸
        (show ((((Γ.seal.freshBelow _).extend _ _).freshBelow _).reveal = ∅) by
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      exact factor_of_plain (.fnPtr (fun hm => hγ (hsub' Γ _ _ hm)) (by rw [hΓ₁]; rfl) hv₀ hv₁
        hlen (hfr.mono (hsub' _ _ _)) hC' (by rw [hΓ₂]; rfl) (fun hm => hδ (hsub' _ _ _ hm))
        (by rw [hΓ₃]; rfl) hιlen hιlive hC hsat
        (fun k hk => (hargs k hk).erase hH₃ hR₃) (hret.erase hH₃ hR₃))
  | .symbolicElim h₀ h₁ hm => exact factor_of_plain (.symbolicElim h₀ h₁ hm)
  | .symbolicSubtype h₀ h₁ hm hs =>
      obtain ⟨a, b, ha, hab, hb⟩ := hs.factor
      rw [ha.lit_left, hb.lit_right] at hab
      exact factor_of_plain (.symbolicSubtype h₀ h₁ hm hab)
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      obtain ⟨a₀, b₀, ha₀, hab₀, hb₀⟩ := hs₀.factor
      obtain ⟨a₁, b₁, ha₁, hab₁, hb₁⟩ := hs₁.factor
      exact ⟨_, _, .ifThenElse h₀ rfl ha₀ ha₁, .ifThenElse rfl rfl hab₀ hab₁,
        .ifThenElse rfl h₁ hb₀ hb₁⟩
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      exact factor_of_plain (.sharedShrLoanLeft hm h₀ h₁ (hs.erase rfl rfl))
  | .sharedBot hm h₀ h₁ hc => exact factor_of_plain (.sharedBot hm h₀ h₁ hc)
  | .sharedMutLoanRight hm h₀ h₁ _ hs =>
      exact factor_of_plain (.sharedMutLoanRight hm h₀ h₁
        (hs.erase (by simp [ExtLftCtx.kill, ExtLftCtx.seal])
          (by simp [ExtLftCtx.kill, ExtLftCtx.seal])))
  | .sharedResLoan hm h₀ h₁ ha hb _ hpc hc hf =>
      subst hm
      obtain ⟨a, b, hua, hab, hbf⟩ := hc.factor
      rw [ExtMode.sealIfDead_ctx] at hab hbf
      exact ⟨_, _, .resLoan h₀ rfl (hua.mono (μ.sealIfDead_reveal_subset _ _ _)),
        .sharedResLoan rfl rfl rfl ha hb hpc hab (hf.erase rfl rfl),
        .resLoan rfl h₁ ha (hbf.mono (μ.sealIfDead_hide_subset _ _ _))⟩
  | .sharedResLoanActivate hm h₀ h₁ hd _ hpc hcf =>
      exact factor_of_plain (.sharedResLoanActivate hm h₀ h₁ hd hpc hcf)

/-! ### Environments -/

/-- The unfold stage on an environment: each binding unfolds at its own part of the pool `R`. -/
def EnvUnfolds (D : DeclCtx) (R : Finset Lifetime) (Ω Ω' : BC.Env) : Prop :=
  match Ω, Ω' with
  | ⟨[]⟩, ⟨[]⟩ => True
  | ⟨(x, τ) :: Ω⟩, ⟨(x', u) :: Ω'⟩ =>
      x = x' ∧ ∃ R₁ R₂, R₁ ⊆ R ∧ R₂ ⊆ R ∧ Disjoint R₁ R₂ ∧
        SpineUnfolds D R₁ τ u ∧ EnvUnfolds D R₂ ⟨Ω⟩ ⟨Ω'⟩
  | _, _ => False

/-- The fold stage on an environment: each binding folds at its own part of the pool `H`. -/
def EnvFolds (μ : ExtMode) (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (W : Bool)
    (H : Finset Lifetime) (Ω Ω' : BC.Env) : Prop :=
  match Ω, Ω' with
  | ⟨[]⟩, ⟨[]⟩ => True
  | ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩ =>
      x = x' ∧ ∃ H₁ H₂, H₁ ⊆ H ∧ H₂ ⊆ H ∧ Disjoint H₁ H₂ ∧
        SpineFolds μ D Δ Γ₀ W H₁ ∅ .regular τ τ' ∧ EnvFolds μ D Δ Γ₀ W H₂ ⟨Ω⟩ ⟨Ω'⟩
  | _, _ => False

private theorem split_two_pools {Γ Γ₁ Γ₂ : ExtLftCtx} (h : Γ.Split [Γ₁, Γ₂]) :
    Γ₁.ctx = Γ.ctx ∧ Γ₂.ctx = Γ.ctx ∧
      Γ₁.reveal ⊆ Γ.reveal ∧ Γ₂.reveal ⊆ Γ.reveal ∧ Disjoint Γ₁.reveal Γ₂.reveal ∧
      Γ₁.hide ⊆ Γ.hide ∧ Γ₂.hide ⊆ Γ.hide ∧ Disjoint Γ₁.hide Γ₂.hide := by
  have hR := h.poolReveal
  have hH := h.poolHide
  exact ⟨h.1 ⟨0, by simp⟩, h.1 ⟨1, by simp⟩, hR.1 0 (by simp), hR.1 1 (by simp),
    hR.2 0 1 (by simp) (by simp) (by omega), hH.1 0 (by simp), hH.1 1 (by simp),
    hH.2 0 1 (by simp) (by simp) (by omega)⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

open LLBCA

/-- **Factorization of extended environment subtyping**, binding by binding. -/
theorem ExtEnvSubtype.factor {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : ExtLftCtx} {Ω Ω' : BC.Env}, ExtEnvSubtype D Δ Γ Ω Ω' →
      ∃ Ωu Ωp : BC.Env, EnvUnfolds D Γ.reveal Ω Ωu ∧ EnvSubtype D Δ Γ.ctx Ωu Ωp ∧
        EnvFolds .strict D Δ Γ.ctx true Γ.hide Ωp Ω'
  | _, ⟨[]⟩, ⟨[]⟩, _ =>
      ⟨⟨[]⟩, ⟨[]⟩, by simp [EnvUnfolds], List.Forall₂.nil, by simp [EnvFolds]⟩
  | _, ⟨[]⟩, ⟨_ :: _⟩, h => by simp [ExtEnvSubtype] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, h => by simp [ExtEnvSubtype] at h
  | Γ, ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, h => by
      simp only [ExtEnvSubtype] at h
      obtain ⟨hx, Γ₁, Γ₂, hsplit, hτ, hrest⟩ := h
      obtain ⟨hc₁, hc₂, hR₁, hR₂, hRd, hH₁, hH₂, hHd⟩ := split_two_pools hsplit
      obtain ⟨u, u', hu, huu, hu'⟩ := hτ.toStrict.factor
      obtain ⟨⟨Ωu⟩, ⟨Ωp⟩, hΩu, hΩp, hΩf⟩ := ExtEnvSubtype.factor hrest
      rw [hc₁] at huu hu'
      rw [hc₂] at hΩp hΩf
      refine ⟨⟨(x, u) :: Ωu⟩, ⟨(x', u') :: Ωp⟩, ?_, List.Forall₂.cons ⟨hx, huu⟩ hΩp, ?_⟩
      · simp only [EnvUnfolds]
        exact ⟨trivial, Γ₁.reveal, Γ₂.reveal, hR₁, hR₂, hRd, hu, hΩu⟩
      · simp only [EnvFolds]
        exact ⟨trivial, Γ₁.hide, Γ₂.hide, hH₁, hH₂, hHd, hu', hΩf⟩

end BorrowCheck.BC

end
