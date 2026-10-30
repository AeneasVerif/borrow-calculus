module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CmlCreate
public import BorrowCheck.LLBCA.Proofs.Typing.ToChainAvoid

@[expose] public section

/-! # The cyclic-borrow creation `MB → CMB`

`ReorgEnd-MutableBorrow-Cyclic` turns the ended mutable borrow `MB(ℓ, α₀, α, τ_{p,0}, τ_p, v)`
(`α` dead) into `CMB(ℓ, Α_c, ∅, τ_{p,0}, τ_p, τ_{c,0}, tobc(w), w)`, where `w` is `v` with the
loan `ML → CML` written below it. The image steps down (`Value.cmbCreate_step`: the lifetime
goes from the dead `α` to `∅`, the content from `tobc(v)` to `tobc(w)`). A positional typing of
the borrow carries over (`HasTypeY.cmbCreate_leaf`): a borrow typed by
HasType-MutableBorrow is retyped by HasType-CyclicMutableBorrow, its chain being the step
`tobc(w) ≤ tobc(v)` followed by the chain of its content typing, funded by the binders of
that typing (`HasTypeY.toChain_hidden`: unconsumed lifetimes of `hidden(v) = hidden(w)`), and
its content typing `has_type(w, τ'_c)` that of `v` re-funded at `hidden(v)`
(`HasTypeY.toHasType`) and carried through the loan write `ML → CML`. -/

namespace BorrowCheck.LLBCA

open scoped Classical

/-- The image step of the cyclic-borrow creation, in every context binding nothing in which the
    borrow's lifetime is dead. -/
theorem Value.cmbCreate_step {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 : BC.Value} {Α_c : BC.LftSet} {v w : Value}
    (hstepC : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ → Γ.NoForbidden v.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular w.toBC v.toBC ∧ Γ.NoForbidden w.toBC)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} (hΓ : Γ.exists = ∅) (hd : BC.LftDead Γ.ctx α)
    (hnf : Γ.NoForbidden (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC) :
    BC.ExtSubtype D Δ.toBC Γ Α .regular
        (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w).toBC
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC ∧
      Γ.NoForbidden (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w).toBC := by
  simp only [Value.toBC] at hnf ⊢
  have hα : Γ.NotForbidden α := fun a ha => BC.ExtLftCtx.noForbidden_iff.mp hnf a (by
    subst ha
    simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have hp : Γ.NoForbidden τ_p := BC.ExtLftCtx.noForbidden_iff.mpr fun γ hγ =>
    BC.ExtLftCtx.noForbidden_iff.mp hnf γ (by
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr hγ))
  have hv : Γ.NoForbidden v.toBC := BC.ExtLftCtx.noForbidden_iff.mpr fun γ hγ =>
    BC.ExtLftCtx.noForbidden_iff.mp hnf γ (by
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr hγ)
  obtain ⟨hs, hw⟩ := hstepC (Α := BC.LftSet.filterLe Γ.ctx none Α) hΓ hv
  refine ⟨.mutBorrow rfl rfl (.deadLe hd) ⟨(fun _ h => by cases h), hα⟩
    (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hp)) hs, ?_⟩
  rw [BC.ExtLftCtx.noForbidden_iff] at hp hw ⊢
  intro γ hγ
  simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
  rcases hγ with (hγ | hγ) | hγ
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hγ
  · exact hp γ hγ
  · exact hw γ hγ

private theorem kill_eq_self_of_dead {Γ : BC.ExtLftCtx} {α : Option Lifetime}
    (hΓ : Γ.exists = ∅) (hd : BC.LftDead Γ.ctx α) : Γ.kill α = Γ := by
  cases Γ with
  | mk c e k =>
    simp only at hΓ hd
    subst hΓ
    simp only [BC.ExtLftCtx.kill, BC.LftCtx.kill_eq_of_dead hd, Finset.empty_inter]

/-- `filter(Γ, α₀, Α)` is empty when `α₀` is dead: its elements are live lifetimes below
    `α₀`. -/
private theorem filterLe_dead {Γ : BC.LftCtx} {α₀ : Lifetime} {Α : BC.LftSet}
    (hd₀ : BC.LftDead Γ (some α₀)) : BC.LftSet.filterLe Γ (some α₀) Α = ∅ := by
  simp only [BC.LftSet.filterLe]
  refine Finset.image_eq_empty.mpr (Finset.filter_eq_empty_iff.mpr fun γ hγ hle => ?_)
  exact (hd₀.leDead hle.1).not_live hγ

/-- `filter(Γ, α^?, Α)` is empty when `α^?` is dead. -/
private theorem filterLe_dead_opt {Γ : BC.LftCtx} {α : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ α) : BC.LftSet.filterLe Γ α Α = ∅ := by
  cases α with
  | none => rfl
  | some a => exact filterLe_dead hd

/-- **The forgettability of the created cyclic borrow** from that of the ended borrow, in a
    context binding nothing in which the borrow's lifetimes `α` and `α₀` are dead.
    Forgettable-MutableBorrow gives a chain `tobc(v) ≤ τ_p` in `kill(Γ, α) = Γ` and the
    forgettability of `v` at `(α, filter(Γ, α₀, Α))`; Forgettable-CyclicMutableBorrow takes the
    chain with the step `tobc(w) ≤ tobc(v)` prepended and the forgettability of `w` at
    `(∅, ∅)`: the `ML → CML` write-back of forgettability, `μ^? = α` dead is `∅`
    (`ForgettableU.mu_dead_none`) and `filter(Γ, α₀, Α) = ∅` since `α₀` is dead. -/
theorem ForgettableU.cmbCreate {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_f : BC.Value}
    {τs : List BC.Value} {v w : Value} {P : PathElems}
    (hlw : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs))
    (hr : Read v P (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hw : Write v P (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) w)
    (hα' : α'_l = some α_l ∨ α'_l = none)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} (hΓ : Γ.exists = ∅) (hd : BC.LftDead Γ.ctx α)
    (hd₀ : BC.LftDead Γ.ctx (some α₀))
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) :
    ForgettableU D Δ Γ μ Α Y U inside
      (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 w.toBC w) := by
  cases h with
  | mutBorrow he hY hc hch hnf hf =>
    injection he with hℓ hα₀ hα hp0 hp hv
    subst hℓ hα₀ hα hp0 hp hv
    rw [kill_eq_self_of_dead hΓ hd] at hch hnf
    obtain ⟨hst, -⟩ := Write.extSubtype_back hw (fun _ hnf' => Value.cmlCreate_step hα' hnf')
      hr (Α := ∅) hΓ hnf
    refine .cyclicMutBorrow rfl hY hc (Chain.cons hst hch) ?_
    have hfw := ForgettableU.write_back_nf (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (fun _ hnf' => Value.cmlCreate_step hα' hnf')
      (fun _ hf' => ForgettableU.cmlCreate_nf hD hlw hα' hf') hw hr hΓ hf
    have hfn := hfw.mu_dead_none hd
    rw [filterLe_dead hd₀] at hfn
    exact hfn.mono_budget (Multiset.le_add_left _ _) (Multiset.le_add_left _ _)
  | _ => simp only [reduceCtorEq] at *

private theorem mutBorrow_hiddenOf {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v : Value} :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]

private theorem cyclicMutBorrow_hiddenOf {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {w : Value} :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w).hiddenOf = w.hiddenOf := by
  simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]

/-- **The leaf of the cyclic-borrow creation**: a positional typing of the ended borrow (in a
    context binding nothing in which its lifetime is dead) is one of the created cyclic
    borrow. HasType-MutableBorrow: HasType-CyclicMutableBorrow (`Γ ⊢ ∅ ≥ β` as `β ≤ α` dead),
    with the content step `tobc(w) ≤ tobc(v)` followed by the chain of the content typing,
    funded by its binders (`HasTypeY.toChain_hidden`, in `hidden(v) = hidden(w)` and outside
    the consumed lifetimes, `filter(Γ, α, Α) = ∅`), and the content typing re-funded at
    `hidden(v)` (`HasTypeY.toHasType`, `v` having pairwise-distinct hidden lists) and carried
    to `w` by `hcontent`. HasType-Exact / -Tail: the image step. HasType-Bot: the image step
    prepended and the forgettability transport `hforget`. -/
theorem HasTypeY.cmbCreate_leaf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 : BC.Value}
    {Α_c : BC.LftSet} {v w : Value}
    (hwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WeakWellFormed D Δ)
    (hhid : w.hiddenOf = v.hiddenOf)
    (hstepC : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ → Γ.NoForbidden v.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular w.toBC v.toBC ∧ Γ.NoForbidden w.toBC)
    (hforget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ → BC.LftDead Γ.ctx α →
      BC.LftDead Γ.ctx (some α₀) →
      ForgettableU D Δ Γ μ Α Y U inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      ForgettableU D Δ Γ μ Α Y U inside
        (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w))
    (hdist : v.HiddenDistinct)
    (hcontent : ∀ {Γ₀ : BC.LftCtx} {τ' : BC.Value}, HasType D Δ Γ₀ ∅ v τ' →
      HasType D Δ Γ₀ ∅ w τ')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value}
    (hΓ : Γ.exists = ∅) (hd : BC.LftDead Γ.ctx α) (hd₀ : BC.LftDead Γ.ctx (some α₀))
    (h : HasTypeY D Δ Γ Α Y U (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) τ) :
    HasTypeY D Δ Γ Α Y U (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w) τ := by
  have hexact : ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet} {Y' U' : Multiset Lifetime},
      Γ'.NoForbidden (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w).toBC →
      HasTypeY D Δ Γ' Α' Y' U' (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w)
        (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w).toBC := by
    intro Γ' Α' Y' U' hnf
    refine .exact rfl ?_ hnf
    rw [Value.cyclicMutBorrow_hiddenOf_sub_own]
    exact Multiset.zero_le _
  generalize hv : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v = u at h
  induction h with
  | @exact _ _ Yn _ _ _ htgt hY hnf =>
    subst hv htgt
    obtain ⟨hst, hnf'⟩ := Value.cmbCreate_step (Α_c := Α_c) (τ_c_0 := τ_c_0)
      hstepC hΓ hd hnf
    exact .tail (Y₁ := 0) (Y₂ := 0) (U₁ := 0) (hexact hnf') (Chain.of_ext hst)
      (Multiset.zero_le _) (Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    refine .tail (ih hΓ hd hd₀ rfl) hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, _⟩ := hbind hne
    cases hb with
    | deadMutBorrow h => cases h
    | activatedResLoan h => cases h
  | @mutBorrow Γn Αn _ _ _ U_c _ _ _ _ _ β _ _ τ'_p τ'_c _ hsrc htgt hge hnf hp hnfp hnfp'
      _ hUc _ hdisj hcont _ =>
    subst htgt
    rw [← hv] at hsrc
    injection hsrc with h₁ h₂ h₃ h₄ h₅ h₆
    subst h₁ h₂ h₃ h₄ h₅ h₆
    have hfl : BC.LftSet.filterLe Γn.ctx α Αn = ∅ := filterLe_dead_opt hd
    obtain ⟨W, hWU, hWH, hc, hvo, hτ⟩ := hcont.toChain_hidden hΓ
    rw [hfl] at hc
    have hcv : HasType D Δ Γn.ctx ∅ v τ'_c := by
      have h := hcont.toHasType hΓ hdist
      rwa [hfl] at h
    obtain ⟨hst, hnfw⟩ := hstepC (Α := ∅) hΓ hvo
    have hWUc : W ≤ U_c := hWU.trans (Multiset.filter_le _ _)
    have hdisj' : W.toFinset ∩ (optLftSet [none, β] ∪ τ_p.lifetimes ∪ τ'_p.lifetimes) = ∅ := by
      refine Finset.subset_empty.mp (fun γ hγ => ?_)
      rw [← hdisj]
      obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hγ
      refine Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le hWUc (Multiset.mem_toFinset.mp h₁)), ?_⟩
      simp only [optLftSet, Finset.mem_union, List.mem_toFinset, List.mem_filterMap,
        List.mem_cons, List.not_mem_nil, or_false, id_eq] at h₂ ⊢
      rcases h₂ with ((⟨a, ha | ha, hs⟩ | h) | h)
      · subst ha
        cases hs
      · exact Or.inl (Or.inl ⟨a, Or.inr ha, hs⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    refine .cyclicMutBorrow rfl rfl (.trans hge (.deadLe hd)) ⟨(fun _ h => by cases h), hnf.2⟩
      hp hnfp hnfp' (Y₂ := W) (hhid ▸ hWH) (hWUc.trans hUc) ?_ hdisj' (Chain.cons hst hc) hnfw
      hτ (hcontent hcv)
    exact Finset.subset_empty.mp (fun γ hγ => absurd (Finset.mem_inter.mp hγ).2
      (Multiset.mem_filter.mp (Multiset.mem_of_le hWU
        (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hγ).1))).2)
  | resLoan hsrc =>
    subst hv
    cases hsrc
  | tuple hsrc =>
    subst hv
    cases hsrc
  | cons hsrc =>
    subst hv
    cases hsrc
  | fold hsrc =>
    subst hv
    cases hsrc
  | cyclicMutBorrow hsrc =>
    subst hv
    cases hsrc
  | shrLoanHidden hsrc =>
    subst hv
    cases hsrc
  | ghost hsrc =>
    subst hv
    cases hsrc
  | box hsrc =>
    subst hv
    cases hsrc
  | @bot Γn _ Yn Un _ _ _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    have hb := HasTypeY.bot_write_back_grow_nf (S := 0) (Γ₀ := Γn.ctx) (Y := Yn) (U := Un)
      (K := Γn.consumed ∪ (Yn + Un + (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hiddenOf).toFinset) hD
      (new := .cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 w.toBC w)
      (fun hL hnf => Value.cmbCreate_step hstepC hL.1 (BC.Ctx.Le.lftDead hL.2.1 hd) hnf)
      (fun hL _ hf => by
        rw [add_zero]
        exact hforget hL.1 (BC.Ctx.Le.lftDead hL.2.1 hd) (BC.Ctx.Le.lftDead hL.2.1 hd₀) hf)
        hwf (.base rfl rfl)
      (.base rfl rfl) ?_
      (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hγ)))))
      hΓ (BC.Ctx.Le.refl _) Finset.subset_union_left hY hYh hc hch hxf hcompat hf hct hnf
    · rw [add_zero] at hb
      exact hb
    · intro Q c R c' hrc hQR hwc
      obtain ⟨hQ, hR⟩ := List.append_eq_nil_iff.mp hQR
      subst hQ hR
      have hc₀ := hrc.det (.base rfl rfl)
      subst hc₀
      have hc₁ := hwc.det (.base rfl rfl)
      subst hc₁
      rw [cyclicMutBorrow_hiddenOf, mutBorrow_hiddenOf, hhid, add_zero]
  | ifThenElseTrue hsrc =>
    subst hv
    cases hsrc
  | ifThenElseFalse hsrc =>
    subst hv
    cases hsrc

/-- **Positional typing through the cyclic-borrow creation** (`HasType.write_back_grow_of_step_nf`
    with the leaf `MB → CMB`, `HasTypeY.cmbCreate_leaf`): a weakly well-formed value typed in
    `Γ`, in which the ended borrow's lifetime is dead, keeps its typing when the ended borrow
    `MB(ℓ, α₀, α, τ_{p,0}, τ_p, v)` below it becomes `CMB(ℓ, ∅, ∅, τ_{p,0}, τ_p, τ_{c,0}, tobc(w), w)`,
    `w` being `v` with the loan `ML → CML` written below it. -/
theorem HasType.cmbCreate_write_back {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_f : BC.Value} {τs : List BC.Value} {v w : Value} {P_l : PathElems}
    (hrML : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwML : Write v P_l (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) w)
    (hα' : α'_l = some α_l ∨ α'_l = none)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {u out : Value} {τ : BC.Value} {R : PathElems}
    (hdead : BC.LftDead Γ α) (hdead₀ : BC.LftDead Γ (some α₀)) (hwf : u.WeakWellFormed D Δ)
    (hdist : v.HiddenDistinct) (h : HasType D Δ Γ Α u τ)
    (hr : Read u R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hw : Write u R (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 w.toBC w) out) :
    HasType D Δ Γ Α out τ := by
  have hadtW : w.hiddenAdt = v.hiddenAdt := hwML.hiddenAdt_congr hrML (by simp [Value.hiddenAdt])
  have hretW : w.retained = v.retained := hwML.retained_congr hrML (by simp [Value.retained])
  have hhid : w.hiddenOf = v.hiddenOf := by
    simp only [Value.hiddenOf, hadtW, hretW]
  have hlw := Value.WeakWellFormed.mutLoan_latest
    ((hwf.read hr).read (.derefMutBorrow rfl rfl hrML))
  have hstepC : ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet}, Γ'.exists = ∅ →
      Γ'.NoForbidden v.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α' .regular w.toBC v.toBC ∧ Γ'.NoForbidden w.toBC :=
    fun hΓ' hnf => Write.extSubtype_back hwML (fun hΓ'' hnf' => Value.cmlCreate_step hα' hnf')
      hrML hΓ' hnf
  have hforget : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α' : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ'.exists = ∅ → BC.LftDead Γ'.ctx α →
      BC.LftDead Γ'.ctx (some α₀) →
      ForgettableU D Δ Γ' μ Α' Y U inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      ForgettableU D Δ Γ' μ Α' Y U inside
        (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 w.toBC w) :=
    fun hΓ' hd hd₀ hf => ForgettableU.cmbCreate hD hlw hrML hwML hα' hΓ' hd hd₀ hf
  refine HasType.write_back_grow_of_step_nf (S := 0) hD
    (fun hL _ _ _ ht => by
      rw [add_zero]
      exact HasTypeY.cmbCreate_leaf hD (hwf.read hr) hhid hstepC hforget hdist
        (fun ht => HasType.cmlCreate_write_back hD hα' (hwf.read hr).2.1 ht hrML hwML) hL.1
        (BC.Ctx.Le.lftDead hL.2.1 hdead) (BC.Ctx.Le.lftDead hL.2.1 hdead₀) ht)
    (fun hL hnf => Value.cmbCreate_step hstepC hL.1 (BC.Ctx.Le.lftDead hL.2.1 hdead) hnf)
    (fun hL _ hf => by
      rw [add_zero]
      exact hforget hL.1 (BC.Ctx.Le.lftDead hL.2.1 hdead) (BC.Ctx.Le.lftDead hL.2.1 hdead₀) hf)
    hwf h hr hw ?_
  intro Q c R' c' hrc hQR hwc
  rw [← hQR] at hr
  obtain ⟨mid, hm, hi⟩ := hr.split
  have he := hm.det hrc
  subst he
  rw [add_zero]
  exact hwc.hiddenOf_congr hi (by simp only [Value.hiddenAdt, hadtW])
    (by simp only [Value.retained, hretW])

end BorrowCheck.LLBCA

end
