/-
  BorrowCheck.BC.Proofs.FnPtrOpen — F-open: inversion of (shared) subtyping between
  function-pointer types, through `Subtype-Trans` and the loan / `⊥` detours.

  A derivation of `fn<n>(τ⃗) → τ where C ≤ fn<n>(τ⃗') → τ' where C'` may go
  through arbitrary intermediate types (`Subtype-Trans`), and in particular
  through loans and `⊥` (`Subtype-MutableLoan-Right`, then
  `Subtype-MutableLoan-Dead-Left`, …). F-open (`Subtype.fnPtr_open`,
  `SharedSubtype.fnPtr_open`) recovers the premises of a *single*
  `Subtype-FnPtr` step, at *every* choice of fresh opening lifetimes `β⃗`.

  Ingredients:
  * `LftCtx.extend_ctxLe_of_satisfies`: opening a binder is monotone under entailed
    constraints (`Γ ∪ {β⃗, C₁}` is weakened by `Γ ∪ {β⃗, C₂}` when the latter
    satisfies `C₁`); this is what composes two `Subtype-FnPtr` steps
    (`FnPremAt.trans`);
  * `FnPremAt.rechoose`: the premises at one fresh choice of `β⃗` hold at any other
    fresh choice (renaming along a permutation);
  * `Value.fnPeel`: the loans and `⊥` that a derivation from a function pointer
    (or a shared borrow) may go through, peeled off; `Subtype.fnPeel_transport`
    shows that every rule preserves a peeled invariant.

  The same transport also inverts `Subtype-SharedBorrow` through `Subtype-Trans`
  (`Subtype.shrBorrow_open`).
-/
module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.BC

/-! ### Opening a binder is monotone under entailed constraints -/

open Classical in
/-- Killing lifetimes that are dead in a weakening keeps it a weakening. -/
theorem Ctx.Le.killSet_of_dead {P Γ : LftCtx} {K : Finset Lifetime} (h : Ctx.Le P Γ)
    (hK : ∀ γ ∈ K, LftDead Γ (some γ)) : Ctx.Le (P.killSet K) Γ := by
  refine ⟨fun c hc => h.1 c (Finset.mem_filter.mp hc).1, ?_⟩
  intro x hx
  by_cases hl : LftLive P x
  · have hk : ∃ α ∈ K, LftLe P (some x) (some α) := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨hl, hn⟩)
    obtain ⟨α, hα, hle⟩ := hk
    exact LftDead.leDead (hK α hα) (h.lftLe hle)
  · exact h.2 x hl

open Classical in
/-- **Opening a binder is monotone under entailed constraints.** If the context
    opened with the constraints `C₂` satisfies `C₁`, it weakens the context
    opened (at the same lifetimes) with `C₁`. -/
theorem LftCtx.extend_ctxLe_of_satisfies (Γ : LftCtx) (βs : List Lifetime)
    {C₁ C₂ : List LftOptConstraint} (hsat : (Γ.extend βs C₂).SatisfiesList C₁) :
    Ctx.Le (Γ.extend βs C₁) (Γ.extend βs C₂) := by
  have hpre : Ctx.Le (Γ.extendPre βs C₁) (Γ.extend βs C₂) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v⟩ hc
      rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hs, hl⟩, -⟩
      · have hc₂ : (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C₂).constraints := by
          simp only [LftCtx.extendPre, Finset.mem_union]
          exact Or.inl hc
        rw [LftCtx.extend_eq_killSet]
        exact (Ctx.Le.killSet_self _ _).lftLe (LftLe.assum hc₂)
      · have := hsat c hcC
        rw [hs, hl] at this
        exact this
    · intro x hx
      refine LftDead.mem ?_
      intro hx₂
      rw [LftCtx.extend_eq_killSet] at hx₂
      have hx₂' := (Finset.mem_filter.mp hx₂).1
      rw [LftCtx.mem_extendPre_live] at hx₂'
      exact hx (LftCtx.mem_extendPre_live.mpr hx₂')
  rw [LftCtx.extend_eq_killSet Γ βs C₁]
  refine hpre.killSet_of_dead ?_
  intro γ hγ
  obtain ⟨-, c, hcC, hs, hd⟩ := LftCtx.mem_extendKilled.mp hγ
  have hle := hsat c hcC
  rw [hs] at hle
  exact LftDead.leDead (hpre.lftDead hd) hle

/-! ### The lifetimes of a type after the replacement of the dead lifetimes -/

/-- A lifetime `x` reached by a lifetime map only from `x` itself does not occur
    after the map when it does not occur before (layout annotations included).
    (BC copy of `LLBCA.not_mem_allLifetimes_mapOpt`.) -/
theorem Value.not_mem_allLifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Value)
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.mapOptLifetimes g).allLifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes a →
      x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a ha hm
    rcases a with _ | (b | b)
    · simp only [LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          cases hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint, x ∉ LftVarConstraint.lifetimes C →
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, x ∉ τ.allLifetimes →
      x ∉ (τ.mapOptLifetimes g).allLifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ →
      x ∉ (τs.map (Value.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp [Value.mapOptLifetimes, Value.allLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes] at h ⊢; exact ih h
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hlist τs ihτ h.1, hlist υs ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `replace_dead(Γ, γ, ·)` only reaches a lifetime other than `γ` from itself. -/
theorem LftCtx.substDead_eq_some {Γ : LftCtx} {γ x : Lifetime} {o : Option Lifetime}
    (h : Γ.substDead γ o = some x) (hx : x ≠ γ) : o = some x := by
  unfold LftCtx.substDead at h
  split_ifs at h with hd
  · exact absurd (Option.some.inj h).symm hx
  · exact h

/-- The replacement of the dead lifetimes only adds `γ`. -/
theorem Value.allLifetimes_mapOpt_substDead_subset (Γ : LftCtx) (γ : Lifetime) (v : Value) :
    (v.mapOptLifetimes (Γ.substDead γ)).allLifetimes ⊆ insert γ v.allLifetimes := by
  intro x hx
  by_cases hxγ : x = γ
  · exact Finset.mem_insert.mpr (Or.inl hxγ)
  · refine Finset.mem_insert_of_mem (by_contra fun h => ?_)
    exact Value.not_mem_allLifetimes_mapOpt (fun _ ho => LftCtx.substDead_eq_some ho hxγ) v h hx

/-! ### The premises of a function-pointer step -/

section FnPrem
variable (R : LftCtx → Value → Value → Prop)

/-- The premises of `Subtype-FnPtr` (`R = Subtype ∅`) or of `SharedSubtype-FnPtr`
    (`R = SharedSubtype`) for `fn<n>(τ⃗) → τ where C ≤ fn<n>(τ⃗') → τ' where C'`, at
    the opening lifetimes `β⃗`. -/
def FnPremAt (Γ : LftCtx) (βs : List Lifetime) (C : List LftVarConstraint) (τs : List Value)
    (τ : Value) (C' : List LftVarConstraint) (τs' : List Value) (τ' : Value) : Prop :=
  ∃ hlen : τs.length = τs'.length,
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
    (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C) ∧
    (∀ k (hk : k < τs.length),
      R (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
        ((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)) (τs[k].openBody (βs.map some))) ∧
    R (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
      (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))

/-- The closure properties of the comparison of the components that the
    function-pointer steps need. -/
structure FnRelOps : Prop where
  mono : ∀ {Γ Γ' : LftCtx} {a b : Value}, Ctx.Le Γ Γ' → R Γ a b → R Γ' a b
  trans : ∀ {Γ : LftCtx} {a b c : Value}, R Γ a b → R Γ b c → R Γ a c
  rename : ∀ {Γ : LftCtx} {a b : Value} (ρ : Equiv.Perm Lifetime), R Γ a b →
    R (Γ.substLifetimes ρ) (a.substLifetimes ρ) (b.substLifetimes ρ)
  collapse : ∀ {Γ Ξ' : LftCtx} {σ : Lifetime → Lifetime} {a b : Value},
    LftMorph (Option.map σ) Γ Ξ' → R Γ a b → R Ξ' (a.substLifetimes σ) (b.substLifetimes σ)

variable {R}

/-- The premises transfer to a weakening of the context. -/
theorem FnPremAt.mono (hR : FnRelOps R) {Γ Γ₀ : LftCtx} {βs : List Lifetime}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (hle : Ctx.Le Γ Γ₀) (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (h : FnPremAt R Γ βs C τs τ C' τs' τ') : FnPremAt R Γ₀ βs C τs τ C' τs' τ' := by
  obtain ⟨hlen, hC', hC, hsat, hargs, hret⟩ := h
  have hext := hle.extend hβ (LftVarConstraint.openFree (βs.map some) C')
  exact ⟨hlen, hC', hC, fun c hc => hext.lftLe (hsat c hc),
    fun k hk => hR.mono hext (hargs k hk), hR.mono hext hret⟩

/-- **Composition of two function-pointer steps** opened at the same lifetimes:
    the context opened with the middle constraints is weakened by the one opened
    with the target constraints, which satisfies them. -/
theorem FnPremAt.trans (hR : FnRelOps R) {Γ : LftCtx} {βs : List Lifetime}
    {C C' C'' : List LftVarConstraint} {τs τs' τs'' : List Value} {τ τ' τ'' : Value}
    (h₁ : FnPremAt R Γ βs C τs τ C' τs' τ') (h₂ : FnPremAt R Γ βs C' τs' τ' C'' τs'' τ'') :
    FnPremAt R Γ βs C τs τ C'' τs'' τ'' := by
  obtain ⟨hlen₁, -, hC₁, hsat₁, hargs₁, hret₁⟩ := h₁
  obtain ⟨hlen₂, hC''₂, -, hsat₂, hargs₂, hret₂⟩ := h₂
  have hext := LftCtx.extend_ctxLe_of_satisfies Γ βs hsat₂
  exact ⟨hlen₁.trans hlen₂, hC''₂, hC₁, fun c hc => hext.lftLe (hsat₁ c hc),
    fun k hk => hR.trans (hargs₂ k (hlen₁ ▸ hk)) (hR.mono hext (hargs₁ k hk)),
    hR.trans (hR.mono hext hret₁) hret₂⟩

/-- The premises transfer along a permutation fixing the context and both
    function pointers (it only moves the opening lifetimes). -/
theorem FnPremAt.rename (hR : FnRelOps R) {Γ : LftCtx} {βs : List Lifetime} {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (ρ : Equiv.Perm Lifetime) (hΓ : ∀ x ∈ Γ.lifetimes, ρ x = x)
    (h₀ : ∀ x ∈ (Value.fnPtr n C τs τ).allLifetimes, ρ x = x)
    (h₁ : ∀ x ∈ (Value.fnPtr n C' τs' τ').allLifetimes, ρ x = x)
    (h : FnPremAt R Γ βs C τs τ C' τs' τ') : FnPremAt R Γ (βs.map ρ) C τs τ C' τs' τ' := by
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C')
    (τs := τs') (τ := τ')
  obtain ⟨hlen, hcl', hcl, hsat, hargs, hret⟩ := h
  have hext : (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).substLifetimes ρ =
      Γ.extend (βs.map ρ) (LftVarConstraint.openFree ((βs.map ρ).map some) C') := by
    rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree,
      LftVarConstraint.substLifetimes_eq_self (fun x hx => h₁ x (hC₁ x hx)),
      LftCtx.substLifetimes_eq_self ρ hΓ]
  have hclosed : ∀ C₀ : List LftVarConstraint,
      (∀ x ∈ LftVarConstraint.lifetimes C₀, ρ x = x) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) →
      LftVarConstraint.Closed (LftVarConstraint.openBody ((βs.map ρ).map some) C₀) := by
    intro C₀ hfix h
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody,
      LftVarConstraint.substLifetimes_eq_self hfix] at h
    exact h
  have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ y = y) →
      (x.openBody (βs.map some)).substLifetimes ρ = x.openBody ((βs.map ρ).map some) := by
    intro x hx
    rw [Value.substLifetimes_openBody, Value.substLifetimes_eq_self hx]
  refine ⟨hlen, hclosed C' (fun x hx => h₁ x (hC₁ x hx)) hcl',
    hclosed C (fun x hx => h₀ x (hC₀ x hx)) hcl, ?_, ?_, ?_⟩
  · intro c hc
    have hc' : c ∈ LftOptConstraint.substLifetimes ρ
        (LftVarConstraint.openFree (βs.map some) C) := by
      rw [LftVarConstraint.substLifetimes_openFree,
        LftVarConstraint.substLifetimes_eq_self (fun x hx => h₀ x (hC₀ x hx))]
      exact hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc'
    rw [← hext]
    exact LftLe.substLifetimes ρ (hsat c₀ hc₀)
  · intro k hk
    have h := hR.rename ρ (hargs k hk)
    rw [hext, hopen _ (fun y hy => h₁ y (hτs₁ _ (List.getElem_mem (hlen ▸ hk)) y hy)),
      hopen _ (fun y hy => h₀ y (hτs₀ _ (List.getElem_mem hk) y hy))] at h
    exact h
  · have h := hR.rename ρ hret
    rw [hext, hopen _ (fun y hy => h₀ y (hτ₀ y hy)), hopen _ (fun y hy => h₁ y (hτ₁ y hy))] at h
    exact h

/-- **Re-choosing the opening lifetimes.** The premises at one fresh choice of
    lifetimes hold at any other fresh choice. -/
theorem FnPremAt.rechoose (hR : FnRelOps R) {Γ : LftCtx} {βs βs' : List Lifetime} {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    {X : Finset Lifetime}
    (hX : Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes ⊆ X)
    (hβ : Fresh n βs X) (hβ' : Fresh n βs' X)
    (h : FnPremAt R Γ βs C τs τ C' τs' τ') : FnPremAt R Γ βs' C τs τ C' τs' τ' := by
  obtain ⟨ρ, hmap, hfix⟩ := hβ.exists_perm hβ'
  have h' := h.rename hR (n := n) ρ (fun x hx => hfix x (hX (by simp [hx])))
    (fun x hx => hfix x (hX (by simp [hx]))) (fun x hx => hfix x (hX (by simp [hx])))
  rwa [hmap] at h'

/-- The premises transfer along any permutation of the lifetimes. -/
theorem FnPremAt.substLifetimes (hR : FnRelOps R) {Γ : LftCtx} {βs : List Lifetime}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (ρ : Equiv.Perm Lifetime) (h : FnPremAt R Γ βs C τs τ C' τs' τ') :
    FnPremAt R (Γ.substLifetimes ρ) (βs.map ρ) (LftVarConstraint.substLifetimes ρ C)
      (τs.map (Value.substLifetimes ρ)) (τ.substLifetimes ρ)
      (LftVarConstraint.substLifetimes ρ C') (τs'.map (Value.substLifetimes ρ))
      (τ'.substLifetimes ρ) := by
  obtain ⟨hlen, hcl', hcl, hsat, hargs, hret⟩ := h
  have hext : (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).substLifetimes ρ =
      (Γ.substLifetimes ρ).extend (βs.map ρ) (LftVarConstraint.openFree ((βs.map ρ).map some)
        (LftVarConstraint.substLifetimes ρ C')) := by
    rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree]
  have hclosed : ∀ C₀ : List LftVarConstraint,
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) →
      LftVarConstraint.Closed (LftVarConstraint.openBody ((βs.map ρ).map some)
        (LftVarConstraint.substLifetimes ρ C₀)) := by
    intro C₀ h
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody] at h
    exact h
  refine ⟨by simp [hlen], hclosed C' hcl', hclosed C hcl, ?_, ?_, ?_⟩
  · intro c hc
    rw [← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    rw [← hext]
    exact LftLe.substLifetimes ρ (hsat c₀ hc₀)
  · intro k hk
    have hk' : k < τs.length := by simpa using hk
    have h := hR.rename ρ (hargs k hk')
    rw [hext, Value.substLifetimes_openBody, Value.substLifetimes_openBody] at h
    simp only [List.getElem_map]
    exact h
  · have h := hR.rename ρ hret
    rw [hext, Value.substLifetimes_openBody, Value.substLifetimes_openBody] at h
    exact h

/-- The (opened) premises of a function-pointer comparison (`Subtype-FnPtr`,
    `SharedSubtype-FnPtr`), at *every* fresh choice of the lifetime `γ` replacing
    the dead lifetimes of `Γ` and of the opening lifetimes. -/
def FnRel (R : LftCtx → Value → Value → Prop) (Γ : LftCtx) (f g : Value) : Prop :=
  ∀ γ, γ ∉ Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes →
    ∃ (n : Nat) (C C' : List LftVarConstraint) (τs τs' : List Value) (τ τ' : Value),
      f.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ ∧
      g.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C' τs' τ' ∧
      ∀ βs, Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes) →
        FnPremAt R (Γ.freshBelow γ) βs C τs τ C' τs' τ'

/-- Re-choosing the opening lifetimes, at a fixed `γ`. -/
theorem FnPremAt.rechoose_at (hR : FnRelOps R) {Γ : LftCtx} {γ : Lifetime} {f g : Value}
    {βs βs' : List Lifetime} {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value}
    (hv₀ : f.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : g.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C' τs' τ')
    (hβ : Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes))
    (hβ' : Fresh n βs' ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes))
    (h : FnPremAt R (Γ.freshBelow γ) βs C τs τ C' τs' τ') :
    FnPremAt R (Γ.freshBelow γ) βs' C τs τ C' τs' τ' := by
  refine h.rechoose hR ?_ hβ hβ'
  rw [← hv₀, ← hv₁]
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl hx)
  · rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ f hx) with
      rfl | hx
    · exact Or.inl (Or.inl (LftCtx.mem_lifetimes_freshBelow Γ x))
    · exact Or.inl (Or.inr hx)
  · rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ g hx) with
      rfl | hx
    · exact Or.inl (Or.inl (LftCtx.mem_lifetimes_freshBelow Γ x))
    · exact Or.inr hx

/-- **The premises at one fresh choice give them at every fresh choice** (of `γ`,
    by exchanging it with any other fresh lifetime, and of the opening lifetimes). -/
theorem FnRel.of_at (hR : FnRelOps R) {Γ : LftCtx} {γ : Lifetime} {f g : Value}
    {βs : List Lifetime} {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value}
    (hγ : γ ∉ Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
    (hv₀ : f.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : g.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C' τs' τ')
    (hβ : Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes))
    (h : FnPremAt R (Γ.freshBelow γ) βs C τs τ C' τs' τ') : FnRel R Γ f g := by
  intro γ' hγ'
  have hfix : ∀ x ∈ Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes, Equiv.swap γ γ' x = x :=
    fun x hx => Equiv.swap_apply_of_ne_of_ne (fun h => hγ (h ▸ hx)) (fun h => hγ' (h ▸ hx))
  have hΓ : Γ.substLifetimes (Equiv.swap γ γ') = Γ :=
    LftCtx.substLifetimes_eq_self _ (fun x hx => hfix x (by simp [hx]))
  have hf : f.substLifetimes (Equiv.swap γ γ') = f :=
    Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))
  have hg : g.substLifetimes (Equiv.swap γ γ') = g :=
    Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))
  have hργ : Equiv.swap γ γ' γ = γ' := Equiv.swap_apply_left γ γ'
  have hmap : ∀ v : Value, v.substLifetimes (Equiv.swap γ γ') = v →
      (v.mapOptLifetimes (Γ.substDead γ)).substLifetimes (Equiv.swap γ γ') =
        v.mapOptLifetimes (Γ.substDead γ') := by
    intro v hv
    rw [Value.substLifetimes_mapOpt_substDead, hv, hΓ, hργ]
  have hv₀' := congrArg (Value.substLifetimes (Equiv.swap γ γ')) hv₀
  have hv₁' := congrArg (Value.substLifetimes (Equiv.swap γ γ')) hv₁
  rw [hmap f hf, Value.substLifetimes_fnPtr] at hv₀'
  rw [hmap g hg, Value.substLifetimes_fnPtr] at hv₁'
  have h' := h.substLifetimes hR (Equiv.swap γ γ')
  rw [LftCtx.freshBelow_substLifetimesR, hΓ, hργ] at h'
  have hβ' := Fresh.substLifetimesR (Equiv.swap γ γ') hβ
  rw [LftCtx.freshBelow_substLifetimesR, hΓ, hργ, hf, hg] at hβ'
  exact ⟨n, _, _, _, _, _, _, hv₀', hv₁',
    fun βs' hβ'' => FnPremAt.rechoose_at hR hv₀' hv₁' hβ' hβ'' h'⟩

/-- A fresh lifetime. -/
theorem Lifetime.exists_fresh (X : Finset Lifetime) : ∃ γ, γ ∉ X :=
  Infinite.exists_notMem_finset X

/-- Unfolding `FnRel` at given function pointers. -/
theorem FnRel.inv {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value}
    (h : FnRel R Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    n = n' ∧ ∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes →
      ∀ βs, Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes) →
        FnPremAt R (Γ.freshBelow γ) βs (LftVarConstraint.mapFree (Γ.substDead γ) C)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
          (LftVarConstraint.mapFree (Γ.substDead γ) C')
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τ'.mapOptLifetimes (Γ.substDead γ)) := by
  have key : ∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes → n = n' ∧
      ∀ βs, Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes) →
        FnPremAt R (Γ.freshBelow γ) βs (LftVarConstraint.mapFree (Γ.substDead γ) C)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
          (LftVarConstraint.mapFree (Γ.substDead γ) C')
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τ'.mapOptLifetimes (Γ.substDead γ)) := by
    intro γ hγ
    obtain ⟨m, D₀, D₁, us, us', u, u', h₀, h₁, h⟩ := h γ hγ
    simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at h₀ h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    exact ⟨rfl, h⟩
  obtain ⟨γ₀, hγ₀⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
    (Value.fnPtr n' C' τs' τ').allLifetimes)
  exact ⟨(key γ₀ hγ₀).1, fun γ hγ => (key γ hγ).2⟩

/-- `FnRel` transfers to a weakening of the context. -/
theorem FnRel.mono (hR : FnRelOps R) {Γ Γ₀ : LftCtx} {f g : Value} (hle : Ctx.Le Γ Γ₀)
    (h : FnRel R Γ f g) : FnRel R Γ₀ f g := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
  obtain ⟨n, C, C', τs, τs', τ, τ', hv₀, hv₁, k⟩ := h γ hγ
  obtain ⟨βs, hlenβ, hndβ, hβ⟩ := Lifetime.exists_fresh_list
    ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes) n
  have hfr := Fresh.of_forall hlenβ hndβ hβ
  obtain ⟨hlen, hcl', hcl, hsat, hargs, hret⟩ := k βs hfr
  -- the premises at `Γ` collapse (along `id`) onto a fresh choice at `Γ₀`
  have hm : LftMorph (Option.map id) Γ Γ₀ := by
    rw [Option.map_id]; exact LftMorph.of_ctxLe hle
  obtain ⟨γ', βs', σ₁, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hm₁, hτs, hτs', hτ,
    hτ', hCeq, hclo, hclo'⟩ := hm.fnPtr_step hγ hv₀ hv₁ hfr
  simp only [Value.substLifetimes_id] at hγ' hw₀ hw₁ hfr'
  have hlen₀ : τs₂.length = τs.length := by
    simpa only [List.length_map] using (congrArg List.length hτs).symm
  have hlen₁ : τs₂'.length = τs'.length := by
    simpa only [List.length_map] using (congrArg List.length hτs').symm
  refine FnRel.of_at hR hγ' hw₀ hw₁ hfr' ⟨by omega, hclo' hcl', hclo hcl, ?_, ?_, ?_⟩
  · intro c hc
    rw [← hCeq] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact hm₁.lftLe (hsat c₀ hc₀)
  · intro j hj
    have hj₀ : j < τs.length := by omega
    have hj₁ : j < τs'.length := by omega
    have hc := hR.collapse hm₁ (hargs j hj₀)
    rw [LftMorph.map_eq_getElem hτs' hj₁ (by omega), LftMorph.map_eq_getElem hτs hj₀ hj] at hc
    exact hc
  · have hc := hR.collapse hm₁ hret
    rw [hτ, hτ'] at hc
    exact hc

/-- `FnRel` is transitive. -/
theorem FnRel.trans (hR : FnRelOps R) {Γ : LftCtx} {f g h : Value}
    (h₁ : FnRel R Γ f g) (h₂ : FnRel R Γ g h) : FnRel R Γ f h := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh
    (Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes ∪ h.allLifetimes)
  simp only [Finset.mem_union, not_or] at hγ
  obtain ⟨n, C, C', τs, τs', τ, τ', hv₀, hv₁, k₁⟩ :=
    h₁ γ (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ.1.1.1, hγ.1.1.2⟩, hγ.1.2⟩)
  obtain ⟨m, D₀, D', us, us', u, u', hw₀, hw₁, k₂⟩ :=
    h₂ γ (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ.1.1.1, hγ.1.2⟩, hγ.2⟩)
  rw [hv₁, Value.fnPtr.injEq] at hw₀
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₀
  obtain ⟨βs, hβ⟩ := Fresh.exists
    ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes ∪ h.allLifetimes) n
  have kk := (k₁ βs (hβ.mono (by intro x; simp only [Finset.mem_union]; tauto))).trans hR
    (k₂ βs (hβ.mono (by intro x; simp only [Finset.mem_union]; tauto)))
  exact FnRel.of_at hR
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ.1.1.1, hγ.1.1.2⟩, hγ.2⟩)
    hv₀ hw₁ (hβ.mono (by intro x; simp only [Finset.mem_union]; tauto)) kk

end FnPrem

/-! ### Peeling the loans and `⊥` a derivation may go through -/

/-- `v.fnPeel P Γ`: the function pointer or shared borrow reached from `v` by
    peeling the mutable, shared and reserved loans satisfies `P`, in the context
    killed at the lifetimes of the mutable and reserved loans peeled; trivially
    true at `⊥`, false at any other value. These are the values a derivation
    from a function pointer (or from a shared borrow) can go through. -/
def Value.fnPeel (P : LftCtx → Value → Prop) : LftCtx → Value → Prop
  | Γ, .fnPtr n C τs τ => P Γ (.fnPtr n C τs τ)
  | Γ, .shrBorrow α τ => P Γ (.shrBorrow α τ)
  | Γ, .mutLoan α τ => Value.fnPeel P (Γ.kill (LftVar.toFree? α)) τ
  | Γ, .shrLoan _ τ => Value.fnPeel P Γ τ
  | Γ, .resLoan _ _ _ β τ => Value.fnPeel P (Γ.kill (LftVar.toFree? β)) τ
  | _, .bot _ => True
  | _, _ => False

/-- Peeling is monotone in the context, when `P` is. -/
theorem Value.fnPeel_mono {P : LftCtx → Value → Prop}
    (hP : ∀ (Γ Γ' : LftCtx) (v : Value), Ctx.Le Γ Γ' → P Γ v → P Γ' v) :
    ∀ (v : Value) {Γ Γ' : LftCtx}, Ctx.Le Γ Γ' → v.fnPeel P Γ → v.fnPeel P Γ'
  | .fnPtr .., _, _, h, hp => hP _ _ _ h hp
  | .shrBorrow .., _, _, h, hp => hP _ _ _ h hp
  | .mutLoan _ τ, _, _, h, hp => Value.fnPeel_mono hP τ (h.kill _) hp
  | .shrLoan _ τ, _, _, h, hp => Value.fnPeel_mono hP τ h hp
  | .resLoan _ _ _ _ τ, _, _, h, hp => Value.fnPeel_mono hP τ (h.kill _) hp
  | .bot _, _, _, _, _ => trivial
  | .lit _, _, _, _, hp => hp
  | .var _, _, _, _, hp => hp
  | .tuple _, _, _, _, hp => hp
  | .mutBorrow .., _, _, _, hp => hp
  | .resBorrow .., _, _, _, hp => hp
  | .box _, _, _, _, hp => hp
  | .adt .., _, _, _, hp => hp
  | .cons .., _, _, _, hp => hp
  | .symbolic .., _, _, _, hp => hp
  | .ifThenElse .., _, _, _, hp => hp

/-- The comparison of the components of `Subtype-FnPtr`. -/
abbrev SubR (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Value → Prop :=
  fun Γ a b => Subtype D Δ Γ ∅ a b

theorem SubR.ops (D : DeclCtx) (Δ : TyVarCtx) : FnRelOps (SubR D Δ) where
  mono h hs := hs.mono h
  trans h₁ h₂ := .transRule h₁ h₂
  rename ρ h := by
    have := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1 h (σ := ρ)
    rwa [Finset.image_empty] at this
  collapse hσ h := by
    have := h.collapse hσ
    rwa [Finset.image_empty] at this

/-- The comparison of the components of `SharedSubtype-FnPtr`. -/
abbrev SharedR (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Value → Prop :=
  SharedSubtype D Δ

theorem SharedR.ops (D : DeclCtx) (Δ : TyVarCtx) : FnRelOps (SharedR D Δ) where
  mono h hs := hs.mono h
  trans h₁ h₂ := .transRule h₁ h₂
  rename ρ h := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1 h (σ := ρ)
  collapse hσ h := h.collapse hσ

/-- **Transport of a peeled invariant along subtyping.** If `P` is monotone in
    the context and preserved by the `Subtype-FnPtr` and `Subtype-SharedBorrow`
    steps, then every subtyping derivation preserves `fnPeel P`, in every
    weakening of its context. -/
theorem Subtype.fnPeel_transport {D : DeclCtx} {Δ : TyVarCtx} {P : LftCtx → Value → Prop}
    (hP : ∀ {Γ Γ' : LftCtx} {v : Value}, Ctx.Le Γ Γ' → P Γ v → P Γ' v)
    (hFn : ∀ {Γ : LftCtx} {f g : Value}, FnRel (SubR D Δ) Γ f g → P Γ f → P Γ g)
    (hShr : ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ τ' : Value}, LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' → P Γ (.shrBorrow α τ) → P Γ (.shrBorrow β τ'))
    {Γ : LftCtx} {Α : LftSet} {m b : Value} (h : Subtype D Δ Γ Α m b) :
    ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀ := by
  refine @Subtype.rec D Δ
      (fun _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      (fun Γ _ m b _ => ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ Α m b h
  case sRefl | sTransRule | sLiteralValue | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sResBorrow | sResBorrowActivate | sResBorrowRight | sResLoan | sResLoanActivate
    | sResLoanDeadRight | sBox | sTuple | sBot | sMutLoanDeadLeft | sShrLoanLeft
    | sMutLoanRight | sShrLoanRight | sAdt | sCons | sConsAdt | sAdtStruct | sFnPtr
    | sSymbolicElim | sSymbolicSubtype | sIfThenElse | sCovariant | sContravariant
    | sInvariant | covariant | contravariant | invariant =>
      intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; trivial
  case refl =>
      intros; rename_i he _ _ hp
      subst he; exact hp
  case transRule =>
      intros; rename_i ih₀ ih₁ Γ₀ hle hp
      exact ih₁ Γ₀ hle (ih₀ Γ₀ hle hp)
  case literalValue | mutBorrow | resBorrow | resBorrowActivate | resBorrowRight | box
    | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
    | ifThenElse =>
      intros; rename_i hp
      subst_vars
      exact hp.elim
  case shrBorrow =>
      intros; rename_i he₀ he₁ hle hs _ Γ₀ hΓ hp
      subst he₀ he₁
      exact hShr (hΓ.lftLe hle) (hs.mono hΓ) hp
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_le (hΓ.lftLe hle))
        (ih _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case resLoan =>
      intros; rename_i he₀ he₁ _ hle _ _ _ _ _ _ ihf Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_le (hΓ.lftLe hle))
        (ihf _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case shrLoan =>
      intros; rename_i he₀ he₁ _ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case shrLoanSubsumed =>
      intros; rename_i he₀ he₁ _ _ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case bot =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _
      subst he₁
      trivial
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hd _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp
      exact ih _ hΓ (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_dead (hΓ.lftDead hd)) hp)
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ _ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ _ ih _ Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
      exact ih _ (hΓ.kill _) (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_self _ _) hp)
  case mutLoanSame =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_self _ _) (ih _ hΓ hp)
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case fnPtr =>
      intro Γ Γ_fb Γ' Α v₀ v₁ γ n C C' τs τs' τ τ' βs _ _ _ hγ hΓ_fb hv₀ hv₁ hlen hfr hC' hΓ' hC hsat hargs hret
        _ _ Γ₀ hΓ hp
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      subst hΓ'
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      exact hFn ((FnRel.of_at (SubR.ops D Δ) hγ hv₀ hv₁ hfr
        ⟨hlen, hC', hC, hsat, hargs, hret⟩).mono (SubR.ops D Δ) hΓ) hp

/-- **Transport of a peeled invariant along shared subtyping** (the shared
    counterpart of `Subtype.fnPeel_transport`). -/
theorem SharedSubtype.fnPeel_transport {D : DeclCtx} {Δ : TyVarCtx}
    {P : LftCtx → Value → Prop}
    (hP : ∀ {Γ Γ' : LftCtx} {v : Value}, Ctx.Le Γ Γ' → P Γ v → P Γ' v)
    (hFn : ∀ {Γ : LftCtx} {f g : Value}, FnRel (SharedR D Δ) Γ f g → P Γ f → P Γ g)
    (hShr : ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ τ' : Value}, LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' → P Γ (.shrBorrow α τ) → P Γ (.shrBorrow β τ'))
    {Γ : LftCtx} {m b : Value} (h : SharedSubtype D Δ Γ m b) :
    ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ m b _ => ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ m b h
  case refl | transRule | literalValue | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resBorrow | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate
    | resLoanDeadRight | shrLoanSubsumed | box | tuple | bot | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons | consAdt
    | adtStruct | fnPtr | symbolicElim | symbolicSubtype | ifThenElse | covariant
    | contravariant | invariant | sCovariant | sContravariant | sInvariant =>
      intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; trivial
  case sRefl =>
      intros; rename_i he _ _ hp
      subst he; exact hp
  case sTransRule =>
      intros; rename_i ih₀ ih₁ Γ₀ hle hp
      exact ih₁ Γ₀ hle (ih₀ Γ₀ hle hp)
  case sLiteralValue | sMutBorrow | sResBorrow | sResBorrowActivate | sResBorrowRight
    | sBox | sTuple | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim
    | sSymbolicSubtype | sIfThenElse =>
      intros; rename_i hp
      subst_vars
      exact hp.elim
  case sShrBorrow =>
      intros; rename_i he₀ he₁ hle hs _ Γ₀ hΓ hp
      subst he₀ he₁
      exact hShr (hΓ.lftLe hle) (hs.mono hΓ) hp
  case sMutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_le (hΓ.lftLe hle)) (ih _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case sResLoan =>
      intros; rename_i he₀ he₁ _ hle _ _ _ _ _ ihf Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_le (hΓ.lftLe hle)) (ihf _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case sShrLoan =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case sBot =>
      intros; rename_i he₀ he₁ _ _ _ _ _
      subst he₁
      trivial
  case sMutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hd _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp
      exact ih _ hΓ (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_dead (hΓ.lftDead hd)) hp)
  case sShrLoanLeft =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case sMutLoanRight =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
      exact ih _ (hΓ.kill _) (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_self _ _) hp)
  case sShrLoanRight =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case sFnPtr =>
      intro Γ Γ_fb Γ' v₀ v₁ γ n C C' τs τs' τ τ' βs _ _ _ hγ hΓ_fb hv₀ hv₁ hlen hfr hC' hΓ' hC hsat hargs hret
        _ _ Γ₀ hΓ hp
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      subst hΓ'
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      exact hFn ((FnRel.of_at (SharedR.ops D Δ) hγ hv₀ hv₁ hfr
        ⟨hlen, hC', hC, hsat, hargs, hret⟩).mono (SharedR.ops D Δ) hΓ) hp

/-! ### F-open -/

/-- The invariant of F-open: the reached function pointer is the source, or is
    related to it by the opened premises of one function-pointer step. -/
private def fnOpenInv (R : LftCtx → Value → Value → Prop) (f : Value) :
    LftCtx → Value → Prop :=
  fun Γ g => f = g ∨ FnRel R Γ f g

private theorem fnOpenInv.mono {R : LftCtx → Value → Value → Prop} (hR : FnRelOps R)
    {f : Value} {Γ Γ' : LftCtx} {g : Value} (hle : Ctx.Le Γ Γ') (h : fnOpenInv R f Γ g) :
    fnOpenInv R f Γ' g :=
  h.imp_right (fun h => h.mono hR hle)

private theorem fnOpenInv.step {R : LftCtx → Value → Value → Prop} (hR : FnRelOps R)
    {f : Value} {Γ : LftCtx} {g h : Value} (hgh : FnRel R Γ g h) (h₀ : fnOpenInv R f Γ g) :
    fnOpenInv R f Γ h := by
  rcases h₀ with rfl | h₀
  · exact Or.inr hgh
  · exact Or.inr (h₀.trans hR hgh)

private theorem fnOpenInv.not_shrBorrow {R : LftCtx → Value → Value → Prop}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value} {Γ : LftCtx}
    {α : Option LftVar} {τ' : Value} :
    ¬ fnOpenInv R (.fnPtr n C τs τ) Γ (.shrBorrow α τ') := by
  rintro (h | h)
  · cases h
  · obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh
      (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.shrBorrow α τ').allLifetimes)
    obtain ⟨_, _, _, _, _, _, _, -, h, -⟩ := h γ hγ
    simp [Value.mapOptLifetimes] at h

/-- **F-open.** A subtyping between two function-pointer types — possibly through
    `Subtype-Trans` and loans or `⊥` — is either reflexive, or gives the opened
    premises of a single `Subtype-FnPtr` step at *every* fresh choice of `γ` and of opening
    lifetimes. -/
theorem Subtype.fnPtr_open {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      FnRel (SubR D Δ) Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  have := Subtype.fnPeel_transport (P := fnOpenInv (SubR D Δ) (.fnPtr n C τs τ))
    (fun hle h => fnOpenInv.mono (SubR.ops D Δ) hle h)
    (fun hgh h => fnOpenInv.step (SubR.ops D Δ) hgh h)
    (fun _ _ h => absurd h fnOpenInv.not_shrBorrow) h Γ (Ctx.Le.refl Γ) (Or.inl rfl)
  exact this

/-- **F-open** for shared subtyping. -/
theorem SharedSubtype.fnPtr_open {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      FnRel (SharedR D Δ) Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  have := SharedSubtype.fnPeel_transport (P := fnOpenInv (SharedR D Δ) (.fnPtr n C τs τ))
    (fun hle h => fnOpenInv.mono (SharedR.ops D Δ) hle h)
    (fun hgh h => fnOpenInv.step (SharedR.ops D Δ) hgh h)
    (fun _ _ h => absurd h fnOpenInv.not_shrBorrow) h Γ (Ctx.Le.refl Γ) (Or.inl rfl)
  exact this

/-- F-open, unfolded: the premises at any fresh choice of the lifetime `γ` replacing the
    dead lifetimes and of the opening lifetimes. -/
theorem Subtype.fnPtr_open_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      (n = n' ∧ ∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes →
        ∀ βs, Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n' C' τs' τ').allLifetimes) →
          FnPremAt (SubR D Δ) (Γ.freshBelow γ) βs (LftVarConstraint.mapFree (Γ.substDead γ) C)
            (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
            (LftVarConstraint.mapFree (Γ.substDead γ) C')
            (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
            (τ'.mapOptLifetimes (Γ.substDead γ))) :=
  (Subtype.fnPtr_open h).imp_right FnRel.inv

/-- Shared F-open, unfolded. -/
theorem SharedSubtype.fnPtr_open_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      (n = n' ∧ ∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes →
        ∀ βs, Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n' C' τs' τ').allLifetimes) →
          FnPremAt (SharedR D Δ) (Γ.freshBelow γ) βs (LftVarConstraint.mapFree (Γ.substDead γ) C)
            (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
            (LftVarConstraint.mapFree (Γ.substDead γ) C')
            (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
            (τ'.mapOptLifetimes (Γ.substDead γ))) :=
  (SharedSubtype.fnPtr_open h).imp_right FnRel.inv

/-! ### Inverting `Subtype-SharedBorrow` through `Subtype-Trans` -/

/-- The invariant of the shared-borrow inversion. -/
private def shrOpenInv (D : DeclCtx) (Δ : TyVarCtx) (α : Option Lifetime) (τ : Value) :
    LftCtx → Value → Prop :=
  fun Γ g => ∃ (β : Option Lifetime) (τ' : Value),
    g = .shrBorrow β τ' ∧ LftGe Γ α β ∧ SharedSubtype D Δ Γ τ τ'

private theorem shrOpenInv.not_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {α : Option Lifetime}
    {τ : Value} {Γ : LftCtx} {f g : Value} (hf : FnRel (SubR D Δ) Γ f g) :
    ¬ shrOpenInv D Δ α τ Γ f := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
  obtain ⟨_, _, _, _, _, _, _, hv₀, -, -⟩ := hf γ hγ
  obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
  rintro ⟨_, _, h, -⟩
  cases h

/-- **Inversion of `Subtype-SharedBorrow`.** A subtyping between two shared
    borrows — possibly through `Subtype-Trans` and loans or `⊥` — orders their
    lifetimes and relates their pointees by shared subtyping. -/
theorem Subtype.shrBorrow_open {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {α β : Option Lifetime} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.shrBorrow α τ) (.shrBorrow β τ')) :
    LftGe Γ α β ∧ SharedSubtype D Δ Γ τ τ' := by
  have := Subtype.fnPeel_transport (P := shrOpenInv D Δ α τ)
    (fun hle ⟨β, τ', he, hl, hs⟩ => ⟨β, τ', he, hle.lftLe hl, hs.mono hle⟩)
    (fun hfg hf => absurd hf (shrOpenInv.not_fnPtr hfg))
    (fun hl hs ⟨β₀, τ₀, he, hl₀, hs₀⟩ => by
      simp only [Value.shrBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, _, rfl, .trans hl hl₀, .transRule hs₀ hs⟩)
    h Γ (Ctx.Le.refl Γ) ⟨α, τ, rfl, .refl rfl, .refl rfl⟩
  obtain ⟨β₀, τ₀, he, hl, hs⟩ := this
  simp only [Value.shrBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hl, hs⟩

end BorrowCheck.BC

end
