/-
  BorrowCheck.BC.Proofs.AllValidLive — a lifetime map sending the valid lifetimes of a
  context (`∅` or live) to live lifetimes of another context turns a type with valid
  lifetimes into a type with live lifetimes (`Value.AllValidLifetimes.mapOpt_live`).
  Instance: `replace_dead(Γ.freshBelow γ, γ, ·)` of a type valid in `Γ`, live in
  `Γ.freshBelow γ` (the type arguments of `Eval-CallPtr-Body-*`).
-/
module

public import BorrowCheck.BC.Proofs.LifetimeMaps

@[expose] public section

namespace BorrowCheck.BC

theorem LftLiveOptV.mapFree_live {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveNonempty Γ' (g a))
    {α : Option LftVar} (h : LftLiveOptV Γ α) : LftLiveNonemptyV Γ' (LftVar.mapFree g α) := by
  obtain ⟨a, rfl, h⟩ := h
  rcases a with _ | a
  · exact ⟨g none, rfl, hg none h⟩
  · exact ⟨g (some a), rfl, hg (some a) h⟩

theorem LftLiveOpt.fixOn_addLives_live {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveNonempty Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveOpt (Γ.addLives βs) a →
      LftLiveNonempty (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · have h := hg none trivial
    rcases hn : g none with _ | l
    · rw [hn] at h
      exact h.elim
    · rw [hn] at h
      simp only [Lifetime.fixOn, hn, LftLiveNonempty]
      exact LftLive.addLives_iff.mpr (Or.inl h)
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, if_true, LftLiveNonempty]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp ha).resolve_right hb
      have h := hg (some b) ha'
      rcases hn : g (some b) with _ | l
      · rw [hn] at h
        exact h.elim
      · rw [hn] at h
        exact LftLive.addLives_iff.mpr (Or.inl h)

theorem LftVarConstraint.AllValid.mapFree_live {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveNonempty Γ' (g a))
    {C : List LftVarConstraint} (h : LftVarConstraint.AllValid Γ C) :
    LftVarConstraint.AllLive Γ' (LftVarConstraint.mapFree g C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c₀ hc₀
  refine ⟨g α, g β, ?_, hg α hα, hg β hβ⟩
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]

/-- **Valid lifetimes become live along a map sending the valid lifetimes to live
    lifetimes** (`⊥` annotations and constructor layout arguments are not
    inspected). -/
theorem Value.AllValidLifetimes.mapOpt_live {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveNonempty Γ' (g a)) :
    ∀ (τ : Value), τ.AllValidLifetimes Γ →
      (τ.mapOptLifetimes g).AllLiveLifetimes Γ' := by
  suffices h : ∀ (τ : Value) (Γ Γ' : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveNonempty Γ' (g a)) →
      τ.AllValidLifetimes Γ → (τ.mapOptLifetimes g).AllLiveLifetimes Γ' from
    fun τ => h τ Γ Γ' g hg
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.mapOptLifetimes, Value.AllLiveLifetimes_lit]
  case var => intros; simp [Value.mapOptLifetimes, Value.AllLiveLifetimes_var]
  case symbolic => intros; simp [Value.mapOptLifetimes, Value.AllLiveLifetimes_symbolic]
  case bot => intros; simp [Value.mapOptLifetimes, Value.AllLiveLifetimes_bot]
  case tuple =>
    intro τs ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes_tuple] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Γ Γ' g hg (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg h
    rw [Value.AllValidLifetimes_mutBorrow] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_mutBorrow]
    exact ⟨LftLiveOptV.mapFree_live hg h.1, ihp Γ Γ' g hg h.2.1, ihc Γ Γ' g hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes_shrBorrow] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_shrBorrow]
    exact ⟨LftLiveOptV.mapFree_live hg h.1, ih Γ Γ' g hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes_mutLoan] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_mutLoan]
    exact ⟨LftLiveOptV.mapFree_live hg h.1, ih Γ Γ' g hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes_shrLoan] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_shrLoan]
    exact ⟨LftLiveOptV.mapFree_live hg h.1, ih Γ Γ' g hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' g hg h
    rw [Value.AllValidLifetimes_resLoan] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_resLoan]
    exact ⟨LftLiveOptV.mapFree_live hg h.1, LftLiveOptV.mapFree_live hg h.2.1,
      ihp Γ Γ' g hg h.2.2.1, ihc Γ Γ' g hg h.2.2.2.1, ihf Γ Γ' g hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' g hg h
    rw [Value.AllValidLifetimes_resBorrow] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_resBorrow]
    exact ⟨LftLiveOptV.mapFree_live hg h.1, LftLiveOptV.mapFree_live hg h.2.1,
      ihp Γ Γ' g hg h.2.2.1, ihf Γ Γ' g hg h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes_box] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_box]
    exact ih Γ Γ' g hg h
  case adt =>
    intro T αs τs ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes_adt] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_adt]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact LftLiveOptV.mapFree_live hg (h.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ Γ' g hg (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg h
    rw [Value.AllValidLifetimes_cons] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Γ Γ' g hg (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' g hg h
    rw [Value.AllValidLifetimes_ifThenElse] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_ifThenElse]
    exact ⟨ih₀ Γ Γ' g hg h.1, ih₁ Γ Γ' g hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).fullLifetimes ∪
      (Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).lifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono ((Finset.union_subset_union subset_rfl
      (Value.lifetimes_subset_fullLifetimes _)).trans Finset.subset_union_left))
    have hfr' := hfr.mono (Y := Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).lifetimes)
      Finset.subset_union_right
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.fullLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).fullLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := LftLiveOpt.fixOn_addLives_live hg βs
    have hcomp : ∀ v : Value,
        (∀ x ∈ v.fullLifetimes, x ∈ (Value.fnPtr n C τs τ).fullLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimes (Lifetime.fixOn βs g)).AllLiveLifetimes
          (Γ'.addLives βs) →
        ((v.mapOptLifetimes g).openBody (βs.map some)).AllLiveLifetimes (Γ'.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimes_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody, ← Lifetime.fixOn_map βs g, ← Value.mapOptLifetimes_openLft]
      exact hval
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_fnPtr]
    refine ⟨βs, ?_, ?_, ?_, ?_⟩
    · rw [← Value.mapOptLifetimes]
      exact hfr'
    · rw [← LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← LftVarConstraint.mapFree_openBody _ (Lifetime.fixOn_map βs g)]
      exact LftVarConstraint.AllValid.mapFree_live hg' hC
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ') ((ihop 0 (βs.map some)).1 τ' hτ' _ _ _ hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ hg' hτ)

/-- **The `replace_dead` instance at a fresh `γ` below the live lifetimes of `Γ`** of a
    type valid in `Γ` has all its lifetimes live in `Γ.freshBelow γ`. -/
theorem Value.AllValidLifetimes.replaceDead_freshBelow {Γ : LftCtx} {γ : Lifetime}
    {τ : Value} (h : τ.AllValidLifetimes Γ) :
    (Value.replaceDead (Γ.freshBelow γ) γ τ).AllLiveLifetimes (Γ.freshBelow γ) := by
  refine Value.AllValidLifetimes.mapOpt_live (fun a ha => ?_) τ h
  rcases a with _ | l
  · rw [LftCtx.substDead_of_dead .empty]
    exact Finset.mem_insert_self _ _
  · have hl : LftLive (Γ.freshBelow γ) l := Finset.mem_insert_of_mem ha
    rw [LftCtx.substDead_of_not_dead (fun hd => by cases hd with | mem hn => exact hn hl)]
    exact hl

end BorrowCheck.BC

end
