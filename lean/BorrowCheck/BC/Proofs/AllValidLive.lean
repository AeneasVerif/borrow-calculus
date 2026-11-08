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
  rcases α with _ | (a | b)
  · exact LftLiveNonemptyV_ofOpt.mpr (hg none LftLiveOpt_none)
  · exact LftLiveNonemptyV_ofOpt.mpr (hg (some a) (LftLiveOpt_some.mpr (LftLiveOptV_free.mp h)))
  · trivial

theorem LftLiveOpt.fixOn_addLives_live {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveNonempty Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveOpt (Γ.addLives βs) a →
      LftLiveNonempty (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · have h := hg none LftLiveOpt_none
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
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp (LftLiveOpt_some.mp ha)).resolve_right hb
      have h := hg (some b) (LftLiveOpt_some.mpr ha')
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
      (τ.mapOptLifetimes g).AllLiveLifetimes Γ' :=
  Value.allLifetimes_mapOptLifetimes fun _ hα => LftLiveOptV.mapFree_live hg hα

/-- **The `replace_dead` instance at a fresh `γ` below the live lifetimes of `Γ`** of a
    type valid in `Γ` has all its lifetimes live in `Γ.freshBelow γ`. -/
theorem Value.AllValidLifetimes.replaceDead_freshBelow {Γ : LftCtx} {γ : Lifetime}
    {τ : Value} (h : τ.AllValidLifetimes Γ) :
    (Value.replaceDead (Γ.freshBelow γ) γ τ).AllLiveLifetimes (Γ.freshBelow γ) := by
  refine Value.AllValidLifetimes.mapOpt_live (fun a ha => ?_) τ h
  rcases a with _ | l
  · rw [LftCtx.substDead_of_dead (.empty rfl)]
    exact Finset.mem_insert_self _ _
  · have hl : LftLive (Γ.freshBelow γ) l := Finset.mem_insert_of_mem (LftLiveOpt_some.mp ha)
    rw [LftCtx.substDead_of_not_dead (fun hd => by exact LftDead.not_live hd hl)]
    exact hl

end BorrowCheck.BC

end
