/-
  BorrowCheck.BC.Proofs.AllValidLive — a lifetime map sending the valid lifetimes of a
  context (`∅` or live) to live lifetimes of another context turns a type with valid
  lifetimes into a type with live lifetimes (`Ty.ValidLifetimes.mapOpt_live`).
  Instance: `replace_dead(Γ.freshBelow γ, γ, ·)` of a type valid in `Γ`, live in
  `Γ.freshBelow γ` (the type arguments of `Eval-CallPtr-Body-*`).
-/
module

public import BorrowCheck.BC.Proofs.LifetimeMaps

@[expose] public section

namespace BorrowCheck.BC

theorem LftValidV.mapFree_live {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftLiveOpt Γ' (g a))
    {α : Option LftVar} (h : LftValidV Γ α) : LftLiveOptV Γ' (LftVar.mapFree g α) := by
  rcases α with _ | (a | b)
  · exact LftLiveOptV_ofOpt.mpr (hg none LftValid_none)
  · exact LftLiveOptV_ofOpt.mpr (hg (some a) (LftValid_some.mpr (LftValidV_free.mp h)))
  · trivial

theorem LftValid.fixOn_addLives_live {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftLiveOpt Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftValid (Γ.addLives βs) a →
      LftLiveOpt (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · have h := hg none LftValid_none
    rcases hn : g none with _ | l
    · rw [hn] at h
      exact h.elim
    · rw [hn] at h
      simp only [Lifetime.fixOn, hn, LftLiveOpt]
      exact LftLive.addLives_iff.mpr (Or.inl h)
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, ite_true, LftLiveOpt]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp (LftValid_some.mp ha)).resolve_right hb
      have h := hg (some b) (LftValid_some.mpr ha')
      rcases hn : g (some b) with _ | l
      · rw [hn] at h
        exact h.elim
      · rw [hn] at h
        exact LftLive.addLives_iff.mpr (Or.inl h)

theorem LftVarConstraint.AllValid.mapFree_live {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftLiveOpt Γ' (g a))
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
theorem Ty.ValidLifetimes.mapOpt_live {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftLiveOpt Γ' (g a)) :
    ∀ (τ : Ty), τ.ValidLifetimes Γ →
      (τ.mapOptLifetimes g).LiveLifetimes Γ' :=
  Ty.allLifetimes_mapOptLifetimes fun _ hα => LftValidV.mapFree_live hg hα

/-- **The `replace_dead` instance at a fresh `γ` below the live lifetimes of `Γ`** of a
    type valid in `Γ` has all its lifetimes live in `Γ.freshBelow γ`. -/
theorem Ty.ValidLifetimes.replaceDead_freshBelow {Γ : LftCtx} {γ : Lifetime}
    {τ : Ty} (h : τ.ValidLifetimes Γ) :
    (Ty.replaceDead (Γ.freshBelow γ) γ τ).LiveLifetimes (Γ.freshBelow γ) := by
  refine Ty.ValidLifetimes.mapOpt_live (fun a ha => ?_) τ h
  rcases a with _ | l
  · rw [LftCtx.substDead_of_dead (.emptyDead rfl)]
    exact Finset.mem_insert_self _ _
  · have hl : LftLive (Γ.freshBelow γ) l := Finset.mem_insert_of_mem (LftValid_some.mp ha)
    rw [LftCtx.substDead_of_not_dead (fun hd => by exact LftDead.not_live hd hl)]
    exact hl

end BorrowCheck.BC

end
