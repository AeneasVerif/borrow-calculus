module

public import BorrowCheck.BC.Lifetime

/-!
# Lifetimes below an unconstrained lifetime (round m27)

At a hide of `h` (Reorg-Fold, Reorg-Forget-MutableBorrow: `h` in no non-trivial constraint of
`Γ`), a lifetime below `h` is `h` itself or dead, and a lifetime below a dead one is dead
(`BC.lftLe_unconstrained_m23`; `reports/bc3-w2-m23.md` §2 (i)). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **Below an unconstrained lifetime**: if `h` occurs in no non-trivial constraint of `Γ`, a
    lifetime below `h` is `h` or dead; below a dead lifetime, every lifetime is dead. -/
theorem lftLe_unconstrained_m23 {Γ : LftCtx} {h : Lifetime}
    (hfree : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ≠ h ∧ c.longer ≠ h)
    {α β : Option Lifetime} (hle : LftLe Γ α β) :
    (β = some h → α = some h ∨ LftDead Γ α) ∧ (LftDead Γ β → LftDead Γ α) := by
  induction hle with
  | refl => exact ⟨.inl, id⟩
  | @assum a b hc =>
      refine ⟨fun hb => ?_, fun hd => ?_⟩
      · cases hb
        by_cases hab : a = h
        · exact .inl (by rw [hab])
        · exact absurd rfl (hfree _ hc hab).2
      · cases hd with
        | dead he hn =>
            cases he
            exact absurd (Γ.liveValid _ hc).2 hn
        | emptyDead he => cases he
  | trans _ _ ih₁ ih₂ =>
      refine ⟨fun hb => ?_, fun hd => ih₁.2 (ih₂.2 hd)⟩
      rcases ih₂.1 hb with hm | hm
      · exact ih₁.1 hm
      · exact .inr (ih₁.2 hm)
  | deadLe hd => exact ⟨fun _ => .inr hd, fun _ => hd⟩

/-- **At a hide** (the constraint premise of Reorg-Fold / Reorg-Forget-MutableBorrow for `H`): a
    lifetime below a lifetime `h ∈ H` is `h` or dead. -/
theorem lftLe_hidden_of_hide_m27 {Γ : LftCtx} {H : Finset Lifetime}
    (hfree : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {h : Lifetime} (hh : h ∈ H) {α : Option Lifetime} (hle : LftLe Γ α (some h)) :
    α = some h ∨ LftDead Γ α :=
  (lftLe_unconstrained_m23 (fun c hc hne =>
      ⟨fun e => (hfree c hc hne).1 (e ▸ hh), fun e => (hfree c hc hne).2 (e ▸ hh)⟩) hle).1 rfl

end BorrowCheck.BC

end
