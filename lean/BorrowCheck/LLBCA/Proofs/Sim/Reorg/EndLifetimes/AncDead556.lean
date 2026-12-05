module

public import BorrowCheck.BC.Lifetime

/-!
# Dead anchors kill nothing (round m556A, R-ANC-D of `reports/bc3-wI-m553.md`)

A folded value's field typing is read at `Γ.killOpt ζ` (`ζ` its anchor). When the anchor is DEAD
in `Γ` (in particular when it is `none`: `BC.LftDead Γ none` by `Lft-Empty-Dead`), killing it
removes nothing: `Γ.killOpt ζ = Γ` (`BC.LftCtx.killOpt_of_dead_m556A`). So every SYNC / NRAISE /
NUNFOLD datum stated for an unanchored container holds verbatim for a dead-anchored one (m553I's
`kill_dead_eq`, kernel-checked in `w4/…/Tests/M553IDeadImgScratch.lean`, ported here).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Below a dead lifetime only dead lifetimes (any context). -/
theorem BC.LftDead.of_le_m556A {Γ : BC.LftCtx} {x y : Option BC.Lifetime} (h : BC.LftLe Γ x y) :
    BC.LftDead Γ y → BC.LftDead Γ x := by
  induction h with
  | refl => exact id
  | assum hc =>
      intro hd
      cases hd with
      | dead heq hn =>
          cases heq
          exact absurd (Γ.liveValid _ hc).2 hn
      | emptyDead heq => cases heq
  | trans _ _ ih₁ ih₂ => exact fun hd => ih₁ (ih₂ hd)
  | deadLe hd => exact fun _ => hd

/-- **Killing a dead lifetime is the identity** (m553I's `kill_dead_eq`): nothing live, frozen or
    constrained is below a dead lifetime. -/
theorem BC.LftCtx.kill_dead_m556A {Γ : BC.LftCtx} {ζ : BC.Lifetime} (hd : BC.LftDead Γ (some ζ)) :
    Γ.kill {ζ} = Γ := by
  have hnl : ∀ β ∈ Γ.live, ¬ BC.LftLe Γ (some β) (some ζ) := by
    intro β hβ hle
    cases BC.LftDead.of_le_m556A hle hd with
    | dead heq hn => injection heq with heq; subst heq; exact hn hβ
    | emptyDead heq => cases heq
  classical
  cases Γ with
  | mk live frozen cs hfl hlv =>
    simp only [BC.LftCtx.kill, BC.LftCtx.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · convert Finset.filter_true_of_mem ?_
      intro β hβ ⟨α, hα, hle⟩
      rw [Finset.mem_singleton] at hα
      subst hα
      exact hnl β hβ hle
    · convert Finset.filter_true_of_mem ?_
      intro β hβ ⟨α, hα, hle⟩
      rw [Finset.mem_singleton] at hα
      subst hα
      exact hnl β (hfl hβ) hle
    · convert Finset.filter_true_of_mem ?_
      intro c hc ⟨γ, hγ, hle⟩
      rw [Finset.mem_singleton] at hγ
      subst hγ
      rcases hle with hle | hle
      · exact hnl _ (hlv c hc).1 hle
      · exact hnl _ (hlv c hc).2 hle

/-- **A dead anchor kills nothing**: `Γ.killOpt ζ = Γ` for `ζ` dead in `Γ` (`none` included). -/
theorem BC.LftCtx.killOpt_of_dead_m556A {Γ : BC.LftCtx} {ζ : Option BC.Lifetime}
    (hd : BC.LftDead Γ ζ) : Γ.killOpt ζ = Γ := by
  cases ζ with
  | none => rfl
  | some ζ => exact BC.LftCtx.kill_dead_m556A hd

end BorrowCheck.LLBCA
