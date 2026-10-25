module

public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.FreshBelowExtend

@[expose] public section

/-!
# LLBC^α lifetime contexts

Elementary facts relating an LLBC^α lifetime context `Γ` to its lifetime context
`Γ.toLftCtx` (in which the hidden lifetimes are ordinary live lifetimes) and to the
context `toBC(Γ)` that BC sees.
-/

namespace BorrowCheck.LLBCA

/-- The lifetime context of `kill(Γ, α^?)` is the BC `kill` of the lifetime context
    of `Γ`. -/
@[simp] theorem LftCtx.kill_toLftCtx (Γ : LftCtx) (α : Option BC.Lifetime) :
    (Γ.kill α).toLftCtx = Γ.toLftCtx.kill α := by
  cases α with
  | none => rfl
  | some a => rfl

/-- The lifetime context of `kill(Γ, Α)` is the BC `kill` of the lifetime context of
    `Γ`. -/
@[simp] theorem LftCtx.killSet_toLftCtx (Γ : LftCtx) (Α : Finset BC.Lifetime) :
    (Γ.killSet Α).toLftCtx = Γ.toLftCtx.killSet Α := rfl

/-- Killing a lifetime preserves weakening of the lifetime contexts. -/
theorem LftCtx.ctxLe_kill {Γ Γ' : LftCtx} (h : BC.Ctx.Le Γ Γ') (α : Option BC.Lifetime) :
    BC.Ctx.Le (Γ.kill α) (Γ'.kill α) := by
  rw [LftCtx.kill_toLftCtx, LftCtx.kill_toLftCtx]
  exact h.kill α

/-- Without hidden lifetimes, BC sees the lifetime context itself. -/
theorem LftCtx.toBC_eq_of_hidden_empty {Γ : LftCtx} (h : Γ.hidden = ∅) :
    Γ.toBC = Γ.toLftCtx := by
  apply BC.LftCtx.ext
  · simp [LftCtx.toBC, h]
  · rfl
  · simp [LftCtx.toBC, h]

/-- A lifetime live in `toBC(Γ)` is live in `Γ`. -/
theorem LftCtx.live_of_toBC_live {Γ : LftCtx} {α : BC.Lifetime}
    (h : BC.LftLive Γ.toBC α) : BC.LftLive Γ α :=
  (Finset.mem_sdiff.mp h).1

/-- A lifetime live in `toBC(Γ)` is not hidden. -/
theorem LftCtx.not_hidden_of_toBC_live {Γ : LftCtx} {α : BC.Lifetime}
    (h : BC.LftLive Γ.toBC α) : α ∉ Γ.hidden :=
  (Finset.mem_sdiff.mp h).2

/-- The lifetimes of an LLBC^α lifetime context are those of its lifetime context. -/
theorem LftCtx.lifetimes_eq (Γ : LftCtx) : Γ.lifetimes = Γ.toLftCtx.lifetimes := rfl

/-- A lifetime of an LLBC^α lifetime context is a live lifetime. -/
theorem LftCtx.mem_lifetimes_iff_live {Γ : LftCtx} {x : BC.Lifetime} :
    x ∈ Γ.lifetimes ↔ x ∈ Γ.live :=
  BC.LftCtx.mem_lifetimes_iff_live Γ.toLftCtx

/-- The hidden lifetimes are closed upwards: a lifetime outliving a hidden one is
    hidden. -/
theorem LftCtx.hidden_of_le {Γ : LftCtx} {η : BC.Lifetime} {b : Option BC.Lifetime}
    (hη : η ∈ Γ.hidden) (hle : BC.LftLe Γ (some η) b) : ∃ β, b = some β ∧ β ∈ Γ.hidden := by
  have key : ∀ {a b : Option BC.Lifetime}, BC.LftLe Γ a b →
      ∀ η, a = some η → η ∈ Γ.hidden → ∃ β, b = some β ∧ β ∈ Γ.hidden := by
    intro a b h
    induction h with
    | refl heq =>
        intro η ha hη
        exact ⟨η, heq ▸ ha, hη⟩
    | assum hc =>
        intro η ha hη
        cases ha
        exact ⟨_, rfl, Γ.hiddenConstraints _ hc hη⟩
    | trans _ _ ih₁ ih₂ =>
        intro η ha hη
        obtain ⟨β, hb, hβ⟩ := ih₁ η ha hη
        exact ih₂ β hb hβ
    | deadLe hd =>
        intro η ha hη
        subst ha
        cases hd with
        | mem hn => exact absurd (Γ.hiddenLive hη) hn
  exact key hle η rfl hη

/-- Killing lifetimes none of which is hidden keeps every hidden lifetime. -/
theorem LftCtx.hidden_subset_killSet {Γ : LftCtx} {Α : Finset BC.Lifetime}
    (hhid : Α ∩ Γ.hidden = ∅) : Γ.hidden ⊆ (Γ.killSet Α).hidden := by
  intro η hη
  have hlive : η ∈ (Γ.toLftCtx.killSet Α).live := by
    simp only [BC.LftCtx.killSet, Finset.mem_filter]
    refine ⟨Γ.hiddenLive hη, ?_⟩
    rintro ⟨α, hα, hle⟩
    obtain ⟨β, hb, hβ⟩ := LftCtx.hidden_of_le hη hle
    rw [← Option.some.inj hb] at hβ
    have hmem : α ∈ Α ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hα, hβ⟩
    rw [hhid] at hmem
    exact Finset.notMem_empty _ hmem
  exact Finset.mem_inter.mpr ⟨hη, hlive⟩

/-- A BC lifetime context seen as an LLBC^α lifetime context without hidden
    lifetimes (proof-side helper). -/
def LftCtx.ofBC (Γ : BC.LftCtx) : LftCtx where
  toLftCtx := Γ
  hidden := ∅
  hiddenLive := Finset.empty_subset _
  hiddenFrozen := Finset.empty_inter _
  hiddenConstraints := fun _ _ h => absurd h (Finset.notMem_empty _)

@[simp] theorem LftCtx.ofBC_toLftCtx (Γ : BC.LftCtx) : (LftCtx.ofBC Γ).toLftCtx = Γ := rfl

end BorrowCheck.LLBCA

end
