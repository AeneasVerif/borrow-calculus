module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.SubjectCover

/-!
# E3's per-step cover carry: the untouched covers (round m11)

`ReorgEnd.Checked.coveredRun` (`Core/SubjectCover.lean`) carries the covers of a subject class
along a run, given a per-step carry `hstep`. Every step of the run (`DirectReorgEnd`) writes at one
or two paths. A cover whose node is neither on nor below a written path, nor above it, is untouched
by the write: its node, its forgettable view and the nodes it shows are read unchanged
(`Env.SubjectCovered.carry_m11`). What a step owes is therefore only the covers it touches
(`Env.CoverTouchedM11`); `reports/bc3-w2-m11.md` §3 classifies them per step kind. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m11): **a cover of the subject at `π` touched by a write at `p`**: the subject at
    `π` in `s` has a cover (as `Env.SubjectCovered`) whose node path is not disjoint from `p` — the
    write is at, above or below the cover's node. -/
def Env.CoverTouchedM11 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (s : Env) (π p : Path) :
    Prop :=
  ∃ (P₁ P₂ : PathElems) (c : Value) (Α : BC.LftSet) (inside : Bool),
    π.projs = P₁ ++ P₂ ∧ EnvRead s ⟨π.pos, P₁⟩ c ∧
    BC.Forgettable D Δ.toBC Θ Α inside c.toBC ∧ c.toBC.WellFormed D Δ.toBC ∧
    (∀ m, Read c P₂ m → BC.Ty.ForgetAt c.toBC m.toBC) ∧ ¬ Path.Disjoint p ⟨π.pos, P₁⟩

/-- **A cover survives a write that does not touch it** (m11): a write at `p` disjoint from the
    cover's node path leaves the node, hence its view and what it shows, unchanged
    (`EnvWrite.read_disjoint`); otherwise the cover is touched. -/
theorem Env.SubjectCovered.carry_m11 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {s t : Env} {π p : Path} {nv : Value} (h : Env.SubjectCovered D Δ Θ s π)
    (hw : EnvWrite s p nv t) :
    Env.SubjectCovered D Δ Θ t π ∨ Env.CoverTouchedM11 D Δ Θ s π p := by
  obtain ⟨P₁, P₂, c, Α, inside, hπ, hrc, hf, hwf, hat⟩ := h
  by_cases hd : Path.Disjoint p ⟨π.pos, P₁⟩
  · exact .inl ⟨P₁, P₂, c, Α, inside, hπ, (EnvWrite.read_disjoint hw hd).mpr hrc, hf, hwf, hat⟩
  · exact .inr ⟨P₁, P₂, c, Α, inside, hπ, hrc, hf, hwf, hat, hd⟩

/-- **Covers across two writes** (m11, the give-back and activation steps write twice): a cover
    untouched by both writes survives; otherwise it is touched by one of them. -/
theorem Env.SubjectCovered.carry2_m11 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {s Ω₁ t : Env} {π p₁ p₂ : Path} {nv₁ nv₂ : Value} (h : Env.SubjectCovered D Δ Θ s π)
    (hw₁ : EnvWrite s p₁ nv₁ Ω₁) (hw₂ : EnvWrite Ω₁ p₂ nv₂ t) :
    Env.SubjectCovered D Δ Θ t π ∨ Env.CoverTouchedM11 D Δ Θ s π p₁ ∨
      Env.CoverTouchedM11 D Δ Θ Ω₁ π p₂ := by
  rcases h.carry_m11 hw₁ with h₁ | h₁
  · rcases h₁.carry_m11 hw₂ with h₂ | h₂
    · exact .inl h₂
    · exact .inr (.inr h₂)
  · exact .inr (.inl h₁)

end BorrowCheck.LLBCA

end
