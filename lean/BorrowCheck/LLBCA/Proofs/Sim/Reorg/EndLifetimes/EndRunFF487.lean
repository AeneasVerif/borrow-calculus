module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487

/-!
# R10.3 across the lifetime-end writes (round m487A, G3)

`reports/bc3-wA-m487.md`. A write of the End run whose local effect is an end-transform
(`Value.EndTransform`, the datum of every `DirectReorgEnd` arm: its `subtypeBack` holds at `∅`)
keeps R10.3: at each folded ancestor of the written position, the end-transform lifted to the
ancestor's field (`Value.endTransform_write` on the sub-write) gives the new field below the old
one at `∅`, which composes with the old field typing at `∅` (`Value.FFAR.write_back_m487A`). The
written node's own R10.3 is the caller's (a leaf, or a given-back value: the transport's
`Value.FFKept`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **A value write whose local effect is an end-transform keeps R10.3** (value level): at a
    well-formed source with a well-formed target (at `Α`), every folded ancestor's field moves
    below its old view at `∅`. -/
theorem Value.FFAR.endWrite_m487A {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems} (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ Α true) (htargetWf : target.WellFormed D Δ Γ Α true)
    (hsourceLoans : source.loanSet ⊆ Λ) (hread : Read source P old)
    (hwrite : Write source P new target)
    (hlocal : old.WellFormed D Δ Γ (Value.alphaAt Γ Α source P) true →
      Value.EndTransform D Δ Γ (Value.alphaAt Γ Α source P) Λ old new)
    (h : source.FFAR D Δ Γ) (hnew : new.FFAR D Δ Γ) : target.FFAR D Δ Γ := by
  refine h.write_back_m487A hwrite hnew fun Q k T c c' hP _ hc hwc => ?_
  subst hP
  have hsplit : Q ++ .field k :: T = (Q ++ [.field k]) ++ T := by simp
  rw [hsplit] at hwrite hread hlocal
  obtain ⟨c₁, c₁', hrc₁, hwc₁, hwout⟩ := Write.split hwrite
  have e₁ : c = c₁ := Read.det hc hrc₁
  subst e₁
  have e₂ : c' = c₁' := Write.det hwc hwc₁
  subst e₂
  obtain ⟨c₂, hrc₂, hrold⟩ := hread.split
  have e₃ : c = c₂ := Read.det hc hrc₂
  subst e₃
  have hsub : c.loanSet ⊆ Λ := fun ℓ hℓ => hsourceLoans (hc.loanSet_subset hℓ)
  have hcWf : c.WellFormed D Δ Γ (Value.alphaAt Γ Α source (Q ++ [.field k])) true :=
    hsourceWf.read_at hc hD
  have hc'Wf : c'.WellFormed D Δ Γ (Value.alphaAt Γ Α source (Q ++ [.field k])) true := by
    have h₁ := htargetWf.read_at hwout.readback hD
    rwa [Value.alphaAt_write_self hwout] at h₁
  rw [Value.alphaAt_append hc] at hlocal
  exact (Value.endTransform_write hD hcWf hc'Wf hsub hrold hwc hlocal).subtypeBack

/-- **An environment end-write keeps R10.3** (G3, the End run): the binding written at `π` with a
    local end-transform at `π` (`Env.alphaAt`), the written root well formed, the new node
    satisfying R10.3, in the End's closed context `Γ` (`Env.hctx Γ Ω = Γ`). -/
theorem EnvWrite.endWrite_ff_m487A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    {allowDead : Bool} (hD : D.WellFormed) (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (htransform : old.WellFormed D Δ Γ (Ω.alphaAt Γ π) true →
      Value.EndTransform D Δ Γ (Ω.alphaAt Γ π) Ω.loanSet old new)
    (htargetRootWf : ∀ {root target : Value}, Ω.lookup π.pos = some root →
      Write root π.projs new target → target.WellFormed D Δ Γ ∅ true)
    (hcl : Env.hctx Γ Ω = Γ)
    (hff : ∀ p ∈ Ω.bindings, p.2.FFAR D Δ Γ) (hnew : new.FFAR D Δ Γ) :
    ∀ p ∈ Ω'.bindings, p.2.FFAR D Δ Γ := by
  cases hread with
  | @base source hlook hreadValue =>
      cases hwrite with
      | @base source' target hlook' hwriteValue hΩ =>
          have hsource : source' = source := Option.some.inj (hlook'.symm.trans hlook)
          subst source' hΩ
          obtain ⟨⟨binder, source₀⟩, hget, hvalue⟩ := Option.map_eq_some_iff.mp hlook
          change source₀ = source at hvalue
          subst hvalue
          have hsourceWf : source₀.WellFormed D Δ Γ ∅ true := by
            have h := (hwf.bindingsWf (binder, source₀) (List.mem_of_getElem? hget)).to_allowDead
            simpa only [hcl] using h
          have htargetWf : target.WellFormed D Δ Γ ∅ true := htargetRootWf hlook hwriteValue
          have hsourceLoans : source₀.loanSet ⊆ Ω.loanSet :=
            (EnvRead.base (π := ⟨π.pos, []⟩) hlook (.base rfl rfl)).loanSet_subset
          simp only [Env.alphaAt, hlook] at htransform
          have htgt := Value.FFAR.endWrite_m487A hD hsourceWf htargetWf hsourceLoans hreadValue
            hwriteValue htransform (hff _ (List.mem_of_getElem? hget)) hnew
          intro p hp
          rw [Env.bindings_update Ω π.pos target hget] at hp
          rcases List.mem_or_eq_of_mem_set hp with hp | rfl
          · exact hff p hp
          · exact htgt

end

end BorrowCheck.LLBCA

end
