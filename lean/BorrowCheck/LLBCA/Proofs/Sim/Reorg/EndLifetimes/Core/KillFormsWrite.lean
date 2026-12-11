module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower

/-!
# Gated kill-step forms across a give-back write

The kill-step clauses of the live mutable borrows added by F-OUT2 (`Env.OuterProtKillForms`, design
R27.37 §5, kill-step at the initial lifetime) and by P2-K (`Env.FksViewKillProt`,
`reports/bc3-inv-p2.md`, kill-step at the view) are, inside an End phase, instances of one
relation `Env.KillFormsAt`: a kill-step context `K α₀ a` and a gate `G π_b α₀ a` per member.
`Env.KillFormsAt.write_giveBack` is the transport `reports/bc3-atk-r2737.md` (F-OUT2) found
missing: a give-back landing **into the content** of an existing member, whose content lowers in
the phase context `Ξ`, keeps the member's kill-step (it generalizes
`Env.OuterViewKillStepsAt.write_giveBack`, the O1 case).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Kill-step forms of the live mutable borrows of `Ω`: each member (gate `G` on its path, initial
    lifetime and view) is typed at its promise in its kill-step context `K α₀ a`. -/
def Env.KillFormsAt (D : BC.DeclCtx) (Δ : TyVarCtx) (K : Lifetime → Lifetime → BC.LftCtx)
    (G : Path → Lifetime → Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → G π_b α₀ a →
    HasType D Δ (K α₀ a) ∅ w τ_p

/-- **Gated kill-step forms across a give-back write.** Above the written path the BC views lower in
    the phase context `Ξ` (`hsub`), which every kill-step context weakens (`hK`), so the members
    whose content contains the write keep their kill-steps; a member not at or below the path
    passes its gate back to the pre-state (`hG`); the members at and below the path (the landed
    borrows) are given (`hin`). -/
theorem Env.KillFormsAt.write_giveBack {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {K : Lifetime → Lifetime → BC.LftCtx} {G G' : Path → Lifetime → Lifetime → Prop}
    {Ω Ω' : Env} (hO : Env.KillFormsAt D Δ K G Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hK : ∀ α₀ a, BC.Ctx.Le Ξ (K α₀ a))
    (hG : ∀ π_b α₀ a, (¬ ∃ S : PathElems, π_b = π ++ S) → G' π_b α₀ a → G π_b α₀ a)
    (hin : ∀ (S : PathElems) ℓ α₀ a τ_p_0 τ_p w,
      Read new S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → G' (π ++ S) α₀ a →
      HasType D Δ (K α₀ a) ∅ w τ_p) :
    Env.KillFormsAt D Δ K G' Ω' := by
  intro π_b ℓ a₀ a p₀ p w hx hg
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
    obtain rfl := EnvRead.det hv₁ hw.read_written
    exact hin S ℓ a₀ a p₀ p w hrx hg
  · have hg₀ := hG π_b a₀ a hbelow hg
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hg₀
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          have h₀ := hO π_b ℓ a₀ a p₀ p w₀ hy hg₀
          unfold HasType at h₀ ⊢
          exact ((hle ∅).mono (hK a₀ a)).trans h₀

/-- The gate of `Env.OuterProtKillForms` (F-OUT2's live half) at `Ω`. -/
def Env.OuterProtKillGate (Γ : BC.LftCtx) (Ω : Env) : Path → Lifetime → Lifetime → Prop :=
  fun π_b α₀ _ => ¬ Ω.InsideFoldedHidingChain π_b α₀ ∧ Ω.OutsideCurFrame π_b ∧
    ¬ Ω.VisiblePath π_b ∧ α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∈ Env.prot Γ Ω ∧
    α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω

/-- F-OUT2's live half is the instance of `Env.KillFormsAt` at the kill-step of the initial
    lifetime in `Env.hctx Γ Ω`. -/
theorem Env.OuterProtKillForms.iff_killFormsAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} :
    Env.OuterProtKillForms D Δ Γ Ω ↔
      Env.KillFormsAt D Δ (fun α₀ _ => (Env.hctx Γ Ω).killOpt (some α₀))
        (Env.OuterProtKillGate Γ Ω) Ω :=
  ⟨fun h π_b ℓ α₀ a τ_p_0 τ_p w hr ⟨hx, ho, hv, hh, hp, hf⟩ =>
      h π_b ℓ α₀ a τ_p_0 τ_p w hr hx ho hv hh hp hf,
    fun h π_b ℓ α₀ a τ_p_0 τ_p w hr hx ho hv hh hp hf =>
      h π_b ℓ α₀ a τ_p_0 τ_p w hr ⟨hx, ho, hv, hh, hp, hf⟩⟩

/-- The gate G₂ of `Env.FksViewKillProt` (P2-K-W, round m278B: no protection component) at `Ω`. -/
def Env.FksViewKillProtGate (Γ : BC.LftCtx) (Ω : Env) (π_b : Path) (α₀ a : Lifetime) : Prop :=
  ¬ Ω.VisiblePath π_b ∧ Ω.OutsideCurFrame π_b ∧ α₀ ∈ Ω.hidden.toFinset ∧
    a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen

/-- P2-K is the instance of `Env.KillFormsAt` at the kill-step of the view in `Env.hctx Γ Ω`. -/
theorem Env.FksViewKillProt.iff_killFormsAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} :
    Env.FksViewKillProt D Δ Γ Ω ↔
      Env.KillFormsAt D Δ (fun _ a => (Env.hctx Γ Ω).killOpt (some a))
        (Env.FksViewKillProtGate Γ Ω) Ω :=
  ⟨fun h π_b ℓ α₀ a τ_p_0 τ_p w hr ⟨hv, ho, hh, ha, hf⟩ =>
      h π_b ℓ α₀ a τ_p_0 τ_p w hr hv ho hh ha hf,
    fun h π_b ℓ α₀ a τ_p_0 τ_p w hr hv ho hh ha hf =>
      h π_b ℓ α₀ a τ_p_0 τ_p w hr ⟨hv, ho, hh, ha, hf⟩⟩

end BorrowCheck.LLBCA

end
