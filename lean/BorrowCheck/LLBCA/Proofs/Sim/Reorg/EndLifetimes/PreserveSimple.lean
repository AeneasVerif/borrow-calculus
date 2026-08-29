module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Endpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Endable

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem frozenOpt_not_dead
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hfrozen : BC.LftFrozenOpt Γ α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      exact hΓ.not_live_of_dead hdead (hΓ.1 hfrozen)

private theorem Env.ReorgInvariant.preserve_simple_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha)
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectSimpleEnd
      (Γ.killSet Alpha) Alpha Ω Ω')
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha))
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hsub : Subtype D Δ (Γ.killSet Alpha) Ω.loanSet old new)
    (hback :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) new.toBC old.toBC) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha := by
  have hsourceWf :=
    hinv.2.2.2.2.2.1.wellFormed_read hread
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hlocalTransform :=
    hsub.toEndTransform hinv.2.2.2.2.2.1.declsWf hkillWf hsourceWf hback
  have hlocalPres :=
    hwrite.endWrite_preserves hinv.2.2.2.2.2.1.declsWf
      hinv.2.2.2.2.2.1.bindingsWf
      hinv.2.2.1
      hinv.2.2.2.2.2.2
      hread hnewWf hnewEndable hnewFrozen hback
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) := by
    intro root target hlook hwriteValue
    have hrootWf :=
      hinv.2.2.2.2.2.1.wellFormed_read
        (EnvRead.base (π := ⟨π.pos, []⟩)
          hlook (.base rfl rfl))
    exact (Value.endWrite_preserves (hidden := true)
      hinv.2.2.2.2.2.1.declsWf
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue hnewWf hnewEndable hnewFrozen hback).wellFormed
  obtain ⟨hwf', hnosb'⟩ :=
    hwrite.endWrite_rootPreserves
      hinv.2.2.2.2.2.1 hinv.2.2.2.1 hnosb hread
      hlocalTransform htargetRootWf
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.2.2.2.2.1
  rw [← hto] at hend
  have hend' := hstep.endTarget hend
  have hvalid' := hstep.allValid hinv.2.2.2.1
  exact ⟨⟨hinv.1, hinv.2.1, hlocalPres.endable,
    hvalid', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable⟩,
    hnosb'⟩

theorem Env.ReorgInvariant.preserve_simple {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha)
    (hstep : DirectSimpleEnd
      (Γ.killSet Alpha) Alpha Ω Ω') :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha := by
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  cases hstep with
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c inner
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.deadMutBorrow none τ_p τ_c inner).WellFormed
            D Δ (Γ.killSet Alpha) := by
        cases inner with
        | none =>
            exact ⟨holdWf.1, .empty, holdWf.2.2.1, holdWf.2.2.2⟩
        | some v =>
            /- Only the borrow's lifetime moves, from the pending `α` to `∅`;
               `Subtype-MutableBorrow` with `Lft-Dead-Le` covers that step, so
               the stored typing goes through unchanged. -/
            have hstep :
                BC.Subtype D Δ.toBC (Γ.killSet Alpha)
                  (.mutBorrow α τ_p τ_c) (.mutBorrow none τ_p τ_c) :=
              .mutBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)
            obtain ⟨τ_v, hto, hsubv⟩ := holdWf.2.2.1
            exact ⟨holdWf.1, .empty, ⟨τ_v, hto, hsubv.trans hstep⟩,
              holdWf.2.2.2.1, holdWf.2.2.2.2.1,
              holdWf.2.2.2.2.2.1, holdWf.2.2.2.2.2.2⟩
      have hnewEnd :
          (Value.deadMutBorrow α τ_p τ_c inner).Endable
            D Δ Γ Alpha →
          (Value.deadMutBorrow none τ_p τ_c inner).Endable
            D Δ Γ Alpha := by
        /- As for `cyclicMutBorrowKeep`: dropping the (pending) lifetime to `∅`
           makes the give-back check unconditional, and it is available because
           the old lifetime was pending. -/
        intro holdEnd
        simp only [Value.Endable, BC.Value.Endable] at holdEnd ⊢
        exact ⟨fun _ => holdEnd.1 (Or.inr hmem), holdEnd.2⟩
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.deadMutBorrow α τ_p τ_c inner)
            (.deadMutBorrow none τ_p τ_c inner) :=
        .deadMutBorrow rfl rfl (.deadLe .empty)
          (.refl rfl) (.refl rfl)
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases inner with
        | none => exact holdWf.2.1
        | some v => exact holdWf.2.1
      have hnewFrozen :
          (Value.deadMutBorrow α τ_p τ_c inner).Frozen
              (Γ.killSet Alpha) →
            (Value.deadMutBorrow none τ_p τ_c inner).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        cases inner with
        | none =>
            simp only [Value.Frozen] at hfrozen
            exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
        | some v =>
            simp only [Value.Frozen] at hfrozen
            exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.deadMutBorrow none τ_p τ_c inner).toBC
            (Value.deadMutBorrow α τ_p τ_c inner).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.deadMutBorrow hread hmem hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ inner
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.deadShrBorrow none τ inner).WellFormed
            D Δ (Γ.killSet Alpha) := by
        cases inner with
        | none => exact ⟨.empty, holdWf.2⟩
        | some v =>
            have hcompat :
                CompatType D v (.shrBorrow none τ) :=
              holdWf.2.1.compat
                (BC.Compat.ofShape
                  (BC.Value.WellFormed.shrBorrow_iff.mpr
                    holdWf.2.2.2.2)
                  (BC.Value.WellFormed.shrBorrow_iff.mpr
                    holdWf.2.2.2.2)
                  (by simp [BC.Value.shape]))
            exact ⟨.empty, hcompat,
              holdWf.2.2.1, holdWf.2.2.2.1, holdWf.2.2.2.2⟩
      have hnewEnd :
          (Value.deadShrBorrow α τ inner).Endable
            D Δ Γ Alpha →
          (Value.deadShrBorrow none τ inner).Endable
            D Δ Γ Alpha := by
        intro _
        cases inner with
        | none => simp only [Value.Endable]
        | some _ => simp only [Value.Endable]
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.deadShrBorrow α τ inner)
            (.deadShrBorrow none τ inner) :=
        .deadShrBorrow rfl rfl (.deadLe .empty)
          (.refl rfl)
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases inner with
        | none => exact holdWf.1
        | some v => exact holdWf.1
      have hnewFrozen :
          (Value.deadShrBorrow α τ inner).Frozen
              (Γ.killSet Alpha) →
            (Value.deadShrBorrow none τ inner).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        cases inner with
        | none =>
            simp only [Value.Frozen] at hfrozen
            exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
        | some v =>
            simp only [Value.Frozen] at hfrozen
            exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.deadShrBorrow none τ inner).toBC
            (Value.deadShrBorrow α τ inner).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.shrBorrow rfl rfl (.deadLe hdead) (.refl rfl)
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.deadShrBorrow hread hmem hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ P α₀ τ₀ α τ
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.shrBorrow ℓ P α₀ τ₀ none τ).WellFormed
            D Δ (Γ.killSet Alpha) :=
        ⟨.deadLe .empty, holdWf.2⟩
      have hnewEnd :
          (Value.shrBorrow ℓ P α₀ τ₀ α τ).Endable
            D Δ Γ Alpha →
          (Value.shrBorrow ℓ P α₀ τ₀ none τ).Endable
            D Δ Γ Alpha := by
        intro _
        simp [Value.Endable]
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.shrBorrow ℓ P α₀ τ₀ α τ)
            (.shrBorrow ℓ P α₀ τ₀ none τ) :=
        .shrBorrow rfl rfl (.deadLe .empty) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.shrBorrow ℓ P α₀ τ₀ none τ).toBC
            (Value.shrBorrow ℓ P α₀ τ₀ α τ).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.shrBorrow rfl rfl (.deadLe hdead) (.refl rfl)
      have hnewFrozen :
          (Value.shrBorrow ℓ P α₀ τ₀ α τ).Frozen
              (Γ.killSet Alpha) →
            (Value.shrBorrow ℓ P α₀ τ₀ none τ).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hkillWf
          hfrozen.2.2.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.shrBorrowKeep hread hmem hdead hlive hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | shrLoan hread hmem hdead hwrite =>
      rename_i π ℓ α inner
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.shrLoan ℓ none inner).WellFormed
            D Δ (Γ.killSet Alpha) := holdWf
      have hnewEnd :
          (Value.shrLoan ℓ α inner).Endable
            D Δ Γ Alpha →
          (Value.shrLoan ℓ none inner).Endable
            D Δ Γ Alpha := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.shrLoan ℓ α inner) (.shrLoan ℓ none inner) :=
        .shrLoan rfl rfl (.deadLe hdead) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.shrLoan ℓ none inner).toBC
            (Value.shrLoan ℓ α inner).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.shrLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have hnewFrozen :
          (Value.shrLoan ℓ α inner).Frozen (Γ.killSet Alpha) →
            (Value.shrLoan ℓ none inner).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.shrLoan hread hmem hdead hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p current
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.mutBorrow ℓ α₀ none τ_p current).WellFormed
            D Δ (Γ.killSet Alpha) :=
        ⟨.deadLe .empty, holdWf.2⟩
      have hnewEnd :
          (Value.mutBorrow ℓ α₀ α τ_p current).Endable
            D Δ Γ Alpha →
          (Value.mutBorrow ℓ α₀ none τ_p current).Endable
            D Δ Γ Alpha := by
        intro holdEnd
        simpa [Value.Endable, hmem] using holdEnd
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.mutBorrow ℓ α₀ α τ_p current)
            (.mutBorrow ℓ α₀ none τ_p current) :=
        .mutBorrow rfl rfl (.deadLe .empty)
          (.refl rfl) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.mutBorrow ℓ α₀ none τ_p current).toBC
            (Value.mutBorrow ℓ α₀ α τ_p current).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have hnewFrozen :
          (Value.mutBorrow ℓ α₀ α τ_p current).Frozen
              (Γ.killSet Alpha) →
            (Value.mutBorrow ℓ α₀ none τ_p current).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hkillWf hfrozen.2.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.mutBorrowKeep hread hmem hdead hlive hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ β τ_p τ_c current
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hdead : BC.LftDead (Γ.killSet Alpha) β := by
        cases β with
        | none => exact .empty
        | some b => exact BC.LftCtx.dead_killSet hmem
      have hnewWf :
          (Value.cyclicMutBorrow ℓ none τ_p τ_c current).WellFormed
            D Δ (Γ.killSet Alpha) :=
        ⟨holdWf.1, .empty, holdWf.2.2⟩
      have hnewEnd :
          (Value.cyclicMutBorrow ℓ β τ_p τ_c current).Endable
            D Δ Γ Alpha →
          (Value.cyclicMutBorrow ℓ none τ_p τ_c current).Endable
            D Δ Γ Alpha := by
        intro holdEnd
        simp only [Value.Endable, BC.Value.Endable] at holdEnd ⊢
        exact ⟨fun _ => holdEnd.1 (Or.inr hmem), holdEnd.2⟩
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.cyclicMutBorrow ℓ β τ_p τ_c current)
            (.cyclicMutBorrow ℓ none τ_p τ_c current) :=
        .cyclicMutBorrow rfl rfl (.deadLe .empty)
          (.refl rfl) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.cyclicMutBorrow ℓ none τ_p τ_c current).toBC
            (Value.cyclicMutBorrow ℓ β τ_p τ_c current).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have hnewFrozen :
          (Value.cyclicMutBorrow ℓ β τ_p τ_c current).Frozen
              (Γ.killSet Alpha) →
            (Value.cyclicMutBorrow ℓ none τ_p τ_c current).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicMutBorrowKeep hread hmem hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α inner
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.fakeMutLoan none inner).WellFormed
            D Δ (Γ.killSet Alpha) := holdWf
      have hnewEnd :
          (Value.fakeMutLoan α inner).Endable
            D Δ Γ Alpha →
          (Value.fakeMutLoan none inner).Endable
            D Δ Γ Alpha := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.fakeMutLoan α inner) (.fakeMutLoan none inner) :=
        .fakeMutLoan rfl rfl (.deadLe hdead) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.fakeMutLoan none inner).toBC
            (Value.fakeMutLoan α inner).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have hnewFrozen :
          (Value.fakeMutLoan α inner).Frozen (Γ.killSet Alpha) →
            (Value.fakeMutLoan none inner).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hkillWf hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.fakeMutLoan hread hmem hdead hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α τ_f τs
      have holdWf :=
        hinv.2.2.2.2.2.1.wellFormed_read hread
      have hnewWf :
          (Value.cyclicMutLoan vis ℓ none τ_f τs).WellFormed
            D Δ (Γ.killSet Alpha) :=
        ⟨fun _ => .empty, holdWf.2.1, holdWf.2.2.1, holdWf.2.2.2⟩
      have hnewEnd :
          (Value.cyclicMutLoan vis ℓ α τ_f τs).Endable
            D Δ Γ Alpha →
          (Value.cyclicMutLoan vis ℓ none τ_f τs).Endable
            D Δ Γ Alpha := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub :
          Subtype D Δ (Γ.killSet Alpha) Ω.loanSet
            (.cyclicMutLoan vis ℓ α τ_f τs)
            (.cyclicMutLoan vis ℓ none τ_f τs) :=
        .cyclicMutLoan rfl rfl (.deadLe hdead)
          (List.prefix_refl τs) holdWf.2.1 (fun _ => .empty)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (Value.cyclicMutLoan vis ℓ none τ_f τs).toBC
            (Value.cyclicMutLoan vis ℓ α τ_f τs).toBC := by
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl rfl
        | true =>
            simpa only [Value.toBC] using
              BC.Subtype.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have hnewFrozen :
          (Value.cyclicMutLoan vis ℓ α τ_f τs).Frozen
              (Γ.killSet Alpha) →
            (Value.cyclicMutLoan vis ℓ none τ_f τs).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        -- `Value.Frozen` of a cyclic mutable loan is `False`.
        simp only [Value.Frozen] at hfrozen
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicMutLoan hread hmem hdead hwrite)
        hnewWf hnewEnd hnewFrozen hsub hback

theorem SimpleReorgEnd.preserve {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hsteps : SimpleReorgEnd
      (Γ.killSet Alpha) Alpha Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha := by
  induction hsteps with
  | refl =>
      exact ⟨hinv, hnosb⟩
  | tail hprefix hlast ih =>
      obtain ⟨hinv₁, hnosb₁⟩ := ih
      exact hinv₁.preserve_simple hnosb₁ hlast

end BorrowCheck.LLBCA

end
