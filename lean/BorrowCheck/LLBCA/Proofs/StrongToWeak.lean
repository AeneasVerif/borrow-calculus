module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.SymbolFacts

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem strong_sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hs : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormed D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := (hs.1.wellFormed_iff hD).mp hw
      have hc := hs.1.toCompat hD hw
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hu, hcu⟩ := ih hs.2 ht u hu
        exact ⟨hu, hc.trans hcu⟩

mutual

theorem Value.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ S Α allowDead) (hD : D.WellFormed) :
    v.WeakWellFormed D Δ := by
  cases v with
  | lit q lv => trivial
  | ifThenElse s b v τ => exact ⟨h.1.weak hD, h.2⟩
  | var a v =>
      obtain ⟨τ, hl, hv, ht, hf, hw, hforget⟩ := h
      exact ⟨τ, hl, hw, BC.Subtype.toCompat hD ht hv.toBC, hv.weak hD⟩
  | tuple vs => exact Values.WellFormed.weak (vs := vs) h hD
  | mutLoan vis ℓ α₀ α tf ts =>
      exact ⟨h.2.2.2.1, strong_sequence_weak hD h.2.2.1 h.2.2.2.1⟩
  | mutBorrow ℓ α₀ α tp v => exact ⟨h.2.1, h.2.2.1.weak hD, h.2.2.2⟩
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none => exact ⟨h.1, h.2.2.1, h.2.2.2⟩
      | some v =>
          exact ⟨h.1, BC.Subtype.toCompat hD h.2.2.1 h.2.2.2.2.1.toBC,
            h.2.2.2.2.1.weak hD, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | cyclicMutLoan vis ℓ α tf ts =>
      exact ⟨h.2.2.1, strong_sequence_weak hD h.2.1 h.2.2.1⟩
  | cyclicMutBorrow ℓ α tp tc v =>
      exact ⟨h.1, BC.Subtype.toCompat hD h.2.2.1 h.2.2.2.1.toBC,
        h.2.2.2.1.weak hD, h.2.2.2.2.1, h.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v tf ts =>
      exact ⟨h.1.weak hD, BC.Subtype.toCompat hD h.2.2.1 h.1.toBC,
        h.2.2.2.2.2.1, strong_sequence_weak hD h.2.2.2.1 h.2.2.2.2.2.1⟩
  | fakeMutLoan α v => exact Value.WellFormed.weak (v := v) h hD
  | shrLoan vis ℓ α v => exact h.2.weak hD
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      exact ⟨(S.compat_resolve h.2.2.1).trans
          ((h.2.1.toCompat hD (S.wellFormed_resolve hD h.2.2.1)).trans
            (S.compat_resolve h.2.2.2).symm), h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => exact h.2
      | some v => exact ⟨h.2.1, h.2.2.2.1.weak hD, h.2.2.2.2⟩
  | resLoan =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := h
      exact ⟨hc.weak hD, hcp, hpf, hp, hf, strong_sequence_weak hD hs hf⟩
  | resBorrow =>
      obtain ⟨ha, hb, hab, hres, hs, hc, hp, hf, hts⟩ := h
      have hlatest := (subtypeSequence.baseToLatest hD hp hs).toCompat hD hp
      exact ⟨hlatest.trans hc, hp, hf, strong_sequence_weak hD hs hp⟩
  | activatedResLoan =>
      exact ⟨h.2.1, h.2.2.1.weak hD, BC.Subtype.toCompat hD h.2.2.2 h.2.2.1.toBC⟩
  | activatedResBorrow =>
      exact ⟨h.1, h.2.1.weak hD, BC.Subtype.toCompat hD h.2.2 h.2.1.toBC⟩
  | cyclicResLoan =>
      exact ⟨h.2.2.2.1.weak hD, h.2.2.2.2.2.1,
        strong_sequence_weak hD h.2.2.1 h.2.2.2.2.2.1⟩
  | cyclicResBorrow =>
      have hlatest := (subtypeSequence.baseToLatest hD h.2.2.2.2.1 h.2.2.1).toCompat
        hD h.2.2.2.2.1
      exact ⟨h.2.1.trans hlatest.symm, h.2.2.2.1, h.2.2.2.2.1,
        strong_sequence_weak hD h.2.2.1 h.2.2.2.2.1⟩
  | box v => exact Value.WellFormed.weak (v := v) h hD
  | adt T n cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hh⟩ := h
      refine ⟨⟨Td, hd, hshape, hα, ht, hn, ?_⟩, hvs.weak hD, hh⟩
      dsimp only
      intro fields he
      have hfields := hf fields he
      exact ⟨hfields.1, hfields.2.1⟩
  | bot ov τ =>
      cases ov with
      | none => exact h
      | some v => exact ⟨h.2.1, h.2.2.1.weak hD, h.2.2.2⟩
termination_by sizeOf v

theorem Values.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ S Α vs allowDead) (hD : D.WellFormed) :
    Values.WeakWellFormed D Δ vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨h.1.weak hD, h.2.weak hD⟩
termination_by sizeOf vs

end

/-- Strong environment well-formedness supplies all weak cross-value links,
    including compatibility for each pair of actual reserved reads. -/
theorem Env.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {Ω : Env} {allowDead : Bool} (h : Ω.WellFormed D Δ Γ S allowDead) :
    Ω.WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ :=
    fun p hp => (h.bindingsWf p hp).weak h.declsWf
  refine ⟨h.declsWf, h.tyVarsWf, hbindings, h.loanUnique, h.borrowUnique,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rename_i hl
    obtain ⟨π_b, β₀, β, p, c, hb, hrel⟩ := h.mlToMb hl
    exact ⟨π_b, β₀, β, p, c, hb,
      (hrel.2.toCompat h.declsWf (hb.weak_value hbindings).2.2).symm⟩
  · intros; rename_i hb
    obtain ⟨π_l, vis, α₀, α, f, ts, hl, hrel⟩ := h.mbToMl hb
    exact ⟨π_l, vis, α₀, α, f, ts, hl,
      (hrel.2.toCompat h.declsWf (hb.weak_value hbindings).2.2).symm⟩
  · intros; rename_i hl
    obtain ⟨π_b, β, p, c, vc, hb, ht⟩ := h.cmlToCmb hl
    exact ⟨π_b, β, p, c, vc, hb,
      BC.Subtype.toCompat h.declsWf ht (hb.weak_value hbindings).2.2.1.toBC⟩
  · intros; rename_i hb
    obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := h.cmbToCml hb
    exact ⟨π_l, vis, α, f, ts, hl,
      BC.Subtype.toCompat h.declsWf ht (hb.weak_value hbindings).2.2.1.toBC⟩
  · intros; rename_i hl hb
    obtain ⟨π_b, res_b, α, β, p, f, ts, hb₀, hp, hf⟩ := h.rlToRb hl
    have hpath := h.borrowUnique hb hb₀ rfl rfl
    rw [hpath] at hb₀
    have he := hb.det hb₀
    cases he
    exact (hf.toCompat h.declsWf (hb.weak_value hbindings).2.2.1).symm
  · intros; rename_i hl hb
    obtain ⟨π_b, β, f, p, ts, hb₀, ht, hf⟩ := h.crlToCrb hl
    have hpath := h.borrowUnique hb hb₀ rfl rfl
    rw [hpath] at hb₀
    have he := hb.det hb₀
    cases he
    exact (hf.toCompat h.declsWf (hb.weak_value hbindings).2.1).symm

end BorrowCheck.LLBCA

end
