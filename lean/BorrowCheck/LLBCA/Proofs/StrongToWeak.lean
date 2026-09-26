module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WellFormed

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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed) :
    v.WeakWellFormed D Δ := by
  cases v with
  | lit lv => trivial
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
      exact ⟨h.2.1.toCompat hD h.2.2.1, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => exact h.2
      | some v => exact ⟨h.2.1, h.2.2.2.1.weak hD, h.2.2.2.2⟩
  | resLoan =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hp, hf, hts⟩ := h
      exact ⟨hc.weak hD, hcp, hpf, hp, hf, strong_sequence_weak hD hs hf⟩
  | resBorrow =>
      obtain ⟨ha, hb, hab, hs, hc, hp, hf, hts⟩ := h
      have hlatest := (subtypeSequence.baseToLatest hD hp hs).toCompat hD hp
      exact ⟨hlatest.trans hc, hp, hf, strong_sequence_weak hD hs hp⟩
  | activatedResLoan =>
      exact ⟨h.2.1, h.2.2.1.weak hD, BC.Subtype.toCompat hD h.2.2.2 h.2.2.1.toBC⟩
  | activatedResBorrow =>
      exact ⟨h.1, h.2.1.weak hD, BC.Subtype.toCompat hD h.2.2 h.2.1.toBC⟩
  | cyclicResLoan =>
      exact ⟨h.2.2.2.1.weak hD, h.2.2.2.2.1,
        strong_sequence_weak hD h.2.2.1 h.2.2.2.2.1⟩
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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hD : D.WellFormed) :
    Values.WeakWellFormed D Δ vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨h.1.weak hD, h.2.weak hD⟩
termination_by sizeOf vs

end

end BorrowCheck.LLBCA

end
