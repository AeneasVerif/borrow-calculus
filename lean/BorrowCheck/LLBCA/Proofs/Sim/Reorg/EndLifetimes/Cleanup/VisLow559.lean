module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.VisDeadIdx497

/-!
# VIS-LOW: a crossing at a low-good node keeps its content typed (round m559B)

`reports/bc3-wB-m559.md`. `Value.visDeadKA_m495I` with its dead clause at the crossing's node (`hgY`: a DEAD node's
current below its promise) replaced by the low-good clause (every node `&b mut (p | c)` with `b ≤ view` of the
crossing, live or dead): the live alternative disappears, so a DEAD-RIGHT-F whose selected crossing misses its
promise has a Dead-Right crossing strictly above its written node. Read at R-LIVE of row `deadRightUngated` when
the fold's field type is low-good (T1 at a raised fold, `Env.lowGoodRaise_m559B`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **VIS-LOW** (round m559B; `Value.visDeadKA_m495I` with the low-good clause `hgY`): the failing crossing
    `Y` of a DEAD-RIGHT-F along a structural path, its content compared at `∅` (`hflt`), lies below a
    Dead-Right crossing of the field's typing strictly above the written node. -/
theorem Value.visLowKA_m559B {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {fv f' C : Value} {F : BC.Ty} {P P₁ P₂ : PathElems} {β : Option Lifetime}
    {τ'_p τ'_c : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value}
    (hfw : fv.toBC.WellFormed D Δ.toBC) (hFw : F.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC Γh Α fv.toBC F)
    (hflt : BC.LftSet.filterLe Γh α (BC.Ty.alphaS Γh Α fv.toBC (PathElems.toBCS P₁)) = ∅)
    (hgY : ∀ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow (BC.LftVar.ofOpt b) p c) →
      BC.LftGe Γh α b → BC.Subtype D Δ.toBC Γh ∅ c p)
    (hP : fv.StructAlong P)
    (hnode : BC.Ty.StructAt F (PathElems.toBCS P) (.mutBorrow β τ'_p τ'_c))
    (hrC : Read fv P C)
    (hwP : Write fv P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f')
    (hPe : P = P₁ ++ .deref :: P₂)
    (hrY : Read fv P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hrY' : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hnt : ¬ HasType D Δ Γh ∅ w' τ_p) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh Α fv.toBC F (PathElems.toBCS P) := by
  subst hPe
  obtain ⟨hP₁, hw₂⟩ := Value.StructAlong.split_fw hP hrY
  change w.StructAlong P₂ at hw₂
  obtain ⟨y, hy, hyC⟩ := Read.split hrC
  cases Read.det hy hrY
  obtain ⟨c₀, hc₀, hrw⟩ := Read.cons_iff.mp hyC
  simp only [Value.childAt, Option.some.injEq] at hc₀
  subst hc₀
  obtain ⟨w'', hww, hrY''⟩ := Write.crossed_content hwP hrY
  cases Read.det hrY'' hrY'
  have htoP : PathElems.toBCS (P₁ ++ .deref :: P₂) =
      PathElems.toBCS P₁ ++ .deref :: PathElems.toBCS P₂ := by
    rw [PathElems.toBCS_append_m409B]
    rfl
  rw [htoP] at hnode ⊢
  obtain ⟨m, hm, hmu⟩ := BC.Ty.StructAt.split_drr hnode
  have hσY : BC.Ty.StructAt fv.toBC (PathElems.toBCS P₁)
      (.mutBorrow α τ_p w.toBC) := by
    have h := Read.structAt_toBC hrY hP₁
    simp only [Value.toBC] at h
    exact h
  have hwY := hσY.wellFormed hfw
  obtain ⟨-, -, hwfw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwY
  have hwm := hm.wellFormed hFw
  rcases BC.SubtypeTF.structPath_inv hσY hfw hsub with ⟨τu, hstu, hsubY, -⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩ | ⟨Q₁, Q₂, a₁, b₁, t₁, t₂, t₃, t₄, hQ, hσ₁, hτ₁, hdr⟩
  · cases hstu.det hm
    cases hmu with
    | box _ => cases hsubY with | _ => simp only [reduceCtorEq] at *
    | @mutBorrow x p c _ _ hcu =>
        obtain ⟨-, hwp, -, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwm
        obtain ⟨b, rfl, ⟨hge, hp, hc, -⟩ | hodr⟩ :=
          BC.SubtypeTF.mutBorrow_cong_or_dr_m440B hsubY hwp
        · rw [hflt] at hc
          have hgood : BC.Subtype D Δ.toBC Γh ∅ c p := by
            refine hgY b p c ?_ hge
            rw [← BC.LftVar.monadLift_eq_ofOpt]
            exact hm
          have hσw : BC.Ty.StructAt w.toBC (PathElems.toBCS P₂) C.toBC :=
            Read.structAt_toBC hrw hw₂
          rcases BC.SubtypeTF.structPath_inv hσw hwfw hc with ⟨τc, hstc, -, hrebC⟩ |
              ⟨Z₁, e', Z₂, τ₂, hZe, hst₂, hnh₂⟩ |
              ⟨Z₁, Z₂, a₂, b₂, s₁, s₂, s₃, s₄, hZ, hσ₂, hτ₂, hdr₂⟩
          · cases hstc.det hcu
            have hrep := Write.toBC_replaceAt_struct P₂ hw₂ hrw hww
            have h' := hrebC _ _ hrep (by
              rw [BC.Ty.alphaS_empty]
              exact .refl (by simp [Value.toBC]))
            exact absurd (BC.Subtype.trans (BC.Subtype.trans h'.toSubtype hgood)
              hp.toSubtype) hnt
          · rw [hZe] at hcu
            exact absurd (hcu.prefix_structHead hst₂) hnh₂
          · refine ⟨PathElems.toBCS P₁ ++ .deref :: Z₁, Z₂, a₂, b₂, s₁, s₂, s₃, s₄,
              by rw [hZ]; simp, BC.Ty.StructAt.append_m440B hσY (.mutBorrow hσ₂),
              BC.Ty.StructAt.append_m440B hm (.mutBorrow hτ₂), ?_⟩
            rw [BC.Ty.alphaS_append_drr hσY]
            simp only [BC.Ty.alphaS, BC.LftVar.toFree?_monadLift]
            rw [hflt, BC.Ty.alphaS_empty]
            rw [BC.Ty.alphaS_empty] at hdr₂
            exact hdr₂
        · exact ⟨PathElems.toBCS P₁, PathElems.toBCS P₂, α, b, τ_p, w.toBC, p, c, rfl, hσY, hm,
            hodr⟩
  · rw [hQe] at hm
    have hm' : BC.Ty.StructAt F (Q₁ ++ e :: (Q₂ ++ .deref :: PathElems.toBCS P₂))
        (.mutBorrow β τ'_p τ'_c) := by
      rw [hQe] at hnode
      simpa using hnode
    exact absurd (hm'.prefix_structHead hst₁) hnh
  · exact ⟨Q₁, Q₂ ++ .deref :: PathElems.toBCS P₂, a₁, b₁, t₁, t₂, t₃, t₄, by rw [hQ]; simp,
      hσ₁, hτ₁, hdr⟩

end BorrowCheck.LLBCA

end
