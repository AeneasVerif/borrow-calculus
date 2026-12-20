module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsImage

@[expose] public section

/-! # The mirror lemma for live borrows (proof layer)

Round 17 (`reports/bc3-w1-r17.md`; design v17 R27.33 §(2)). This is the live-borrow twin of the
mirror lemma `DeadFormsImage.form_of_mirror`. Take a plain mutable borrow
`M = MB(ℓ, α₀, some a, τ_p₀, τ_p, w)` whose BC image `&a mut (τ_p | w)` lies along a structural
path of a value tied by `HasType` to an endable stored type `τ` (the content of a PMB/CMB).
Descending the tie to `M`'s image in `τ` gives its kill-step at its current lifetime `a`,
`kill(Γ, a) ⊢ w : τ_p`, and so at `α₀` (`HasType.kill_le`). There are three cases:
* the image is a `⊥` at or above `M`: the BC `Forgettable` of Subtype-Bot read down to `M`
  (`BC.Forgettable.structAt_kill`);
* the image is a mutable-borrow type `&β mut (P | C)` whose region `β` is dead: `endable`'s dead
  clause `C ≤ P` composes with Subtype-MutableBorrow's premises. Those are `C₀ ≤ C` under the
  shared loans below `a`, which are dead in `kill(Γ, a)`, and `P ≤ τ_p`;
* the residues: an image region that is **live** (`LiveImage`), or a stored type that leaves the
  structural heads at a non-`⊥` node (`MirrorResidue`, R-IMG-HDR).

The live-image residue is genuinely open at the value level. BC checks a borrow's content against
its promise only when the region dies, so with `β` live the tie says nothing about `w` against
`τ_p`. A value-level counterexample: `M = &a mut (&x u32 | &y u32)` tied to `&a mut (&x u32 |
&y u32)` with `a` live and `y` not outliving `x`. At FoldHide #8 the Fold context excludes it
(round 28): the live region `β ≤ a` recorded by `LiveImage` is, by the chain lemma
`Env.le_unprotAfterHide_mem`, a hidden lifetime `γ⃗` of the Fold, which `hviews` keeps out of the
named current-frame bindings. -/

namespace BorrowCheck.LLBCA.DeadFormsImage

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)

/-- The live-image residue of a mirror of `&a mut (P₀ | C₀)`: the stored type reads, along the
    subject's path, a mutable-borrow type whose region `β` is not dead, and `β ≤ a` (round 28:
    the region is related to the subject's, Subtype-MutableBorrow's `a ≥ β`). -/
def LiveImage (Γ : LftCtx) (τ : BC.Ty) (Q : BC.PathElems) (a : Lifetime) : Prop :=
  ∃ β P C, BC.Ty.StructAt τ Q (.mutBorrow (BC.LftVar.ofOpt β) P C) ∧ ¬ BC.LftDead Γ β ∧
    BC.LftLe Γ β (some a)

/-- Every lifetime of a filter below `a` is dead once `a` is killed. -/
theorem filterLe_dead_kill {Γ : LftCtx} {a : Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ (some a) Α, BC.LftDead (Γ.killOpt (some a)) β := fun _ h =>
  BC.LftDead.of_le_kill ((BC.Ctx.Le.kill_self Γ (some a)).lftLe (BC.LftSet.le_of_mem_filterLe h))

/-- Inversion at the image node of a live mirror: the mirror node `τu` of `&a mut (P₀ | C₀)` gives
    the kill-step `kill(Γ, a) ⊢ C₀ ≤ P₀` when it is a mutable-borrow type with a dead region and
    a good header (`hgood`), or a `⊥`. Otherwise it is a live image or a residue. -/
theorem mirror_node_live {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ τu : BC.Ty} {Q : BC.PathElems} {a : Lifetime} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hw : (BC.Ty.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀).WellFormed D Δ)
    (hst : BC.Ty.StructAt τ Q τu)
    (hgood : ∀ β P C, τu = .mutBorrow (BC.LftVar.ofOpt β) P C → BC.LftDead Γ β →
      BC.Subtype D Δ Γ ∅ C P)
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀) τu) :
    BC.Subtype D Δ (Γ.killOpt (some a)) ∅ C₀ P₀ ∨ LiveImage Γ τ Q a ∨ MirrorResidue τ Q := by
  have hkill := BC.Ctx.Le.kill_self Γ (some a)
  cases h with
  | refl he =>
      by_cases hd : BC.LftDead Γ (some a)
      · exact .inl ((hgood (some a) P₀ C₀ he.symm hd).mono hkill)
      · exact .inr (.inl ⟨some a, P₀, C₀, he ▸ hst, hd, .reflOld rfl⟩)
  | @mutBorrow _ _ _ _ α β _ P _ C h0 h1 hge hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0
      obtain ⟨hα, rfl, rfl⟩ := h0
      have hα' := congrArg BC.LftVar.toFree? hα
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'
      subst hα'
      rw [BC.LftVar.monadLift_eq_ofOpt] at h1
      by_cases hβ : BC.LftDead Γ β
      · have hCP := hgood β P C h1 hβ
        have hcC : BC.Subtype D Δ (Γ.killOpt (some a)) ∅ C₀ C :=
          (hc.toSubtype.mono hkill).to_empty_alpha filterLe_dead_kill
        exact .inl (BC.Subtype.trans hcC
          (BC.Subtype.trans (hCP.mono hkill) (hp.toSubtype.mono hkill)))
      · exact .inr (.inl ⟨β, P, C, h1 ▸ hst, hβ, hge⟩)
  | bot h0 h1 hf _ _ =>
      subst h0
      have := BC.Forgettable.structAt_kill hD .nil rfl hw hf
      rw [BC.LftVar.toFree?_ofOpt] at this
      exact .inl this
  | mutBorrowDeadRight _ _ hf _ _ =>
      have := BC.Forgettable.structAt_kill hD .nil rfl hw hf
      rw [BC.LftVar.toFree?_ofOpt] at this
      exact .inl this
  | shrBorrowDeadRight _ _ hf _ =>
      have := BC.Forgettable.structAt_kill hD .nil rfl hw hf
      rw [BC.LftVar.toFree?_ofOpt] at this
      exact .inl this
  | adt | adtStruct | adtStructAdt | adtVariants | box | cons | consAdt | consVariants | fnPtr
    | ifThenElse | literalValue | mutLoan | mutLoanDeadLeft | resBorrow | resBorrowLeft | resLoan
    | resLoanLeft | shrBorrow | shrLoan | shrLoanDeadLeft | shrLoanSubsumed | symbolicElim
    | symbolicLeft | symbolicSubtype | tuple | variants | variantsAdt | variantsCons
    | variantsStruct =>
      exfalso
      simp_all
  | mutLoanRight | mutLoanRightForget | resBorrowRight | resLoanRight | shrLoanRight =>
      exact .inr (.inr ⟨Q, [], _, by simp, hst, by simp_all [BC.Ty.StructHead],
        by simp_all⟩)

/-- The live mirror at the third outcome of `BC.SubtypeTF.structPath_inv`: the crossed borrow is
    forgettable (`DeadFormsImage.DeadRightAlong.forgettable`), and its forgettability read down
    to the mirror gives the kill-step. -/
theorem live_of_deadRightAlong {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {σ τ : BC.Ty} {Q₀ Q : BC.PathElems} {a : Lifetime} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ Α σ τ)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q₀) (hpre : ∃ Q₃, Q = Q₀ ++ Q₃)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀)) :
    BC.Subtype D Δ (Γ.killOpt (some a)) ∅ C₀ P₀ := by
  obtain ⟨Q₁, Q₂, α, τ_p, τ_c, Α', rfl, hσ₁, hf⟩ := DeadFormsImage.DeadRightAlong.forgettable hwσ hdr hTF
  obtain ⟨Q₃, rfl⟩ := hpre
  rw [List.append_assoc] at hst
  obtain ⟨N, hN, hNu⟩ := BC.Ty.StructAt.split_arlShapes hst
  cases hN.det hσ₁
  have := BC.Forgettable.structAt_kill hD hNu rfl (hσ₁.wellFormed hwσ) hf
  rw [BC.LftVar.toFree?_ofOpt] at this
  exact this

/-- **The live mirror lemma, generic form**: the twin of `form_of_mirror_gen` for a live plain
    mutable borrow `&a mut (P₀ | C₀)` read along a structural path `Q` of `σ ≤ τ`. -/
theorem form_of_mirror_gen_live {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {σ τ : BC.Ty} {Q : BC.PathElems} {a : Lifetime} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ Α σ τ)
    (hgood : ∀ β P C, BC.Ty.StructAt τ Q (.mutBorrow (BC.LftVar.ofOpt β) P C) →
      BC.LftDead Γ β → BC.Subtype D Δ Γ ∅ C P)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀)) :
    BC.Subtype D Δ (Γ.killOpt (some a)) ∅ C₀ P₀ ∨ LiveImage Γ τ Q a ∨ MirrorResidue τ Q := by
  have hw := hst.wellFormed hwσ
  rcases BC.SubtypeTF.structPath_inv hst hwσ hTF with
    ⟨τu, hstτ, hsub, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  · exact mirror_node_live hD hw hstτ (fun β P C he hβ => hgood β P C (he ▸ hstτ) hβ) hsub
  · by_cases hb : ∃ τ_b, τ₁ = .bot τ_b
    · obtain ⟨τ_b, rfl⟩ := hb
      subst hQ
      obtain ⟨σ₁, hσ₁, hσ₁'⟩ := BC.Ty.StructAt.split_arlShapes hst
      have hhead : σ₁.StructHead := hσ₁'.structHead trivial
      rcases BC.SubtypeTF.structPath_inv hσ₁ hwσ hTF with
        ⟨τu, hstτ, hsub, -⟩ | ⟨Q₁', e', Q₂', τ₁', hQ', hst₁', hn'⟩ | hdr
      · cases hstτ.det hst₁
        cases hsub with
        | bot h0 h1 hf _ _ =>
            subst h0
            have := BC.Forgettable.structAt_kill hD hσ₁' rfl (hσ₁.wellFormed hwσ) hf
            rw [BC.LftVar.toFree?_ofOpt] at this
            exact .inl this
        | _ => exfalso; simp_all [BC.Ty.StructHead]
      · subst hQ'
        exact absurd (BC.Ty.StructAt.prefix_structHead hst₁ hst₁') hn'
      · exact .inl (live_of_deadRightAlong hD hwσ hTF hdr ⟨e :: Q₂, rfl⟩ hst)
    · exact .inr (.inr ⟨Q₁, e :: Q₂, τ₁, hQ, hst₁, hn, fun τ_b h => hb ⟨τ_b, h⟩⟩)
  · exact .inl (live_of_deadRightAlong hD hwσ hTF hdr ⟨[], by simp⟩ hst)

/-- **The live mirror lemma**: the twin of `form_of_mirror`, with `τ` endable in `Γ₂` and moved to
    the tie context `Γ₁` by `MirrorTransfer`. -/
theorem form_of_mirror_live {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems} {a : Lifetime} {P₀ C₀ : BC.Ty}
    (hD : D.WellFormed) (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ₁ Α σ τ)
    (hend : τ.Endable D Δ Γ₂) (htr : MirrorTransfer D Δ Γ₁ Γ₂ τ)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow (BC.LftVar.ofOpt (some a)) P₀ C₀)) :
    BC.Subtype D Δ (Γ₁.killOpt (some a)) ∅ C₀ P₀ ∨ LiveImage Γ₁ τ Q a ∨ MirrorResidue τ Q :=
  form_of_mirror_gen_live hD hwσ hTF
    (fun β P C hstτ hβ => htr.2 Q β P C hstτ
      (BC.Ty.Endable.structAt_dead hstτ rfl hend (htr.1 β hβ))) hst

/-- **The live descent through a WF tie** `Γ₁ ⊢ v : τ` (`Value.hasType_liveMB_killStep`, design
    v17 R27.33 §(2)): a live plain mutable borrow `MB(ℓ, α₀, some a, τ_p₀, τ_p, w)` whose BC image
    is read along a structural path `R` of `v`'s BC view has its kill-step at its current lifetime
    in `Γ₁`, `τ` being endable in `Γ₂`, unless its image region in `τ` is live or `τ` leaves the
    structural heads along `R` at a non-`⊥` node. -/
theorem Value.hasType_liveMB_killStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α Α' : BC.LftSet} {ad : Bool} {v : Value} {τ : BC.Ty} {R : BC.PathElems} {a : Lifetime}
    {τ_p : BC.Ty} {w : Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ₁ Α' ad) (htie : HasType D Δ Γ₁ Α v τ)
    (hend : τ.Endable D Δ.toBC Γ₂) (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ τ)
    (hst : BC.Ty.StructAt v.toBC R (.mutBorrow (BC.LftVar.ofOpt (some a)) τ_p w.toBC)) :
    HasType D Δ (Γ₁.killOpt (some a)) ∅ w τ_p ∨ LiveImage Γ₁ τ R a ∨ MirrorResidue τ R := by
  have hσc : v.toBC.Closed := hwf.toBC_closed
  have hwσ : v.toBC.WellFormed D Δ.toBC := hwf.toBC.toWF hσc
  have hτc : τ.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
  exact form_of_mirror_live hD hwσ (BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie) hend htr hst

/-- **The live descent below a PMB** (the PMB instance of `Value.hasType_liveMB_killStep`, WF tie
    `HasType v τ_c`): the live twin of `form_of_pmb_mirror`, with the kill-step moved from the
    current lifetime `a` to any `α₀ ≥ a` (`HasType.kill_le`). -/
theorem form_of_pmb_mirror_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {ℓ' : LoanId} {α₀' : Lifetime} {β : Option Lifetime}
    {τ'_p_0 τ'_p τ_c : BC.Ty} {v : Value} {R : BC.PathElems} {a α₀ : Lifetime}
    {τ_p : BC.Ty} {w : Value} (hD : D.WellFormed)
    (hwf : (Value.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v).WellFormed D Δ Γ₁ Α ad)
    (hend : (Value.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v).toBC.Endable D Δ.toBC Γ₂)
    (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ τ_c)
    (hst : BC.Ty.StructAt v.toBC R (.mutBorrow (BC.LftVar.ofOpt (some a)) τ_p w.toBC))
    (hle : BC.LftLe Γ₁ (some a) (some α₀)) :
    HasType D Δ (Γ₁.killOpt (some α₀)) ∅ w τ_p ∨ LiveImage Γ₁ τ_c R a ∨ MirrorResidue τ_c R := by
  obtain ⟨-, -, htie, hwfv, -⟩ := hwf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hend
  rcases Value.hasType_liveMB_killStep hD hwfv htie (BC.Ty.Endable_mutBorrow.mp hend).2 htr
      hst with h | h
  · exact .inl (h.mono (BC.Ctx.Le.kill_le hle))
  · exact .inr h

/-- **The live descent below a CMB**, as `form_of_pmb_mirror_live`. -/
theorem form_of_cmb_mirror_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {ℓ' : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ'_p_0 τ'_p τ_c_0 τ_c : BC.Ty} {v : Value} {R : BC.PathElems} {a α₀ : Lifetime}
    {τ_p : BC.Ty} {w : Value} (hD : D.WellFormed)
    (hwf : (Value.cyclicMutBorrow ℓ' Α_c β τ'_p_0 τ'_p τ_c_0 τ_c v).WellFormed D Δ Γ₁ Α ad)
    (hend : (Value.cyclicMutBorrow ℓ' Α_c β τ'_p_0 τ'_p τ_c_0 τ_c v).toBC.Endable D Δ.toBC Γ₂)
    (htr : MirrorTransfer D Δ.toBC Γ₁ Γ₂ τ_c)
    (hst : BC.Ty.StructAt v.toBC R (.mutBorrow (BC.LftVar.ofOpt (some a)) τ_p w.toBC))
    (hle : BC.LftLe Γ₁ (some a) (some α₀)) :
    HasType D Δ (Γ₁.killOpt (some α₀)) ∅ w τ_p ∨ LiveImage Γ₁ τ_c R a ∨ MirrorResidue τ_c R := by
  obtain ⟨-, -, htie, hwfv, -⟩ := hwf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hend
  rcases Value.hasType_liveMB_killStep hD hwfv htie (BC.Ty.Endable_mutBorrow.mp hend).2 htr
      hst with h | h
  · exact .inl (h.mono (BC.Ctx.Le.kill_le hle))
  · exact .inr h

end BorrowCheck.LLBCA.DeadFormsImage
