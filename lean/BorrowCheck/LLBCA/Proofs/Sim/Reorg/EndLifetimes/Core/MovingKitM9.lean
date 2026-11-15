module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OuterLoanCover

/-!
# The moving steps' forms on the ORC slots: K4 and K-C (rounds m6, m9)

`Env.OrcSlotFormsM9` (`Core/FksExit.lean`) asks, on an ORC slot (`Env.OrcSlotM9`: a non-visible
position of a named outer binding on a forget-free path, whose lifetime `a` is neither frozen nor
hidden), for the landed forms of a give-back (K4) and the kill-step of a reserved or cyclic
reserved borrow (K-C). Both come from `outer_revealed_covered`: its forgettable cover descends to
the node (`Env.orcSlot_forgettable_m9`), whose forgettable BC view carries the dead clauses
(`reports/bc3-inv-deadclause-m8.md` §2–3). It discharges the slices of
`Env.ClassKillFormsMoving.of_rest_m6` for every subject class. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **An ORC slot is covered** (m9): a non-MB node `u` read on an ORC slot for one of its hard
    initial lifetimes `a`, frozen with the node (`hfz`), has a forgettable BC view in `Ξ`, and its
    BC view is well formed. -/
theorem Env.orcSlot_forgettable_m9 {D : BC.DeclCtx} {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {s : Env}
    (hD : D.WellFormed) (horc : Env.OuterRevealedCovered D Δ K s) (hW : Env.hctx K s = Ξ)
    (hwfs : Env.WellFormed D Δ Ξ s true)
    (hanc : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsDead Ξ) {π : Path} {u : Value} {a : Lifetime}
    (hru : EnvRead s π u) (hslot : Env.OrcSlotM9 Ξ s π a) (ha : a ∈ u.hardInitLfts)
    (hfz : ∀ Γ' : BC.LftCtx, u.Frozen Γ' → a ∈ Γ'.frozen)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    (∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside u.toBC) ∧ u.toBC.WellFormed D Δ.toBC := by
  subst hW
  obtain ⟨x, root, Γ₀, hb, hout, hff, hnv, hvf, haΓ₀, haΞ, hah⟩ := hslot
  have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings := by
    have hget' := hb
    unfold Env.OutsideCurFrame at hout
    rw [s.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hget'
    rw [Env.outFrames_bindings]
    exact List.mem_of_getElem? hget'
  have hr : Read root π.projs u := by
    cases hru with
    | base hl hrd =>
        have hlk : s.lookup π.pos = some root := by simp [Env.lookup, hb]
        rw [hlk] at hl
        cases hl
        exact hrd
  have hwfb : ∀ p ∈ s.bindings, p.2.WellFormed D Δ (Env.hctx K s) ∅ true := by
    intro p hp
    simpa only [Env.hctx_idem] using hwfs.bindingsWf p hp
  have hmemb := Env.mem_bindings_of_mem_outFrames hmem
  have hwu : u.toBC.WellFormed D Δ.toBC := (((hwfb _ hmemb).read_at hr hD).weak hD).toBCWF
  obtain ⟨Q₀, e, R, y, c, hQ, hvis, hry, hcont, hc, hrc, hnovar⟩ :=
    Value.loanCover_read hr hff hnv fun P e R name w hQ hrv => by
      have hr' := hr
      rw [hQ] at hr'
      obtain ⟨u', hu', hur⟩ := Read.split hr'
      obtain rfl := Read.det hrv hu'
      have hw : w.Frozen Γ₀ := hvf _ hmemb hrv
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hur
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact haΓ₀ (hfz _ (hw.read hcr))
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  rw [hQ] at hff
  obtain ⟨R₁, R₂, w, rfl, hrw, Α, inside, hfw⟩ := horc x root Q₀ e R y c u hmem hvis hry hcont hc
    hrc hff hmb ⟨a, ha, fun h => haΞ (Env.frozen_subset_hctx K s h), hah⟩
  have hrw' : Read root (Q₀ ++ e :: R₁) w :=
    Read.append hry (Read.cons_iff.mpr ⟨c, hc, hrw⟩)
  have hffw : root.ForgetFreeAlong (Q₀ ++ e :: R₁ ++ R₂) := by simpa using hff
  have hww := (hwfb _ hmemb).read_at hrw' hD
  have hadw : w.AnchorsDead (Env.hctx K s) :=
    (hanc _ _ hmemb).read_forgetFree hrw' (Value.ForgetFreeAlong.left_of_append hffw)
  obtain ⟨w', hw', hw'r⟩ := Read.split hrc
  cases Read.det hrw hw'
  obtain ⟨Α', inside', hfl⟩ := Value.forgettable_descendRead hD hw'r
    (Value.ForgetFreeAlong.right_of_read hffw hrw')
    (fun P e' R' name u' hR hrv => hnovar (R₁ ++ P) e' R' name u' (by rw [hR]; simp)
      (Read.append hrw hrv)) hww hadw hfw
  exact ⟨⟨Α', inside', hfl⟩, hwu⟩

/-- **The forms on the ORC slots** (m9): `Env.OrcSlotFormsM9` holds. K4 is
    `Env.k4_landedKillForm_read` on the slot; K-C is Forgettable-ReservedBorrow (resp. the cyclic
    reserved borrow's mutable view) at the slot's forgettable view. -/
theorem Env.orcSlotForms_m9 {D : BC.DeclCtx} {Δ : TyVarCtx} : Env.OrcSlotFormsM9 D Δ := by
  refine ⟨?_, ?_⟩
  · intro K Ξ s hwf horc hW hsrc π_l vis_l ℓ α₀ α_l α'_l τ_f τs hrl hdead Α_l Λ v_c v_f hseq S hP
      ℓ' β₀ β σ_0 σ w hrS
    obtain ⟨⟨x, root, Γ₀, hb, hout, hff, hnv, hvf, hα₀f, -, -⟩, RE, rfl, hRE⟩ := hP
    obtain ⟨Γ₁, A₁, Ω₁, heq, hri⟩ := hsrc
    have hanc : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsDead Ξ := by
      intro b v hm
      rw [heq]
      exact hri.hiddenWf.2.2.2.1 b v hm
    have hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w) := by
      cases vis_l with
      | true =>
          simp only [↓reduceIte, List.singleton_append] at hrS
          obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hrS
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          exact hrc
      | false => simpa using hrS
    exact Env.k4_landedKillForm_read hwf.declsWf horc hW hwf hanc hvf hb hout hff hnv hrl hα₀f
      hdead hseq hRE hrE
  · intro K Ξ s hwf horc hW hsrc π_b u a β τ_f τ_l hru hslot hview
    have hD : D.WellFormed := hwf.declsWf
    obtain ⟨Γ₁, A₁, Ω₁, heq, hri⟩ := hsrc
    have hanc : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsDead Ξ := by
      intro b v hm
      rw [heq]
      exact hri.hiddenWf.2.2.2.1 b v hm
    rcases hview with ⟨res, ℓ, α, τ_p, τs, β₀, τ_f_0, rfl, rfl⟩ |
        ⟨ℓ, Α_c, τ_f_0, τ_p, τs, rfl, rfl⟩
    · obtain ⟨⟨Α, inside, hf⟩, hwu⟩ := Env.orcSlot_forgettable_m9 hD horc hW hwf hanc hru hslot
        (by simp [Value.hardInitLfts]) (fun _ h => h.1) (fun _ _ _ _ _ _ he => by cases he)
      cases res with
      | true =>
          simp only [Value.toBC] at hf hwu
          have hh := hf.forgetHead hD hwu
          simp only [BC.ForgetHead, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hh
          exact hh.1
      | false =>
          simp only [Value.toBC] at hf hwu
          have hh := hf.forgetHead hD hwu
          simp only [BC.ForgetHead, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hh
          exact hh.1
    · obtain ⟨⟨Α, inside, hf⟩, hwu⟩ := Env.orcSlot_forgettable_m9 hD horc hW hwf hanc hru hslot
        (by simp [Value.hardInitLfts]) (fun _ h => h.1) (fun _ _ _ _ _ _ he => by cases he)
      simp only [Value.toBC] at hf hwu
      have hh := hf.forgetHead hD hwu
      simp only [BC.ForgetHead, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hh
      exact hh.1

end BorrowCheck.LLBCA

end
