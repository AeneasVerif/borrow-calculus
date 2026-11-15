/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutLeft — exact layout absorption on the left of
  extended subtyping (B1b, the mirror of `LLBCA.ExtSubtype.layoutRight`).

  `Γ ⊢ τ₁ ≤ τ` and `τ₁ ≈ τ₂` (`≈` is `Value.LayoutEquivalent`) give `Γ ⊢ τ₂ ≤ τ` when `τ₁`
  avoids the forbidden lifetimes of `Γ`. Rules whose premises are all sealed are re-derived
  in `Γ.seal` and composed with the layout change by ExtSubtype-Trans
  (`LLBCA.ExtSubtype.transLayoutLeft`); the others recurse on their premises in `Γ`, and transport
  their extended forgettability premises by `LLBCA.ExtForgettable.layoutEx`. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutEx

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- The lifetimes of a component are lifetimes of the whole. -/
local macro "nf_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Value.lifetimes, Finset.mem_union, hx, true_or, or_true]))

open ExtLftCtx in
/-- **Layout absorption on the left.** `Γ ⊢ τ₁ ≤ τ` and `τ₁ ≈ τ₂` give `Γ ⊢ τ₂ ≤ τ`, when
    `τ₁` avoids the forbidden lifetimes of `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.layoutLeft
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ₁ τ : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ₁ τ) : ∀ ⦃τ₂ : Value⦄, Value.LayoutEquivalent D τ₁ τ₂ →
      Γ.Tidy → Γ.NoForbidden τ₁ → τ₁.WellFormedV D Δ → τ₂.WellFormedV D Δ →
      LLBCA.ExtSubtype μ D Δ Γ Α m τ₂ τ := by
  match h with
  | .refl h₀ h₁ hnfτ =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀ h₁
      exact .transLayoutLeft hD (.refl rfl rfl hnfτ.seal) he hnf hw₁ hw₂
  | .literalValue h₀ h₁ =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      rw [he.lit_inv]
      exact .literalValue rfl h₁
  | .transRule h₀ h₁ =>
      have ih_h₀ := h₀.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transRule (ih_h₀ he ht.toSeal hnf.seal hw₁ hw₂) h₁
  | .mutBorrow h₀ h₁ hle hnfαβ hp hc =>
      have ih_hc := hc.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨p', c', rfl, ep, ec⟩ := he.mutBorrow_inv
      have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
      exact .mutBorrow rfl h₁ hle hnfαβ
        (hp.layoutRight_sealed hD rfl rfl ep (hnf.seal.mono (by nf_sub))
          (hl₁.2.1.toV (by lcv_close)) (hl₂.2.1.toV (by lcv_close)))
        (ih_hc ec (ht.sealIfDead _ _ _) ((hnf.mono (by nf_sub)).sealIfDead _ _ _)
          (hl₁.2.2.toV (by lcv_close)) (hl₂.2.2.toV (by lcv_close)))
  | .shrBorrow h₀ h₁ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.shrBorrow h₀ h₁ hle
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .mutLoan h₀ h₁ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.mutLoan h₀ h₁ hle
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .resBorrow h₀ h₁ ha hb hnfαβ hp hf =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.resBorrow h₀ h₁ ha hb
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.1.mono (seal_forbidden_sub Γ),
          hnfαβ.2.2.1.mono (seal_forbidden_sub Γ), hnfαβ.2.2.2.mono (seal_forbidden_sub Γ)⟩
        (by rwa [seal_seal]) (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .resBorrowActivate h₀ h₁ hm hd hnfβ =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.resBorrowActivate h₀ h₁ hm hd
        (hnfβ.mono (seal_forbidden_sub Γ))) he hnf hw₁ hw₂
  | .resBorrowRight h₀ h₁ hnfαβ =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.resBorrowRight h₀ h₁
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩)
        he hnf hw₁ hw₂
  | .resLoan h₀ h₁ ha hb hnfαβ hp hc hf =>
      have ih_hc := hc.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨p', c', f', rfl, ep, ec, ef⟩ := he.resLoan_inv
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .resLoan rfl h₁ ha hb hnfαβ
        (hp.layoutRight_sealed hD rfl rfl ep (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.1.toV (by lcv_close)) (hl₂.2.2.1.toV (by lcv_close)))
        (ih_hc ec (ht.sealIfDead _ _ _) ((hnf.mono (by nf_sub)).sealIfDead _ _ _)
          (hl₁.2.2.2.1.toV (by lcv_close)) (hl₂.2.2.2.1.toV (by lcv_close)))
        (hf.layoutLeft_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.2.2.toV (by lcv_close)) (hl₂.2.2.2.2.toV (by lcv_close)))
  | .resLoanActivate h₀ h₁ hm hd hle hnfβ hcf hfg hf =>
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨p', c', f', rfl, ep, ec, ef⟩ := he.resLoan_inv
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      have hwc₁ : Value.WellFormedV D Δ _ := hl₁.2.2.2.1.toV (by lcv_close)
      have hwc₂ : Value.WellFormedV D Δ _ := hl₂.2.2.2.1.toV (by lcv_close)
      have hwf₁ : Value.WellFormedV D Δ _ := hl₁.2.2.2.2.toV (by lcv_close)
      have hwf₂ : Value.WellFormedV D Δ _ := hl₂.2.2.2.2.toV (by lcv_close)
      have hcf' : Compat D c' f' :=
        (ec.compatV hD hwc₁.toL hwc₂).symm.trans (hcf.trans (ef.compatV hD hwf₁.toL hwf₂))
      have hwm₁ : Value.WellFormedV D Δ (.mutBorrow _ _ _) :=
        (Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₁.1, hl₁.2.2.1, hl₁.2.2.2.1⟩).toV
          (by lcv_close)
      have hwm₂ : Value.WellFormedV D Δ (.mutBorrow _ _ _) :=
        (Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₂.1, hl₂.2.2.1, hl₂.2.2.2.1⟩).toV
          (by lcv_close)
      exact .resLoanActivate rfl h₁ hm hd hle hnfβ hcf'
        (hfg.layoutEx hD (.mutBorrow rfl rfl ep ec) ht hwm₁ hwm₂)
        (hf.layoutLeft_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub)) hwf₁ hwf₂)
  | .resLoanDeadRight h₀ h₁ hm hd hnfβ hnp hnc hpc hcf =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.resLoanDeadRight h₀ h₁ hm hd
        (hnfβ.mono (seal_forbidden_sub Γ)) hnp.seal hnc.seal hpc hcf) he hnf hw₁ hw₂
  | .shrLoan h₀ h₁ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.shrLoan h₀ h₁ hle
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnfαβ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.shrLoanSubsumed h₀ h₁ hm hβ hle
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .box h₀ h₁ hs =>
      have ih_hs := hs.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨a', rfl, ea⟩ := he.box_inv
      have hl₁ := Value.WellFormedL.box_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.box_iff.mp hw₂.toL
      exact .box rfl h₁ (ih_hs ea ht (hnf.mono (by nf_sub))
        (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .bot h₀ h₁ hf hc hm =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      refine .bot rfl h₁ (hf.layoutEx hD he ht hw₁ hw₂)
        (hc.trans (he.compatV hD hw₁.toL hw₂)) fun hfn => ?_
      obtain ⟨b, rfl⟩ := hm hfn
      obtain ⟨b', rfl, -⟩ := he.bot_inv
      exact ⟨b', rfl⟩
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨a', rfl, ea⟩ := he.mutLoan_inv
      have hl₁ := Value.WellFormedL.mutLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutLoan_iff.mp hw₂.toL
      exact .mutLoanDeadLeft rfl h₁ hm hd (ih_hs ea ht (hnf.mono (by nf_sub))
        (hl₁.toV (by lcv_close)) (hl₂.toV (by lcv_close)))
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.shrLoanDeadLeft h₀ h₁ hm hd (by rwa [seal_seal]))
        he hnf hw₁ hw₂
  | .mutLoanRight h₀ h₁ hm hnfα hs hf =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      exact .mutLoanRight rfl h₁ hm hnfα (hs.layoutLeft_sealed hD (sealKill_hide Γ _)
        (sealKill_reveal Γ _) he (hnf.of_forbidden_sub (forbidden_sealKill Γ _)) hw₁ hw₂)
        (hf.layoutEx hD he ht hw₁ hw₂)
  | .mutLoanSame h₀ h₁ hnfα hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.mutLoanSame h₀ h₁ (hnfα.mono (seal_forbidden_sub Γ))
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .shrLoanRight h₀ h₁ hnfα hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.shrLoanRight h₀ h₁ (hnfα.mono (seal_forbidden_sub Γ))
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .tuple h₀ h₁ hlen hsplit hlenΓ hall =>
      have ih_all := fun i hi => (hall i hi).layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.tuple_inv
      have hl₁ := Value.WellFormedL.tuple_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
      refine .tuple rfl h₁ (hlenw.symm.trans hlen) hsplit (hlenΓ.trans hlenw) fun i hi => ?_
      have hi' : i < _ := hlenw ▸ hi
      have hm₁ := List.getElem_mem hi'
      have hm₂ := List.getElem_mem hi
      exact ih_all i hi' (hr i hi') (ht.split_child hsplit i (by omega))
        ((hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hm₁, hx⟩)).of_forbidden_sub
          (Split.forbidden_sub hsplit i (by omega)))
        ((hl₁ _ hm₁).toV (by lcv_close)) ((hl₂ _ hm₂).toV (by lcv_close))
  | .adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ hτ =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.adt h₀ h₁ hd hlenα hlenτ hα
        (fun i hi => ⟨(hnfα i hi).1.mono (seal_forbidden_sub Γ),
          (hnfα i hi).2.mono (seal_forbidden_sub Γ)⟩)
        (fun j hj => ⟨(hnfτ j hj).1.seal, (hnfτ j hj).2.seal⟩)
        (by rwa [seal_seal])) he hnf hw₁ hw₂
  | .symbolicElim h₀ h₁ hm =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      rw [he.symbolic_inv]
      exact .symbolicElim rfl h₁ hm
  | .symbolicSubtype h₀ h₁ hm hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      rw [he.symbolic_inv]
      exact .symbolicSubtype rfl h₁ hm hs
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih₀ := hs₀.layoutLeft hD
      have ih₁ := hs₁.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨a', b', rfl, ea, eb⟩ := he.ifThenElse_inv
      have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
      exact .ifThenElse rfl h₁
        (ih₀ ea ht (hnf.mono (by nf_sub)) (hl₁.2.1.toV (by lcv_close))
          (hl₂.2.1.toV (by lcv_close)))
        (ih₁ eb ht (hnf.mono (by nf_sub)) (hl₁.2.2.toV (by lcv_close))
          (hl₂.2.2.toV (by lcv_close)))
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.sharedShrLoanLeft hm h₀ h₁ (by rwa [seal_seal]))
        he hnf hw₁ hw₂
  | .sharedBot hm h₀ h₁ hc =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      exact .sharedBot hm rfl h₁ ((he.compatV hD hw₁.toL hw₂).symm.trans hc)
  | .sharedMutLoanRight hm h₀ h₁ hnfα hs =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst h₀
      exact .sharedMutLoanRight hm rfl h₁ hnfα (hs.layoutLeft_sealed hD (sealKill_hide Γ _)
        (sealKill_reveal Γ _) he (hnf.of_forbidden_sub (forbidden_sealKill Γ _)) hw₁ hw₂)
  | .sharedResLoan hm h₀ h₁ ha hb hnfαβ hcp hc hf =>
      have ih_hc := hc.layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨p', c', f', rfl, ep, ec, ef⟩ := he.resLoan_inv
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .sharedResLoan hm rfl h₁ ha hb hnfαβ
        ((ep.compatV hD hl₁.2.2.1 (hl₂.2.2.1.toV (by lcv_close))).symm.trans hcp)
        (ih_hc ec (ht.sealIfDead _ _ _) ((hnf.mono (by nf_sub)).sealIfDead _ _ _)
          (hl₁.2.2.2.1.toV (by lcv_close)) (hl₂.2.2.2.1.toV (by lcv_close)))
        (hf.layoutLeft_sealed hD rfl rfl ef (hnf.seal.mono (by nf_sub))
          (hl₁.2.2.2.2.toV (by lcv_close)) (hl₂.2.2.2.2.toV (by lcv_close)))
  | .sharedResLoanActivate hm h₀ h₁ hd hnfβ hpc hcf =>
      intro τ₂ he ht hnf hw₁ hw₂
      exact .transLayoutLeft hD (.sharedResLoanActivate hm h₀ h₁ hd
        (hnfβ.mono (seal_forbidden_sub Γ)) hpc hcf) he hnf hw₁ hw₂
  | .cons h₀ h₁ hlenτ hct hlenυ hsplit hlenΓ hall =>
      have ih_all := fun k hk => (hall k hk).layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .cons rfl h₁ (hlenu.symm.trans hlenτ)
        (fun j hj => (hcu j (hlenu ▸ hj)).symm.trans (hct j (hlenu ▸ hj)))
        (hlenw.symm.trans hlenυ) hsplit (hlenΓ.trans hlenw) fun k hk => ?_
      have hk' : k < _ := hlenw ▸ hk
      have hm₁ := List.getElem_mem hk'
      have hm₂ := List.getElem_mem hk
      exact ih_all k hk' (hr k hk') (ht.split_child hsplit k (by omega))
        ((hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hm₁, hx⟩)).of_forbidden_sub
          (Split.forbidden_sub hsplit k (by omega)))
        ((hl₁.2.2 _ hm₁).toV (by lcv_close)) ((hl₂.2.2 _ hm₂).toV (by lcv_close))
  | @LLBCA.ExtSubtype.consAdt _ _ _ _ _ _ _ _ _ T_d n αs' _ τs' υs _ γs _ h₀ h₁ hd hlenα hlenτ hct hn hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_all := fun k hk hk' => (hall k hk hk').layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀
      obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .consAdt rfl h₁ hd hlenα (hlenu.symm.trans hlenτ)
        (fun j hj => (hcu j (hlenu ▸ hj)).symm.trans (hct j (hlenu ▸ hj)))
        hn hγlen hγ hnd hnα hnτ hτf (hlenw.symm.trans hlenυ) hsplit (hlenΓ.trans hlenw)
        fun k hk hk' => ?_
      have hk₁ : k < υs.length := hlenw ▸ hk
      have hm₁ := List.getElem_mem hk₁
      have hm₂ := List.getElem_mem hk
      exact ih_all k hk₁ hk' (hr k hk₁)
        ((ht.withHide Finset.sdiff_subset).split_child hsplit k (by omega))
        ((hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hm₁, hx⟩)).of_forbidden_sub
          fun x hx => by
            have hx' := Split.forbidden_sub hsplit k (by omega) hx
            simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withHide,
              Finset.mem_union, Finset.mem_sdiff] at hx' ⊢
            tauto)
        ((hl₁.2.2 _ hm₁).toV (by lcv_close)) ((hl₂.2.2 _ hm₂).toV (by lcv_close))
  | @LLBCA.ExtSubtype.adtStruct _ _ _ _ _ _ _ _ _ T_d αs _ τs' υs _ γs _ h₀ h₁ hd hlenα hn1 hlenτ hct hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_all := fun k hk hk' => (hall k hk hk').layoutLeft hD
      intro τ₂ he ht hnf hw₁ hw₂
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      subst h₀ hτf
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      have hτc : ∀ τ ∈ _, Value.Closed τ := Values.LC_iff.mp (by lcv_close)
      have hkf : ∀ k, k < υs.length → ∀ ws' : List Value,
          k < (T_d.fieldTypes 0 αs ws' (γs.map some)).length := by
        intro k hk ws'
        simp only [TypeDecl.fieldTypes, List.length_map, Constructor.length_types]
        omega
      refine .adtStruct rfl h₁ hd hlenα hn1 (hlenw.symm.trans hlenτ)
        (fun j hj => ((hr j (hlenw ▸ hj)).compatV hD (hl₁ _ (List.getElem_mem _))
          ((hl₂ _ (List.getElem_mem _)).toV (by lcv_close))).symm.trans
          (hct j (hlenw ▸ hj)))
        hγlen hγ hnd hnα
        (fun j hj => ((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnτ j (hlenw ▸ hj)))
        rfl hlenυ hsplit hlenΓ fun k hk hk' => ?_
      obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_layout_ext hD hd hw₁ hw₂ hlenw hr k
        (hkf k hk _)
      exact ih_all k hk (hkf k hk _) ek
        ((ht.withReveal Finset.sdiff_subset).split_child hsplit k (by omega))
        (TypeDecl.fieldTypes_noForbidden_reveal hD hd ht hγ hsplit k (by omega) hτc
          (fun i hi => hnα i hi) (fun j hj => hnτ j hj) (List.getElem_mem (hkf k hk _)))
        wk₁ wk₂
  | .fnPtr hnf₀ hnf₁ hγ hΓ' hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret =>
      intro τ₂ he ht hnf hw₁ hw₂
      subst hΓ'
      have hseal : LLBCA.ExtSubtype μ D Δ Γ.seal Α m _ _ :=
        .fnPtr (hnf₀.of_forbidden_sub (seal_forbidden_sub Γ))
          (hnf₁.of_forbidden_sub (seal_forbidden_sub Γ)) (by rwa [ht.seal_lifetimes])
          (by rw [seal_seal]) hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret
      exact .transLayoutLeft hD hseal he hnf hw₁ hw₂

end BorrowCheck.BC

end
