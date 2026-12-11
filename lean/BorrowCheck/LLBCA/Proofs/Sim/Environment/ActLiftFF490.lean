module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesActLift121
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFStep490

@[expose] public section

/-! # ACT-LIFT under the `∅` seed keeps R10.3 (round m490B, R10.3 round I)

Proof-only (`reports/bc3-wI-m488.md` cp. 1). ACT-LIFT (`Env.actLift_m121D`) wraps the live
reservation of a fold field into visible shared loans of the NON-DEAD MEMBERS OF THE DERIVATION
INDEX `Αn` and re-checks the field by Subtype-SharedLoan-Subsumed then the descent's rebuild. Seeded
at the fold's value index (before round m490B), `Αn` held the fold's own live value loans, and the
written view `⌊'b shr …⌋` re-checked at `{'b}` but not at `∅` (investigator m488I's break,
`Tests/M490BActLiftRegScratch.lean`, a copy of `w4`'s `M488IActLiftScratch.lean`). Seeded at the
derivation index `Env.FoldSite_m73D.ΑD` (`∅` under R10.3), the rebuild re-checks the new field at
`∅` itself, and the relaxed content keeps R10.3 (VGE, `Value.VGE_m123D.ffar_m490B`):
**`Env.actLiftFF_m490B`** — the class step ACT-LIFT builds carries its R10.3 data
(`Env.StepFF_m490B`), so R10.3 holds after it (`Env.RealStepClass_m75D.ffOf_m490B`). The proof is
`Env.actLift_m121D`'s construction verbatim, ending with the data instead of the decrease. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/- `Value.FFAR.shrWrap_m490B` moved to `HidingShapesActLift121.lean` (round m493B). -/

/-- **ACT-LIFT under R10.3 is a class step with its R10.3 data** (round m490B): the hypotheses of
    `Env.actLift_m121D` at a state where R10.3 holds give the same class step (`rewriteAt`) and its
    `Env.StepFF_m490B` (a fold-field rewrite re-checked at `∅`). -/
theorem Env.actLiftFF_m490B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hK : Value.ActLiftContentKept_m121D D Δ)
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hrel : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC e)
    (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    ∃ Ω', Env.RealStepClass_m75D D Δ Γ Ω Ω' ∧ Env.StepFF_m490B D Δ Γ Ω Ω' := by
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hVwf := hst.viewWf hs
  simp only [Value.toBC] at hVwf
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  set Γh := Env.hctx Γ Ω
  have hP : F.fld.LoanSpineAlong false R := hpath.loanSpine
  obtain ⟨hNwf, hNal, hNhl⟩ := Env.spineNode_wf_m81D hs F.hget F.hQ F.hrK F.hk hP hread
  set V := Value.alphaAt Γh (Value.alphaAt Γh ∅ F.root F.Q₀) F.fld R
  have hNwf' := hNwf
  simp only [Value.WellFormed] at hNwf'
  obtain ⟨hαα₀, hβ₀β, hα₀β₀, hcwf, hcty, hpf, hseq, -, hvis, hwtp, hwtf, hwts⟩ := hNwf'
  have hNal' := hNal
  simp only [Value.AllValidLifetimes] at hNal'
  obtain ⟨hlα₀, -, hlβ₀, hlβ, hcal, hvtp, hvtf, hvts⟩ := hNal'
  /- the wraps: the non-dead members of the derivation's index, with fresh ids -/
  obtain ⟨L, hfresh, hmap, hout⟩ := exists_shrWrapFresh_m121D
    (Αn.filter fun γ => ¬ BC.LftDead Γh γ).toList Ω.loanSet
  have hLmem : ∀ p ∈ L, p.2 ∈ Αn ∧ ¬ BC.LftDead Γh p.2 := fun p hp => by
    have hm : p.2 ∈ L.map Prod.snd := List.mem_map_of_mem hp
    rw [hmap] at hm
    simpa using hm
  have hLcov : ∀ γ ∈ Αn, BC.LftDead Γh γ ∨ ∃ p ∈ L, p.2 = γ := fun γ hγ => by
    by_cases hd : BC.LftDead Γh γ
    · exact .inl hd
    · have hm : γ ∈ L.map Prod.snd := by
        rw [hmap]
        simpa using And.intro hγ hd
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact .inr ⟨p, hp, hpe⟩
  have hLval : ∀ p ∈ L, BC.LftValid Γh p.2 := fun p hp => by
    have hnd := (hLmem p hp).2
    cases hq : p.2 with
    | none => exact absurd (.emptyDead hq) hnd
    | some γ =>
        refine .inr ?_
        by_contra hn
        exact hnd (.dead hq hn)
  have hrAll : Read F.root (F.Q₀ ++ .field F.k :: R)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
  have hl : Ω.lookup i = some F.root := by simp [Env.lookup, F.hget]
  have hNloans : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet ⊆ Ω.loanSet :=
    (EnvRead.base (π := ⟨i, F.Q₀ ++ .field F.k :: R⟩) hl hrAll).loanSet_subset
  have hnotN : ∀ p ∈ L, p.1 ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet :=
    fun p hp h => hout p hp (hNloans h)
  /- the content step, at the content's value index below the wraps -/
  set Ac := BC.LftSet.filterLe Γh (some α₀) (shrWrapIdx_m117C L V)
  have hVsub : BC.AlphaRetarget Γh V (shrWrapIdx_m117C L V) :=
    BC.AlphaRetarget.insertMembers_m117C fun γ hγ => .inr (mem_shrWrapIdx_m117C L V γ (.inl hγ))
  have hcHL : v_c.HiddenLive Γh := fun η hη => hNhl η (by simpa [Value.hidden] using hη)
  have hcwf' : v_c.WellFormed D Δ Γh Ac :=
    hcwf.retarget (BC.AlphaRetarget.filterLe_m117C hVsub BC.LftLe.refl) hcHL
  have hb : PathElem.bot ∉ F.Q₀ ++ .field F.k :: R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨F.hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine R hP).var_bot_not_mem.2⟩
  have hcAD : v_c.AnchorsDead Γh := by
    have h := Read.anchorsDead_of_binding (Γ' := Γh) hs.2.1 (List.mem_of_getElem? F.hget) hrAll hb
    simpa [Value.AnchorsDead] using h
  have hcloans : v_c.loanSet ⊆ insert ℓ (shrWrapLoans_m117C L Ω.loanSet) := fun x hx =>
    Finset.mem_insert_of_mem (shrWrapLoans_sub_m121D L Ω.loanSet
      (hNloans ((Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩ :
        Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [.loan] v_c).loanSet_subset hx)))
  obtain ⟨v_c', e₀, hsc, hto, hw', hv', he0, hfcK, hkeep⟩ :=
    hK Γh (BC.LftSet.filterLe Γh α Αn) Ac _ v_c e hD hcloans hcwf' hcal hrel
      (shrWrapIdx_align_m117C L hLcov hαα₀) hcHL hcAD
  /- the guard of the de-reserved reservation: `e₀ ≤ e ≤ τ_p` at `∅`, `e₀` forgettable inside -/
  obtain ⟨hpc, -, hwp, hwc, hwfF, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD
    ((BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL)
    ((BC.Compat.closed_iff hD hcomp).mp hM0.closed) hfg
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hfe' : BC.Forgettable D Δ.toBC Γh ∅ true e := hfe.change_alpha_inside
  have hg : BC.Subtype D Δ.toBC Γh ∅ v_c'.toBC τ_p := by
    rw [hto]
    exact BC.SubtypeM.trans he0 hep'
  have hfc' : Forgettable D Δ Γh ∅ true v_c' := hfcK (BC.Forgettable.subtype he0 hfe')
  /- the LLBCα leaf -/
  have hseq' : subtypeSequence D Δ Γh (shrWrapIdx_m117C L V) τ_f τs_l :=
    hseq.retarget_alpha fun β' hβ' =>
      .inr ⟨β', mem_shrWrapIdx_m117C L V β' (.inl hβ'), BC.LftLe.refl⟩
  have hinner : Subtype D Δ Γh (shrWrapIdx_m117C L V) (shrWrapLoans_m117C L Ω.loanSet)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l) :=
    Subtype.resLoan rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) BC.LftLe.refl BC.SubtypeM.refl
      hsc (List.prefix_refl _) hseq' (fun _ => .emptyDead rfl) (fun _ => hfc') (fun _ => hg) hvis
  have hleaf := Subtype.shrWrap_m117C L V Ω.loanSet hfresh hnotN hinner
  /- the new node is well formed and valid -/
  have hcty' : CompatType D v_c' τ_p :=
    BC.Compat.trans (BC.Compat.symm (Subtype.weak_compat hsc hD (hcwf'.weak hD)).2) hcty
  have hRLwf : (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (shrWrapIdx_m117C L V) :=
    ⟨BC.LftLe.deadLe (.emptyDead rfl), hβ₀β, hα₀β₀, hw', hcty', hpf, hseq',
      fun _ => ⟨.emptyDead rfl, hg, hfc'⟩, hvis, hwtp, hwtf, hwts⟩
  have hwwf := Value.shrWrap_wf_m121D L V hRLwf
  have hwal := Value.shrWrap_valid_m121D L hLval
    (show (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).AllValidLifetimes Γh from
      ⟨hlα₀, .inl rfl, hlβ₀, hlβ, hv', hvtp, hvtf, hvts⟩)
  /- the field re-check: the de-reserved view does not depend on the content -/
  have hX : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).toBC t := by
    cases vis with
    | true =>
        rw [Value.resLoan_flip_toBC_frf]
        exact hcont
    | false =>
        simp only [Value.toBC]
        exact deadLoanPeel_m74D hD (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwfF, hβc⟩) _ _ rfl _ _
          (hvis rfl) hcont
  have hXw : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).toBC t := by
    rw [Value.shrWrap_toBC_m117C]
    exact shrWrapTy_subtypeTF_m117C hX L fun p hp => ⟨p.2, (hLmem p hp).1, BC.LftLe.refl⟩
  obtain ⟨f', hwP⟩ := read_write_exists hread
    (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l))
  obtain ⟨out, hwK⟩ := read_write_exists F.hrK
    (.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs (F.vs.set F.k f') F.ηs none F.φ)
  have hFR : Env.FoldFieldRewriteAt_m109C D Δ Γ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)) Ω
      (Ω.update i out) :=
    ⟨i, F.x, F.root, out, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs, F.φ, F.k, F.hk, R, f',
      F.hcur, F.hget, F.hQ, F.hrK, hwK, hP, hread, hwP, hleaf, hwwf, hwal,
      fun T_d hT' hk' => by
        cases F.hT.unique hT'
        exact (F.upTF_m490B (hreb _ f'.toBC (hpath.write_toBC hread hwP) hXw)).toSubtype,
      rfl⟩
  /- the class step -/
  obtain ⟨hkeptN, hancN, hrider, -, -⟩ := Value.ActContentKept_m121D.node (ℓ := ℓ)
    (α₀ := α₀) (α := α) (β₀ := β₀) (β := β) (τ_p := τ_p) (τ_f := τ_f) (vis := vis) (τs := τs_l)
    L hkeep
  /- the R10.3 data: the new node keeps R10.3 (VGE, `Value.ActContentKept_m121D.ffar`), the new
     field re-checks at the derivation index, `∅` under R10.3 -/
  have hd : Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) := .inl ⟨i, .named F.x, F.root, out,
    F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs, none, F.φ, F.k, F.hk, R, _, _, f', F.hget,
    F.hrK, hwK, hP, hread, hwP, fun hN => ?_, fun T_d hT' hk' => ?_, rfl⟩
  · exact ⟨Ω.update i out, .rewriteAt hFR hancN hkeptN hrider fun _ => hd, hd⟩
  · refine (Value.FFAR.shrWrap_m490B L).mpr ?_
    simp only [Value.FFAR] at hN ⊢
    exact hkeep.ffar _ hN
  · cases F.hT.unique hT'
    exact F.ff0_m490B hff (hreb _ f'.toBC (hpath.write_toBC hread hwP) hXw).toSubtype

end BorrowCheck.LLBCA

end
