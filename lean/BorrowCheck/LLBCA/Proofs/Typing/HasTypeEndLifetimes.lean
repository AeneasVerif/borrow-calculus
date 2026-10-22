module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA

set_option hygiene false in
/-- Unfold the `callable` part `hcs` of the well-formedness of the source. -/
local macro "cs_simp" : tactic => `(tactic|
  simp only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt, BC.Value.WellFormedCS.mutBorrow_iff,
    BC.Value.WellFormedCS.shrBorrow_iff, BC.Value.WellFormedCS.mutLoan_iff,
    BC.Value.WellFormedCS.shrLoan_iff, BC.Value.WellFormedCS.resLoan_iff,
    BC.Value.WellFormedCS.resBorrow_iff, BC.Value.WellFormedCS.ifThenElse_iff,
    BC.Value.WellFormedCS.box_iff, BC.Value.WellFormedCS.lit_iff,
    BC.Value.WellFormedCS.symbolic_iff, BC.Value.WellFormedCS.var_iff] at hcs ⊢)

set_option hygiene false in
/-- The `callable` part of the well-formedness of a component of the source, read from
    the hypotheses `hcs`, `hcsb` in context. -/
local macro "cs_close" : tactic => `(tactic| first
  | assumption
  | exact hcsb.1
  | exact hcsb.2
  | exact hcsb.2.1
  | exact hcsb.2.2
  | exact hcs.1
  | exact hcs.2
  | exact hcs.2.1
  | exact hcs.2.2
  | exact hcs.2.2.1
  | exact hcs.2.2.2
  | (cs_simp; done)
  | (cs_simp; assumption)
  | (cs_simp; exact hcs.1)
  | (cs_simp; exact hcs.2)
  | (cs_simp; exact hcs.2.1)
  | (cs_simp; exact hcs.2.2)
  | (cs_simp; exact hcs.2.2.1)
  | (cs_simp; exact hcs.2.2.2))

open BorrowCheck.BC (LftCtx)

private theorem BC.LftLe.toEnded
    {Γ : LftCtx}
    (α : Option Lifetime) :
    BC.LftLe Γ α (BC.LftCtx.endLft Γ α) :=
  (BorrowCheck.BC.LftEq.endLifetime Γ α).1

private theorem BC.LftLe.fromEnded
    {Γ : LftCtx}
    (α : Option Lifetime) :
    BC.LftLe Γ (BC.LftCtx.endLft Γ α) α :=
  (BorrowCheck.BC.LftEq.endLifetime Γ α).2


private theorem reservedLoan_end_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {α β : Option Lifetime} {p c f out : BC.Value}
    (h : BC.Value.EndLifetimes D Δ Γ (.resLoan α p c β f) out) :
    ∃ p' c' f', out = .resLoan (BC.LftCtx.endLft Γ α) p' c'
        (BC.LftCtx.endLft Γ β) f' ∧
      BC.Value.EndLifetimes D Δ Γ p p' ∧ BC.Value.EndLifetimes D Δ Γ c c' ∧
      BC.Value.EndLifetimes D Δ Γ f f' := by
  cases h with
  | resLoan hv ho ha hb hp hc hf =>
      injection hv
      subst_free
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | symbolic hv | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrowDead hv
  | mutBorrowLive hv | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
  | shrLoanDead hv | shrLoanLive hv | resBorrow hv | box hv | adt hv | cons hv | bot hv
  | fnPtr hv =>
      cases hv

private theorem reservedBorrow_end_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {α β : Option Lifetime} {p f out : BC.Value}
    (h : BC.Value.EndLifetimes D Δ Γ (.resBorrow α p β f) out) :
    ∃ p' f', out = .resBorrow (BC.LftCtx.endLft Γ α) p' (BC.LftCtx.endLft Γ β) f' ∧
      BC.Value.EndLifetimes D Δ Γ p p' ∧ BC.Value.EndLifetimes D Δ Γ f f' := by
  cases h with
  | resBorrow hv ho ha hb hp hf =>
      injection hv
      subst_free
      exact ⟨_, _, rfl, hp, hf⟩
  | symbolic hv | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrowDead hv
  | mutBorrowLive hv | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
  | shrLoanDead hv | shrLoanLive hv | resLoan hv | box hv | adt hv | cons hv | bot hv
  | fnPtr hv =>
      cases hv

theorem latestFuture.endLifetimes
    {Δ : BC.TyVarCtx} {Ξ : LftCtx} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes D Δ Ξ τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Δ Ξ τs[i] τs'[i]) :
    (latestFuture τ_f τs).EndLifetimes D Δ Ξ
      (latestFuture τ'_f τs') := by
  induction τs generalizing τs' τ_f τ'_f with
  | nil =>
      cases τs' with
      | nil => exact hf
      | cons τ τs => simp at hlen
  | cons τ τs ih =>
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          apply ih (hs 0 (by simp)) hlen
          intro i hi
          have h := hs (Nat.succ i) (by simp; omega)
          change BC.Value.EndLifetimes D Δ Ξ τs[i] τs'[i] at h
          exact h

private theorem bcConditionalEnd_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ : LftCtx}
    {s : SymbolId} {τ₀ τ₁ out : BC.Value}
    (h : BC.Value.EndLifetimes D Δ Ξ (.ifThenElse s τ₀ τ₁) out) :
    ∃ a b, out = .ifThenElse s a b ∧
      BC.Value.EndLifetimes D Δ Ξ τ₀ a ∧ BC.Value.EndLifetimes D Δ Ξ τ₁ b := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | symbolic he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

/-- Ending a value is compatible with ending its deterministic BC view,
    up to ordinary subtyping. -/
theorem Value.EndLifetimes.toBCSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ξ : LftCtx} (hD : D.WellFormed) :
    ∀ {v v' : Value} {τ' : BC.Value},
      v.EndLifetimes D Δ Ξ v' →
      BC.Value.WellFormedL D Δ.toBC v.toBC → v.toBC.ClosedIn [] →
      BC.Value.WellFormedCS D Δ.toBC v.toBC →
      v.toBC.EndLifetimes D Δ.toBC Ξ τ' →
      BC.Subtype D Δ.toBC Ξ ∅ v'.toBC τ' := by
  intro v v' τ' hend hwf hl hcs hbc
  induction hend generalizing τ' with
  | @ifThenElse source target v v' s b τ_i_0 τ'_i_0 τ τ_alt he ho hv hi₀ ht ih =>
      subst source; subst target
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hwf hcs hbc ⊢
          obtain ⟨a, c, ho, ha, hc⟩ := bcConditionalEnd_inv hbc
          rw [ho]
          have hw := BC.Value.WellFormedL.ifThenElse_iff.mp hwf
          exact .ifThenElse rfl rfl (ht.relatedRec hD hw.2.1 (by lcv_close) (by cs_close) ha).1
            (ih hw.2.2 (by lcv_close) (BC.Value.WellFormedCS.ifThenElse_iff.mp hcs).2 hc)
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hwf hcs hbc ⊢
          obtain ⟨a, c, ho, ha, hc⟩ := bcConditionalEnd_inv hbc
          rw [ho]
          have hw := BC.Value.WellFormedL.ifThenElse_iff.mp hwf
          exact .ifThenElse rfl rfl
            (ih hw.2.1 (by lcv_close) (BC.Value.WellFormedCS.ifThenElse_iff.mp hcs).1 ha)
            (ht.relatedRec hD hw.2.2 (by lcv_close) (by cs_close) hc).1
  | lit hsource hout =>
      rename_i q l
      subst_vars
      have hexpected : BC.Value.EndLifetimes D Δ.toBC Ξ
          (Value.lit q l).toBC (Value.lit q l).toBC := by
        cases q with
        | none =>
            simp only [Value.toBC]
            exact .lit rfl rfl
        | some tag =>
            obtain ⟨s, vis⟩ := tag
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact .lit rfl rfl
            | true =>
                simp only [Value.toBC]
                exact .symbolic rfl rfl
      exact (hexpected.relatedRec hD hwf (by lcv_close) (by cs_close) hbc).1
  | var hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using
        ((BC.Value.EndLifetimes.var rfl rfl).relatedRec hD (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf) (by lcv_close) (by cs_close) hbc).1
  | tuple hsource hout hlen hends ih =>
      rename_i source ended
      subst_vars
      cases hbc with
      | tuple hsourceBC houtBC hlenBC hendsBC =>
        simp only [Value.toBC] at hsourceBC
        injection hsourceBC
        subst_vars
        exact .tuple (τs := ended.map Value.toBC)
          (by simp only [Value.toBC]) rfl
          (by
            simpa using hlen.symm.trans (by simpa using hlenBC))
          (fun i hi => by
            have hiEnded : i < ended.length := by simpa using hi
            have hiSource : i < source.length := by omega
            have hb := hendsBC i (by simpa using hiSource)
            rw [List.getElem_map] at hb
            simpa only [List.getElem_map] using ih i hiSource
              (BC.Value.WellFormedL.tuple_iff.mp
                (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)
                source[i].toBC
                (List.mem_map.mpr
                  ⟨source[i], List.getElem_mem hiSource, rfl⟩)) (by lcv_close)
              (BC.Value.WellFormedCS.tuple_iff.mp (by simpa only [Value.toBC] using hcs)
                source[i].toBC (List.mem_map.mpr ⟨source[i], List.getElem_mem hiSource, rfl⟩)) hb)
      | _ => simp_all [Value.toBC]
  | mutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
      have hlatest := latestFuture.endLifetimes hf hlen hs
      /- EndValue-MutLoan preserves the visibility flag, so the source and the ended
         value take the same `toBC` ML equation; the two equations give different BC
         images, so the flag has to be split on. -/
      cases vis with
      | false =>
          simp only [Value.toBC] at hbc ⊢
          exact (hlatest.relatedRec hD (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf) (by lcv_close) (by cs_close) hbc).1
      | true =>
          simp only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] at hbc
          obtain ⟨τ_inner, houtBC, hinner⟩ := hbc.mutLoan_inv
          rw [houtBC]
          exact .mutLoan (by simp only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt]) rfl
            (BC.LftLe.toEnded _)
            (hlatest.relatedRec hD (BC.Value.WellFormedL.mutLoan_iff.mp
                (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close) (by cs_close) hinner).1
  | mutBorrow hsource hout _ hp hc ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormedL.mutBorrow_iff.mp
        (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)
      have hcsb := BC.Value.WellFormedCS.mutBorrow_iff.mp
        (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.relatedRec hD hwfb.2.1 (by lcv_close) (by cs_close) hp).1
        (hpBC.wf_fwd hD (hwfb.2.1.toWF (by lcv_close) hcsb.1))
        (ih hwfb.2.2 (by lcv_close) hcsb.2 hcBC).of_empty_alpha
  | deadMutBorrow hsource hout hp₀ hp hc₀ hc =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormedL.mutBorrow_iff.mp
        (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)
      have hcsb := BC.Value.WellFormedCS.mutBorrow_iff.mp
        (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.relatedRec hD hwfb.2.1 (by lcv_close) (by cs_close) hp).1
        (hpBC.wf_fwd hD (hwfb.2.1.toWF (by lcv_close) hcsb.1))
        (hc.relatedRec hD hwfb.2.2 (by lcv_close) (by cs_close) hcBC).1.of_empty_alpha
  | cyclicMutLoan hsource hout hf hlen hs =>
      subst_vars
      have hlatest := latestFuture.endLifetimes hf hlen hs
      /- Exactly as for `mutLoan`: `EndValue-CyclicMutLoan` preserves the
         visibility flag, and the two `ToBc` rules give different BC images. -/
      rename_i vis _ _ _ _ _ _ _
      cases vis with
      | false =>
          simp only [Value.toBC] at hbc ⊢
          exact (hlatest.relatedRec hD (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf) (by lcv_close) (by cs_close) hbc).1
      | true =>
          simp only [Value.toBC] at hbc
          obtain ⟨τ_inner, houtBC, hinner⟩ := hbc.mutLoan_inv
          rw [houtBC]
          exact .mutLoan (by simp only [Value.toBC]) rfl
            (BC.LftLe.toEnded _)
            (hlatest.relatedRec hD (BC.Value.WellFormedL.mutLoan_iff.mp
                (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close) (by cs_close) hinner).1
  | cyclicMutBorrow hsource hout hp₀ hp hc₀ hc hinner ih =>
      subst_vars
      /- A cyclic mutable borrow converts like a dead one: BC never sees the
         retained value, so the inner IH is unused. -/
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormedL.mutBorrow_iff.mp
        (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)
      have hcsb := BC.Value.WellFormedCS.mutBorrow_iff.mp
        (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.relatedRec hD hwfb.2.1 (by lcv_close) (by cs_close) hp).1
        (hpBC.wf_fwd hD (hwfb.2.1.toWF (by lcv_close) hcsb.1))
        (hc.relatedRec hD hwfb.2.2 (by lcv_close) (by cs_close) hcBC).1.of_empty_alpha
  | virtualMutLoan hsource hout hinner hf hlen hs ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      have hlatest := latestFuture.endLifetimes hf hlen hs
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := BC.Value.EndLifetimes.mutLoan_inv (α := some _) hbc
      rw [houtBC]
      exact .mutLoan (α := some _) (by simp only [Value.toBC]; rfl) rfl
        (BC.LftLe.toEnded _)
        (hlatest.relatedRec hD (BC.Value.WellFormedL.mutLoan_iff.mp
            (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close) (by cs_close) hinnerBC).1
  | resLoan hsource hout hp hc hf hlen hs ih =>
      subst_vars
      rename_i v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ'_p τ_f τ'_f τs τs'
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hwf hbc ⊢
              exact (hlatest.relatedRec hD hwf (by lcv_close) (by cs_close) hbc).1
          | true =>
              simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff] at hwf
              simp only [Value.toBC] at hbc ⊢
              obtain ⟨τ_inner, ho, hi⟩ := hbc.mutLoan_inv
              rw [ho]
              exact .mutLoan rfl rfl (BC.LftLe.toEnded _) (hlatest.relatedRec hD hwf (by lcv_close) (by cs_close) hi).1
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.resLoan_iff] at hwf
          simp only [Value.toBC, BC.Value.WellFormedCS.resLoan_iff] at hcs
          simp only [Value.toBC] at hbc ⊢
          obtain ⟨ep, ec, ef, ho, hep, hec, hef⟩ := reservedLoan_end_inv hbc
          rw [ho]
          exact .resLoan rfl rfl (BC.LftLe.fromEnded _) (BC.LftLe.toEnded _)
            (hep.relatedRec hD hwf.2.2.1 (by lcv_close) (by cs_close) hp).1
            (hep.wf_fwd hD (hwf.2.2.1.toWF (by lcv_close) hcs.1))
            (ih hwf.2.2.2.1 (by lcv_close) hcs.2.1 hec).of_empty_alpha
            (hlatest.relatedRec hD hwf.2.2.2.2 (by lcv_close) (by cs_close) hef).1
  | resBorrow hsource hout hp hlen hs hf₀ hf =>
      subst_vars
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      cases res with
      | false =>
          simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff] at hwf
          simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff] at hcs
          simp only [Value.toBC] at hbc ⊢
          obtain ⟨ep, ec, ho, hep, hec⟩ := hbc.mutBorrow_inv
          rw [ho]
          exact .mutBorrow rfl rfl (BC.LftLe.fromEnded _)
            (hep.relatedRec hD hwf.2.1 (by lcv_close) (by cs_close) hf).1
            (hep.wf_fwd hD (hwf.2.1.toWF (by lcv_close) hcs.1))
            ((latestFuture.endLifetimes hp hlen hs).relatedRec hD hwf.2.2 (by lcv_close) (by cs_close) hec).1.of_empty_alpha
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.resBorrow_iff] at hwf
          simp only [Value.toBC, BC.Value.WellFormedCS.resBorrow_iff] at hcs
          simp only [Value.toBC] at hbc ⊢
          obtain ⟨ep, ef, ho, hep, hef⟩ := reservedBorrow_end_inv (α := some _) hbc
          rw [ho]
          exact .resBorrow (α := some _) rfl rfl (BC.LftLe.toEnded _) (BC.LftLe.fromEnded _)
            ((latestFuture.endLifetimes hp hlen hs).relatedRec hD hwf.2.1 (by lcv_close) (by cs_close) hep).1.of_empty_alpha
            (hef.relatedRec hD hwf.2.2 (by lcv_close) (by cs_close) hf).1
            (hef.wf_fwd hD (hwf.2.2.toWF (by lcv_close) hcs.2))
  | activatedResLoan hsource hout hp hc hf hi ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.WellFormedL.resLoan_iff] at hwf
      simp only [Value.toBC, BC.Value.WellFormedCS.resLoan_iff] at hcs
      simp only [Value.toBC] at hbc ⊢
      obtain ⟨ep, ec, ef, ho, hep, hec, hef⟩ := reservedLoan_end_inv hbc
      rw [ho]
      exact .resLoan rfl rfl (BC.LftLe.fromEnded _) (BC.LftLe.toEnded _)
        (hep.relatedRec hD hwf.2.2.1 (by lcv_close) (by cs_close) hp).1
        (hep.wf_fwd hD (hwf.2.2.1.toWF (by lcv_close) hcs.1))
        (hc.relatedRec hD hwf.2.2.2.1 (by lcv_close) (by cs_close) hec).1.of_empty_alpha
        (hf.relatedRec hD hwf.2.2.2.2 (by lcv_close) (by cs_close) hef).1
  | activatedResBorrow hsource hout hp hf hi ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.WellFormedL.resBorrow_iff] at hwf
      simp only [Value.toBC, BC.Value.WellFormedCS.resBorrow_iff] at hcs
      simp only [Value.toBC] at hbc ⊢
      obtain ⟨ep, ef, ho, hep, hef⟩ := reservedBorrow_end_inv hbc
      rw [ho]
      exact .resBorrow rfl rfl (BC.LftLe.toEnded _) (BC.LftLe.fromEnded _)
        (hp.relatedRec hD hwf.2.1 (by lcv_close) (by cs_close) hep).1.of_empty_alpha
        (hef.relatedRec hD hwf.2.2 (by lcv_close) (by cs_close) hf).1
        (hef.wf_fwd hD (hwf.2.2.toWF (by lcv_close) hcs.2))
  | cyclicResLoan hsource hout hf hlen hs hc ih =>
      subst_vars
      rename_i v_c v'_c vis ℓ _ β₀ β τ_f τ'_f τs τs'
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | false =>
          simp only [Value.toBC] at hwf hbc ⊢
          exact (hlatest.relatedRec hD hwf (by lcv_close) (by cs_close) hbc).1
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff] at hwf
          simp only [Value.toBC] at hbc ⊢
          obtain ⟨τ_inner, ho, hi⟩ := BC.Value.EndLifetimes.mutLoan_inv (α := some _) hbc
          rw [ho]
          exact .mutLoan (α := some _) rfl rfl (BC.LftLe.toEnded _) (hlatest.relatedRec hD hwf (by lcv_close) (by cs_close) hi).1
  | cyclicResBorrow hsource hout hp hlen hs _ hf =>
      subst_vars
      simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff] at hwf
      simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff] at hcs
      simp only [Value.toBC] at hbc ⊢
      obtain ⟨ef, ep, ho, hef, hep⟩ := hbc.mutBorrow_inv
      rw [ho]
      exact .mutBorrow rfl rfl (BC.LftLe.fromEnded _)
        (hef.relatedRec hD hwf.2.1 (by lcv_close) (by cs_close) hf).1
        (hef.wf_fwd hD (hwf.2.1.toWF (by lcv_close) hcs.1))
        ((latestFuture.endLifetimes hp hlen hs).relatedRec hD hwf.2.2 (by lcv_close) (by cs_close) hep).1.of_empty_alpha
  | fakeMutLoan hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.mutLoan_inv
      rw [houtBC]
      exact .mutLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded _)
        (ih (BC.Value.WellFormedL.mutLoan_iff.mp
          (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close)
          (BC.Value.WellFormedCS.mutLoan_iff.mp (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs)) hinnerBC)
  | shrLoan hsource hout hinner ih =>
      subst_vars
      rename_i vis ℓ α
      /- EndValue-SharedLoan preserves the visibility flag, so the source and the
         ended value take the same ToBc rule; as for a mutable loan, the two
         rules give different BC images, so the flag has to be split on. -/
      cases vis with
      | false =>
          simp only [Value.toBC] at hbc ⊢
          exact ih (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf) (by lcv_close)
            (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs) hbc
      | true =>
          simp only [Value.toBC] at hbc
          obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrLoan_inv
          rw [houtBC]
          exact .shrLoan (by simp only [Value.toBC]) rfl
            (BC.LftLe.toEnded _)
            ((ih (BC.Value.WellFormedL.shrLoan_iff.mp
              (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close)
              (BC.Value.WellFormedCS.shrLoan_iff.mp (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs))
              hinnerBC).of_empty_alpha)
  | shrBorrow hsource hout h₀ hb =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hb.relatedRec hD (BC.Value.WellFormedL.shrBorrow_iff.mp
            (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close) (by cs_close) hinnerBC).2.2.1
  | deadShrBorrow hsource hout hb₀ hb =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hb.relatedRec hD (BC.Value.WellFormedL.shrBorrow_iff.mp
            (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close) (by cs_close) hinnerBC).2.2.1
  | box hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      cases hbc with
      | box hsourceBC houtBC hinnerBC =>
        injection hsourceBC
        subst_vars
        exact .box (by simp only [Value.toBC]) rfl
          (ih (BC.Value.WellFormedL.box_iff.mp
            (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)) (by lcv_close)
            (BC.Value.WellFormedCS.box_iff.mp (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs)) hinnerBC)
      | lit hsource _ => cases hsource
      | var hsource _ => cases hsource
      | tuple hsource _ _ _ => cases hsource
      | mutBorrowDead hsource _ _ _ _ => cases hsource
      | mutBorrowLive hsource _ _ _ _ => cases hsource
      | shrBorrowDead hsource _ _ _ => cases hsource
      | shrBorrowLive hsource _ _ _ => cases hsource
      | mutLoanDead hsource _ _ _ => cases hsource
      | mutLoanLive hsource _ _ _ => cases hsource
      | shrLoanDead hsource _ _ _ => cases hsource
      | shrLoanLive hsource _ _ _ => cases hsource
      | resLoan hsource | resBorrow hsource => cases hsource
      | symbolic hsource | ifThenElse hsource => cases hsource
      | adt hsource _ _ _ => cases hsource
      | cons hsource _ _ _ _ _ => cases hsource
      | bot hsource _ => cases hsource
      | fnPtr hsource _ _ _ _ => cases hsource
  | adt hsource hout hlenα hαs hlenτ hendsτ hlenυ hendsυ ih =>
      subst_vars
      simp only [Value.toBC, coeLft_eq_map] at hwf hl hcs hbc ⊢
      refine ((BC.Value.EndLifetimes.adt rfl rfl ?_ ?_ hlenτ hendsτ).relatedRec hD hwf hl hcs hbc).1
      · exact hlenα
      · intro i hi
        exact hαs i hi
  | cons hsource hout hlenτ hcompτ hwρ hlenυ hendsυ ih =>
      rename_i T n τs ρs υs υs'
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨σs, ws, rfl, hlenBC, hlenυBC, hcompBC, hendsυBC⟩ := hbc.cons_inv
      refine .cons (τs := ρs) (υs := υs'.map Value.toBC)
        (by simp only [Value.toBC]) rfl (hlenτ.symm.trans hlenBC)
        (fun j hj => (hcompτ j (by omega)).symm.trans (hcompBC j (by omega)))
        (BC.Value.EndLifetimes.cons_annot_wf hbc)
        (by simp only [List.length_map] at hlenυBC ⊢; omega) ?_
      intro k hk
      simp only [List.length_map] at hk
      have hkυ : k < υs.length := by omega
      have hb := hendsυBC k (by simpa only [List.length_map] using hkυ)
      rw [List.getElem_map] at hb
      simpa only [List.getElem_map] using ih k hkυ
        ((BC.Value.WellFormedL.cons_iff.mp
          (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf)).2.2
          υs[k].toBC
          (List.mem_map.mpr ⟨υs[k], List.getElem_mem hkυ, rfl⟩)) (by lcv_close)
        ((BC.Value.WellFormedCS.cons_iff.mp (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hcs)).2
          υs[k].toBC (List.mem_map.mpr ⟨υs[k], List.getElem_mem hkυ, rfl⟩)) hb
  | fnPtr hsource hout _ _ hτ =>
      subst_vars
      simp only [Value.toBC] at hwf hl hcs hbc ⊢
      exact (hτ.relatedRec hD hwf hl hcs hbc).1
  | botNone hsource hout hc hwb =>
      subst_vars
      simp only [Value.toBC] at hbc
      simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using
        ((BC.Value.EndLifetimes.bot rfl rfl hc hwb).relatedRec hD
          (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf) (by lcv_close) (by cs_close) hbc).1
  | botSome hsource hout hinner hc hwb ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using
        ((BC.Value.EndLifetimes.bot rfl rfl hc hwb).relatedRec hD
          (by simpa only [Value.toBC, ← BC.LftVar.monadLift_eq_ofOpt] using hwf) (by lcv_close) (by cs_close) hbc).1

theorem BC.Value.existsEndLifetimes {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (Ξ : LftCtx) (τ : BC.Value) (hw : τ.WellFormed D Δ) : ∃ τ', τ.EndLifetimes D Δ Ξ τ' :=
  BC.Value.exists_endLifetimes hD Ξ τ hw

end BorrowCheck.LLBCA

end
