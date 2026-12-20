/-
  The LLBC images of an arbitrary LLBCα expansion (`Env.Expand`), and not only of the
  structural one (`Env.expandFn`, `BorrowCheck.LLBC.Proofs.Sim.Statement.SymbolicExpansion`).

  `Expand-FnPtr` only chooses its opening lifetimes fresh for the lifetimes of the type
  outside its layout annotations, so the BC types of an expansion only coincide with the
  structural ones up to their layout annotations (`BC.Ty.Expand.compat`). The weak
  invariants and the LLBC images only depend on layouts, hence are preserved by any
  expansion. Proof-only.
-/
module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.SymbolicExpansion
public import BorrowCheck.BC.Proofs.ExpandAnnotations
import all BorrowCheck.LLBCA.Proofs.RawRepresentation
import all BorrowCheck.LLBC.Proofs.Sim.Statement.SymbolicExpansion

@[expose] public section

namespace BorrowCheck.LLBCA.SymbolicExpansion

open private repr_futures repr_loan_compat repr_shrLoan_compat repr_bot_compat repr_adt_fold
  from BorrowCheck.LLBCA.Proofs.RawRepresentation
open private adt_weak_compat selected_inv child_size selected_child endpoint_not_selected
  from BorrowCheck.LLBC.Proofs.Sim.Statement.SymbolicExpansion

/-- A BC expansion of a well-formed type is compatible with it. -/
private theorem bc_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    {s : SymbolicId} {b : Bool} {τ τ' : BC.Ty} (h : BC.Ty.Expand s b τ τ')
    (hw : τ.WellFormed D δ) : BC.Compat D τ τ' :=
  (h.compat hD hw.toL (hw.closed _)).symm

/-- A BC expansion of a well-formed type is well formed. -/
private theorem bc_wf {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    {s : SymbolicId} {b : Bool} {τ τ' : BC.Ty} (h : BC.Ty.Expand s b τ τ')
    (hw : τ.WellFormed D δ) : τ'.WellFormed D δ :=
  h.wellFormed hD hw

/-- A BC expansion of an ADT type is an ADT type with as many arguments. -/
private theorem expand_adt_inv {s : SymbolicId} {b : Bool} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {θ : BC.Ty}
    (h : BC.Ty.Expand s b (.adt T (αs.map BC.LftVar.ofOpt) τs) θ) :
    ∃ (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
      θ = .adt T (αs'.map BC.LftVar.ofOpt) τs' ∧ αs'.length = αs.length ∧
        τs'.length = τs.length := by
  cases h with
  | @adt τ₀ τ₁ T₁ αs₁ τs₁ τs'₁ h h' hlen _ =>
      simp only [BC.Ty.adt.injEq] at h
      obtain ⟨rfl, hα, rfl⟩ := h
      subst h'
      refine ⟨αs₁, τs'₁, rfl, ?_, hlen.symm⟩
      simpa only [List.length_map] using (congrArg List.length hα).symm
  | lit h | var h | tuple h | mutBorrow h | shrBorrow h | resBorrow h | box h | cons h
  | mutLoan h | shrLoan h | resLoan h | bot h | fnPtr h | symbolic h | ifThenElseTrue h
  | ifThenElseFalse h | ifThenElseOther h | variants h => cases h

/-- Every element of a pointwise expansion is the expansion of an element. -/
private theorem values_expand_mem {s : SymbolicId} {b : Bool} {ts ts' : List BC.Ty}
    (h : BC.Tys.Expand s b ts ts') {t' : BC.Ty} (ht' : t' ∈ ts') :
    ∃ t ∈ ts, BC.Ty.Expand s b t t' := by
  induction h with
  | nil => simp at ht'
  | cons hx _ ih =>
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨_, List.mem_cons_self .., hx⟩
      · obtain ⟨t, ht, he⟩ := ih ht'
        exact ⟨t, List.mem_cons_of_mem _ ht, he⟩

/-- The future views of a loan after an arbitrary expansion. -/
private theorem futures_weak_compat_rel {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {s : SymbolicId} {b : Bool} {τ τ' : BC.Ty} {ts ts' : List BC.Ty}
    (hτ : BC.Ty.Expand s b τ τ') (hts : BC.Tys.Expand s b ts ts')
    (hw : τ.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) :
    (τ'.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts', t.WellFormed D Δ.toBC ∧ BC.Compat D τ' t) ∧
    BC.Compat D (latestFuture τ ts) (latestFuture τ' ts') := by
  have hc := bc_compat hD hτ hw.1
  refine repr_futures hD hc ?_ hw
  intro t' ht'
  obtain ⟨t, ht, he⟩ := values_expand_mem hts ht'
  exact hc.symm.trans ((hw.2 t ht).2.trans (bc_compat hD he (hw.2 t ht).1))

/-- **An arbitrary expansion preserves the weak local checks and the canonical BC
    view's compatibility** (`weak_compat` for the structural expansion). -/
theorem weak_compat_rel {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {s : SymbolicId} {b : Bool} {v v' : Value} (h : Value.Expand s b v v') :
    v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  induction h with
  | lit h h' =>
      subst h h'
      exact fun hw => ⟨hw, .refl⟩
  | var h h' _ ih =>
      subst h h'
      intro hw
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      obtain ⟨hnew, hcomp⟩ := ih hv
      simp only [Value.toBC]
      exact ⟨⟨τ, hl, ht, hcomp.symm.trans hc, hnew⟩, .refl⟩
  | @tuple v v' vs vs' h h' hlen _ ih =>
      subst h h'
      intro hw
      have hc : ∀ i (hi : i < vs.length), vs'[i].WeakWellFormed D Δ ∧
          BC.Compat D vs[i].toBC vs'[i].toBC := fun i hi =>
        ih i hi ((show Values.WeakWellFormed D Δ vs from hw).mem (List.getElem_mem hi))
      refine ⟨Values.WeakWellFormed.of_mem fun u hu => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact (hc i (by omega)).1
      · simp only [Value.toBC]
        refine .tuple rfl rfl (by simp [hlen]) fun i hi => ?_
        simpa only [List.getElem_map] using (hc i (by simpa using hi)).2
  | box h h' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hcomp⟩ := ih hw
      simp only [Value.toBC]
      exact ⟨hnew, .box rfl rfl hcomp⟩
  | @mutLoan v v' vis ℓ α₀ α τ_f τ'_f τ_s τ'_s h h' hf hs =>
      subst h h'
      intro hw
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat_rel hD hf hs hw
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simp only [Value.toBC]
          exact repr_loan_compat (α := some α) (β := some α) hcomp
  | @cyclicMutLoan v v' vis ℓ Α_c α τ_f τ'_f τ_s τ'_s h h' hf hs =>
      subst h h'
      intro hw
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat_rel hD hf hs hw
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat hcomp
  | mutBorrow h h' hp₀ hp' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hcomp⟩ := ih hw.2.1
      have hp := bc_compat hD hp' hw.2.2.1
      have hp0 := bc_compat hD hp₀ hw.2.2.2.2
      simp only [Value.toBC]
      exact ⟨⟨hcomp.symm.trans (hw.1.trans hp), hnew, bc_wf hD hp' hw.2.2.1,
        hp.symm.trans (hw.2.2.2.1.trans hp0), bc_wf hD hp₀ hw.2.2.2.2⟩,
        .mutBorrow rfl rfl hp hcomp⟩
  | @deadMutBorrowSome _ _ _ _ α _ _ _ _ _ _ _ _ h h' hp₀ hp' hc₀ hc' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hpc, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀, hct, hwv⟩ := hw
      have hp := bc_compat hD hp' hwp
      have hc := bc_compat hD hc' hwc
      have hp0 := bc_compat hD hp₀ hwp₀
      have hc0 := bc_compat hD hc₀ hwc₀
      obtain ⟨hnew, hchild⟩ := ih hwv
      have hcomp := BC.Compat.mutBorrow (D := D) (α := α) (β := α) rfl rfl hp hc
      simp only [Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), bc_wf hD hp' hwp, bc_wf hD hc' hwc,
        hp.symm.trans (hpp₀.trans hp0), bc_wf hD hp₀ hwp₀,
        hc0.symm.trans (hc₀c.trans hc), bc_wf hD hc₀ hwc₀,
        hchild.symm.trans (hct.trans hcomp), hnew⟩, hcomp⟩
  | deadMutBorrowNone h h' hp₀ hp' hc₀ hc' =>
      subst h h'
      intro hw
      obtain ⟨hpc, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀⟩ := hw
      have hp := bc_compat hD hp' hwp
      have hc := bc_compat hD hc' hwc
      have hp0 := bc_compat hD hp₀ hwp₀
      have hc0 := bc_compat hD hc₀ hwc₀
      simp only [Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), bc_wf hD hp' hwp, bc_wf hD hc' hwc,
        hp.symm.trans (hpp₀.trans hp0), bc_wf hD hp₀ hwp₀,
        hc0.symm.trans (hc₀c.trans hc), bc_wf hD hc₀ hwc₀⟩, .mutBorrow rfl rfl hp hc⟩
  | cyclicMutBorrow h h' hp₀ hp' hc₀ hc' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀⟩ := hw
      have hp := bc_compat hD hp' hwp
      have hc := bc_compat hD hc' hwc
      have hp0 := bc_compat hD hp₀ hwp₀
      have hc0 := bc_compat hD hc₀ hwc₀
      obtain ⟨hnew, hchild⟩ := ih hwv
      simp only [Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), hchild.symm.trans (hvc.trans hc), hnew,
        bc_wf hD hp' hwp, bc_wf hD hc' hwc, hp.symm.trans (hpp₀.trans hp0),
        bc_wf hD hp₀ hwp₀, hc0.symm.trans (hc₀c.trans hc), bc_wf hD hc₀ hwc₀⟩,
        .mutBorrow rfl rfl hp hc⟩
  | pinnedMutBorrow h h' hp₀' hp' hc' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp₀, hwp₀⟩ := hw
      have hp := bc_compat hD hp' hwp
      have hc := bc_compat hD hc' hwc
      have hp0 := bc_compat hD hp₀' hwp₀
      obtain ⟨hnew, hchild⟩ := ih hwv
      simp only [Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), hchild.symm.trans (hvc.trans hc), hnew,
        bc_wf hD hp' hwp, bc_wf hD hc' hwc, hp.symm.trans (hpp₀.trans hp0),
        bc_wf hD hp₀' hwp₀⟩, .mutBorrow rfl rfl hp hc⟩
  | @virtualMutLoan v v' α₀ α v_l v'_l τ_f τ'_f τ_s τ'_s h h' _ hf' hs ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hchild⟩ := ih hw.1
      have hc := bc_compat hD hf' hw.2.2.1
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat_rel hD hf' hs hw.2.2
      simp only [Value.toBC]
      exact ⟨⟨hnew, hchild.symm.trans (hw.2.1.trans hc), hfuture⟩,
        repr_loan_compat (α := some α) (β := some α) hcomp⟩
  | fakeMutLoan h h' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hcomp⟩ := ih hw
      simp only [Value.toBC]
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | @shrLoan v v' vis ℓ α v_l v'_l h h' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hcomp⟩ := ih hw
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_shrLoan_compat hcomp
  | shrBorrow h h' h₀' hτ' =>
      subst h h'
      intro hw
      have h₀ := bc_compat hD h₀' hw.2.1
      have hc := bc_compat hD hτ' hw.2.2
      simp only [Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc), bc_wf hD h₀' hw.2.1, bc_wf hD hτ' hw.2.2⟩,
        .shrBorrow rfl rfl hc⟩
  | @deadShrBorrowSome _ _ _ _ α _ _ _ _ h h' h₀' hτ' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hwτ, h₀c, hw₀, hct, hwv⟩ := hw
      have hc := bc_compat hD hτ' hwτ
      have h₀ := bc_compat hD h₀' hw₀
      obtain ⟨hnew, hchild⟩ := ih hwv
      have hcomp := BC.Compat.shrBorrow (D := D) (α := α) (β := α) rfl rfl hc
      simp only [Value.toBC]
      exact ⟨⟨bc_wf hD hτ' hwτ, h₀.symm.trans (h₀c.trans hc), bc_wf hD h₀' hw₀,
        hchild.symm.trans (hct.trans hcomp), hnew⟩, hcomp⟩
  | deadShrBorrowNone h h' h₀' hτ' =>
      subst h h'
      intro hw
      obtain ⟨hwτ, h₀c, hw₀⟩ := hw
      have hc := bc_compat hD hτ' hwτ
      have h₀ := bc_compat hD h₀' hw₀
      simp only [Value.toBC]
      exact ⟨⟨bc_wf hD hτ' hwτ, h₀.symm.trans (h₀c.trans hc), bc_wf hD h₀' hw₀⟩,
        .shrBorrow rfl rfl hc⟩
  | @resLoan v v' res vis ℓ α₀ β₀ α β τ_p τ'_p τ_f τ'_f v_c v'_c τ_s τ'_s h h' hp' _ hf' hs
      ih =>
      subst h h'
      intro hw
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
      have hp := bc_compat hD hp' hwp
      have hf := bc_compat hD hf' hwf
      obtain ⟨hcurrent, hchild⟩ := ih hc
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat_rel hD hf' hs ⟨hwf, hts⟩
      have hnew : (Value.resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τ'_s).WeakWellFormed D Δ :=
        ⟨hcurrent, hchild.symm.trans (hcp.trans hp), hp.symm.trans (hpf.trans hf),
          bc_wf hD hp' hwp, hfuture⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hcomp.toShape
          | true => simpa only [Value.toBC, BC.Ty.shape] using hcomp.toShape
      | true => simpa only [Value.toBC, BC.Ty.shape] using hchild.toShape
  | @resBorrow v v' res ℓ α₀ α β₀ β τ_p τ'_p τ_f_0 τ'_f_0 τ_f τ'_f τ_s τ'_s h h' hp' hs hf₀'
      hf' =>
      subst h h'
      intro hw
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hpf, hwp, hwf, hfpin, hwfpin, hts⟩ := hw
      have hf := bc_compat hD hf' hwf
      have hf₀ := bc_compat hD hf₀' hwfpin
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat_rel hD hp' hs ⟨hwp, hts⟩
      have hp := bc_compat hD hp' hwp
      have hnew : (Value.resBorrow res ℓ α₀ α τ'_p τ'_s β₀ β τ'_f_0 τ'_f).WeakWellFormed
          D Δ :=
        ⟨hp.symm.trans (hpf.trans hf), hcurrent.1, bc_wf hD hf' hwf,
          hf.symm.trans (hfpin.trans hf₀), bc_wf hD hf₀' hwfpin, hcurrent.2⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      cases res with
      | false =>
          simp only [Value.toBC, BC.Ty.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
      | true =>
          simp only [Value.toBC, BC.Ty.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
  | @activatedResLoan v v' α β τ_p τ'_p τ_c τ'_c τ_f τ'_f v_c v'_c h h' hp' hc' hf' _ ih =>
      subst h h'
      intro hw
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hpc₀, hpf₀, hwp₀, hwc₀, hwf₀, hα₀, hβ₀⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw.1
      have hp := bc_compat hD hp' hwp₀
      have hc := bc_compat hD hc' hwc₀
      have hf := bc_compat hD hf' hwf₀
      obtain ⟨hcurrent, hchild⟩ := ih hw.2.1
      have hnewBC : (BC.Ty.resLoan α τ'_p τ'_c β τ'_f).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.resLoan_iff.mpr
          ⟨hp.symm.trans (hpc₀.trans hc), hp.symm.trans (hpf₀.trans hf),
            bc_wf hD hp' hwp₀, bc_wf hD hc' hwc₀, bc_wf hD hf' hwf₀, hα₀, hβ₀⟩
      have hnew : (Value.activatedResLoan α τ'_p τ'_c β τ'_f v'_c).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (repr_loan_compat hf))⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      simpa only [Value.toBC, BC.Ty.shape] using hc.toShape
  | @activatedResBorrow v v' α β τ_p τ'_p τ_f τ'_f v_c v'_c h h' hp' hf' _ ih =>
      subst h h'
      intro hw
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hpf₀, hwp₀, hwf₀, hα₀, hβ₀⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw.1
      have hp := bc_compat hD hp' hwp₀
      have hf := bc_compat hD hf' hwf₀
      obtain ⟨hcurrent, hchild⟩ := ih hw.2.1
      have hnewBC : (BC.Ty.resBorrow α τ'_p β τ'_f).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.resBorrow_iff.mpr
          ⟨hp.symm.trans (hpf₀.trans hf), bc_wf hD hp' hwp₀, bc_wf hD hf' hwf₀, hα₀, hβ₀⟩
      have hnew : (Value.activatedResBorrow α τ'_p β τ'_f v'_c).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (.mutBorrow rfl rfl hf hp))⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      simp only [Value.toBC, BC.Ty.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape hp.toShape
  | @cyclicResLoan v v' vis ℓ Α_c β₀ β τ_f τ'_f τ_s τ'_s v_c v'_c h h' hf' hs _ ih =>
      subst h h'
      intro hw
      obtain ⟨hcurrent, hchild⟩ := ih hw.1
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat_rel hD hf' hs hw.2
      refine ⟨⟨hcurrent, hfuture⟩, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simp only [Value.toBC]
          exact repr_loan_compat (α := some β) (β := some β) hcomp
  | cyclicResBorrow h h' hf₀' hf' hp' hs =>
      subst h h'
      intro hw
      have hf := bc_compat hD hf' hw.2.1
      have hf₀ := bc_compat hD hf₀' hw.2.2.2.1
      have hp := bc_compat hD hp' hw.2.2.2.2.1
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat_rel hD hp' hs hw.2.2.2.2
      simp only [Value.toBC]
      exact ⟨⟨hf.symm.trans (hw.1.trans hp), bc_wf hD hf' hw.2.1,
        hf.symm.trans (hw.2.2.1.trans hf₀), bc_wf hD hf₀' hw.2.2.2.1, hcurrent⟩,
        .mutBorrow rfl rfl hf hcomp⟩
  | @adtCons v v' T n αs τs vs vs' ηs ζ φ h h' hlen _ ih =>
      subst h h'
      intro hw
      have hc : ∀ i (hi : i < vs.length), vs'[i].WeakWellFormed D Δ ∧
          BC.Compat D vs[i].toBC vs'[i].toBC := fun i hi => ih i hi (hw.2.1.mem (List.getElem_mem hi))
      have hnew : Values.WeakWellFormed D Δ vs' :=
        Values.WeakWellFormed.of_mem fun u hu => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact (hc i (by omega)).1
      have hcomp : List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (vs'.map Value.toBC) := by
        refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h₁ h₂ => ?_⟩
        simpa only [List.get_eq_getElem, List.getElem_map] using (hc i (by simpa using h₁)).2
      exact adt_weak_compat hD hw rfl (fun _ _ _ _ he => by
        have hnone := hw.1.choose_spec.2.1.mp rfl
        rw [hnone] at he
        cases he) rfl (fun _ _ => .refl) hnew hcomp hw.2.2
  | @adt v v' T n αs αs' τs τs' vs vs' ηs ζ φ h h' hαs hτs hlen _ ih =>
      subst h h'
      intro hw
      have hc : ∀ i (hi : i < vs.length), vs'[i].WeakWellFormed D Δ ∧
          BC.Compat D vs[i].toBC vs'[i].toBC := fun i hi => ih i hi (hw.2.1.mem (List.getElem_mem hi))
      have hnew : Values.WeakWellFormed D Δ vs' :=
        Values.WeakWellFormed.of_mem fun u hu => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact (hc i (by omega)).1
      have hcomp : List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (vs'.map Value.toBC) := by
        refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h₁ h₂ => ?_⟩
        simpa only [List.get_eq_getElem, List.getElem_map] using (hc i (by simpa using h₁)).2
      obtain ⟨hτlen, hτget⟩ := List.forall₂_iff_get.mp hτs
      refine adt_weak_compat hD hw ?_ ?_ hτlen ?_ hnew hcomp ?_
      · cases hαs with
        | none => rfl
        | some hh => simp only [Option.map_some, hh.1]
      · intro Td hTd as θ he
        cases hαs with
        | none => cases he
        | @some h₀ h₁ hh =>
            cases he
            obtain ⟨as₀, θ₀⟩ := h₀
            obtain ⟨hfst, hexp⟩ := hh
            simp only at hfst hexp
            subst hfst
            obtain ⟨Td', hd', -, hα, -⟩ := hw.1
            cases hTd.unique hd'
            obtain ⟨-, ⟨αs₀, τs₀, rfl, h₁, h₂⟩, hwθ, hcθ⟩ := hα _ θ₀ rfl
            obtain ⟨αs₁, τs₁, rfl, hl₁, hl₂⟩ := expand_adt_inv hexp
            refine ⟨⟨αs₁, τs₁, rfl, hl₁.trans h₁, hl₂.trans h₂⟩, bc_wf hD hexp hwθ, ?_⟩
            refine (bc_compat hD hexp hwθ).symm.trans (hcθ.trans ?_)
            exact .adt rfl rfl rfl hτlen fun j hj =>
              bc_compat hD (hτget j hj (by omega)) (hw.2.2 _ (List.getElem_mem hj))
      · intro i hi
        exact bc_compat hD (hτget i hi (by omega)) (hw.2.2 _ (List.getElem_mem hi))
      · intro τ' hτ'
        obtain ⟨τ, hτ, he⟩ := values_expand_mem hτs hτ'
        exact bc_wf hD he (hw.2.2 τ hτ)
  | @variants v v' T n τs vs vs' V V' h h' hlen _ hVV hnoneV hlensV hexpV ih =>
      subst h h'
      intro hw
      have hsrcL : (BC.Ty.variants T τs (V.set n (some (vs.map Value.toBC)))).WellFormedL D
          Δ.toBC := by simpa only [Value.toBC] using hw.toBC
      have hc : ∀ i (hi : i < vs.length), vs'[i].WeakWellFormed D Δ ∧
          BC.Compat D vs[i].toBC vs'[i].toBC := fun i hi => ih i hi (hw.2.2.mem
              (List.getElem_mem hi))
      obtain ⟨hnone, ⟨Td, hd, hn, hVw, hf⟩, -⟩ := hw
      obtain ⟨-, ⟨Td', hd', -, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVw.toL
      obtain rfl := hd.unique hd'
      rw [List.length_set] at hVlen
      have hnV : n < V.length := hVlen ▸ hn
      have hnV' : n < V'.length := hVV ▸ hnV
      have hset : ∀ m μs, BC.Variants.lookup V m = some μs →
          BC.Variants.lookup (V.set n (some (Td.fieldTypes n Td.emptyLftArgs τs))) m =
            some μs := by
        intro m μs hm
        have hmn : m ≠ n := by
          rintro rfl
          rw [hnone] at hm
          cases hm
        rw [BC.Variants.lookup_set_ne hmn]
        exact hm
      have hV' := BC.Ty.WellFormed.variants_retarget_set hD hVw hd hn rfl (fun _ _ => .refl) hVV
        hlensV
        (fun m μs μs' hm l hl hl' => bc_compat hD (hexpV m μs μs' hm l hl hl')
          (hVw.variants_inv.2 m μs (hset m μs hm.1) l hl))
        (fun m μs' hm => absurd ((hnoneV m).mp hm.1) (by simp [hm.2]))
        (fun m μs' hm => absurd ((hnoneV m).mp hm.1) (by simp [hm.2]))
      have hnew : Values.WeakWellFormed D Δ vs' :=
        Values.WeakWellFormed.of_mem fun u hu => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact (hc i (by omega)).1
      refine ⟨⟨(hnoneV n).mp hnone, ⟨Td, hd, hn, hV', fun τf he => ?_⟩, hnew⟩, ?_⟩
      · obtain ⟨hl, hfc⟩ := hf τf he
        refine ⟨by omega, fun k hk hk' => ?_⟩
        have hk₀ : k < vs.length := by omega
        exact (hc k hk₀).2.symm.trans (hfc k hk₀ hk')
      · simp only [Value.toBC]
        refine (BC.Compat.variants_of_fields hsrcL (by simp [hVV]) (fun m υs hm => ?_)).symm
        by_cases hmn : m = n
        · subst hmn
          rw [BC.Variants.lookup_set_self hnV'] at hm
          cases hm
          refine ⟨vs.map Value.toBC, BC.Variants.lookup_set_self hnV, by simp [hlen], ?_⟩
          intro k hk hk'
          have hk₀ : k < vs.length := by simpa using hk'
          simpa only [List.getElem_map] using (hc k hk₀).2.symm
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          obtain ⟨υs₀, h₀⟩ : ∃ υs₀, BC.Variants.lookup V m = some υs₀ := by
            cases h₀ : BC.Variants.lookup V m with
            | none =>
                rw [(hnoneV m).mp h₀] at hm
                cases hm
            | some υs₀ => exact ⟨υs₀, rfl⟩
          have hl := hlensV m υs₀ υs ⟨h₀, hm⟩
          refine ⟨υs₀, by rw [BC.Variants.lookup_set_ne hmn]; exact h₀, hl.symm, ?_⟩
          intro k hk hk'
          exact (bc_compat hD (hexpV m υs₀ υs ⟨h₀, hm⟩ k hk' hk)
            (hVw.variants_inv.2 m υs₀ (hset m υs₀ h₀) k hk')).symm
  | botNone h h' =>
      subst h h'
      exact fun hw => ⟨hw, .refl⟩
  | botSome h h' _ ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hchild⟩ := ih hw.2.1
      simp only [Value.toBC]
      exact ⟨⟨hchild.symm.trans hw.1, hnew, hw.2.2⟩, .refl⟩
  | fnPtr h h' hfn' hfn₀' =>
      subst h h'
      intro hw
      obtain ⟨hwτs, hwτ, f_d, hf, ⟨n, κs, hcs⟩, hlτ, hc₀, hw₀⟩ := hw
      have hc := bc_compat hD hfn' hwτ
      have hc0 := bc_compat hD hfn₀' hw₀
      simp only [Value.toBC]
      exact ⟨⟨hwτs, bc_wf hD hfn' hwτ, f_d, hf, ⟨n, κs, hcs.1, hcs.2.trans hc⟩, hlτ,
        hc0.symm.trans (hc₀.trans hc), bc_wf hD hfn₀' hw₀⟩, hc⟩
  | @ifThenElseSame v v' bit v₀ τ_i_0 τ h _ ih =>
      subst h
      intro hw
      obtain ⟨hnew, hchild⟩ := ih hw.1
      have hview : BC.Compat D (Value.ifThenElse s bit v₀ τ_i_0 τ).toBC v₀.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hw.2.2.1.symm (.refl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl) hw.2.2.1.symm
      exact ⟨hnew, hview.trans hchild⟩
  | @ifThenElseOther v v' s' bit v₀ v'₀ τ_i_0 τ'_i_0 τ τ' h hs h' _ hi' hτ' ih =>
      subst h h'
      intro hw
      obtain ⟨hnew, hchild⟩ := ih hw.1
      have hc := bc_compat hD hτ' hw.2.1
      have hi := bc_compat hD hi' hw.2.2.2.2
      have hview : BC.Compat D (Value.ifThenElse s' bit v₀ τ_i_0 τ).toBC v₀.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hw.2.2.1.symm (.refl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl) hw.2.2.1.symm
      have hnewView : (Value.ifThenElse s' bit v'₀ τ'_i_0 τ').WeakWellFormed D Δ :=
        ⟨hnew, bc_wf hD hτ' hw.2.1, hchild.symm.trans (hw.2.2.1.trans hc),
          hi.symm.trans (hw.2.2.2.1.trans hc), bc_wf hD hi' hw.2.2.2.2⟩
      have hout : BC.Compat D (Value.ifThenElse s' bit v'₀ τ'_i_0 τ').toBC v'₀.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hnewView.2.2.1.symm (.refl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl) hnewView.2.2.1.symm
      exact ⟨hnewView, hview.trans (hchild.trans hout.symm)⟩

/-- An arbitrary expansion keeps the instantiated layout (`metadata_layout` for the
    structural expansion). -/
theorem metadata_layout_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {τ τ' w : BC.Ty}
    {s : SymbolicId} {b : Bool} (hD : D.WellFormed) (hw : τ.WellFormedV D Δ.toBC)
    (hexp : BC.Ty.Expand s b τ τ') (h : BC.Compat D (τ.subst Δ.layoutSubst) w)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ'.subst Δ.layoutSubst) w :=
  (Call.compat_layout hD hw.toL.arityOk (bc_compat hD hexp hw.toWF)).symm.trans h

/-- **An arbitrary expansion retains the exact raw LLBC representation** (`toLLBC` for
    the structural expansion). -/
theorem toLLBC_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {s : SymbolicId} {b : Bool} {v v' : Value}
    (hD : D.WellFormed) (h : Value.Expand s b v v')
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∀ {w : LLBC.Value}, v.WeakWellFormed D Δ → ToLLBC D Δ v w → ToLLBC D Δ v' w := by
  induction h with
  | lit h h' =>
      subst h h'
      exact fun _ ht => ht
  | var h h' _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, hl, hτ, hc, hv⟩ := hw
      exact ih hv ht
  | @tuple v v' vs vs' h h' hlen _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨ws, rfl, hs⟩ := ht
      refine ⟨ws, rfl, List.forall₂_iff_get.mpr ⟨hlen.symm.trans hs.length_eq, fun i h₁ h₂ => ?_⟩⟩
      have hi : i < vs.length := by omega
      exact ih i hi ((show Values.WeakWellFormed D Δ vs from hw).mem (List.getElem_mem hi))
        (hs.get hi (by simpa [← hs.length_eq] using hi))
  | box h h' _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨id_box, w₀, rfl, ht⟩ := ht
      exact ⟨id_box, w₀, rfl, ih hw ht⟩
  | mutLoan h h' hf _ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, rfl, hc⟩ := ht
      exact ⟨τ, rfl, metadata_layout_rel hD hw.1.toV hf hc⟩
  | cyclicMutLoan h h' hf _ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, rfl, hc⟩ := ht
      exact ⟨τ, rfl, metadata_layout_rel hD hw.1.toV hf hc⟩
  | mutBorrow h h' _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨w_c, rfl, ht⟩ := ht
      exact ⟨w_c, rfl, ih hw.2.1 ht⟩
  | pinnedMutBorrow h h' _ _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨w_c, rfl, ht⟩ := ht
      exact ⟨w_c, rfl, ih hw.2.2.1 ht⟩
  | deadMutBorrowSome h h' _ _ _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.2.2.2.2.2.2.2.2 ht
  | @deadMutBorrowNone v v' α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c h h' _ hp _ hc =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, rfl, hcompat⟩ := ht
      have htype : (BC.Ty.mutBorrow α τ_p τ_c).WellFormedV D Δ.toBC :=
        BC.Ty.WellFormedV.mutBorrow_iff.mpr ⟨hw.1, hw.2.1.toV, hw.2.2.1.toV, by simp⟩
      exact ⟨τ, rfl, metadata_layout_rel hD htype (.mutBorrow rfl rfl hp hc) hcompat⟩
  | @cyclicMutBorrow v v' ℓ Α_c α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c v_c v'_c h h' _
      hp _ hc _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, w_c, rfl, hcompat, ht⟩ := ht
      have htype : (BC.Ty.mutBorrow α τ_p τ_c).WellFormedV D Δ.toBC :=
        BC.Ty.WellFormedV.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.2.1.toV, hw.2.2.2.2.1.toV, by simp⟩
      exact ⟨τ, w_c, rfl, metadata_layout_rel hD htype (.mutBorrow rfl rfl hp hc) hcompat,
        ih hw.2.2.1 ht⟩
  | virtualMutLoan h h' _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.1 ht
  | fakeMutLoan h h' _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw ht
  | shrLoan h h' _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨w₀, rfl, ht⟩ := ht
      exact ⟨w₀, rfl, ih hw ht⟩
  | shrBorrow h h' _ hτ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ', rfl, hc⟩ := ht
      exact ⟨τ', rfl, metadata_layout_rel hD hw.2.2.toV hτ hc⟩
  | deadShrBorrowSome h h' _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.2.2.2.2 ht
  | @deadShrBorrowNone v v' α τ₀ τ'₀ τ τ' h h' _ hτ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ'', rfl, hc⟩ := ht
      have htype : (BC.Ty.shrBorrow α τ).WellFormedV D Δ.toBC :=
        BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hw.1.toV, by simp⟩
      exact ⟨τ'', rfl, metadata_layout_rel hD htype (.shrBorrow rfl rfl hτ) hc⟩
  | resBorrow h h' hp _ _ _ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, rfl, hc⟩ := ht
      exact ⟨τ, rfl, metadata_layout_rel hD hw.2.1.toV hp hc⟩
  | activatedResBorrow h h' _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.2.1 ht
  | cyclicResBorrow h h' _ _ hp _ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, rfl, hc⟩ := ht
      exact ⟨τ, rfl, metadata_layout_rel hD hw.2.2.2.2.1.toV hp hc⟩
  | resLoan h h' _ _ hf _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, w_c, rfl, ht, hc⟩ := ht
      exact ⟨τ, w_c, rfl, ih hw.1 ht, metadata_layout_rel hD hw.2.2.2.2.1.toV hf hc⟩
  | activatedResLoan h h' _ _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.2.1 ht
  | cyclicResLoan h h' hf _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τ, w_c, rfl, ht, hc⟩ := ht
      exact ⟨τ, w_c, rfl, ih hw.1 ht, metadata_layout_rel hD hw.2.1.toV hf hc⟩
  | @adtCons v v' T n αs τs vs vs' ηs ζ φ h h' hlen _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τs', ws, rfl, hτ, hs⟩ := ht
      refine ⟨τs', ws, rfl, hτ,
        List.forall₂_iff_get.mpr ⟨hlen.symm.trans hs.length_eq, fun i h₁ h₂ => ?_⟩⟩
      have hi : i < vs.length := by omega
      exact ih i hi (hw.2.1.mem (List.getElem_mem hi))
        (hs.get hi (by simpa [← hs.length_eq] using hi))
  | @variants v v' T n τs vs vs' V V' h h' hlen _ _ _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τs', ws, rfl, hτ, hs⟩ := ht
      refine ⟨τs', ws, rfl, hτ,
        List.forall₂_iff_get.mpr ⟨hlen.symm.trans hs.length_eq, fun i h₁ h₂ => ?_⟩⟩
      have hi : i < vs.length := by omega
      exact ih i hi (hw.2.2.mem (List.getElem_mem hi))
        (hs.get hi (by simpa [← hs.length_eq] using hi))
  | @adt v v' T n αs αs' τs τs' vs vs' ηs ζ φ h h' hαs hτs hlen _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      obtain ⟨τs'', ws, rfl, hτ, hs⟩ := ht
      obtain ⟨hτlen, hτget⟩ := List.forall₂_iff_get.mp hτs
      refine ⟨τs'', ws, rfl,
        List.forall₂_iff_get.mpr ⟨hτlen.symm.trans hτ.length_eq, fun i h₁ h₂ => ?_⟩,
        List.forall₂_iff_get.mpr ⟨hlen.symm.trans hs.length_eq, fun i h₁ h₂ => ?_⟩⟩
      · have hi : i < τs.length := by omega
        exact metadata_layout_rel hD (hw.2.2 _ (List.getElem_mem hi)).toV
          (hτget i hi (by omega)) (hτ.get hi (by simpa [← hτ.length_eq] using hi))
      · have hi : i < vs.length := by omega
        exact ih i hi (hw.2.1.mem (List.getElem_mem hi))
          (hs.get hi (by simpa [← hs.length_eq] using hi))
  | botNone h h' =>
      subst h h'
      exact fun _ ht => ht
  | botSome h h' _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.2.1 ht
  | fnPtr h h' _ _ =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ht
  | ifThenElseSame h _ ih =>
      subst h
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht
      exact ih hw.1 ht
  | ifThenElseOther h _ h' _ _ _ ih =>
      subst h h'
      intro w hw ht
      rw [ToLLBC.cases_iff] at ht ⊢
      exact ih hw.1 ht

/-- An arbitrary expansion of an environment keeps its exact LLBC image
    (`envToLLBC` for the structural expansion). -/
theorem envToLLBC_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {s : SymbolicId} {b : Bool}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) (hexp : Env.Expand s b Ω Ω')
    (h : EnvToLLBC D Δ Ω Ω_l) (hΔc : Δ.TypesClosed := by types_closed) :
    EnvToLLBC D Δ Ω' Ω_l := by
  induction h generalizing Ω' with
  | empty he hl =>
      subst he
      obtain ⟨es', U'⟩ := Ω'
      simp only [Env.Expand] at hexp
      obtain ⟨hexp, -⟩ := hexp
      cases hexp
      exact .empty rfl hl
  | frame he hl h ih =>
      subst he
      obtain ⟨es', U'⟩ := Ω'
      simp only [Env.Expand, Env.pushFrame] at hexp
      obtain ⟨hexp, hU⟩ := hexp
      subst hU
      obtain ⟨e', es'', hx, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hexp
      rcases hx with ⟨-, rfl⟩ | ⟨binder, v, v', he, -, -⟩
      · exact .frame (Ω'_r := ⟨es'', _⟩) rfl hl (ih (fun p hp => hw p (by simpa [Env.bindings, Env.pushFrame]
          using hp)) ⟨hrest, rfl⟩)
      · cases he
  | @binding Ω_r Ω'_r Ω_l Ω'_l binder v w he hl hv h ih =>
      subst he
      obtain ⟨es', U'⟩ := Ω'
      simp only [Env.Expand] at hexp
      obtain ⟨hexp, hU⟩ := hexp
      subst hU
      obtain ⟨e', es'', hx, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hexp
      rcases hx with ⟨he, -⟩ | ⟨binder', v₁, v', he, rfl, hv'⟩
      · cases he
      · obtain ⟨rfl, rfl⟩ := EnvElem.binding.inj he
        have hwv : v.WeakWellFormed D Δ := hw (binder, v) (by simp [Env.bindings])
        exact .binding (Ω'_r := ⟨es'', _⟩) rfl hl (toLLBC_rel hD hv' (hΔc := hΔc) hwv hv)
          (ih (fun p hp => hw p (by simpa [Env.bindings] using Or.inr hp)) ⟨hrest, rfl⟩)

private theorem rel_some_left {α β : Type} {R : α → β → Prop} {a : α} {o : Option β}
    (h : Option.Rel R (some a) o) : ∃ b, o = some b ∧ R a b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

private theorem rel_some_right {α β : Type} {R : α → β → Prop} {b : β} {o : Option α}
    (h : Option.Rel R o (some b)) : ∃ a, o = some a ∧ R a b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

/-- An expansion of a conditional on the expanded symbol is an expansion of its
    payload. -/
private theorem expand_ite_same {s : SymbolicId} {b bit : Bool} {v₀ v' : Value}
    {τ_i_0 τ : BC.Ty} (h : Value.Expand s b (.ifThenElse s bit v₀ τ_i_0 τ) v') :
    Value.Expand s b v₀ v' := by
  cases h with
  | ifThenElseSame he hv =>
      cases he
      exact hv
  | ifThenElseOther he hs => cases he; exact (hs rfl).elim
  | lit he | var he | tuple he | mutLoan he | mutBorrow he | deadMutBorrowNone he
  | deadMutBorrowSome he | deadShrBorrowNone he | deadShrBorrowSome he
  | cyclicMutLoan he | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he
  | fakeMutLoan he | shrLoan he | shrBorrow he | resBorrow he | activatedResBorrow he
  | cyclicResBorrow he | resLoan he | activatedResLoan he | cyclicResLoan he | box he
  | adtCons he | adt he | botNone he | botSome he | fnPtr he | variants he => cases he

/-- The children of an expansion are expansions of the children, at an unselected
    node. -/
private theorem child_rel {s : SymbolicId} {b : Bool} {v v' : Value}
    (h : Value.Expand s b v v') (hs : selected s v = false) (e : PathElem) :
    Option.Rel (Value.Expand s b) (v.childAt e) (v'.childAt e) := by
  have hlist : ∀ {vs vs' : List Value} (hlen : vs.length = vs'.length),
      (∀ i (hi : i < vs.length), Value.Expand s b vs[i] (vs'[i]'(hlen ▸ hi))) →
      ∀ i : Nat, Option.Rel (Value.Expand s b) vs[i]? vs'[i]? := by
    intro vs vs' hlen hvs i
    by_cases hi : i < vs.length
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
      exact .some (hvs i hi)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact .none
  cases h with
  | lit h h' =>
      subst h h'
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  | var h h' hv =>
      subst h h'
      cases e with
      | var => exact .some hv
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt]
  | tuple h h' hlen hvs =>
      subst h h'
      cases e with
      | field i => exact hlist hlen hvs i
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt]
  | box h h' hv =>
      subst h h'
      cases e with
      | deref => exact .some hv
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  | mutBorrow h h' _ _ hv =>
      subst h h'
      cases e with
      | deref => exact .some hv
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  | pinnedMutBorrow h h' _ _ _ hv =>
      subst h h'
      cases e with
      | deref => exact .some hv
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  | cyclicMutBorrow h h' _ _ _ _ hv =>
      subst h h'
      cases e with
      | cycle => exact .some hv
      | deref | loan | bot | var | field | ifThenElse => simp [Value.childAt]
  | virtualMutLoan h h' hv _ _ =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | fakeMutLoan h h' hv =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | shrLoan h h' hv =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | resLoan h h' _ hv _ _ =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | activatedResLoan h h' _ _ _ hv =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | activatedResBorrow h h' _ _ hv =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | cyclicResLoan h h' _ _ hv =>
      subst h h'
      cases e with
      | loan => exact .some hv
      | deref | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | botSome h h' hv | deadMutBorrowSome h h' _ _ _ _ hv | deadShrBorrowSome h h' _ _ hv =>
      subst h h'
      cases e with
      | bot => exact .some hv
      | deref | cycle | loan | var | field | ifThenElse => simp [Value.childAt]
  | adtCons h h' hlen hvs =>
      subst h h'
      cases e with
      | field i => exact hlist hlen hvs i
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt]
  | adt h h' _ _ hlen hvs =>
      subst h h'
      cases e with
      | field i => exact hlist hlen hvs i
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt]
  | variants h h' hlen hvs =>
      subst h h'
      cases e with
      | field i => exact hlist hlen hvs i
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt]
  | ifThenElseSame h _ =>
      subst h
      simp [selected] at hs
  | ifThenElseOther h _ h' hv _ _ =>
      subst h h'
      cases e with
      | ifThenElse => exact .some hv
      | deref | loan | bot | var | cycle | field => simp [Value.childAt]
  | mutLoan h h' | deadMutBorrowNone h h' | cyclicMutLoan h h' | shrBorrow h h'
  | deadShrBorrowNone h h' | resBorrow h h' | cyclicResBorrow h h' | botNone h h' | fnPtr h h' =>
      subst h h'
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

/-- Forward reads through an arbitrary expansion use the contracted path
    (`read_forward` for the structural expansion). -/
theorem read_forward_rel {s : SymbolicId} {b : Bool} {v v' out : Value} {P : PathElems}
    (hr : Read v P out) (h : Value.Expand s b v v') :
    ∃ out', Read v' (contract s v P) out' ∧ Value.Expand s b out out' := by
  induction P generalizing v v' with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst out
      exact ⟨v', .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨child, hc, hchildRead⟩ := Read.cons_iff.mp hr
      cases hs : selected s v with
      | false =>
          have hrel := child_rel h hs e
          rw [hc] at hrel
          obtain ⟨child', hc', hch⟩ := rel_some_left hrel
          obtain ⟨out', hread', hout⟩ := ih hchildRead hch
          simp only [contract, hc, hs, Bool.false_eq_true, ↓reduceIte]
          exact ⟨out', Read.cons_iff.mpr ⟨child', hc', hread'⟩, hout⟩
      | true =>
          obtain ⟨bit, τ_i_0, τ, rfl, rfl⟩ := selected_child hs hc
          obtain ⟨out', hread', hout⟩ := ih hchildRead (expand_ite_same h)
          refine ⟨out', ?_, hout⟩
          simpa only [contract, Value.childAt, selected, beq_self_eq_true, ↓reduceIte]
            using hread'

/-- Every read through an arbitrary expansion comes from a source node whose own
    wrapper is retained (`read_back` for the structural expansion). -/
theorem read_back_rel {s : SymbolicId} {b : Bool} {v v' out : Value} {Q : PathElems}
    (h : Value.Expand s b v v') (hr : Read v' Q out) :
    ∃ P source, Read v P source ∧ contract s v P = Q ∧
      Value.Expand s b source out ∧ selected s source = false := by
  cases hs : selected s v with
  | true =>
      obtain ⟨bit, child, τ_i_0, τ, rfl⟩ := selected_inv hs
      obtain ⟨P, source, hread, hP, hout, hsel⟩ := read_back_rel (expand_ite_same h) hr
      refine ⟨.ifThenElse :: P, source, .ifThenElse rfl rfl hread, ?_, hout, hsel⟩
      simpa only [contract, selected, Value.childAt, beq_self_eq_true, ↓reduceIte] using hP
  | false =>
      cases Q with
      | nil =>
          exact ⟨[], v, .base rfl rfl, rfl, (hr.det (.base rfl rfl)) ▸ h, hs⟩
      | cons e Q =>
          obtain ⟨child', hc', hr⟩ := Read.cons_iff.mp hr
          have hrel := child_rel h hs e
          rw [hc'] at hrel
          obtain ⟨child, hc, hch⟩ := rel_some_right hrel
          obtain ⟨P, source, hread, hP, hout, hsel⟩ := read_back_rel hch hr
          refine ⟨e :: P, source, Read.cons_iff.mpr ⟨child, hc, hread⟩, ?_, hout, hsel⟩
          simp only [contract, hc, hs, Bool.false_eq_true, ↓reduceIte, hP]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    first
    | exact child_size hc
    | subst_vars; simp +arith

/-- The mutable-link observations of an unselected node survive an arbitrary
    expansion (`heads` for the structural expansion). -/
theorem heads_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {s : SymbolicId} {b : Bool} {v v' : Value}
    (hD : D.WellFormed) (h : Value.Expand s b v v') (hw : v.WeakWellFormed D Δ)
    (hs : selected s v = false) :
    WeakHeads.loan v = WeakHeads.loan v' ∧ WeakHeads.borrow v = WeakHeads.borrow v' := by
  cases h with
  | mutLoan h h' hf _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hf hw.1).toShape]
      trivial
  | cyclicMutLoan h h' hf _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hf hw.1).toShape]
      trivial
  | mutBorrow h h' _ hp _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hp hw.2.2.1).toShape]
      trivial
  | cyclicMutBorrow h h' _ _ _ _ hv =>
      subst h h'
      have hc := (weak_compat_rel hD hv hw.2.2.1).2.toShape
      simp only [WeakHeads.loan, WeakHeads.borrow, ← hc]
      trivial
  | pinnedMutBorrow h h' _ hp _ _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hp hw.2.2.2.1).toShape]
      trivial
  | resBorrow h h' hp _ _ _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hp hw.2.1).toShape]
      trivial
  | cyclicResBorrow h h' _ _ hp _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hp hw.2.2.2.2.1).toShape]
      trivial
  | resLoan h h' _ _ hf _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hf hw.2.2.2.2.1).toShape]
      trivial
  | cyclicResLoan h h' hf _ _ =>
      subst h h'
      simp only [WeakHeads.loan, WeakHeads.borrow, (bc_compat hD hf hw.2.1).toShape]
      trivial
  | ifThenElseSame h _ =>
      subst h
      simp [selected] at hs
  | ifThenElseOther h _ h' _ _ _ =>
      subst h h'
      simp [WeakHeads.loan, WeakHeads.borrow]
  | lit h h' | var h h' | tuple h h' | box h h' | deadMutBorrowNone h h' | deadMutBorrowSome h h' | virtualMutLoan h h'
  | fakeMutLoan h h' | shrLoan h h' | shrBorrow h h' | deadShrBorrowNone h h' | deadShrBorrowSome h h'
  | activatedResBorrow h h' | activatedResLoan h h' | adtCons h h' | adt h h' | botNone h h'
  | botSome h h' | fnPtr h h' | variants h h' =>
      subst h h'
      simp [WeakHeads.loan, WeakHeads.borrow]

/-- The bindings of an arbitrary expansion of an environment are pointwise expansions. -/
theorem bindings_rel {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (h : Env.Expand s b Ω Ω') :
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.Expand s b p.2 p'.2)
      Ω.bindings Ω'.bindings := by
  obtain ⟨es, U⟩ := Ω
  obtain ⟨es', U'⟩ := Ω'
  simp only [Env.Expand] at h
  obtain ⟨h, -⟩ := h
  simp only [Env.bindings]
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
      rcases hx with ⟨rfl, rfl⟩ | ⟨binder, v, v', rfl, rfl, hv⟩
      · simpa only [List.filterMap_cons] using ih
      · simp only [List.filterMap_cons]
        exact .cons ⟨rfl, hv⟩ ih

private theorem lookup_forward {s : SymbolicId} {b : Bool} {Ω Ω' : Env} {i : Nat} {root : Value}
    (h : Env.Expand s b Ω Ω') (hl : Ω.lookup i = some root) :
    ∃ root', Ω'.lookup i = some root' ∧ Value.Expand s b root root' := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp (bindings_rel h)
  simp only [Env.lookup, Option.map_eq_some_iff] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have hi' : i < Ω'.bindings.length := hlen ▸ hi
  refine ⟨(Ω'.bindings[i]'hi').2, ?_, (hget i hi hi').2⟩
  simp only [Env.lookup, List.getElem?_eq_getElem hi', Option.map_some]

private theorem lookup_back {s : SymbolicId} {b : Bool} {Ω Ω' : Env} {i : Nat} {root' : Value}
    (h : Env.Expand s b Ω Ω') (hl : Ω'.lookup i = some root') :
    ∃ root, Ω.lookup i = some root ∧ Value.Expand s b root root' := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp (bindings_rel h)
  simp only [Env.lookup, Option.map_eq_some_iff] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have hi : i < Ω.bindings.length := hlen ▸ hi'
  refine ⟨(Ω.bindings[i]'hi).2, ?_, (hget i hi hi').2⟩
  simp only [Env.lookup, List.getElem?_eq_getElem hi, Option.map_some]

theorem envRead_forward_rel {s : SymbolicId} {b : Bool} {Ω Ω' : Env} {π : Path} {v : Value}
    (hexp : Env.Expand s b Ω Ω') (hr : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' (envContract s Ω π) v' ∧ Value.Expand s b v v' := by
  cases hr with
  | base hl hr =>
      obtain ⟨root', hl', he⟩ := lookup_forward hexp hl
      obtain ⟨out', hr', ho⟩ := read_forward_rel hr he
      refine ⟨out', .base (v₀ := root') ?_ ?_, ho⟩
      · simpa only [envContract] using hl'
      · simpa only [envContract, hl] using hr'

theorem envRead_back_rel {s : SymbolicId} {b : Bool} {Ω Ω' : Env} {ρ : Path} {w : Value}
    (hexp : Env.Expand s b Ω Ω') (hr : EnvRead Ω' ρ w) :
    ∃ π v, EnvRead Ω π v ∧ envContract s Ω π = ρ ∧
      Value.Expand s b v w ∧ selected s v = false := by
  cases hr with
  | base hl hr =>
      obtain ⟨root, hroot, he⟩ := lookup_back hexp hl
      obtain ⟨P, v, hread, hP, hw, hs⟩ := read_back_rel he hr
      refine ⟨⟨ρ.pos, P⟩, v, .base hroot hread, ?_, hw, hs⟩
      simp only [envContract, hroot, hP]

/-- **An arbitrary expansion preserves weak well-formedness** (`env_weakWellFormed` for
    the structural expansion). -/
theorem env_weakWellFormed_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (hw : Ω.WeakWellFormed D Δ Γ)
    (hexp : Env.Expand s b Ω Ω') : Ω'.WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
    intro p' hp'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp'
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp (bindings_rel hexp)
    have hi : i < Ω.bindings.length := hlen ▸ hi'
    exact (weak_compat_rel hw.declsWf (hget i hi hi').2
      (hw.bindingsWf _ (List.getElem_mem hi))).1
  apply hw.relocate_heads hbindings (fun π ρ => envContract s Ω π = ρ)
  · intro π v hr hv
    obtain ⟨v', hr', he⟩ := envRead_forward_rel hexp hr
    exact ⟨envContract s Ω π, v', hr', rfl,
      heads_rel hw.declsWf he (hw.read hr) (endpoint_not_selected hv)⟩
  · intro ρ w hr hendpoint
    obtain ⟨π, v, hread, he, hexpv, hs⟩ := envRead_back_rel hexp hr
    exact ⟨π, v, hread, he, heads_rel hw.declsWf hexpv (hw.read hread) hs⟩
  · intro π ρ ρ' v v' he he' hr hr' hv hv'
    exact he'.symm.trans he

private theorem cyclicMutLoan_source_rel {s : SymbolicId} {b : Bool} {v w : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {tf : BC.Ty}
    {ts : List BC.Ty} (h : Value.Expand s b v w) (hs : selected s v = false)
    (he : w = .cyclicMutLoan vis ℓ Α_c α tf ts) :
    ∃ tf₀ ts₀, v = .cyclicMutLoan vis ℓ Α_c α tf₀ ts₀ := by
  cases h with
  | cyclicMutLoan h h' _ _ =>
      subst h h'
      cases he
      exact ⟨_, _, rfl⟩
  | ifThenElseSame h _ =>
      subst h
      simp [selected] at hs
  | ifThenElseOther h _ h' _ _ _ =>
      subst h h'
      cases he
  | lit h h' | var h h' | tuple h h' | box h h' | mutLoan h h' | mutBorrow h h'
  | deadMutBorrowNone h h' | deadMutBorrowSome h h' | cyclicMutBorrow h h' | pinnedMutBorrow h h'
  | virtualMutLoan h h' | fakeMutLoan h h'
  | shrLoan h h' | shrBorrow h h' | deadShrBorrowNone h h' | deadShrBorrowSome h h' | resBorrow h h'
  | activatedResBorrow h h' | cyclicResBorrow h h' | resLoan h h' | activatedResLoan h h'
  | cyclicResLoan h h' | adtCons h h' | adt h h' | botNone h h' | botSome h h' | fnPtr h h'
  | variants h h' =>
      subst h h'
      cases he

private theorem cyclicResBorrow_source_rel {s : SymbolicId} {b : Bool} {v w : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {g tf tp : BC.Ty}
    {ts : List BC.Ty} (h : Value.Expand s b v w) (hs : selected s v = false)
    (he : w = .cyclicResBorrow ℓ Α_c β₀ β g tf tp ts) :
    ∃ g₀ tf₀ tp₀ ts₀, v = .cyclicResBorrow ℓ Α_c β₀ β g₀ tf₀ tp₀ ts₀ := by
  cases h with
  | cyclicResBorrow h h' _ _ _ _ =>
      subst h h'
      cases he
      exact ⟨_, _, _, _, rfl⟩
  | ifThenElseSame h _ =>
      subst h
      simp [selected] at hs
  | ifThenElseOther h _ h' _ _ _ =>
      subst h h'
      cases he
  | lit h h' | var h h' | tuple h h' | box h h' | mutLoan h h' | mutBorrow h h'
  | deadMutBorrowNone h h' | deadMutBorrowSome h h' | cyclicMutLoan h h' | cyclicMutBorrow h h'
  | pinnedMutBorrow h h' | virtualMutLoan h h'
  | fakeMutLoan h h' | shrLoan h h' | shrBorrow h h' | deadShrBorrowNone h h' | deadShrBorrowSome h h' | resBorrow h h'
  | activatedResBorrow h h' | resLoan h h' | activatedResLoan h h' | cyclicResLoan h h'
  | adtCons h h' | adt h h' | botNone h h' | botSome h h' | fnPtr h h' | variants h h' =>
      subst h h'
      cases he

private theorem cyclicMutBorrow_target_rel {s : SymbolicId} {b : Bool} {w : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {tp₀ tp tc₀ tc : BC.Ty}
    {child : Value} (h : Value.Expand s b (.cyclicMutBorrow ℓ Α_c β tp₀ tp tc₀ tc child) w) :
    ∃ tp₀' tp' tc₀' tc' child', w = .cyclicMutBorrow ℓ Α_c β tp₀' tp' tc₀' tc' child' := by
  cases h with
  | cyclicMutBorrow h h' _ _ _ _ _ =>
      cases h
      subst h'
      exact ⟨_, _, _, _, _, rfl⟩
  | ifThenElseSame h _ => cases h
  | ifThenElseOther h => cases h
  | lit h | var h | tuple h | box h | mutLoan h | mutBorrow h | deadMutBorrowNone h | deadMutBorrowSome h
  | cyclicMutLoan h | pinnedMutBorrow h | virtualMutLoan h | fakeMutLoan h | shrLoan h
  | shrBorrow h
  | deadShrBorrowNone h | deadShrBorrowSome h | resBorrow h | activatedResBorrow h | cyclicResBorrow h | resLoan h
  | activatedResLoan h | cyclicResLoan h | adtCons h | adt h | botNone h | botSome h
  | fnPtr h | variants h => cases h

private theorem cyclicResLoan_target_rel {s : SymbolicId} {b : Bool} {w : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {tf : BC.Ty}
    {ts : List BC.Ty} {child : Value}
    (h : Value.Expand s b (.cyclicResLoan vis ℓ Α_c β₀ β tf ts child) w) :
    ∃ tf' ts' child', w = .cyclicResLoan vis ℓ Α_c β₀ β tf' ts' child' := by
  cases h with
  | cyclicResLoan h h' _ _ _ =>
      cases h
      subst h'
      exact ⟨_, _, _, rfl⟩
  | ifThenElseSame h _ => cases h
  | ifThenElseOther h => cases h
  | lit h | var h | tuple h | box h | mutLoan h | mutBorrow h | deadMutBorrowNone h | deadMutBorrowSome h
  | cyclicMutLoan h | cyclicMutBorrow h | pinnedMutBorrow h | virtualMutLoan h | fakeMutLoan h
  | shrLoan h | shrBorrow h | deadShrBorrowNone h | deadShrBorrowSome h | resBorrow h | activatedResBorrow h | cyclicResBorrow h
  | resLoan h | activatedResLoan h | adtCons h | adt h | botNone h | botSome h
  | fnPtr h | variants h => cases h

/-- **An arbitrary expansion preserves cycle containment** (`env_closedCycles` for the
    structural expansion). -/
theorem env_closedCycles_rel {s : SymbolicId} {b : Bool} {Ω Ω' : Env}
    (hclosed : Ω.ClosedCycles) (hexp : Env.Expand s b Ω Ω') : Ω'.ClosedCycles := by
  constructor
  · intro ρ vis ℓ A α tf ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back_rel hexp hr
    obtain ⟨tf₀, ts₀, rfl⟩ := cyclicMutLoan_source_rel he hs rfl
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, child, hb, hprefix⟩ := hclosed.1 hread
    obtain ⟨w_b, hb', hbe⟩ := envRead_forward_rel hexp hb
    obtain ⟨tp₀', tp', tc₀', tc', child', rfl⟩ := cyclicMutBorrow_target_rel hbe
    refine ⟨envContract s Ω π_b, β, tp₀', tp', tc₀', tc', child', hb', ?_⟩
    rw [← hπ]
    exact owner_prefix s hb rfl hprefix
  · intro ρ ℓ A β₀ β g tf tp ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back_rel hexp hr
    obtain ⟨g₀, tf₀, tp₀, ts₀, rfl⟩ := cyclicResBorrow_source_rel he hs rfl
    obtain ⟨π_l, vis, β_l, tf_l, ts_l, child, hl, hprefix⟩ := hclosed.2 hread
    obtain ⟨w_l, hl', hle⟩ := envRead_forward_rel hexp hl
    obtain ⟨tf', ts', child', rfl⟩ := cyclicResLoan_target_rel hle
    refine ⟨envContract s Ω π_l, vis, β_l, tf', ts', child', hl', ?_⟩
    rw [← hπ]
    exact owner_prefix s hl rfl hprefix

end BorrowCheck.LLBCA.SymbolicExpansion

end
