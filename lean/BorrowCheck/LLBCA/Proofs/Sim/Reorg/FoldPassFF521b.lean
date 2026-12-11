module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509b
public import BorrowCheck.BC.Proofs.BotPremises

/-! # The R10.3 carry of an index-free fold-field rewrite (round m521B)

Proof-only (`reports/bc3-wB-m521.md`). A fold-pass move writes an index-free node `u` (`⊥ τ_b`, or a
mutable borrow type with a dead region: NORM's `&∅ mut`, DEAD-RIGHT-F's view) at a loan path of a
folded field. Under R10.3 the old field is typed at `∅`; the move re-checks the new field at the
fold's value index. `BC.SubtypeTF.ffCarry_m521B`: descend the `∅` typing
(`BC.SubtypeTF.coreDesc_m509B`, with its certificate):

* reached congruently (outcome (A)): the new field is typed at `∅` (`BC.CDC_m521B.carry`,
  m517I's case (i) included);
* a `⊥` judgement above the node (combo (ii)): the new region is forgettable at the `∅` side's
  index — the old region's forgettability with the new part from the value side
  (`BC.Forgettable.replaceSeg_m521B`): carried as well;
* a live RightForget or a Dead-Right judgement above the node: returned (the caller's
  R10.3-keeping alternatives, `Env.altFieldDesc_m509B` / `Env.altDescLeaf_m509B`). -/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

namespace Ty.SrcSeg_m521B

/-- The node of a well-formed segment is well formed. -/
theorem wf_down {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) (hw : σ.WellFormed D Δ) :
    x.WellFormed D Δ := by
  induction h with
  | base => exact hw
  | mutLoan _ ih => exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1

/-- The forgettability (any flag) of a segment gives that of its node at some index. -/
theorem forg_down_any (hD : D.WellFormed) {Γ : LftCtx} {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) :
    ∀ {Β : LftSet} {b : Bool}, σ.WellFormed D Δ → Forgettable D Δ Γ Β b σ →
      ∃ Β', Forgettable D Δ Γ Β' b x := by
  induction h with
  | base => exact fun _ hf => ⟨_, hf⟩
  | mutLoan _ ih =>
      intro Β b hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro Β b hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1

/-- A type compatible with the node of a segment is compatible with the segment. -/
theorem compat_up {A σ x : Ty} (h : Ty.SrcSeg_m521B σ x) (hw : σ.WellFormed D Δ)
    (hc : Compat D A x) : Compat D A σ := by
  induction h with
  | base => exact hc
  | mutLoan _ ih =>
      obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      exact Compat.trans (ih hw₀ hc) (Compat.symm (Compat.mutLoan rfl Compat.refl))
  | shrLoan _ ih =>
      obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      exact Compat.trans (ih hw₀ hc) (Compat.symm (Compat.shrLoan rfl Compat.refl))

end Ty.SrcSeg_m521B

/-- **The forgettability of a region after an index-free node is written in it** (round m521B, combo
    (ii) of `reports/bc3-wI-m517.md`): the old region forgettable at `Α`, the new one's segment node
    forgettable at some index (the value side) — then the new region is forgettable at `Α`. Below a
    box or a mutable borrow the index is inert (the value side's forgettability is taken); the
    siblings and the loans' side conditions are the old region's; at the node, index-freeness. -/
theorem Forgettable.replaceSeg_m521B (hD : D.WellFormed) {Γ : LftCtx} :
    ∀ {σ R N u σ'}, Ty.LoanReplaceFP σ R N u σ' →
      (∀ Β Β' b, Forgettable D Δ Γ Β b u → Forgettable D Δ Γ Β' b u) → u.NoLoanHead_m521B →
      ∀ {Α Β : LftSet} {b : Bool} {x' : Ty},
      σ.WellFormed D Δ → σ'.WellFormed D Δ → Forgettable D Δ Γ Α b σ →
      Ty.SrcSeg_m521B σ' x' → Forgettable D Δ Γ Β b x' → Forgettable D Δ Γ Α b σ' := by
  intro σ R N u σ' h
  induction h with
  | nil =>
      intro hfu hu Α Β b x' _ _ _ hs hfx
      cases hs.eq_of_noLoan hu
      exact hfu _ _ _ hfx
  | box _ _ =>
      intro _ _ Α Β b x' _ hw' _ hs hfx
      cases hs.eq_of_noLoan trivial
      have hh := hfx.forgetHead hD hw'
      simp only [ForgetHead] at hh
      exact .box rfl hh.change_alpha_inside
  | @mutBorrow α τ_p τ_c τ'_c u' w' P _ _ =>
      intro _ _ Α Β b x' _ hw' _ hs hfx
      cases hs.eq_of_noLoan trivial
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv (Ty.WellFormed.mutBorrow_iff.mp hw').2.2.2
      exact Forgettable.mutBorrowIdx_m509B hD hw' hfx
  | @tuple τs i τ τ' u' w' P hget hr ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      cases hs.eq_of_noLoan trivial
      have hh := hF.forgetHead hD hw
      have hh' := hfx.forgetHead hD hw'
      simp only [ForgetHead] at hh hh'
      have hmem : τ ∈ τs := List.mem_of_getElem? hget
      have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hmem' : τ' ∈ τs.set i τ' := List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
      have hw₀' := Ty.WellFormed.tuple_iff.mp hw' _ hmem'
      obtain ⟨x₀, hs₀⟩ := Ty.SrcSeg_m521B.of_replace hr ⟨w', .base hu⟩
      obtain ⟨Β₀, hf₀⟩ := hs₀.forg_down_any hD hw₀' (hh' _ hmem')
      have hrec := ih hfu hu (Ty.WellFormed.tuple_iff.mp hw _ hmem) hw₀' (hh _ hmem) hs₀ hf₀
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        exact hrec
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' u' w' P hget hr ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      cases hs.eq_of_noLoan trivial
      have hh := hF.forgetHead hD hw
      have hh' := hfx.forgetHead hD hw'
      simp only [ForgetHead] at hh hh'
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := Ty.WellFormed.cons_iff.mp hw
      have hmem : υ ∈ υs := List.mem_of_getElem? hget
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hmem' : υ' ∈ υs.set k υ' := List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩
      have hw₀' := (Ty.WellFormed.cons_iff.mp hw').2.2 _ hmem'
      obtain ⟨x₀, hs₀⟩ := Ty.SrcSeg_m521B.of_replace hr ⟨w', .base hu⟩
      obtain ⟨Β₀, hf₀⟩ := hs₀.forg_down_any hD hw₀' (hh' _ hmem')
      have hrec := ih hfu hu (hυwf _ hmem) hw₀' (hh _ hmem) hs₀ hf₀
      refine .cons rfl hT hlenτ hn (by simpa [TypeDecl.length_fieldTypes] using hlenυ.symm)
        fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact hrec
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | @mutLoan α τ τ' u' w' P _ ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      have hh := hF.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.mutLoan_iff.mp hw
      exact .mutLoan (β := LftVar.toFree? α) (τ := τ')
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hfu hu hc.1 (Ty.WellFormed.mutLoan_iff.mp hw').1 hh.2.1 hs.mutLoan_inv hfx) hh.1
  | @shrLoan α τ τ' u' w' P _ ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      have hh := hF.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.shrLoan_iff.mp hw
      exact .shrLoan (β := LftVar.toFree? α) (τ := τ')
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (by
          have e : Α ∪ {LftVar.toFree? α} = insert (LftVar.toFree? α) Α := by
            ext x
            simp [or_comm]
          rw [e]
          exact ih hfu hu hc.1 (Ty.WellFormed.shrLoan_iff.mp hw').1 hh.2.1 hs.shrLoan_inv hfx) hh.1
  | @ite0 s τ₀ τ₀' τ₁ u' w' P hr ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      cases hs.eq_of_noLoan trivial
      have hh := hF.forgetHead hD hw
      have hh' := hfx.forgetHead hD hw'
      simp only [ForgetHead] at hh hh'
      have hw₀' := (Ty.WellFormed.ifThenElse_iff.mp hw').2.1
      obtain ⟨x₀, hs₀⟩ := Ty.SrcSeg_m521B.of_replace hr ⟨w', .base hu⟩
      obtain ⟨Β₀, hf₀⟩ := hs₀.forg_down_any hD hw₀' hh'.1
      exact .ifThenElse rfl (ih hfu hu (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hw₀' hh.1 hs₀ hf₀)
        hh.2
  | @ite1 s τ₀ τ₁ τ₁' u' w' P hr ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      cases hs.eq_of_noLoan trivial
      have hh := hF.forgetHead hD hw
      have hh' := hfx.forgetHead hD hw'
      simp only [ForgetHead] at hh hh'
      have hw₀' := (Ty.WellFormed.ifThenElse_iff.mp hw').2.2
      obtain ⟨x₀, hs₀⟩ := Ty.SrcSeg_m521B.of_replace hr ⟨w', .base hu⟩
      obtain ⟨Β₀, hf₀⟩ := hs₀.forg_down_any hD hw₀' hh'.2
      exact .ifThenElse rfl hh.1
        (ih hfu hu (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hw₀' hh.2 hs₀ hf₀)

  | @variants T τs V n υs k υ υ' u' w' P hl hget hr ih =>
      intro hfu hu Α Β b x' hw hw' hF hs hfx
      cases hs.eq_of_noLoan trivial
      have hh := hF.forgetHead hD hw
      have hh' := hfx.forgetHead hD hw'
      simp only [ForgetHead] at hh hh'
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      obtain ⟨hkυ, hυeq⟩ := List.getElem?_eq_some_iff.mp hget
      have hl' : Variants.lookup (V.set n (some (υs.set k υ'))) n = some (υs.set k υ') :=
        Variants.lookup_set_self hnV
      have hk' : k < (υs.set k υ').length := by simpa using hkυ
      have hw₀' : υ'.WellFormed D Δ := by
        have h₀ := (Ty.WellFormed.variants_inv hw').2 n _ hl' k hk'
        simpa using h₀
      obtain ⟨x₀, hs₀⟩ := Ty.SrcSeg_m521B.of_replace hr ⟨w', .base hu⟩
      obtain ⟨Β₀, hf₀⟩ := hs₀.forg_down_any hD hw₀'
        (hh' _ (Variants.lookup_mem hl') _ (List.mem_iff_getElem.mpr ⟨k, hk', by simp⟩))
      have hrec := ih hfu hu (hυeq ▸ (Ty.WellFormed.variants_inv hw).2 n υs hl k hkυ) hw₀'
        (hh υs (Variants.lookup_mem hl) υ (List.mem_of_getElem? hget)) hs₀ hf₀
      exact Forgettable.variants_setField_m639 hD hw hl hF hrec

/-- The replaced node of a replacement is read at the same path in the result. -/
theorem Ty.LoanReplaceFP.loanAt_new_m521B {σ u w σ' : Ty} {P : PathElems}
    (h : Ty.LoanReplaceFP σ P u w σ') : Ty.LoanAtFP σ' P w := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih =>
      exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1) ih
  | cons hget _ ih =>
      exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1) ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hget _ ih =>
      exact .variants (Variants.lookup_set_self (Variants.lt_length_of_lookup hl))
        (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1) ih

/-- A replacement splits at a prefix of its path. -/
theorem Ty.LoanReplaceFP.split_m521B : ∀ {σ : Ty} {P₁ P₂ : PathElems} {N u σ' u₁ : Ty},
    Ty.LoanReplaceFP σ (P₁ ++ P₂) N u σ' → Ty.LoanAtFP σ P₁ u₁ →
    ∃ u₁', Ty.LoanReplaceFP σ P₁ u₁ u₁' σ' ∧ Ty.LoanReplaceFP u₁ P₂ N u u₁' := by
  intro σ P₁ P₂ N u σ' u₁ h h₁
  induction h₁ generalizing σ' with
  | nil => exact ⟨σ', .nil, h⟩
  | box _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | box h =>
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .box h₁', h₂'⟩
  | tuple hg _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | tuple hg' h =>
          rw [hg] at hg'
          cases hg'
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .tuple hg h₁', h₂'⟩
  | cons hg _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | cons hg' h =>
          rw [hg] at hg'
          cases hg'
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .cons hg h₁', h₂'⟩
  | mutBorrow _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | mutBorrow h =>
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .mutBorrow h₁', h₂'⟩
  | mutLoan _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | mutLoan h =>
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .mutLoan h₁', h₂'⟩
  | shrLoan _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | shrLoan h =>
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .shrLoan h₁', h₂'⟩
  | ite0 _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | ite0 h =>
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .ite0 h₁', h₂'⟩
  | ite1 _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | ite1 h =>
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .ite1 h₁', h₂'⟩
  | variants hl hg _ ih =>
      simp only [List.cons_append] at h
      cases h with
      | variants hl' hg' h =>
          rw [hl] at hl'
          cases hl'
          rw [hg] at hg'
          cases hg'
          obtain ⟨u₁', h₁', h₂'⟩ := ih h
          exact ⟨u₁', .variants hl hg h₁', h₂'⟩

/-- An if-then-else source below a borrow type: only by a Dead-Right rule. -/
theorem SubtypeTF.ite_borrow_inv_m521B {Γ : LftCtx} {Β : LftSet} {s : SymbolicId} {a b t : Ty}
    (h : SubtypeTF D Δ Γ Β (.ifThenElse s a b) t) (ht : t.BorrowTy_m509B) :
    Forgettable D Δ Γ Β false (.ifThenElse s a b) ∧ Compat D (.ifThenElse s a b) t ∧
      ((∃ (α : Option Lifetime) (τ_p τ_c : Ty), t = .mutBorrow α τ_p τ_c ∧ LftDead Γ α ∧
          Compat D τ_p τ_c) ∨
        (∃ (α : Option Lifetime) (τ' : Ty), t = .shrBorrow α τ' ∧ LftDead Γ α)) := by
  generalize hs : Ty.ifThenElse s a b = x at h
  cases h with
  | refl he =>
      subst hs he
      exact ht.elim
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      subst h1 hs
      exact ⟨hf, hc, .inl ⟨_, _, _, rfl, hd, hpc⟩⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      subst h1 hs
      exact ⟨hf, hc, .inr ⟨_, _, rfl, hd⟩⟩
  | ifThenElse _ h1 =>
      subst h1
      exact ht.elim
  | bot _ h1 =>
      subst h1
      exact ht.elim
  | mutLoanRightForget _ h1 =>
      subst h1
      exact ht.elim
  | mutLoanRight _ h1 =>
      subst h1
      exact ht.elim
  | shrLoanRight _ h1 =>
      subst h1
      exact ht.elim
  | resLoanRight h1 =>
      subst h1
      exact ht.elim
  | resBorrowRight h1 =>
      subst h1
      exact ht.elim
  | _ => subst_vars; contradiction

/-- **The R10.3 carry of an index-free rewrite** (round m521B): the old field `σ` typed at `∅`
    against `τ`, the new field `σ'` (`σ` with its node `N` at the loan path `P` replaced by an
    index-free, non-loan `u`) re-checked at some index; then the new field is typed at `∅`, or the
    `∅` side judges strictly above the node by a live RightForget or a Dead-Right (whose
    alternatives the caller supplies). The `∅` side's congruent outcome and its `⊥` judgement
    above the node (combo (ii)) are both carried. -/
theorem SubtypeTF.ffCarry_m521B (hD : D.WellFormed) {Γ : LftCtx} {Αv : LftSet}
    {σ τ N u σ' : Ty} {P : PathElems}
    (hσP : Ty.LoanAtFP σ P N) (hwσ : σ.WellFormed D Δ) (hwσ' : σ'.WellFormed D Δ)
    (hwτ : τ.WellFormed D Δ) (hrep : Ty.LoanReplaceFP σ P N u σ') (hu : u.NoLoanHead_m521B)
    (hfree : ∀ Γ'' Β Β' y, Ctx.Le Γ Γ'' → SubtypeTF D Δ Γ'' Β u y → SubtypeTF D Δ Γ'' Β' u y)
    (hfu : ∀ Γ'' Β Β' b, Ctx.Le Γ Γ'' → Forgettable D Δ Γ'' Β b u → Forgettable D Δ Γ'' Β' b u)
    (h0 : SubtypeTF D Δ Γ ∅ σ τ) (hv : SubtypeTF D Δ Γ Αv σ' τ) :
    SubtypeTF D Δ Γ ∅ σ' τ ∨
      (∃ (P₁ P₂ : PathElems) (u₁ : Ty) (ρ : Option Lifetime) (τ' : Ty) (Α' : LftSet),
        P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ ¬ LftDead Γ ρ ∧
        SubtypeTF D Δ (Γ.killOpt ρ) Α' u₁ τ' ∧ Forgettable D Δ Γ Α' true u₁ ∧
        ∀ w σ'', Ty.LoanReplaceFP σ P₁ u₁ w σ'' →
          SubtypeTF D Δ Γ Α' w (.mutLoan (LftVar.ofOpt ρ) τ') → SubtypeTF D Δ Γ ∅ σ'' τ) ∨
      (∃ (P₁ P₂ : PathElems) (a : Option LftVar) (p c : Ty) (β : Option Lifetime) (τ'_p τ'_c : Ty)
        (Α' : LftSet), P = P₁ ++ P₂ ∧ P₂ ≠ [] ∧ Ty.LoanAtFP σ P₁ (.mutBorrow a p c) ∧
        LftDead Γ β ∧ Forgettable D Δ Γ Α' false (.mutBorrow a p c) ∧
        Compat D (.mutBorrow a p c) (.mutBorrow β τ'_p τ'_c) ∧
        SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
        ∀ w σ'', Ty.LoanReplaceFP σ P₁ (.mutBorrow a p c) w σ'' →
          SubtypeTF D Δ Γ Α' w (.mutBorrow β τ'_p τ'_c) → SubtypeTF D Δ Γ ∅ σ'' τ) := by
  have hseg : ∃ x, Ty.SrcSeg_m521B u x := ⟨u, .base hu⟩
  have hvh : VH_m521B D Δ Γ σ' τ := .of_sub hD hv hwσ' (Ty.SrcSeg_m521B.of_replace hrep hseg)
  rcases SubtypeTF.coreDesc_m509B hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) hσP hwσ h0 with
    ⟨t, Α₀, c, -, -, -, ht, hcd, -⟩ |
      ⟨P₁, P₂, u₁, t₁, Α₂, c₁, hPe, hP₂, hlt₁, hj, hnl, hst₁, hc₁, ht₁, hcd, hr₁⟩
  · -- reached congruently: Lemma G with the index-free node
    have hwt : t.WellFormed D Δ := ht.1 hD hwτ
    refine .inl (hcd.carry hD hrep hwσ' hseg (Ctx.Le.refl Γ) AlphaRetarget.same hvh ?_)
    intro Γ'' Α'' hΓ _ hvh'
    obtain ⟨x, hsx, hvx⟩ := hvh'
    cases hsx.eq_of_noLoan hu
    exact hvx.toSub (fun Γ₃ Β Β' y hle hs => hfree Γ₃ Β Β' y (hΓ.trans hle) hs) hwt Α''
  · rcases hj with ⟨A, rfl, hbot⟩ | hj | hj
    · -- a `⊥` judgement above the node (combo (ii)): carried
      subst hPe
      obtain ⟨u₁', hrep₁, hrep₂⟩ := Ty.LoanReplaceFP.split_m521B hrep hlt₁
      have hwu₁ := hlt₁.wellFormed hwσ
      have hwu₁' := (Ty.LoanReplaceFP.loanAt_new_m521B hrep₁).wellFormed hwσ'
      obtain ⟨hf₁, -, -⟩ := SubtypeTF.bot_premises hD hwu₁ hbot
      refine .inl (hcd.carry hD hrep₁ hwσ' (Ty.SrcSeg_m521B.of_replace hrep₂ hseg)
        (Ctx.Le.refl Γ) AlphaRetarget.same hvh ?_)
      intro Γ'' Α'' hΓ hr hvh'
      obtain ⟨x', hsx, hvx⟩ := hvh'
      cases hvx with
      | base _ hsub =>
          obtain ⟨hfx, hcx, hwA⟩ := SubtypeTF.bot_premises hD (hsx.wf_down hwu₁') hsub
          exact .bot rfl rfl
            (Forgettable.replaceSeg_m521B hD hrep₂
              (fun Β Β' b hf => hfu Γ'' Β Β' b hΓ hf) hu hwu₁ hwu₁'
              ((hf₁.mono hΓ).change_alpha hr) hsx hfx)
            (hsx.compat_up hwu₁' hcx) hwA
    · -- a live RightForget above the node: the caller's alternative
      obtain ⟨ρ, τ', rfl, hρ, hkill, hfg⟩ := hj
      exact .inr (.inl ⟨P₁, P₂, u₁, ρ, τ', Α₂, hPe, hlt₁, hρ, hkill, hfg, hr₁⟩)
    · -- a Dead-Right judgement above the node
      obtain ⟨hdt, hf₁, hcp₁⟩ := hj
      have hbt : t₁.BorrowTy_m509B := by
        rcases hdt with ⟨α, τ_p, τ_c, rfl, -⟩ | ⟨α, τ', rfl, -⟩
        · trivial
        · trivial
      have hsh := hcp₁.toShape
      subst hPe
      have hu₂' := Ty.LoanAtFP.split_m509B hlt₁ hσP
      cases hu₂' with
      | nil => exact absurd rfl hP₂
      | mutBorrow =>
          -- at a mutable borrow: the caller's DEAD-RIGHT-F alternative
          rcases hdt with ⟨α, τ_p, τ_c, rfl, hd⟩ | ⟨α, τ', rfl, -⟩
          · exact .inr (.inr ⟨P₁, _, _, _, _, α, τ_p, τ_c, Α₂, rfl, hP₂, hlt₁, hd, hf₁, hcp₁, ht₁,
              hr₁⟩)
          · simp [Ty.shape] at hsh
      | box =>
          rcases hdt with ⟨α, τ_p, τ_c, rfl, -⟩ | ⟨α, τ', rfl, -⟩
          · simp [Ty.shape] at hsh
          · simp [Ty.shape] at hsh
      | tuple =>
          rcases hdt with ⟨α, τ_p, τ_c, rfl, -⟩ | ⟨α, τ', rfl, -⟩
          · simp [Ty.shape] at hsh
          · simp [Ty.shape] at hsh
      | cons =>
          rcases hdt with ⟨α, τ_p, τ_c, rfl, -⟩ | ⟨α, τ', rfl, -⟩
          · simp [Ty.shape] at hsh
          · simp [Ty.shape] at hsh
      | variants =>
          rcases hdt with ⟨α, τ_p, τ_c, rfl, -⟩ | ⟨α, τ', rfl, -⟩
          · simp [Ty.shape] at hsh
          · simp [Ty.shape] at hsh
      | mutLoan => exact absurd ⟨trivial, hbt⟩ hnl
      | shrLoan => exact absurd ⟨trivial, hbt⟩ hnl
      | ite0 | ite1 =>
          -- at an if-then-else (combo (iii)): the value side also judges Dead-Right there; carried
          obtain ⟨u₁', hrep₁, hrep₂⟩ := Ty.LoanReplaceFP.split_m521B hrep hlt₁
          have hwu₁ := hlt₁.wellFormed hwσ
          have hwu₁' := (Ty.LoanReplaceFP.loanAt_new_m521B hrep₁).wellFormed hwσ'
          have hite : ∃ s a b, u₁' = .ifThenElse s a b := by
            cases hrep₂
            exact ⟨_, _, _, rfl⟩
          obtain ⟨s', a', b', rfl⟩ := hite
          refine .inl (hcd.carry hD hrep₁ hwσ' (Ty.SrcSeg_m521B.of_replace hrep₂ hseg)
            (Ctx.Le.refl Γ) AlphaRetarget.same hvh ?_)
          intro Γ'' Α'' hΓ hr hvh'
          obtain ⟨Β, hsub⟩ := hvh'.sub trivial (by
            rcases hdt with ⟨α, τ_p, τ_c, rfl, -⟩ | ⟨α, τ', rfl, -⟩
            · trivial
            · trivial)
          obtain ⟨hfx, hcx, hdr⟩ := SubtypeTF.ite_borrow_inv_m521B hsub hbt
          have hF := Forgettable.replaceSeg_m521B hD hrep₂
            (fun Β Β' b hf => hfu Γ'' Β Β' b hΓ hf) hu hwu₁ hwu₁'
            ((hf₁.mono hΓ).change_alpha hr) (.base trivial) hfx
          rcases hdr with ⟨α, τ_p, τ_c, rfl, hd, hpc⟩ | ⟨α, τ', rfl, hd⟩
          · exact .mutBorrowDeadRight rfl hd hF hpc hcx
          · exact .shrBorrowDeadRight rfl hd hF hcx

/-- A `⊥` type is an index-free node in every context. -/
theorem SubtypeTF.nodeBot_m521B {Γ : LftCtx} {τ_b : Ty} :
    (∀ Γ'' Β Β' y, Ctx.Le Γ Γ'' → SubtypeTF D Δ Γ'' Β (.bot τ_b) y →
        SubtypeTF D Δ Γ'' Β' (.bot τ_b) y) ∧
      (∀ Γ'' Β Β' b, Ctx.Le Γ Γ'' → Forgettable D Δ Γ'' Β b (.bot τ_b) →
        Forgettable D Δ Γ'' Β' b (.bot τ_b)) :=
  ⟨fun _ _ _ _ _ h => SubtypeTF.botIdx_m509B _ (Nat.lt_succ_self _) rfl h,
    fun _ _ _ _ _ _ => .bot rfl⟩

/-- A well-formed mutable borrow type with a dead region is an index-free node in every weaker
    context. -/
theorem SubtypeTF.nodeDeadMut_m521B (hD : D.WellFormed) {Γ : LftCtx} {β : Option Lifetime}
    {p c : Ty} (hw : (Ty.mutBorrow β p c).WellFormed D Δ) (hd : LftDead Γ β) :
    (∀ Γ'' Β Β' y, Ctx.Le Γ Γ'' → SubtypeTF D Δ Γ'' Β (.mutBorrow β p c) y →
        SubtypeTF D Δ Γ'' Β' (.mutBorrow β p c) y) ∧
      (∀ Γ'' Β Β' b, Ctx.Le Γ Γ'' → Forgettable D Δ Γ'' Β b (.mutBorrow β p c) →
        Forgettable D Δ Γ'' Β' b (.mutBorrow β p c)) :=
  ⟨fun _ _ _ _ hle h =>
      SubtypeTF.deadMutIdx_m509B hD _ (Nat.lt_succ_self _) rfl (hle.lftDead hd) hw h,
    fun _ _ _ _ _ hf => Forgettable.mutBorrowIdx_m509B hD hw hf⟩

end BorrowCheck.BC

end
