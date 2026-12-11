module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormEndable348
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRightL
public import BorrowCheck.BC.Proofs.BotPremises

/-!
# WRAP-MB: a Subtype-Bot outcome of the field descent at ANY node is a `⊥`-wrap of a mutable borrow (round m362B)

`reports/bc3-wB-m362.md`; investigator m361I's move WRAP-MB (`reports/bc3-wI-m361.md` cp. 4–5,
kernel-checked in `w4/.../Tests/M361IIndexScratch.lean`).

The field descent `Value.fieldDesc_of_wf_fwv` of a folded field along the subject's `Value.SLPathFP`
path may end by Subtype-Bot at a node `N` that is forgettable only at the descent's index `Α'`,
not at `N`'s own LLBCα index (`Value.alphaAt`): BC's Subtype-SharedLoan congruence and
-SharedLoan-Right put the TARGET's lifetime `β ≥ α` into the index where LLBCα has the value's `α`
(m326A's index obstruction; crate `m361_llbca_not_forgettable`). The `⊥`-wrap of `N` itself then
fails its LLBCα forgettability premise. WRAP-MB wraps instead the FIRST mutable borrow `C` below
`N` on the subject's path (it exists: the subject is one): a mutable borrow's forgettability is
index-free (`BC.Forgettable.mutBorrow_anyIndex_m361I`), and the new field re-checks by the
descent's rebuild at `N` fed `N.toBC[Pm ↦ ⊥]`, still forgettable at `Α'` because the segment `Pm`
from `N` to `C` crosses no mutable borrow (`BC.Forgettable.replace_m361I`).

Contents:
* `BC.Forgettable.replace_m361I` (m361I, ported): replacing a node off any mutable borrow by an
  always-forgettable type keeps forgettability.
* `Value.SLPathFP.drop_m362B` (the rest of an `SLPathFP` path below a prefix is an `SLPathFP`
  path) and `Value.SLPathFP.firstMB_m362B` (the first mutable borrow below a node, with a BC
  segment crossing no mutable borrow).
* `BC.SubtypeTF.FieldDescBot_m362B`: the Subtype-Bot outcomes of `BC.SubtypeTF.FieldDescRes_fwv`
  (both shapes), `.ofRes` (a descent outcome with a `⊥` target is one), and
  `Value.SLPathFP.descBot_node_m362B` (its node read in the value).
* `Env.wrapViaMB_core_m362B`: the WRAP-MB candidate data at `C` (any frame), from which the
  fold pass's `Env.FoldCurBotWrap_m326A` (`FoldPassViaMB362.lean`) and the End exit's
  `Env.FoldWrapCandR_m230I` (`ExitLive.lean`) are assembled.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **Replacing a node off any mutable borrow by an always-forgettable type keeps
    forgettability** (investigator m361I, ported in round m362B): along a loan path crossing no
    mutable borrow, the forgettability of a well-formed root survives replacing the node by `w`
    (e.g. a `⊥`). -/
theorem Forgettable.replace_m361I {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {w : Ty} (hw : ∀ (Α : LftSet) (ins : Bool), Forgettable D Δ Γ Α ins w) :
    ∀ {σ u σ' : Ty} {R : PathElems}, Ty.LoanReplaceFP σ R u w σ' → σ.WellFormed D Δ →
      (∀ (R₁ R₂ : PathElems) (a : Option LftVar) (p c : Ty), R = R₁ ++ .deref :: R₂ →
        ¬ Ty.LoanAtFP σ R₁ (.mutBorrow a p c)) →
      ∀ {Α : LftSet} {ins : Bool}, Forgettable D Δ Γ Α ins σ → Forgettable D Δ Γ Α ins σ' := by
  intro σ u σ' R hr
  induction hr with
  | nil => intro _ _ Α ins _; exact hw Α ins
  | box _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .box rfl (ih hw (Ty.WellFormed.box_iff.mp hwf) (fun R₁ R₂ a p c hR h =>
        hnm (.deref :: R₁) R₂ a p c (by simp [hR]) (.box h)) hh)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        have hmem : τ ∈ τs := List.mem_of_getElem? hget
        exact ih hw (Ty.WellFormed.tuple_iff.mp hwf _ hmem) (fun R₁ R₂ a p c hR h =>
          hnm (.field j :: R₁) R₂ a p c (by simp [hR]) (.tuple hget h)) (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := Ty.WellFormed.cons_iff.mp hwf
      refine .cons rfl hT hlenτ hn (by simpa [TypeDecl.length_fieldTypes] using hlenυ.symm)
        fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        have hmem : υ ∈ υs := List.mem_of_getElem? hget
        exact ih hw (hυwf _ hmem) (fun R₁ R₂ a p c hR h =>
          hnm (.field j :: R₁) R₂ a p c (by simp [hR]) (.cons hget h)) (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | mutBorrow _ _ =>
      intro _ hnm
      exact absurd .nil (hnm [] _ _ _ _ rfl)
  | @mutLoan α τ τ' u w P _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.mutLoan_iff.mp hwf
      exact .mutLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (fun R₁ R₂ a p c hR h => hnm (.loan :: R₁) R₂ a p c (by simp [hR])
          (.mutLoan h)) hh.2.1) hh.1
  | @shrLoan α τ τ' u w P _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.shrLoan_iff.mp hwf
      exact .shrLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hw hc.1 (fun R₁ R₂ a p c hR h => hnm (.loan :: R₁) R₂ a p c (by simp [hR])
          (.shrLoan h)) (by
            have e : Α ∪ {LftVar.toFree? α} = insert (LftVar.toFree? α) Α := by
              ext x; simp [or_comm]
            rw [e]; exact hh.2.1)) hh.1
  | ite0 _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.1
        (fun R₁ R₂ a p c hR h => hnm (.field 0 :: R₁) R₂ a p c (by simp [hR]) (.ite0 h)) hh.1) hh.2
  | ite1 _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl hh.1 (ih hw (Ty.WellFormed.ifThenElse_iff.mp hwf).2.2
        (fun R₁ R₂ a p c hR h => hnm (.field 1 :: R₁) R₂ a p c (by simp [hR]) (.ite1 h)) hh.2)
  | @variants T τs V n υs k υ υ' u w P hl hget _ ih =>
      intro hwf hnm Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hτlen, hVlen, hlenF, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      have hυwf := (Ty.WellFormed.variants_inv hwf).2 n υs hl
      refine .variants rfl hT hτlen (by rw [List.length_set]; exact hVlen.symm)
        (fun m υs₁ hm => ?_) (fun m υs₁ hm j hj => ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          rw [List.length_set]
          exact (hlenF m υs hl).symm
        · rw [Variants.lookup_set_ne hmn] at hm
          exact (hlenF m υs₁ hm).symm
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            have hmem : υ ∈ υs := List.mem_of_getElem? hget
            obtain ⟨hkl, hυe⟩ := List.getElem?_eq_some_iff.mp hget
            exact ih hw (hυe ▸ hυwf j hkl) (fun R₁ R₂ a p c hR h =>
              hnm (.field m :: .field j :: R₁) R₂ a p c (by simp [hR]) (.variants hl hget h))
              (hh _ (Variants.lookup_mem hl) _ hmem)
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hh _ (Variants.lookup_mem hl) _ (List.getElem_mem hj')
        · rw [Variants.lookup_set_ne hmn] at hm
          exact hh _ (Variants.lookup_mem hm) _ (List.getElem_mem hj)

/-- A replacement along `P ++ R` splits at the node read at `P` (round m362B: a copy of
    `Ty.LoanReplaceFP.split_m69D`, whose module `Environment/HidingShapesExist.lean` lies downstream
    of `ExitLive.lean`, which imports this file). -/
theorem Ty.LoanReplaceFP.split_m362B {σ σ₁ : Ty} {P : PathElems} (h₁ : Ty.LoanAtFP σ P σ₁) :
    ∀ {R : PathElems} {u w σ' : Ty}, Ty.LoanReplaceFP σ (P ++ R) u w σ' →
      ∃ σ₁', Ty.LoanReplaceFP σ₁ R u w σ₁' ∧ Ty.LoanReplaceFP σ P σ₁ σ₁' σ' := by
  induction h₁ with
  | nil =>
      intro R u w σ' h
      exact ⟨σ', h, .nil⟩
  | box _ ih =>
      intro R u w σ' h
      cases h with
      | box h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .box hr'⟩
  | tuple hget _ ih =>
      intro R u w σ' h
      cases h with
      | tuple hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .tuple hget hr'⟩
  | cons hget _ ih =>
      intro R u w σ' h
      cases h with
      | cons hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .cons hget hr'⟩
  | mutBorrow _ ih =>
      intro R u w σ' h
      cases h with
      | mutBorrow h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .mutBorrow hr'⟩
  | mutLoan _ ih =>
      intro R u w σ' h
      cases h with
      | mutLoan h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .mutLoan hr'⟩
  | shrLoan _ ih =>
      intro R u w σ' h
      cases h with
      | shrLoan h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .shrLoan hr'⟩
  | ite0 _ ih =>
      intro R u w σ' h
      cases h with
      | ite0 h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .ite0 hr'⟩
  | ite1 _ ih =>
      intro R u w σ' h
      cases h with
      | ite1 h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .ite1 hr'⟩
  | variants hl hget _ ih =>
      intro R u w σ' h
      cases h with
      | variants hl' hg h' =>
          rw [hl] at hl'
          cases hl'
          rw [hget] at hg
          cases hg
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .variants hl hget hr'⟩

/-- **Forgettability descends along a loan path** (as `Forgettable.descend`, with the two
    branches of a conditional type), for some index and some `inside` flag (round m362B: a copy
    of `Ty.LoanAtFP.forgettable_m69D`, for the same import reason). -/
theorem Ty.LoanAtFP.forgettable_m362B {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u P m}, Ty.LoanAtFP u P m → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      ∃ (Α' : LftSet) (inside' : Bool), Forgettable D Δ Γ Α' inside' m := by
  intro u P m h
  induction h with
  | nil => exact fun _ hf => ⟨_, _, hf⟩
  | box _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | ite0 _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hh.1
  | ite1 _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hh.2
  | variants hl hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih ((Ty.WellFormed.variants_inv hw).2 _ _ hl _ hkl)
        (hh _ (Variants.lookup_mem hl) _ (List.getElem_mem hkl))

/-- Proof-only (round m362B): **the Subtype-Bot outcomes of the field descent**
    (`SubtypeTF.FieldDescRes_fwv` with a `⊥` target): `u` reached and typed `u ≤ ⊥A` at the
    descent's index `Α'`, or Subtype-Bot ending the descent at the node `u₁` of a prefix `P₁`
    (`SubtypeTF.ArlPreJ`'s first disjunct); each with the rebuild. -/
def SubtypeTF.FieldDescBot_m362B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ (A : Ty) (Α' : LftSet), SubtypeTF D Δ Γ Α' u (.bot A) ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w (.bot A) →
      SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (P₁ P₂ : PathElems) (u₁ A : Ty) (Α' : LftSet), P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧
    SubtypeTF D Δ Γ Α' u₁ (.bot A) ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w (.bot A) →
      SubtypeTF D Δ Γ Α σ' τ)

/-- **Every outcome of the field descent is a Subtype-Bot outcome or has a non-`⊥` target**
    (round m362B): the descent `SubtypeTF.FieldDescRes_fwv` either is a
    `SubtypeTF.FieldDescBot_m362B`, or reaches `u` below a target node that is not a `⊥`, or ends
    at a prefix by a node judgement other than Subtype-Bot (`SubtypeTF.ArlPreJ`'s RightForget or
    Dead-Right disjunct). -/
theorem SubtypeTF.FieldDescRes_fwv.bot_or_m362B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty}
    (h : SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ P u) :
    SubtypeTF.FieldDescBot_m362B D Δ Γ Α σ τ P u ∨
      (∃ t Α', SubtypeTF D Δ Γ Α' u t ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧ (∀ A, t ≠ .bot A) ∧
        ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
          SubtypeTF D Δ Γ Α σ' τ) ∨
      (∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
        (∀ A, t ≠ .bot A) ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧
        ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
          SubtypeTF D Δ Γ Α σ' τ) := by
  rcases h with ⟨t, Α', hs, ht, hr⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hj, ht, hr⟩
  · by_cases hb : ∃ A, t = .bot A
    · obtain ⟨A, rfl⟩ := hb
      exact .inl (.inl ⟨A, Α', hs, hr⟩)
    · exact .inr (.inl ⟨t, Α', hs, ht, fun A he => hb ⟨A, he⟩, hr⟩)
  · by_cases hb : ∃ A, t = .bot A
    · obtain ⟨A, rfl⟩ := hb
      have hjb : SubtypeTF D Δ Γ Α' u₁ (.bot A) := by
        rcases hj with ⟨A', he, hs⟩ | ⟨ρ, τ', he, -⟩ | ⟨⟨α, τ_p, τ_c, he, -⟩ | ⟨α, τ', he, -⟩, -⟩
        · exact hs
        · cases he
        · cases he
        · cases he
      exact .inl (.inr ⟨P₁, P₂, u₁, A, Α', hP, hst, hjb, hr⟩)
    · exact .inr (.inr ⟨P₁, P₂, u₁, t, Α', hP, hst, hj, fun A he => hb ⟨A, he⟩, ht, hr⟩)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **The rest of an `SLPathFP` path below a prefix is an `SLPathFP` path** (round m362B): the
    BC image of a value path through loans is determined by the path (a hidden shared loan's
    `.loan` has no image), so it splits along any split of the value path. -/
theorem Value.SLPathFP.drop_m362B {v : Value} {R₁ : PathElems} {P₁ : BC.PathElems}
    (h₁ : v.SLPathFP R₁ P₁) : ∀ {R₂ : PathElems} {P : BC.PathElems} {N : Value},
      v.SLPathFP (R₁ ++ R₂) P → Read v R₁ N → ∃ P₂, P = P₁ ++ P₂ ∧ N.SLPathFP R₂ P₂ := by
  induction h₁ with
  | nil =>
      intro R₂ P N h hr
      cases Read.det hr (.base rfl rfl)
      exact ⟨P, rfl, by simpa using h⟩
  | box _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | box h' =>
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | mutBorrow _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | mutBorrow h' =>
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | tuple hget _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases h with
      | tuple hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | adt hget _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases h with
      | adt hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | fakeMutLoan _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | fakeMutLoan h' =>
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | shrLoanVis _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | shrLoanVis h' =>
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | shrLoanHid _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | shrLoanHid h' => exact ih h' hcr
  | iteT _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | iteT h' =>
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | iteF _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | iteF h' =>
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩
  | variants _ hget _ ih =>
      intro R₂ P N h hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases h with
      | variants _ hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨P₂, rfl, h₂⟩ := ih h' hcr
          exact ⟨P₂, rfl, h₂⟩

/-- `SLPathFP` paths compose (investigator m361I, ported in round m362B). -/
theorem Value.SLPathFP.append_m361I {v : Value} {R₁ : PathElems} {P₁ : BC.PathElems}
    (h₁ : v.SLPathFP R₁ P₁) : ∀ {u : Value} {R₂ : PathElems} {P₂ : BC.PathElems},
      Read v R₁ u → u.SLPathFP R₂ P₂ → v.SLPathFP (R₁ ++ R₂) (P₁ ++ P₂) := by
  induction h₁ with
  | nil => intro u R₂ P₂ hr h₂; cases Read.det hr (.base rfl rfl); simpa using h₂
  | box _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .box (ih hcr h₂)
  | mutBorrow _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .mutBorrow (ih hcr h₂)
  | tuple hget _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
      exact .tuple hget (ih hcr h₂)
  | adt hget _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
      exact .adt hget (ih hcr h₂)
  | fakeMutLoan _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .fakeMutLoan (ih hcr h₂)
  | shrLoanVis _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .shrLoanVis (ih hcr h₂)
  | shrLoanHid _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .shrLoanHid (ih hcr h₂)
  | iteT _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .iteT (ih hcr h₂)
  | iteF _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
      exact .iteF (ih hcr h₂)
  | variants hn hget _ ih =>
      intro u R₂ P₂ hr h₂
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
      exact .variants hn hget (ih hcr h₂)

/-- One step of the "no mutable borrow crossed" clause: through a head that is not a mutable
    borrow type, whose step `e` reads the child `σ`. -/
private theorem noMbCons_m362B {σ' σ : BC.Ty} {e : BC.PathElem} {Pm : BC.PathElems}
    (hhead : ∀ (a : Option BC.LftVar) (p c : BC.Ty), σ' ≠ .mutBorrow a p c)
    (hstep : ∀ {Q : BC.PathElems} {x : BC.Ty}, BC.Ty.LoanAtFP σ' (e :: Q) x →
      BC.Ty.LoanAtFP σ Q x)
    (h : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP σ R₁' (.mutBorrow a p c)) :
    ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      e :: Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP σ' R₁' (.mutBorrow a p c) := by
  intro R₁' R₂' a p c hP hl
  cases R₁' with
  | nil => exact hhead a p c hl.nil_inv.symm
  | cons e' R₁'' =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      exact h R₁'' R₂' a p c hP (hstep hl)

/-- **The first mutable borrow below a node** (round m362B, WRAP-MB): along an `SLPathFP` path of
    `N` ending at a mutable borrow, there is a first mutable borrow `C` (at a prefix `Rm`, BC image
    `Pm`): the segment's BC image crosses no mutable borrow type of `N`'s view. -/
theorem Value.SLPathFP.firstMB_m362B {N : Value} {R : PathElems} {P : BC.PathElems}
    (h : N.SLPathFP R P) : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}, Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
        Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c) := by
  have hnil : ∀ {σ : BC.Ty} (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      ([] : BC.PathElems) = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP σ R₁' (.mutBorrow a p c) := by
    intro σ R₁' R₂' a p c hP
    simp at hP
  induction h with
  | nil =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      cases Read.det hr (.base rfl rfl)
      exact ⟨[], [], [], ℓ, α₀, α, τ_p_0, τ_p, w, rfl, .nil, .base rfl rfl, hnil⟩
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' _ _ =>
      intro _ _ _ _ _ _ _
      exact ⟨[], .deref :: P, [], ℓ, α₀, α, τ_p_0, τ_p, v, rfl, .nil, .base rfl rfl, hnil⟩
  | box _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.deref :: Rm, R₃, .deref :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .box hs,
        Read.cons_iff.mpr ⟨_, rfl, hrC⟩, ?_⟩
      simp only [Value.toBC]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | box hl => exact hl) hnm
  | tuple hget _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.field _ :: Rm, R₃, .field _ :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .tuple hget hs,
        Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hrC⟩, ?_⟩
      simp only [Value.toBC]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by
          cases hl with
          | tuple hg hl =>
              rw [List.getElem?_map, hget] at hg
              cases hg
              exact hl) hnm
  | adt hget _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.field _ :: Rm, R₃, .field _ :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .adt hget hs,
        Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hrC⟩, ?_⟩
      simp only [Value.toBC]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by
          cases hl with
          | cons hg hl =>
              rw [List.getElem?_map, hget] at hg
              cases hg
              exact hl) hnm
  | fakeMutLoan _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.loan :: Rm, R₃, .loan :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .fakeMutLoan hs,
        Read.cons_iff.mpr ⟨_, rfl, hrC⟩, ?_⟩
      simp only [Value.toBC]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | mutLoan hl => exact hl) hnm
  | shrLoanVis _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.loan :: Rm, R₃, .loan :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .shrLoanVis hs,
        Read.cons_iff.mpr ⟨_, rfl, hrC⟩, ?_⟩
      simp only [Value.toBC]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | shrLoan hl => exact hl) hnm
  | shrLoanHid _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.loan :: Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .shrLoanHid hs,
        Read.cons_iff.mpr ⟨_, rfl, hrC⟩, ?_⟩
      simpa only [Value.toBC] using hnm
  | iteT _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.ifThenElse :: Rm, R₃, .field 0 :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .iteT hs,
        Read.cons_iff.mpr ⟨_, rfl, hrC⟩, ?_⟩
      simp only [Value.toBC, if_true]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | ite0 hl => exact hl) hnm
  | iteF _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.ifThenElse :: Rm, R₃, .field 1 :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, .iteF hs,
        Read.cons_iff.mpr ⟨_, rfl, hrC⟩, ?_⟩
      simp only [Value.toBC, Bool.false_eq_true, if_false]
      exact noMbCons_m362B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | ite1 hl => exact hl) hnm
  | variants hn hget _ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hs, hrC, hnm⟩ := ih hcr
      refine ⟨.field _ :: Rm, R₃, .field _ :: .field _ :: Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl,
        .variants hn hget hs, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hrC⟩, ?_⟩
      simp only [Value.toBC]
      intro R₁' R₂' a p c hP hl
      rcases R₁' with _ | ⟨e₁, _ | ⟨e₂, R₁''⟩⟩
      · simp at hP
      · simp at hP
      · simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl, hP⟩ := hP
        cases hl with
        | variants hl' hg hl'' =>
            rw [BC.Variants.lookup_set_self hn] at hl'
            cases hl'
            rw [List.getElem?_map, hget] at hg
            cases hg
            exact hnm R₁'' R₂' a p c hP hl''

/-- **The node of a Subtype-Bot outcome, in the value** (round m362B): for a field `f` read along
    the `SLPathFP` path `R` (BC image `R'`) down to `u`, a Subtype-Bot outcome of the descent of
    `f.toBC ≤ τ` along `R'` is typed at a node `N` of the value read at a prefix `R₁` of `R`
    (BC image `P₁`), `N ≤ ⊥A` at the descent's index, with the rebuild at `P₁`, and the rest of
    the path from `N` to `u` is an `SLPathFP` path. -/
theorem Value.SLPathFP.descBot_node_m362B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {f u : Value} {τ : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hs : f.SLPathFP R R') (hru : Read f R u)
    (h : BC.SubtypeTF.FieldDescBot_m362B D Δ Γ Α f.toBC τ R' u.toBC) :
    ∃ (R₁ R₂ : PathElems) (P₁ P₂ : BC.PathElems) (N : Value) (A : BC.Ty) (Α' : BC.LftSet),
      R = R₁ ++ R₂ ∧ f.SLPathFP R₁ P₁ ∧ Read f R₁ N ∧ N.SLPathFP R₂ P₂ ∧ Read N R₂ u ∧
      BC.SubtypeTF D Δ Γ Α' N.toBC (.bot A) ∧
      ∀ w σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w σ' → BC.SubtypeTF D Δ Γ Α' w (.bot A) →
        BC.SubtypeTF D Δ Γ Α σ' τ := by
  rcases h with ⟨A, Α', hj, hreb⟩ | ⟨P₁, P₂, u₁, A, Α', hP, hst, hj, hreb⟩
  · exact ⟨R, [], R', [], u, A, Α', by simp, hs, hru, .nil, .base rfl rfl, hj, hreb⟩
  · obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := hs.split_fwv hP hst
    obtain ⟨N, hrN, hrNu⟩ := hru.split
    have hNu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
    subst hNu
    exact ⟨R₁, R₂, P₁, P₂, N, A, Α', rfl, hs₁, hrN, hrest hrN, hrNu, hj, hreb⟩

/-- **WRAP-MB core with an abstract leaf** (round m413B; investigator m410I's
    `Env.wrapViaMB_coreJ_m410I`, `reports/bc3-wI-m410.md` cp. 1, kernel-checked there): inside the
    field `k` (value `f`) of the unanchored folded value read at `Q₀` along a folded spine, `N` is
    the node at the `SLPathFP` prefix `R₁` (BC image `P₁`), forgettable at the descent's index `Α'`
    (`hfN`), with the descent's rebuild at `N` against a target `t`; `C` is a mutable borrow read
    from `N` along the `SLPathFP` segment `Rm` whose BC image `Pm` crosses no mutable borrow of
    `N`'s view; `hJ` is the leaf: any well-formed `N'`, forgettable at `Α'` and compatible with
    `N.toBC`, is below `t`. Then the write `C ↦ ⊥(some C) : C.toBC` at `R₁ ++ Rm` has `C`
    forgettable at its own LLBCα index (index-free, `BC.Forgettable.mutBorrow_anyIndex_m361I`), is
    compatible and well formed, and re-checks the field (the rebuild at `N` fed
    `N.toBC[Pm ↦ ⊥ C.toBC]`, forgettable at `Α'` by `BC.Forgettable.replace_m361I`, then `hJ`).
    Round m362B's `Env.wrapViaMB_core_m362B` is its instance at `t = ⊥A`; the Dead-Right node
    outcomes (`BC.SubtypeTF.drLeaf_m410I`) are the other instance. -/
theorem Env.wrapViaMB_coreJ_m410I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ Rm : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {P₁ Pm : BC.PathElems} {T_d : BC.TypeDecl}
    {t : BC.Ty} {Α' : BC.LftSet} {ℓc : LoanId} {αc₀ : Lifetime} {αc : Option Lifetime}
    {τc_0 τc : BC.Ty} {wc : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC)
    (hJ : ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
      BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ f' : Value, f.LoanSpineAlong false (R₁ ++ Rm) ∧
      Read f (R₁ ++ Rm) (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      Write f (R₁ ++ Rm) (.bot (some (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
        (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC) f' ∧
      Forgettable D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f (R₁ ++ Rm)) false
        (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      CompatType D (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
        (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC ∧
      BC.Ty.WellFormed D Δ.toBC (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC ∧
      ∀ T_d', D.HasTypeDecl T T_d' →
        ∀ (_hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
            (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set C : Value := .mutBorrow ℓc αc₀ αc τc_0 τc wc
  have hCto : C.toBC = .mutBorrow αc τc wc.toBC := by simp only [C, Value.toBC]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  -- the path to `C`
  have hsC : vs[k].SLPathFP (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m361I hrN hsm
  have hrCf : Read vs[k] (R₁ ++ Rm) C := hrN.append hrC
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  -- `C`'s forgettability, index-free
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwN hfN
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: (R₁ ++ Rm)) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine _ hsC.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrCf⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: (R₁ ++ Rm)) C :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrCf)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: (R₁ ++ Rm)⟩ C := .base hl hrAll
  have halN : C.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : C.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: (R₁ ++ Rm) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    have h2 := (Value.LoanSpineAlong.foldedSpine _ hsC.loanSpine).var_bot_not_mem.2
    simp only [List.mem_append, not_or] at h2
    exact ⟨hQ₀.var_bot_not_mem.2, h2⟩
  have hancN : C.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] (R₁ ++ Rm)) false C.toBC := by
    rw [hCto] at hfC hwC ⊢
    exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hwC hfC _ _
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfC' hHLN hancN
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  obtain ⟨f', hwP⟩ := read_write_exists hrCf (.bot (some C) C.toBC)
  have hrep := hsC.write_toBC hrCf hwP
  refine ⟨f', hsC.loanSpine, hrCf, hwP, hforg, hcompT, hwC, fun T_d' hT' _ => ?_⟩
  cases hT.unique hT'
  -- the re-check, by the rebuild at `N` fed `N.toBC[Pm ↦ ⊥ C.toBC]` and the leaf `hJ`
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceFP.split_m362B hLN hrep
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨hwN', hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw
    (.symm (.bot rfl .refl))
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false N' :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  simpa [Value.toBC] using (hreb N' f'.toBC hrf' (hJ N' hwN' hfN' hcN')).toSubtype

/-- **The Dead-Right leaf** (round m413B; m410I's `BC.SubtypeTF.drLeaf_m410I`): a type `N'`
    forgettable at `Α'` and compatible with a node view `u₁` that is compatible with a dead borrow
    type `t` is below `t` by the same Subtype-MutableBorrow- / Subtype-SharedBorrow-Dead-Right rule
    (`Compat N' t` by transitivity through `u₁`; the mutable rule's `Compat τ'_p τ'_c` from `t`'s
    well-formedness). -/
theorem BC.SubtypeTF.drLeaf_m410I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α' : BC.LftSet} {u₁ t : BC.Ty} (htw : t.WellFormed D Δ)
    (hdead : (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead Γ β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧ BC.LftDead Γ β))
    (hcu : BC.Compat D u₁ t) :
    ∀ N', BC.Forgettable D Δ Γ Α' false N' → BC.Compat D u₁ N' → BC.SubtypeTF D Δ Γ Α' N' t := by
  intro N' hfN' hcN'
  have hct : BC.Compat D N' t := .trans (.symm hcN') hcu
  rcases hdead with ⟨β, τ'_p, τ'_c, rfl, hβ⟩ | ⟨β, τ', rfl, hβ⟩
  · exact .mutBorrowDeadRight rfl hβ hfN' (BC.Ty.WellFormed.mutBorrow_iff.mp htw).1 hct
  · exact .shrBorrowDeadRight rfl hβ hfN' hct

/-- **WRAP-MB: the `⊥`-wrap of the first mutable borrow below a Subtype-Bot node** (round m362B;
    investigator m361I's `Env.foldCurBotWrap_of_descViaMB_m361I`, kernel-checked there, here
    stated for any named binding and returning the candidate's data): inside the field `k`
    (value `f`) of the unanchored folded value read at `Q₀` along a folded spine, the descent
    types the node `N` at the `SLPathFP` prefix `R₁` (BC image `P₁`) `N ≤ ⊥A` at its index `Α'`,
    with its rebuild; `C` is a mutable borrow read from `N` along the `SLPathFP` segment `Rm` whose
    BC image `Pm` crosses no mutable borrow of `N`'s view. Then the write `C ↦ ⊥(some C) : C.toBC`
    at `R₁ ++ Rm` has `C` forgettable at its own LLBCα index (index-free,
    `BC.Forgettable.mutBorrow_anyIndex_m361I`), is compatible and well formed, and re-checks the
    field (the rebuild at `N` fed `N.toBC[Pm ↦ ⊥ C.toBC]`, forgettable at `Α'` by
    `BC.Forgettable.replace_m361I`). No forgettability of `N` at its own LLBCα index is asked.
    Round m413B: the instance `t = ⊥A` of `Env.wrapViaMB_coreJ_m410I` (the leaf is Subtype-Bot,
    from `BC.SubtypeTF.bot_premises`). -/
theorem Env.wrapViaMB_core_m362B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ Rm : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {P₁ Pm : BC.PathElems} {T_d : BC.TypeDecl}
    {A : BC.Ty} {Α' : BC.LftSet} {ℓc : LoanId} {αc₀ : Lifetime} {αc : Option Lifetime}
    {τc_0 τc : BC.Ty} {wc : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁) (hrN : Read f R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ f' : Value, f.LoanSpineAlong false (R₁ ++ Rm) ∧
      Read f (R₁ ++ Rm) (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      Write f (R₁ ++ Rm) (.bot (some (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
        (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC) f' ∧
      Forgettable D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f (R₁ ++ Rm)) false
        (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
      CompatType D (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
        (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC ∧
      BC.Ty.WellFormed D Δ.toBC (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC ∧
      ∀ T_d', D.HasTypeDecl T T_d' →
        ∀ (_hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
            (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  cases hT.unique hT'
  have hwN : N.toBC.WellFormed D Δ.toBC :=
    (hs₁.read_toBC hrN).wellFormed ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  exact Env.wrapViaMB_coreJ_m410I hwf hhw hget hQ₀ hrK (List.getElem?_eq_getElem hkv) hs₁ hrN hsm
    hrC hnmb hT hk' hfN (fun N' _ hfN' hcN' => .bot rfl rfl hfN' (.trans hcA hcN') hAwf) hreb

/-- **WRAP-MB from a Subtype-Bot node on the subject's path** (round m362B): the WRAP-MB data of
    `Env.wrapViaMB_core_m362B` whenever the Subtype-Bot node `N` (at the `SLPathFP` prefix `R₁`)
    lies above a mutable borrow `M` at the end of an `SLPathFP` segment `R₂` (the subject):
    the first mutable borrow `C` below `N` (`Value.SLPathFP.firstMB_m362B`) at `R₁ ++ Rm`,
    `R₂ = Rm ++ R₃`. -/
theorem Env.wrapViaMB_of_bot_m362B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R₁ R₂ : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {P₁ P₂ : BC.PathElems} {T_d : BC.TypeDecl}
    {A : BC.Ty} {Α' : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁) (hrN : Read f R₁ N)
    (hs₂ : N.SLPathFP R₂ P₂) (hrM : Read N R₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ (Rm R₃ : PathElems) (c f' : Value), R₂ = Rm ++ R₃ ∧ f.LoanSpineAlong false (R₁ ++ Rm) ∧
      Read f (R₁ ++ Rm) c ∧ Write f (R₁ ++ Rm) (.bot (some c) c.toBC) f' ∧
      Forgettable D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f (R₁ ++ Rm))
        false c ∧
      CompatType D c c.toBC ∧ BC.Ty.WellFormed D Δ.toBC c.toBC ∧
      ∀ T_d', D.HasTypeDecl T T_d' →
        ∀ (_hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
            (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hsm, hrC, hnmb⟩ := hs₂.firstMB_m362B hrM
  obtain ⟨f', hsp, hrc, hwc, hforg, hcomp, hwC, hre⟩ :=
    Env.wrapViaMB_core_m362B hwf hhw hget hQ₀ hrK hf hs₁ hrN hsm hrC hnmb hT hk' hj hreb
  exact ⟨Rm, R₃, _, f', rfl, hsp, hrc, hwc, hforg, hcomp, hwC, hre⟩

end BorrowCheck.LLBCA

end
