module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Typing.StructPathInvR301

/-!
# DEAD-RIGHT-F along loan-aware paths (round m301B, DRF-L = C-DRL (i))

`reports/bc3-wC-m296.md` cp. 7 (f), C-DRL (i); `reports/bc3-wI-m299.md` cp. 4 (KD7). Proof-side;
no rule, invariant or statement change. The build's DEAD-RIGHT-F existence
(`Env.FoldDeadRightAt.of_deadRightAlong`) finds the Dead-Right-typed borrow along a STRUCTURAL
path of the field (`Value.StructAlong`, BC `Ty.StructAt`), which crosses no loan. At crate KD7 the
borrow `q` sits in the content of a caller reservation of the field
(`Box(RL(true, ℓ1, a, …, q, …, c, …))`, loan-aware path `[deref, loan]`), typed by the header's
`Box<res_loan('a, Tp, &∅ mut (…), 'c, Tp)>` through Subtype-Box, Subtype-ReservedLoan (covariant
current) and Subtype-MutableBorrow-Dead-Right.

Here the crossing is followed along the VALUE's loan spine, in lockstep with the trans-free BC
derivation of the field typing (`Value.DrCongrL_m301B`): boxes, mutable borrows, tuples,
constructor values, fake mutable loans (`FML`, image `mut_loan`), hidden shared loans (image
transparent), live reservations (`RL(true)`, image `res_loan`, its current) and conditionals
(`ite`). This merges the twins of `BC.SubtypeTF.DeadRightAlong.first_fdr` (the rebuild above the
crossing, `Value.DrCongrL_m301B.rebuild`) and of `Value.StructAlong.mutBorrow_of_toBC_drr` (the
crossing is a mutable borrow of the value, read at the matching prefix): the lockstep relation is
indexed by the value path, so no image-path translation is needed. The inversion of an arbitrary
trans-free derivation along such a path (`Value.drInv_m301B`) has four outcomes: the lockstep
reaches the end of the path; it stops at a node whose target has another head (`¬
Value.DrHead_m301B`, e.g. a `⊥`); it stops at a loan node related by a non-congruence loan rule
(`BC.SubtypeTF.LoanEscape_m301B`); or a crossed mutable borrow is related only by Dead-Right
(`Value.DeadRightAlongL_m301B`, the trigger). Round m362B (R3 of `reports/bc3-wI-m361.md`): a
VISIBLE shared loan is followed by the Subtype-SharedLoan congruence at the TARGET's index
`insert β Α` (`Value.DrCongrL_m301B.shrLoanVis`); this needs no index transport, since the only
forgettability DEAD-RIGHT-F reads off the lockstep is the crossed mutable borrow's, which is
index-free (`BC.Forgettable.mutBorrow_anyIndex_m361I`; the former transport
`Value.DrCongrL_m301B.retarget` is deleted). The existence
`Env.FoldDeadRightAtFH_m301B.of_deadRightAtL_m301B` (from the Dead-Right premises at the crossed
borrow, `Value.DeadRightAtL_m301B`) and its corollary `…of_deadRightAlongL_m301B` produce the
relaxed step (P37 "frozen or hidden", `Env.FoldDeadRightAtFH_m301B`): at KD7 the crossed
reservation has the hard initial lifetimes `{a, c}`. KD7 regression (not in the build):
`Tests/M301BKD7Scratch.lean`.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **A mutable borrow's forgettability is index-free** (investigator m361I, kernel-checked in
    `Tests/M361IIndexScratch.lean`; ported in round m362B; m326A's argument in
    `Env.foldCurBotWrap_of_descMB_m326A`, as a lemma): at any index and `inside` flag
    (`Forgettable.mutBorrow_inv`: a kill-context subtyping and the content's forgettability
    `inside`, neither reading the index). So DEAD-RIGHT-F's crossed borrow `C` and the WRAP-MB
    candidates of the fold pass / the End exit need no index transport at all. -/
theorem Forgettable.mutBorrow_anyIndex_m361I {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {β : Option Lifetime} {p c : Ty}
    (hw : (Ty.mutBorrow β p c).WellFormed D Δ) {Α : LftSet} {ins : Bool}
    (h : Forgettable D Δ Γ Α ins (.mutBorrow β p c)) (Α' : LftSet) (ins' : Bool) :
    Forgettable D Δ Γ Α' ins' (.mutBorrow β p c) := by
  obtain ⟨hkf, hcf⟩ := Forgettable.mutBorrow_inv hD hw h
  exact .mutBorrow rfl hkf hcf.change_alpha_inside

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only (round m301B): **the lockstep congruence of `v.toBC ≤ τ` along the value path `P`**
    (index `Α` at the root): every node crossed is related to the target's node by the congruence
    of its head (Subtype-Box, -MutableBorrow, -Tuple, -Cons, -MutableLoan at an `FML`, nothing at a
    hidden shared loan (its image is its content's), -ReservedLoan at a live reservation (its
    current), -IfThenElse at a conditional (its concrete branch)), the siblings related; the end of
    `P` is related to `u` at the index `Α'` tracked along the way. -/
inductive Value.DrCongrL_m301B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → BC.Ty → PathElems → BC.LftSet → BC.Ty → Prop
  | nil {Α : BC.LftSet} {v : Value} {τ : BC.Ty} : Value.DrCongrL_m301B D Δ Γ Α v τ [] Α τ
  | box {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.box v) (.box τ) (.deref :: P) Α' u
  | mutBorrow {Α Α' : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ u : BC.Ty} {v : Value} {P : PathElems} :
      BC.LftGe Γ α β → BC.SubtypeTF D Δ Γ ∅ τ'_p τ_p → τ'_p.WellFormed D Δ →
      Value.DrCongrL_m301B D Δ Γ (BC.LftSet.filterLe Γ α Α) v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.mutBorrow β τ'_p τ)
        (.deref :: P) Α' u
  | tuple {Α Α' : BC.LftSet} {vs : List Value} {τs : List BC.Ty} {i : Nat} {v : Value}
      {τ u : BC.Ty} {P : PathElems} :
      vs[i]? = some v → τs[i]? = some τ → vs.length = τs.length →
      (∀ j (hj : j < vs.length) (hj' : j < τs.length), j ≠ i →
        BC.SubtypeTF D Δ Γ Α vs[j].toBC τs[j]) →
      Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.tuple vs) (.tuple τs) (.field i :: P) Α' u
  | cons {Α Α' : BC.LftSet} {T : String} {n : Nat} {αs? : Option AdtHeader} {τs τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υs : List BC.Ty}
      {i : Nat} {v : Value} {τ u : BC.Ty} {P : PathElems} :
      vs[i]? = some v → υs[i]? = some τ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) → vs.length = υs.length →
      (∀ j (hj : j < vs.length) (hj' : j < υs.length), j ≠ i →
        BC.SubtypeTF D Δ Γ Α vs[j].toBC υs[j]) →
      (∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ τs'[j]) →
      Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.adt T n true αs? τs vs ηs ζ φ) (.cons T n τs' υs)
        (.field i :: P) Α' u
  | fakeMutLoan {Α Α' : BC.LftSet} {α β : Option Lifetime} {v : Value} {τ u : BC.Ty}
      {P : PathElems} :
      BC.LftLe Γ α β → Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.fakeMutLoan α v) (.mutLoan β τ) (.loan :: P) Α' u
  | shrLoanHidden {Α Α' : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
      {τ u : BC.Ty} {P : PathElems} :
      Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.shrLoan false ℓ α v) τ (.loan :: P) Α' u
  /-- Round m362B (R3 of `reports/bc3-wI-m361.md`): a VISIBLE shared loan related by the
      Subtype-SharedLoan congruence: its content against the target's content at the TARGET's
      index `insert β Α` (the BC rule's index; LLBCα's `Value.alphaAt` would insert the value's
      `α ≤ β`, which is why no index transport is read off the lockstep any more: DEAD-RIGHT-F's
      crossed borrow is forgettable at every index, `BC.Forgettable.mutBorrow_anyIndex_m361I`). -/
  | shrLoanVis {Α Α' : BC.LftSet} {ℓ : LoanId} {α β : Option Lifetime} {v : Value}
      {τ u : BC.Ty} {P : PathElems} :
      BC.LftLe Γ α β → Value.DrCongrL_m301B D Δ Γ (insert β Α) v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.shrLoan true ℓ α v) (.shrLoan β τ) (.loan :: P) Α' u
  /-- Round m310B (LoanEscape outcome 1, Subtype-MutableLoan-Dead-Left): a DEAD fake mutable
      loan (an earlier give-back's arrival `FML(∅, …)`) is transparent: its content is related to
      the same target node. -/
  | fmlDead {Α Α' : BC.LftSet} {α : Option Lifetime} {v : Value} {τ u : BC.Ty}
      {P : PathElems} :
      BC.LftDead Γ α → Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.fakeMutLoan α v) τ (.loan :: P) Α' u
  | resLoan {Α Α' : BC.LftSet} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f τ u : BC.Ty} {τs : List BC.Ty} {vis : Bool} {v : Value}
      {P : PathElems} :
      BC.LftGe Γ α α' → BC.LftLe Γ β β' → BC.SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      BC.SubtypeTF D Δ Γ Α (latestFuture τ_f τs) τ'_f → τ'_p.WellFormed D Δ →
      Value.DrCongrL_m301B D Δ Γ (BC.LftSet.filterLe Γ α Α) v τ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs)
        (.resLoan α' τ'_p τ β' τ'_f) (.loan :: P) Α' u
  | iteThen {Α Α' : BC.LftSet} {s : SymbolicId} {v : Value} {τ_i_0 τ τ₀ τ₁ u : BC.Ty}
      {P : PathElems} :
      BC.SubtypeTF D Δ Γ Α τ τ₁ → Value.DrCongrL_m301B D Δ Γ Α v τ₀ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.ifThenElse s true v τ_i_0 τ) (.ifThenElse s τ₀ τ₁)
        (.ifThenElse :: P) Α' u
  | iteElse {Α Α' : BC.LftSet} {s : SymbolicId} {v : Value} {τ_i_0 τ τ₀ τ₁ u : BC.Ty}
      {P : PathElems} :
      BC.SubtypeTF D Δ Γ Α τ τ₀ → Value.DrCongrL_m301B D Δ Γ Α v τ₁ P Α' u →
      Value.DrCongrL_m301B D Δ Γ Α (.ifThenElse s false v τ_i_0 τ) (.ifThenElse s τ₀ τ₁)
        (.ifThenElse :: P) Α' u

/-- A write at `e :: P` is a write at `P` in the child at `e`, put back at `e`. -/
theorem Write.cons_split_m301B {v nd v' : Value} {e : PathElem} {P : PathElems}
    (hw : Write v (e :: P) nd v') :
    ∃ c c', v.childAt e = some c ∧ Write c P nd c' ∧ Write v [e] c' v' := by
  obtain ⟨c, c', hr, hwc, hwe⟩ := Write.split (π₀ := [e]) (π₁ := P) hw
  obtain ⟨c₀, hc₀, hr₀⟩ := Read.cons_iff.mp hr
  cases Read.det hr₀ (.base rfl rfl)
  exact ⟨c, c', hc₀, hwc, hwe⟩

namespace Value.DrCongrL_m301B

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- **The rebuild above the end of the lockstep** (the loan-aware twin of the closure of
    `BC.SubtypeTF.DeadRightAlong.first_fdr`): replacing the node at the end of `P` by any node
    whose image is below `u` at the tracked index keeps the root's subtyping. -/
theorem rebuild {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) :
    ∀ {nd v' : Value}, Write v P nd v' → BC.SubtypeTF D Δ Γ Α' nd.toBC u →
      BC.SubtypeTF D Δ Γ Α v'.toBC τ := by
  induction h with
  | nil =>
      intro nd v' hw hs
      cases Write.det hw (.base rfl rfl)
      exact hs
  | @box Α Α' v τ u P _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.derefBox rfl rfl rfl (.base rfl rfl))
      exact .box (by simp [Value.toBC]) rfl (ih hwc hs)
  | @mutBorrow Α Α' ℓ α₀ α β τ_p_0 τ_p τ'_p τ u v P hge hp hwfp _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
      exact .mutBorrow (by simp [Value.toBC]) rfl hge hp (ih hwc hs) hwfp
  | @tuple Α Α' vs τs i v τ u P hv hτ hlen hsib _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, hv, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.fieldTuple rfl hv rfl rfl (.base rfl rfl))
      refine .tuple (τs := (vs.set i c').map Value.toBC) (by simp [Value.toBC]) rfl (by simp [hlen])
        fun j hj => ?_
      have hj₁ : j < vs.length := by simpa using hj
      have hj₂ : j < τs.length := hlen ▸ hj₁
      by_cases hji : j = i
      · subst hji
        have e₁ : τs[j] = τ := (List.getElem?_eq_some_iff.mp hτ).2
        simp only [List.getElem_map, List.getElem_set_self, e₁]
        exact ih hwc hs
      · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
        exact hsib j hj₁ hj₂ hji
  | @cons Α Α' T n αs? τs τs' vs ηs ζ φ υs i v τ u P hv hτ hlenτ hcomp hlen hsib hwfτ _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, hv, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.fieldAdt rfl hv rfl rfl (.base rfl rfl))
      refine .cons (υs := (vs.set i c').map Value.toBC) (by simp [Value.toBC]) rfl hlenτ hcomp
        (by simp [hlen]) (fun j hj => ?_) hwfτ
      have hj₁ : j < vs.length := by simpa using hj
      have hj₂ : j < υs.length := hlen ▸ hj₁
      by_cases hji : j = i
      · subst hji
        have e₁ : υs[j] = τ := (List.getElem?_eq_some_iff.mp hτ).2
        simp only [List.getElem_map, List.getElem_set_self, e₁]
        exact ih hwc hs
      · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
        exact hsib j hj₁ hj₂ hji
  | @fakeMutLoan Α Α' α β v τ u P hle _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.fakeMutLoan rfl rfl rfl (.base rfl rfl))
      exact .mutLoan (by simp [Value.toBC]) rfl hle (ih hwc hs)
  | @shrLoanHidden Α Α' ℓ α v τ u P _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.shrLoan rfl rfl rfl (.base rfl rfl))
      simpa [Value.toBC] using ih hwc hs
  | @shrLoanVis Α Α' ℓ α β v τ u P hle _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.shrLoan rfl rfl rfl (.base rfl rfl))
      exact .shrLoan (by simp [Value.toBC]) rfl hle (ih hwc hs)
  | @fmlDead Α Α' α v τ u P hd _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.fakeMutLoan rfl rfl rfl (.base rfl rfl))
      exact .mutLoanDeadLeft (by simp [Value.toBC]) rfl hd (ih hwc hs)
  | @resLoan Α Α' ℓ α₀ β₀ α α' β β' τ_p τ'_p τ_f τ'_f τ u τs vis v P hge hle hp hf hwfp _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.resLoan rfl rfl rfl (.base rfl rfl))
      exact .resLoan (by simp [Value.toBC]) rfl hge hle hp (ih hwc hs) hf hwfp
  | @iteThen Α Α' s v τ_i_0 τ τ₀ τ₁ u P hsib _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.ifThenElse rfl rfl rfl (.base rfl rfl))
      exact .ifThenElse (by simp [Value.toBC]) rfl (ih hwc hs) hsib
  | @iteElse Α Α' s v τ_i_0 τ τ₀ τ₁ u P hsib _ ih =>
      intro nd v' hw hs
      obtain ⟨c, c', hc, hwc, hwe⟩ := Write.cons_split_m301B hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Write.det hwe (.ifThenElse rfl rfl rfl (.base rfl rfl))
      exact .ifThenElse (by simp [Value.toBC]) rfl hsib (ih hwc hs)

/-- The lockstep follows a loan spine of the value (no activated node). -/
theorem loanSpine {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) (act : Bool) : v.LoanSpineAlong act P := by
  induction h with
  | nil => trivial
  | box _ ih => exact ih
  | mutBorrow _ _ _ _ ih => exact ih
  | tuple hv _ _ _ _ ih => exact ⟨_, hv, ih⟩
  | cons hv _ _ _ _ _ _ _ ih => exact ⟨_, hv, ih⟩
  | fakeMutLoan _ _ ih => exact ih
  | shrLoanHidden _ ih => exact ih
  | shrLoanVis _ _ ih => exact ih
  | fmlDead _ _ ih => exact ih
  | resLoan _ _ _ _ _ _ ih => exact ih
  | iteThen _ _ ih => exact ih
  | iteElse _ _ ih => exact ih

/-- The lockstep reads the end of `P` in the value. -/
theorem read {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) : ∃ c, Read v P c := by
  induction h with
  | nil => exact ⟨_, .base rfl rfl⟩
  | box _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | mutBorrow _ _ _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | tuple hv _ _ _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hv], hc⟩⟩
  | cons hv _ _ _ _ _ _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hv], hc⟩⟩
  | fakeMutLoan _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | shrLoanHidden _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | shrLoanVis _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | fmlDead _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | resLoan _ _ _ _ _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | iteThen _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩
  | iteElse _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, Read.cons_iff.mpr ⟨_, rfl, hc⟩⟩

/-- **The target side of the lockstep is a loan-aware path of the target type** through
    reservations and conditionals (`BC.Ty.StructAtR_m301B`; a hidden shared loan takes no step). -/
theorem structAtR_target {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) : ∃ Q, BC.Ty.StructAtR_m301B τ Q u := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | box _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .box hQ⟩
  | mutBorrow _ _ _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .mutBorrow hQ⟩
  | tuple _ hτ _ _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .tuple hτ hQ⟩
  | cons _ hτ _ _ _ _ _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .cons hτ hQ⟩
  | fakeMutLoan _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .mutLoan hQ⟩
  | shrLoanHidden _ ih => exact ih
  | shrLoanVis _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .shrLoan hQ⟩
  | fmlDead _ _ ih => exact ih
  | resLoan _ _ _ _ _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .resLoan hQ⟩
  | iteThen _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .iteThen hQ⟩
  | iteElse _ _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, .iteElse hQ⟩

end Value.DrCongrL_m301B

/- Round m362B: `Value.DrCongrL_m301B.retarget` (the BC index tracked by the lockstep covered by
   LLBCα's `Value.alphaAt`) is deleted. Its single use, DEAD-RIGHT-F's forgettability of the
   crossed borrow in `Env.foldDeadRightAtL_core_m306B`, transports a MUTABLE-BORROW type, whose
   forgettability is index-free (`BC.Forgettable.mutBorrow_anyIndex_m361I`); and the lemma is false
   for the new constructor `shrLoanVis` (BC's index there holds the TARGET's `β ≥ α`, LLBCα's the
   value's `α`; m361I's crate `m361_llbca_not_forgettable`). -/

/-- The coercion of optional free lifetimes into optional lifetime variables is injective. -/
theorem BC.LftVar.ofOpt_inj_m301B {a b : Option Lifetime}
    (h : (a : Option BC.LftVar) = (b : Option BC.LftVar)) : a = b := by
  have h' := congrArg BC.LftVar.toFree? h
  simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] using h'

/-- Proof-only (round m301B): **the target has the head the lockstep follows** at the value's step
    `e` (`Value.DrCongrL_m301B`): a hidden shared loan is transparent; round m362B: a visible one
    has the head of a shared-loan target (followed by congruence, `Value.DrCongrL_m301B.shrLoanVis`;
    a one-sided shared-loan rule there is a `BC.SubtypeTF.LoanEscape_m301B`). -/
def Value.DrHead_m301B : Value → PathElem → BC.Ty → Prop
  | .box _, .deref, .box _ => True
  | .mutBorrow .., .deref, .mutBorrow .. => True
  | .tuple _, .field _, .tuple _ => True
  | .adt _ _ true _ _ _ _ _ _, .field _, .cons .. => True
  | .fakeMutLoan _ _, .loan, .mutLoan _ _ => True
  | .shrLoan false _ _ _, .loan, _ => True
  | .shrLoan true _ _ _, .loan, .shrLoan _ _ => True
  | .resLoan true .., .loan, .resLoan .. => True
  | .ifThenElse .., .ifThenElse, .ifThenElse .. => True
  | _, _, _ => False

/-- Proof-only (round m301B): **a loan node related by a non-congruence loan rule** (both sides
    with the lockstep's head): Subtype-MutableLoan-Dead-Left, -Right / -RightForget (the target's
    loan consumed alone), the focused activation of the source reservation (its current related to
    an intermediate type only, the target compared with its future), or the target reservation
    dead (the source compared with its future). The lockstep's alignment ends there.
    Round m310B: the first disjunct (Dead-Left) is no longer an outcome of `Value.drInv_m301B` —
    the lockstep crosses a dead fake mutable loan (`Value.DrCongrL_m301B.fmlDead`); the other
    three remain open (`reports/bc3-wB-m310.md`, checkpoint 4).
    Round m362B: a fifth disjunct, a VISIBLE shared loan against a shared-loan target related by a
    one-sided shared-loan rule (Subtype-SharedLoan-Subsumed, -Dead-Left, or -Right); the
    congruence there is followed (`Value.DrCongrL_m301B.shrLoanVis`). -/
def BC.SubtypeTF.LoanEscape_m301B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (σ τ : BC.Ty) : Prop :=
  (∃ (α : Option Lifetime) (σ₀ : BC.Ty), σ = .mutLoan α σ₀ ∧ BC.LftDead Γ α ∧
    BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
  (∃ (α : Option Lifetime) (τ₀ : BC.Ty), τ = .mutLoan α τ₀ ∧
    (BC.SubtypeTF D Δ Γ Α σ τ₀ ∨
      (BC.SubtypeTF D Δ (Γ.killOpt α) Α σ τ₀ ∧ BC.Forgettable D Δ Γ Α true σ))) ∨
  (∃ (α β : Option Lifetime) (τ_p τ_c τ_f e : BC.Ty), σ = .resLoan α τ_p τ_c β τ_f ∧
    BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c e ∧
    BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ Γ Α (.mutLoan β τ_f) τ) ∨
  (∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty), τ = .resLoan α τ_p τ_c β τ_f ∧
    BC.LftDead Γ α ∧ BC.SubtypeTF D Δ Γ Α σ (.mutLoan β τ_f)) ∨
  (∃ (α : Option Lifetime) (σ₀ : BC.Ty) (β : Option BC.LftVar) (τ₀ : BC.Ty),
    σ = .shrLoan α σ₀ ∧ τ = .shrLoan β τ₀ ∧
    ((∃ b ∈ Α, BC.LftLe Γ α b ∧ BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
      (BC.LftDead Γ α ∧ BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
      ∃ β' : Option Lifetime, β = β' ∧ BC.SubtypeTF D Δ Γ (insert β' Α) σ τ₀))

/-- Proof-only (round m301B, C-DRL (i)): **the loan-aware Dead-Right trigger** (the twin of
    `BC.SubtypeTF.DeadRightAlong` read through the value, merged with
    `Value.StructAlong.mutBorrow_of_toBC_drr`): along the value path `P = P₁ ++ deref :: P₂` of `v`,
    the lockstep of `v.toBC ≤ τ` reaches a mutable borrow `C` of `v` at `P₁`, related to the
    target's node `&β mut (τ'_p | τ'_c)` (at the tracked index) only by
    Subtype-MutableBorrow-Dead-Right. -/
def Value.DeadRightAlongL_m301B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (v : Value) (τ : BC.Ty) (P : PathElems) : Prop :=
  ∃ (P₁ P₂ : PathElems) (Α' : BC.LftSet) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    P = P₁ ++ .deref :: P₂ ∧ Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α' (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF D Δ Γ Α' (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.OnlyDeadRight D Δ Γ Α' α β τ_p w.toBC τ'_p τ'_c

/-- Proof-only (round m301B): **the outcomes of the loan-aware inversion** (`Value.drInv_m301B`):
    the lockstep reaches the end of `P` (the node there below the target's node); or it stops at a
    node read at a strict prefix whose target has another head or which is related by a
    non-congruence loan rule; or a crossed mutable borrow is related only by Dead-Right. -/
def Value.DrInvOut_m301B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Ty) (P : PathElems) (c : Value) : Prop :=
  (∃ (Α' : BC.LftSet) (u : BC.Ty), Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u ∧
    BC.SubtypeTF D Δ Γ Α' c.toBC u) ∨
  (∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (Α' : BC.LftSet) (v₁ : Value)
      (τ₁ : BC.Ty), P = P₁ ++ e :: P₂ ∧ Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α' τ₁ ∧
    Read v P₁ v₁ ∧ BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁ ∧
    (¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁)) ∨
  Value.DeadRightAlongL_m301B D Δ Γ Α v τ P

namespace Value.DrInvOut_m301B

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- An outcome at a child lifts through one lockstep step. -/
theorem lift {Α Αc : BC.LftSet} {v child c : Value} {τ τc : BC.Ty} {e : PathElem}
    {P : PathElems} (hch : v.childAt e = some child)
    (mk : ∀ {Α'' : BC.LftSet} {P' : PathElems} {u : BC.Ty},
      Value.DrCongrL_m301B D Δ Γ Αc child τc P' Α'' u →
      Value.DrCongrL_m301B D Δ Γ Α v τ (e :: P') Α'' u)
    (h : Value.DrInvOut_m301B D Δ Γ Αc child τc P c) :
    Value.DrInvOut_m301B D Δ Γ Α v τ (e :: P) c := by
  rcases h with ⟨Α', u, hc, hs⟩ | ⟨P₁, e', P₂, Α', v₁, τ₁, rfl, hc, hr, hs, hst⟩ |
      ⟨P₁, P₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, rfl, hr, hc, hs, hodr⟩
  · exact .inl ⟨Α', u, mk hc, hs⟩
  · exact .inr (.inl ⟨e :: P₁, e', P₂, Α', v₁, τ₁, rfl, mk hc,
      Read.cons_iff.mpr ⟨child, hch, hr⟩, hs, hst⟩)
  · exact .inr (.inr ⟨e :: P₁, P₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, rfl,
      Read.cons_iff.mpr ⟨child, hch, hr⟩, mk hc, hs, hodr⟩)

/-- The lockstep stops at the root. -/
theorem stop {Α : BC.LftSet} {v c : Value} {τ : BC.Ty} {e : PathElem} {P : PathElems}
    (h : BC.SubtypeTF D Δ Γ Α v.toBC τ)
    (hst : ¬ Value.DrHead_m301B v e τ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α v.toBC τ) :
    Value.DrInvOut_m301B D Δ Γ Α v τ (e :: P) c :=
  .inr (.inl ⟨[], e, P, Α, v, τ, rfl, .nil, .base rfl rfl, h, hst⟩)

end Value.DrInvOut_m301B

set_option maxRecDepth 8000 in
/-- **The loan-aware inversion** (round m301B; the twin of `BC.SubtypeTF.structPath_inv` /
    `BC.SubtypeTF.DeadRightAlong.first_fdr` along a LOAN SPINE of the value, merged with
    `Value.StructAlong.mutBorrow_of_toBC_drr`): a trans-free derivation of `v.toBC ≤ τ` and a
    loan-spine path `P` of `v` give one of `Value.DrInvOut_m301B`'s outcomes. At each node the
    target either lacks the lockstep's head (stop), or the derivation is the head's congruence (or
    reflexivity), followed; or, at a loan node, a non-congruence loan rule (stop, recorded); or, at
    a mutable borrow whose congruence premises fail, Subtype-MutableBorrow-Dead-Right (the trigger
    `Value.DeadRightAlongL_m301B`). -/
theorem Value.drInv_m301B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {v c : Value} {Α : BC.LftSet} {τ : BC.Ty},
      v.LoanSpineAlong false P → Read v P c → v.toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → Value.DrInvOut_m301B D Δ Γ Α v τ P c
  | [], v, c, Α, τ, _, hr, _, h => by
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨Α, τ, .nil, h⟩
  | e :: P, v, c, Α, τ, hls, hr, hwf, h => by
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              simp only [Value.toBC] at hwf
              have hwf₀ : w.toBC.WellFormed D Δ := BC.Ty.WellFormed.box_iff.mp hwf
              by_cases hd : Value.DrHead_m301B (.box w) .deref τ
              · obtain ⟨τ₀, rfl⟩ : ∃ τ₀, τ = .box τ₀ := by
                  cases τ with
                  | box τ₀ => exact ⟨τ₀, rfl⟩
                  | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                have h' : BC.SubtypeTF D Δ Γ Α (.box w.toBC) (.box τ₀) := by
                  simpa only [Value.toBC] using h
                cases h' with
                | refl he =>
                    injection he with he
                    subst he
                    exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                      fun hc => .box hc
                | box h0 h1 hc =>
                    injection h0 with h0
                    injection h1 with h1
                    subst h0 h1
                    exact (Value.drInv_m301B P hls hr₁ hwf₀ hc).lift rfl fun hc' => .box hc'
                | _ =>
                    subst_vars
                    simp only [reduceCtorEq] at *
              · exact Value.DrInvOut_m301B.stop h (.inl hd)
          | _ => simp [Value.LoanSpineAlong] at hls
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              simp only [Value.toBC] at hwf
              obtain ⟨-, hwfp, hwf₀, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwf
              by_cases hd : Value.DrHead_m301B (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) .deref τ
              · obtain ⟨x, p, q, rfl⟩ : ∃ x p q, τ = .mutBorrow x p q := by
                  cases τ with
                  | mutBorrow x p q => exact ⟨x, p, q, rfl⟩
                  | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                have h' : BC.SubtypeTF D Δ Γ Α (.mutBorrow α τ_p w.toBC) (.mutBorrow x p q) := by
                  simpa only [Value.toBC] using h
                have h₀ := h'
                cases h' with
                | refl he =>
                    injection he with e1 e2 e3
                    subst e1 e2 e3
                    exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                      fun hc => .mutBorrow (BC.LftLe.reflOld rfl) (.refl rfl) hwfp hc
                | mutBorrow h0 h1 hge hp hc hwfp' =>
                    injection h0 with e1 e2 e3
                    obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                    subst e2 e3
                    injection h1 with f1 f2 f3
                    subst f1 f2 f3
                    exact (Value.drInv_m301B P hls hr₁ hwf₀ hc).lift rfl
                      fun hc' => .mutBorrow hge hp hwfp' hc'
                | @mutBorrowDeadRight _ _ _ _ β τ'_p τ'_c h1 hdd _ _ _ =>
                    injection h1 with f1 f2 f3
                    subst f1 f2 f3
                    by_cases hcg : BC.LftGe Γ α β ∧ BC.SubtypeTF D Δ Γ ∅ p τ_p ∧
                        BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α Α) w.toBC q ∧
                        p.WellFormed D Δ
                    · obtain ⟨hge, hp, hc, hwfp'⟩ := hcg
                      exact (Value.drInv_m301B P hls hr₁ hwf₀ hc).lift rfl
                        fun hc' => .mutBorrow hge hp hwfp' hc'
                    · exact .inr (.inr ⟨[], P, Α, ℓ, α₀, α, τ_p_0, τ_p, w, β, p, q, rfl,
                        .base rfl rfl, .nil, h₀, hdd, hcg⟩)
                | _ =>
                    subst_vars
                    simp only [reduceCtorEq] at *
              · exact Value.DrInvOut_m301B.stop h (.inl hd)
          | _ => simp [Value.LoanSpineAlong] at hls
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hls'⟩ := hls
              simp only [Value.childAt, hw, Option.some.injEq] at hc₁
              subst hc₁
              simp only [Value.toBC] at hwf
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hw).1
              have hwi : vs[i] = w := (List.getElem?_eq_some_iff.mp hw).2
              have hwf₀ : w.toBC.WellFormed D Δ :=
                BC.Ty.WellFormed.tuple_iff.mp hwf _
                  (List.mem_map.mpr ⟨w, List.mem_of_getElem? hw, rfl⟩)
              by_cases hd : Value.DrHead_m301B (.tuple vs) (.field i) τ
              · obtain ⟨τs', rfl⟩ : ∃ τs', τ = .tuple τs' := by
                  cases τ with
                  | tuple τs' => exact ⟨τs', rfl⟩
                  | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                have h' : BC.SubtypeTF D Δ Γ Α (.tuple (vs.map Value.toBC)) (.tuple τs') := by
                  simpa only [Value.toBC] using h
                cases h' with
                | refl he =>
                    injection he with he
                    subst he
                    exact (Value.drInv_m301B P hls' hr₁ hwf₀ (.refl rfl)).lift
                      (by simp [Value.childAt, hw])
                      fun hc => .tuple hw (by simp [hw]) (by simp)
                        (fun j hj hj' _ => by
                          simp only [List.getElem_map]
                          exact .refl rfl) hc
                | tuple h0 h1 hlen hall =>
                    injection h0 with h0
                    injection h1 with h1
                    subst h0 h1
                    have hi' : i < τs'.length := by
                      rw [← hlen]
                      simpa using hi
                    have hci := hall i (by simpa using hi)
                    simp only [List.getElem_map, hwi] at hci
                    exact (Value.drInv_m301B P hls' hr₁ hwf₀ hci).lift
                      (by simp [Value.childAt, hw])
                      fun hc => .tuple hw (List.getElem?_eq_getElem hi') (by simpa using hlen)
                        (fun j hj _ _ => by
                          have hs := hall j (by simpa using hj)
                          simp only [List.getElem_map] at hs
                          exact hs) hc
                | _ =>
                    subst_vars
                    simp only [reduceCtorEq] at *
              · exact Value.DrInvOut_m301B.stop h (.inl hd)
          | _ => simp [Value.LoanSpineAlong] at hls
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hls'⟩ := hls
                  simp only [Value.childAt, hw, Option.some.injEq] at hc₁
                  subst hc₁
                  simp only [Value.toBC] at hwf
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hw).1
                  have hwi : vs[i] = w := (List.getElem?_eq_some_iff.mp hw).2
                  obtain ⟨hwfτs, -, hwfυs⟩ := BC.Ty.WellFormed.cons_iff.mp hwf
                  have hwf₀ : w.toBC.WellFormed D Δ :=
                    hwfυs _ (List.mem_map.mpr ⟨w, List.mem_of_getElem? hw, rfl⟩)
                  by_cases hd : Value.DrHead_m301B (.adt T n true αs? τs vs ηs ζ φ) (.field i) τ
                  · obtain ⟨T', n', τs', υs', rfl⟩ :
                        ∃ T' n' τs' υs', τ = .cons T' n' τs' υs' := by
                      cases τ with
                      | cons T' n' τs' υs' => exact ⟨T', n', τs', υs', rfl⟩
                      | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                    have h' : BC.SubtypeTF D Δ Γ Α (.cons T n τs (vs.map Value.toBC))
                        (.cons T' n' τs' υs') := by
                      simpa only [Value.toBC] using h
                    cases h' with
                    | refl he =>
                        injection he with e1 e2 e3 e4
                        subst e1 e2 e3 e4
                        exact (Value.drInv_m301B P hls' hr₁ hwf₀ (.refl rfl)).lift
                          (by simp [Value.childAt, hw])
                          fun hc => .cons hw (by simp [hw]) rfl (fun _ _ => BC.Compat.reflOld rfl)
                            (by simp)
                            (fun j hj hj' _ => by
                              simp only [List.getElem_map]
                              exact .refl rfl)
                            (fun j hj => hwfτs _ (List.getElem_mem hj)) hc
                    | cons h0 h1 hlenτ hcomp hlen hall hwf' =>
                        injection h0 with e1 e2 e3 e4
                        subst e1 e2 e3 e4
                        injection h1 with f1 f2 f3 f4
                        subst f1 f2 f3 f4
                        have hi' : i < υs'.length := by
                          rw [← hlen]
                          simpa using hi
                        have hci := hall i (by simpa using hi)
                        simp only [List.getElem_map, hwi] at hci
                        exact (Value.drInv_m301B P hls' hr₁ hwf₀ hci).lift
                          (by simp [Value.childAt, hw])
                          fun hc => .cons hw (List.getElem?_eq_getElem hi') hlenτ hcomp
                            (by simpa using hlen)
                            (fun j hj _ _ => by
                          have hs := hall j (by simpa using hj)
                          simp only [List.getElem_map] at hs
                          exact hs) hwf' hc
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  · exact Value.DrInvOut_m301B.stop h (.inl hd)
              | _ => simp [Value.LoanSpineAlong] at hls
          | false => cases e with | _ => simp [Value.LoanSpineAlong] at hls
      | variants T n τs vs V =>
          /- Merge m637: no lockstep head at a set of variants; the alignment stops there. -/
          cases e with
          | field i => exact Value.DrInvOut_m301B.stop h (.inl (by simp [Value.DrHead_m301B]))
          | _ => simp [Value.LoanSpineAlong] at hls
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              simp only [Value.toBC] at hwf
              have hwf₀ : w.toBC.WellFormed D Δ := (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1
              /- round m310B: a dead fake mutable loan related by Subtype-MutableLoan-Dead-Left
                 is transparent (`fmlDead`); the lockstep continues into its content -/
              by_cases hDL : BC.LftDead Γ α ∧ BC.SubtypeTF D Δ Γ Α w.toBC τ
              · exact (Value.drInv_m301B P hls hr₁ hwf₀ hDL.2).lift rfl
                  fun hc => .fmlDead hDL.1 hc
              by_cases hd : Value.DrHead_m301B (.fakeMutLoan α w) .loan τ
              · obtain ⟨x, q, rfl⟩ : ∃ x q, τ = .mutLoan x q := by
                  cases τ with
                  | mutLoan x q => exact ⟨x, q, rfl⟩
                  | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                have h' : BC.SubtypeTF D Δ Γ Α (.mutLoan α w.toBC) (.mutLoan x q) := by
                  simpa only [Value.toBC] using h
                cases h' with
                | refl he =>
                    injection he with e1 e2
                    subst e1 e2
                    exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                      fun hc => .fakeMutLoan (BC.LftLe.reflOld rfl) hc
                | mutLoan h0 h1 hle hc =>
                    injection h0 with e1 e2
                    obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                    subst e2
                    injection h1 with f1 f2
                    subst f1 f2
                    exact (Value.drInv_m301B P hls hr₁ hwf₀ hc).lift rfl
                      fun hc' => .fakeMutLoan hle hc'
                | mutLoanDeadLeft h0 h1 hdl hc =>
                    subst h1
                    injection h0 with e1 e2
                    obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                    subst e2
                    exact absurd ⟨hdl, hc⟩ hDL
                | mutLoanRightForget h0 h1 hc hf =>
                    subst h0
                    exact Value.DrInvOut_m301B.stop h
                      (.inr (by simp only [Value.toBC]; exact .inr (.inl ⟨_, _, h1, .inr ⟨hc, hf⟩⟩)))
                | mutLoanRight h0 h1 hc =>
                    subst h0
                    exact Value.DrInvOut_m301B.stop h
                      (.inr (by simp only [Value.toBC]; exact .inr (.inl ⟨_, _, h1, .inl hc⟩)))
                | _ =>
                    subst_vars
                    simp only [reduceCtorEq] at *
              · exact Value.DrInvOut_m301B.stop h (.inl hd)
          | _ => simp [Value.LoanSpineAlong] at hls
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              cases vis with
              | false =>
                  simp only [Value.toBC] at hwf
                  exact (Value.drInv_m301B P hls hr₁ hwf (by simpa only [Value.toBC] using h)).lift
                    rfl fun hc => .shrLoanHidden hc
              | true =>
                  /- round m362B: a visible shared loan is followed by the Subtype-SharedLoan
                     congruence at the target's index; a one-sided shared-loan rule stops -/
                  simp only [Value.toBC] at hwf
                  have hwf₀ : w.toBC.WellFormed D Δ := (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1
                  by_cases hd : Value.DrHead_m301B (.shrLoan true ℓ α w) .loan τ
                  · obtain ⟨x, q, rfl⟩ : ∃ x q, τ = .shrLoan x q := by
                      cases τ with
                      | shrLoan x q => exact ⟨x, q, rfl⟩
                      | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                    have h' : BC.SubtypeTF D Δ Γ Α (.shrLoan α w.toBC) (.shrLoan x q) := by
                      simpa only [Value.toBC] using h
                    cases h' with
                    | refl he =>
                        injection he with e1 e2
                        subst e1 e2
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                          fun hc => .shrLoanVis (BC.LftLe.reflOld rfl) hc
                    | shrLoan h0 h1 hle hc =>
                        injection h0 with e1 e2
                        obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                        subst e2
                        injection h1 with f1 f2
                        subst f1 f2
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ hc).lift rfl
                          fun hc' => .shrLoanVis hle hc'
                    | shrLoanSubsumed h0 h1 hmem hle hc =>
                        subst h1
                        injection h0 with e1 e2
                        obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                        subst e2
                        exact Value.DrInvOut_m301B.stop h (.inr (by
                          simp only [Value.toBC]
                          exact .inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl,
                            .inl ⟨_, hmem, hle, hc⟩⟩)))))
                    | shrLoanDeadLeft h0 h1 hdl hc =>
                        subst h1
                        injection h0 with e1 e2
                        obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                        subst e2
                        exact Value.DrInvOut_m301B.stop h (.inr (by
                          simp only [Value.toBC]
                          exact .inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl,
                            .inr (.inl ⟨hdl, hc⟩)⟩)))))
                    | shrLoanRight h0 h1 hc =>
                        subst h0
                        injection h1 with f1 f2
                        subst f1 f2
                        exact Value.DrInvOut_m301B.stop h (.inr (by
                          simp only [Value.toBC]
                          exact .inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl,
                            .inr (.inr ⟨_, rfl, hc⟩)⟩)))))
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  · exact Value.DrInvOut_m301B.stop h (.inl hd)
          | _ => simp [Value.LoanSpineAlong] at hls
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc₁
                  subst hc₁
                  simp only [Value.toBC] at hwf
                  obtain ⟨-, -, hwfp, hwf₀, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwf
                  by_cases hd : Value.DrHead_m301B
                      (.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs) .loan τ
                  · obtain ⟨x, p, q, y, f, rfl⟩ : ∃ x p q y f, τ = .resLoan x p q y f := by
                      cases τ with
                      | resLoan x p q y f => exact ⟨x, p, q, y, f, rfl⟩
                      | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                    have h' : BC.SubtypeTF D Δ Γ Α
                        (.resLoan α τ_p w.toBC β (latestFuture τ_f τs)) (.resLoan x p q y f) := by
                      simpa only [Value.toBC] using h
                    cases h' with
                    | refl he =>
                        injection he with e1 e2 e3 e4 e5
                        subst e1 e2 e3 e4 e5
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                          fun hc => .resLoan (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl)
                            (.refl rfl) (.refl rfl) hwfp hc
                    | resLoan h0 h1 hge hle hp hc hf hwfp' =>
                        injection h0 with e1 e2 e3 e4 e5
                        obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
                        obtain rfl := BC.LftVar.ofOpt_inj_m301B e4
                        subst e2 e3 e5
                        injection h1 with f1 f2 f3 f4 f5
                        subst f1 f2 f3 f4 f5
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ hc).lift rfl
                          fun hc' => .resLoan hge hle hp hf hwfp' hc'
                    | resLoanLeft h0 _ _ hsub _ hforg hcont _ =>
                        exact Value.DrInvOut_m301B.stop h
                          (.inr (by
                            simp only [Value.toBC]
                            exact .inr (.inr (.inl ⟨_, _, _, _, _, _, h0, hsub, hforg, hcont⟩))))
                    | resLoanRight h1 hdd _ _ hcont _ _ =>
                        exact Value.DrInvOut_m301B.stop h
                          (.inr (by
                            simp only [Value.toBC]
                            exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, h1, hdd, hcont⟩)))))
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  · exact Value.DrInvOut_m301B.stop h (.inl hd)
              | _ => simp [Value.LoanSpineAlong] at hls
          | false => cases e with | _ => simp [Value.LoanSpineAlong] at hls
      | ifThenElse s b w τ_i_0 τ' =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              cases b with
              | true =>
                  simp only [Value.toBC, if_true] at hwf
                  have hwf' : (BC.Ty.ifThenElse s w.toBC τ').WellFormed D Δ := hwf
                  have hwf₀ := (BC.Ty.WellFormed.ifThenElse_iff.mp hwf').2.1
                  by_cases hd :
                      Value.DrHead_m301B (.ifThenElse s true w τ_i_0 τ') .ifThenElse τ
                  · obtain ⟨s', t0, t1, rfl⟩ : ∃ s' t0 t1, τ = .ifThenElse s' t0 t1 := by
                      cases τ with
                      | ifThenElse s' t0 t1 => exact ⟨s', t0, t1, rfl⟩
                      | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                    have h' : BC.SubtypeTF D Δ Γ Α (.ifThenElse s w.toBC τ')
                        (.ifThenElse s' t0 t1) := by
                      simpa only [Value.toBC, if_true, Bool.false_eq_true, if_false] using h
                    cases h' with
                    | refl he =>
                        injection he with e1 e2 e3
                        subst e1 e2 e3
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                          fun hc => .iteThen (.refl rfl) hc
                    | ifThenElse h0 h1 hc0 hc1 =>
                        injection h0 with e1 e2 e3
                        subst e1 e2 e3
                        injection h1 with f1 f2 f3
                        subst f1 f2 f3
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ hc0).lift rfl
                          fun hc => .iteThen hc1 hc
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  · exact Value.DrInvOut_m301B.stop h (.inl hd)
              | false =>
                  simp only [Value.toBC, Bool.false_eq_true, if_false] at hwf
                  have hwf' : (BC.Ty.ifThenElse s τ' w.toBC).WellFormed D Δ := hwf
                  have hwf₀ := (BC.Ty.WellFormed.ifThenElse_iff.mp hwf').2.2
                  by_cases hd :
                      Value.DrHead_m301B (.ifThenElse s false w τ_i_0 τ') .ifThenElse τ
                  · obtain ⟨s', t0, t1, rfl⟩ : ∃ s' t0 t1, τ = .ifThenElse s' t0 t1 := by
                      cases τ with
                      | ifThenElse s' t0 t1 => exact ⟨s', t0, t1, rfl⟩
                      | _ => exact absurd hd (by simp [Value.DrHead_m301B])
                    have h' : BC.SubtypeTF D Δ Γ Α (.ifThenElse s τ' w.toBC)
                        (.ifThenElse s' t0 t1) := by
                      simpa only [Value.toBC, if_true, Bool.false_eq_true, if_false] using h
                    cases h' with
                    | refl he =>
                        injection he with e1 e2 e3
                        subst e1 e2 e3
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ (.refl rfl)).lift rfl
                          fun hc => .iteElse (.refl rfl) hc
                    | ifThenElse h0 h1 hc0 hc1 =>
                        injection h0 with e1 e2 e3
                        subst e1 e2 e3
                        injection h1 with f1 f2 f3
                        subst f1 f2 f3
                        exact (Value.drInv_m301B P hls hr₁ hwf₀ hc1).lift rfl
                          fun hc => .iteElse hc0 hc
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  · exact Value.DrInvOut_m301B.stop h (.inl hd)
          | _ => simp [Value.LoanSpineAlong] at hls
      | _ => cases e with | _ => simp [Value.LoanSpineAlong] at hls

/-- Proof-only (round m301B): **the Dead-Right premises at a crossed borrow along the lockstep**:
    as `Value.DeadRightAlongL_m301B`, with the premises of Subtype-MutableBorrow-Dead-Right at the
    node (`β` dead, the source borrow's image forgettable at the tracked index and compatible
    with the target node) in place of "only by Dead-Right" (`SubtypeTF.OnlyDeadRight` + the node
    derivation, which give them, `BC.SubtypeTF.DeadRightAlongF.node`). DEAD-RIGHT-F needs only
    these. -/
def Value.DeadRightAtL_m301B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (v : Value) (τ : BC.Ty) (P : PathElems) : Prop :=
  ∃ (P₁ P₂ : PathElems) (Α' : BC.LftSet) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    P = P₁ ++ .deref :: P₂ ∧ Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α' (.mutBorrow β τ'_p τ'_c) ∧
    BC.LftDead Γ β ∧ BC.Forgettable D Δ Γ Α' false (.mutBorrow α τ_p w.toBC) ∧
    BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c)

/-- **The data of DEAD-RIGHT-F along a loan-aware path** (round m301B, C-DRL (i)–(ii); the
    loan-aware twin of `Env.FoldDeadRightAt.of_deadRightAlong`; round m306B: stated without its
    P37 premise, returning the step under either P37 — the strict one of
    `Env.FoldDeadRightAt`, or the relaxed one of `Env.FoldDeadRightAtFH_m301B` — at the
    rewritten borrow's path `P₁`). Inside the field `k` of a folded value read
    at `Q` along a folded spine of the named binding `i` (any frame), let the trigger
    `Value.DeadRightAtL_m301B` hold along the loan-spine path `P` of the field for the
    declaration's field type: the lockstep of the field typing reaches a mutable borrow `C` at
    `P₁` (`P = P₁ ++ deref :: P₂`) and the premises of Dead-Right hold there against the field
    type's node `&β mut (τ'_p | τ'_c)`. Then `C` (no hard initial lifetime) is rewritten into
    `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` by the step whose P37 holds at `P₁`: the leaf is
    LLBCα Subtype-MutableBorrow-Dead-Right (`β`
    dead; `C` forgettable at its LLBCα index by `BC.Forgettable.mutBorrow_anyIndex_m361I` (round
    m362B; it was `Value.DrCongrL_m301B.retarget`, deleted) and `Forgettable.of_toBC`; compatible
    with the target); the new
    field re-checks by the lockstep's rebuild with the reflexive leaf (the dead borrow's image is
    the target node, `Value.DrCongrL_m301B.rebuild`); the target node's well-formedness and
    validity descend along the target path (`Value.DrCongrL_m301B.structAtR_target`,
    `BC.Ty.StructAtR_m301B.wellFormed` / `.allValid`). The write position is returned. -/
theorem Env.foldDeadRightAtL_core_m306B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : Value.DeadRightAtL_m301B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P) :
    ∃ (out : Value) (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write root (Q ++ .field k :: P₁)
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out ∧
      ((∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) →
        Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out)) ∧
      ((∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
          ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) →
        Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω (Ω.update i out)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  obtain ⟨P₁, P₂, Α', ℓ, α₀, α', τ_p_0, τ_p', w, β, τ'_p, τ'_c, rfl, hrC, hcong, hβd, hfB,
    hcomp⟩ := hdr
  have hP₁ : vs[k].LoanSpineAlong false P₁ := hcong.loanSpine false
  have hP₁f := Value.LoanSpineAlong.foldedSpine P₁ hP₁
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α' τ_p' w.toBC := by
    simp [Value.toBC]
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, hP₁f⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hP₁f.var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index: a mutable borrow's is index-free (round m362B)
  have hwC : (BC.Ty.mutBorrow α' τ_p' w.toBC).WellFormed D Δ.toBC := by
    rw [← hCto]
    exact (hnwf.weak hD).toBCWF
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC :=
    hCto ▸ BC.Forgettable.mutBorrow_anyIndex_m361I hD hwC hfB _ _
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  obtain ⟨Qτ, hQτ⟩ := hcong.structAtR_target
  have hwτ₁ := hQτ.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hQτ.allValid hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβd, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh ΑK f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hcong.rebuild hwP (.refl (by simp [Value.toBC]))).toSubtype
  have hxal : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).AllValidLifetimes Γh :=
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩
  refine ⟨out, P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, β, τ'_p, τ'_c, rfl, hrC, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    fun hhard => ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
      τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hP₁, hrC, hwP, hhard,
      fun _ => .mutBorrowDeadRight rfl hβd (.refl rfl) hforg hpc hcompT, hxwf, hxal, hre, rfl⟩,
    fun hhard => ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
      τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hP₁, hrC, hwP, hhard,
      fun _ => .mutBorrowDeadRight rfl hβd (.refl rfl) hforg hpc hcompT, hxwf, hxal, hre, rfl⟩⟩

/-- **DEAD-RIGHT-F exists along a loan-aware path** (round m301B, C-DRL (i)–(ii); the loan-aware
    twin of `Env.FoldDeadRightAt.of_deadRightAlong`; round m306B: a corollary of
    `Env.foldDeadRightAtL_core_m306B`). If the nodes at the strict prefixes of `P` have their
    hard initial lifetimes frozen or hidden on forget-free paths (`hP37`; at crate KD7 the caller
    reservation `{a, c}`, frozen in the callee), the relaxed step `Env.FoldDeadRightAtFH_m301B`
    rewrites the crossed borrow. The write position is returned. -/
theorem Env.FoldDeadRightAtFH_m301B.of_deadRightAtL_m301B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : Value.DeadRightAtL_m301B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P)
    (hP37 : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    ∃ (out : Value) (P₁ P₂ : PathElems) (C : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      P = P₁ ++ .deref :: P₂ ∧ Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω (Ω.update i out) ∧
      Read vs[k] P₁ C ∧
      Write root (Q ++ .field k :: P₁) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) out := by
  obtain ⟨out, P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, rfl, hrC, hw, -, hFH⟩ :=
    Env.foldDeadRightAtL_core_m306B hwf hhw hget hQ hrK hk hT hk' hdr
  refine ⟨out, P₁, P₂, .mutBorrow ℓ α₀ α τ_p_0 τ_p w, β, τ'_p, τ'_c, rfl,
    hFH fun P' S y hPS hy hff a ha => ?_, hrC, hw⟩
  cases S with
  | nil =>
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrC
      simp [Value.hardInitLfts] at ha
  | cons e S' =>
      exact hP37 P' e (S' ++ .deref :: P₂) y (by simp [hPS]) hy hff a ha

/-- **The STRICT DEAD-RIGHT-F exists along a loan-aware path** (round m306B, DRF-R): as
    `Env.FoldDeadRightAtFH_m301B.of_deadRightAtL_m301B`, when no node at a strict prefix of `P`
    has a hard initial lifetime (`hP37s`, the strict P37 of `Env.FoldDeadRightAt`); the step is
    then the strict one, whose caller-frame kill carry holds at every family
    (`Env.FoldDeadRightAt.killCarry_guard_m188B`). -/
theorem Env.FoldDeadRightAt.of_deadRightAtL_m306B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : Value.DeadRightAtL_m301B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P)
    (hP37s : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → y.hardInitLfts = ∅) :
    ∃ (out : Value) (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      P = P₁ ++ .deref :: P₂ ∧ Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write root (Q ++ .field k :: P₁)
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out := by
  obtain ⟨out, P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, rfl, hrC, hw, hS, -⟩ :=
    Env.foldDeadRightAtL_core_m306B hwf hhw hget hQ hrK hk hT hk' hdr
  refine ⟨out, P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, rfl,
    hS fun P' S y hPS hy => ?_, hrC, hw⟩
  cases S with
  | nil =>
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrC
      rfl
  | cons e S' =>
      exact hP37s P' e (S' ++ .deref :: P₂) y (by simp [hPS]) hy

/-- **DEAD-RIGHT-F exists at the loan-aware trigger** (`Value.DeadRightAlongL_m301B`, "only by
    Dead-Right"): its node derivation and `SubtypeTF.OnlyDeadRight` give the Dead-Right premises
    (`BC.SubtypeTF.DeadRightAlongF.node`, the node well formed as a value of the field), then
    `Env.FoldDeadRightAtFH_m301B.of_deadRightAtL_m301B`. -/
theorem Env.FoldDeadRightAtFH_m301B.of_deadRightAlongL_m301B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : Value.DeadRightAlongL_m301B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P)
    (hP37 : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    ∃ (out : Value) (P₁ P₂ : PathElems) (C : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      P = P₁ ++ .deref :: P₂ ∧ Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω (Ω.update i out) ∧
      Read vs[k] P₁ C ∧
      Write root (Q ++ .field k :: P₁) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨P₁, P₂, Α', ℓ, α₀, α', τ_p_0, τ_p', w, β, τ'_p, τ'_c, hPe, hrC, hcong, hnode, hodr⟩ :=
    hdr
  have hP₁f := Value.LoanSpineAlong.foldedSpine P₁ (hcong.loanSpine false)
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, hP₁f⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  have hwfC : (BC.Ty.mutBorrow α' τ_p' w.toBC).WellFormed D Δ.toBC := by
    have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α' τ_p' w.toBC := by
      simp [Value.toBC]
    rw [← hCto]
    exact (hnwf.weak hD).toBCWF
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfC hnode hodr
  exact Env.FoldDeadRightAtFH_m301B.of_deadRightAtL_m301B hwf hhw hget hQ hrK hk hT hk'
    ⟨P₁, P₂, Α', ℓ, α₀, α', τ_p_0, τ_p', w, β, τ'_p, τ'_c, hPe, hrC, hcong, hodr.1, hfB, hcomp⟩ hP37

end BorrowCheck.LLBCA

end
