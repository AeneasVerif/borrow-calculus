module

public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Restore strict well-formedness after a write. The permissive target supplies
    mode-independent constraints; unchanged nodes retain their strict source
    justifications, and the replacement is strict at the actual local index. -/
theorem Write.wellFormed_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {source target new : Value} {P : PathElems}
    (hwrite : Write source P new target)
    (hsource : source.WellFormed D Δ Γ Α)
    (htarget : target.WellFormed D Δ Γ Α true)
    (hnew : new.WellFormed D Δ Γ (Value.alphaAt Γ Α source P)) :
    target.WellFormed D Δ Γ Α := by
  induction hwrite generalizing Α with
  | ifThenElse hv hP hout hi ih =>
      subst_vars
      exact ⟨ih hsource.1 htarget.1 hnew, htarget.2⟩
  | resLoan hv hP hout hi ih =>
      subst_vars
      exact ⟨htarget.1, htarget.2.1, htarget.2.2.1,
        ih hsource.2.2.2.1 htarget.2.2.2.1 hnew, htarget.2.2.2.2⟩
  | cyclicResLoan hv hP hout hi ih =>
      subst_vars
      exact htarget
  | activatedResLoan hv hP hout hi ih =>
      subst_vars
      exact ⟨htarget.1, htarget.2.1,
        ih hsource.2.2.1 htarget.2.2.1 hnew, htarget.2.2.2⟩
  | activatedResBorrow hv hP hout hi ih =>
      subst_vars
      exact ⟨htarget.1, ih hsource.2.1 htarget.2.1 hnew, htarget.2.2⟩
  | base hP hout =>
      subst_vars
      exact hnew
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst_vars
      exact htarget
  | derefBox hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      exact ih hsource htarget hnew
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      exact ⟨htarget.1, htarget.2.1, htarget.2.2.1,
        ih hsource.2.2.2.1 htarget.2.2.2.1 hnew, htarget.2.2.2.2⟩
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      exact ⟨ih hsource.1 htarget.1 hnew, htarget.2⟩
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      exact ⟨hsource.1, ih hsource.2 htarget.2 hnew⟩
  | bot hv hP hout hinner ih =>
      subst_vars
      exact ⟨htarget.1, htarget.2.1,
        ih hsource.2.2.1 htarget.2.2.1 hnew, htarget.2.2.2⟩
  | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      exact ⟨htarget.1, htarget.2.1, htarget.2.2.1, htarget.2.2.2.1, htarget.2.2.2.2.1,
        htarget.2.2.2.2.2.1, htarget.2.2.2.2.2.2.1, htarget.2.2.2.2.2.2.2.1,
        htarget.2.2.2.2.2.2.2.2.1,
        ih hsource.2.2.2.2.2.2.2.2.2 htarget.2.2.2.2.2.2.2.2.2 hnew⟩
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      exact ⟨htarget.1, htarget.2.1, htarget.2.2.1, htarget.2.2.2.1, htarget.2.2.2.2.1,
        htarget.2.2.2.2.2.1, ih hsource.2.2.2.2.2.2 htarget.2.2.2.2.2.2 hnew⟩
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hsourceField := Values.WellFormed.get hsource _ hi
      have htargetField := Values.WellFormed.get htarget _ (by simpa using hi)
      rw [hvalue] at hsourceField
      rw [List.getElem_set_self (by simpa using hi)] at htargetField
      exact Values.WellFormed.set hsource hi
        (ih hsourceField htargetField (by simpa only [Value.alphaAt, hget] using hnew))
  | fieldAdt hv hget hP hout hinner ih =>
      subst_vars
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hsourceField := Values.WellFormed.get hsource.adt_values _ hi
      have htargetField := Values.WellFormed.get htarget.adt_values _ (by simpa using hi)
      rw [hvalue] at hsourceField
      rw [List.getElem_set_self (by simpa using hi)] at htargetField
      obtain ⟨T_d, hd, hshape, hα, hτ, hn, hcons, hnc, hlen, hcompat, hhas, -, hargs⟩ :=
        htarget
      exact ⟨T_d, hd, hshape, hα, hτ, hn, hcons, hnc, hlen, hcompat, hhas,
        Values.WellFormed.set hsource.adt_values hi
          (ih hsourceField htargetField (by simpa only [Value.alphaAt, hget] using hnew)),
        hargs⟩
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hsourceField := Values.WellFormed.get hsource.2.2 _ hi
      have htargetField := Values.WellFormed.get htarget.2.2 _ (by simpa using hi)
      rw [hvalue] at hsourceField
      rw [List.getElem_set_self (by simpa using hi)] at htargetField
      exact ⟨htarget.1, htarget.2.1, Values.WellFormed.set hsource.2.2 hi
        (ih hsourceField htargetField (by simpa only [Value.alphaAt, hget] using hnew))⟩

private theorem Write.mutBorrow_header {source new : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {current : Value}
    (hwrite : Write source P new (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hP : P ≠ []) :
    ∃ old, source = .mutBorrow ℓ α₀ α τ_p_0 τ_p old := by
  cases hwrite with
  | ifThenElse hv hp hout hi => cases hout
  | base hp hout => exact (hP hp).elim
  | derefMutBorrow hv hp hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | var hv hp hout hinner
  | resLoan hv hp hout hinner | activatedResLoan hv hp hout hinner
  | activatedResBorrow hv hp hout hinner | cyclicResLoan hv hp hout hinner
  | derefBox hv hp hout hinner
  | virtualMutLoan hv hp hout hinner
  | fakeMutLoan hv hp hout hinner
  | cyclicMutBorrow hv hp hout hinner
  | pinnedMutBorrow hv hp hout hinner
  | shrLoan hv hp hout hinner
  | bot hv hp hout hinner
  | deadMutBorrow hv hp hout hinner | deadShrBorrow hv hp hout hinner => cases hout
  | fieldTuple hv hget hp hout hinner
  | fieldAdt hv hget hp hout hinner => cases hout
  | fieldVariants hv hget hp hout hinner => cases hout

private theorem Write.sharedBorrow_no_child {source new : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty}
    (hwrite : Write source P new (.shrBorrow ℓ α₀ τ₀ α τ))
    (hP : P ≠ []) : False := by
  cases hwrite with
  | ifThenElse hv hp hout hi => cases hout
  | base hp hout => exact hP hp
  | var hv hp hout hinner
  | resLoan hv hp hout hinner | activatedResLoan hv hp hout hinner
  | activatedResBorrow hv hp hout hinner | cyclicResLoan hv hp hout hinner
  | derefBox hv hp hout hinner
  | derefMutBorrow hv hp hout hinner
  | virtualMutLoan hv hp hout hinner
  | fakeMutLoan hv hp hout hinner
  | cyclicMutBorrow hv hp hout hinner
  | pinnedMutBorrow hv hp hout hinner
  | shrLoan hv hp hout hinner
  | bot hv hp hout hinner
  | deadMutBorrow hv hp hout hinner | deadShrBorrow hv hp hout hinner => cases hout
  | fieldTuple hv hget hp hout hinner
  | fieldAdt hv hget hp hout hinner => cases hout
  | fieldVariants hv hget hp hout hinner => cases hout

/-- A write preserves outgoing mutable-borrow linkage when both the old root
    and the chosen replacement are linked to the same environment. Ancestor
    mutable borrows keep their identifier, initial lifetime, and promise. -/
theorem Write.mutBorrowLinked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {source target new : Value} {P : PathElems}
    (hwrite : Write source P new target)
    (hsource : source.MutBorrowLinked D Δ Γ Ω)
    (hnew : new.MutBorrowLinked D Δ Γ Ω) :
    target.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ α τ_p_0 τ_p current hread
  rcases write_read_cases hwrite hread with
    ⟨hdisjoint, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, hP, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · exact hnew hreadNew
  · obtain ⟨old, hmidEq⟩ := hwriteMid.mutBorrow_header hsuffix
    subst mid
    exact hsource hmid

/-- Outgoing shared-borrow linkage is local under writes: shared borrows have
    no value children, so any surviving one is either unchanged or inside the
    explicitly linked replacement. -/
theorem Write.sharedBorrowLinked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {source target new : Value} {P : PathElems}
    (hwrite : Write source P new target)
    (hsource : source.SharedBorrowLinked D Δ Γ Ω)
    (hnew : new.SharedBorrowLinked D Δ Γ Ω) :
    target.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ τ₀ α τ hread
  rcases write_read_cases hwrite hread with
    ⟨hdisjoint, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, hP, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · exact hnew hreadNew
  · exact (hwriteMid.sharedBorrow_no_child hsuffix).elim

private theorem Read.after_step {source child out : Value} {e : PathElem} {P : PathElems}
    (h : Read source (e :: P) out) (hc : source.childAt e = some child) :
    Read child P out :=
  h.after_child hc

private theorem toBC_set_subtypes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {vs : List Value} {old new : Value} {i : Nat}
    (hget : vs[i]? = some old)
    (hsub : BC.Subtype D Δ.toBC Γ Α new.toBC old.toBC) :
    ∀ j (hj : j < vs.length),
      BC.Subtype D Δ.toBC Γ Α
        ((vs.set i new)[j]'(by simpa using hj)).toBC vs[j].toBC := by
  intro j hj
  by_cases hji : j = i
  · subst j
    have hvalue := (List.getElem?_eq_some_iff.mp hget).2
    simpa only [List.getElem_set_self, hvalue] using hsub
  · exact .reflOld (by simp [Ne.symm hji])

/-- A fixed-context refinement of the replacement's BC image lifts
    through an arbitrary value write. Opaque retained values leave the image
    unchanged; actual BC children use their ordinary subtype congruences, which ask the
    unchanged promises and constructor arguments `well_formed` (the weak invariant of
    `source`). -/
theorem Write.subtype_back_at {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hback : ∀ (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Γ Α new.toBC old.toBC) (hsw : source.WeakWellFormed D Δ) :
    ∀ (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  induction hwrite generalizing old with
  | @ifThenElse source new target inner inner' s b τ_i_0 τ P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step rfl) hback hsw.1 Α
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, if_false] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (.refl) hb
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl hb (.refl)
  | @resLoan source new target c c' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      cases res with
      | false =>
          cases vis with
          | false => exact .reflOld (by simp only [Value.toBC])
          | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl) (.refl) (.refl)
            (ih (hread.after_step rfl) hback hsw.1 _) (.refl)
  | @cyclicResLoan source new target c c' vis ℓ β₀ β f ts P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true => exact .reflOld (by simp only [Value.toBC])
  | activatedResLoan hv hP hout hi ih | activatedResBorrow hv hP hout hi ih =>
      subst_vars
      intro Α
      exact .reflOld (by simp only [Value.toBC])
  | base hP hout =>
      subst_vars
      have heq := Read.det hread (.base rfl rfl)
      subst old
      exact hback
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      intro Α
      exact .reflOld (by simp only [Value.toBC])
  | derefBox hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .box rfl rfl (ih (hread.after_step rfl) hback hsw Α)
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl) (.refl)
        (ih (hread.after_step rfl) hback hsw.2.1 _)
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl) (ih (hread.after_step rfl) hback hsw Α)
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step rfl) hback hsw
      cases vis with
      | false => simpa only [Value.toBC] using hb Α
      | true =>
          simp only [Value.toBC]
          exact .shrLoanOld rfl rfl .refl (hb (insert α Α))
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step (by simpa [Value.childAt] using hget)) hback
        (Values.WeakWellFormed.get hsw hget) Α
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp) ?_
      intro j hj
      simpa only [List.getElem_map] using
        toBC_set_subtypes hget hb j (by simpa using hj)
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step (by simpa [Value.childAt] using hget)) hback
        (Values.WeakWellFormed.get hsw.2.1 hget) Α
      cases cons with
      | false =>
          cases αs with
          | none => exact .reflOld (by simp only [Value.toBC])
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl)
            (by simp) ?_
          intro j hj
          simpa only [List.getElem_map] using
            toBC_set_subtypes hget hb j (by simpa using hj)
  | @fieldVariants source new target inner inner' T n τs vs V i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step (by simpa [Value.childAt] using hget)) hback
        (Values.WeakWellFormed.get hsw.2.2 hget) Α
      simp only [Value.toBC]
      obtain ⟨T_dF, -, -, hbcF, -⟩ := hsw.2.1
      exact BC.SubtypeM.variants_set_fields_of_set hbcF (by simp) (fun j hj _ => by
        simpa only [List.getElem_map] using toBC_set_subtypes hget hb j (by simpa using hj))

/-- A context-independent replacement bound lifts through a value write. -/
theorem Write.subtype_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hback : ∀ (Γ : LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Γ Α new.toBC old.toBC) (hsw : source.WeakWellFormed D Δ) :
    ∀ (Γ : LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  intro Γ
  exact hwrite.subtype_back_at hread (hback Γ) hsw

theorem Read.loanSet_subset {v w : Value} {P : PathElems} (h : Read v P w) :
    w.loanSet ⊆ v.loanSet := by
  intro ℓ hmem
  have hmem' : ℓ ∈ w.loans := by simpa [Value.loanSet] using hmem
  simpa [Value.loanSet] using h.loans_subset ℓ hmem'

private theorem tuple_loanSet_subset {xs ys : List Value}
    (hmem : ∀ v ∈ xs, v ∈ ys) :
    (Value.tuple xs).loanSet ⊆ (Value.tuple ys).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet_tuple, List.mem_toFinset] at hℓ ⊢
  induction xs with
  | nil => simp [Values.loans] at hℓ
  | cons v vs ih =>
      simp only [Values.loans, List.mem_append] at hℓ
      rcases hℓ with hv | hvs
      · exact Values.loans_of_mem (hmem v (by simp)) hv
      · exact ih (fun w hw => hmem w (by simp [hw])) hvs

private theorem take_set_self {A : Type} (xs : List A) (i : Nat) (x : A) :
    (xs.set i x).take i = xs.take i := by
  induction xs generalizing i with
  | nil =>
      cases i with
      | zero => rfl
      | succ i => rfl
  | cons head tail ih =>
      cases i with
      | zero => rfl
      | succ i => simp [ih]

theorem subtype_set_fields {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {vs : List Value}
    {old new : Value} {i : Nat}
    (hget : vs[i]? = some old)
    (hvalid : (Value.tuple vs).loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ Α Λ old new) :
    ∀ j (hj : j < vs.length),
      Subtype D Δ Γ Α
        ((Λ ∪ (Value.tuple (vs.take j ++ vs.drop (j + 1))).loanSet) ∪
          (Value.tuple ((vs.set i new).take j)).loanSet)
        vs[j] ((vs.set i new)[j]'(by simpa using hj)) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    have hrest : (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet ⊆ Λ :=
      (tuple_loanSet_subset (fun v hv => by
        rcases List.mem_append.mp hv with ht | hd
        · exact List.mem_of_mem_take ht
        · exact List.mem_of_mem_drop hd)).trans hvalid
    have hprefix : (Value.tuple ((vs.set i new).take i)).loanSet ⊆ Λ := by
      rw [take_set_self]
      exact (tuple_loanSet_subset (fun v hv => List.mem_of_mem_take hv)).trans hvalid
    have hvalue := (List.getElem?_eq_some_iff.mp hget).2
    simpa only [Finset.union_eq_left.mpr hrest, Finset.union_eq_left.mpr hprefix,
      List.getElem_set_self, hvalue] using hsub
  · exact .refl (by simp [Ne.symm hji])

/-- Lean-only: `v'` keeps the LLBCα forgettability of `v` in every weakening `Γe` of `Γ` that
    keeps its frozen and live lifetimes, at every index covering `Α` (the premise of
    `Forgettable.change_alpha`). A write below a reserved loan or a bottom needs it for the
    written value: the content's forgettability is a premise of `Subtype-ReservedLoan` and
    `Subtype-Bottom`. -/
def Value.ForgetKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v v' : Value) : Prop :=
  ∀ ⦃Γe : LftCtx⦄ ⦃Αe : BC.LftSet⦄ ⦃inside : Bool⦄, BC.Ctx.Le Γ Γe →
    Γ.frozen ⊆ Γe.frozen → (∀ x ∈ Γ.live, x ∈ Γe.live) →
    (∀ β ∈ Α, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ) →
    Forgettable D Δ Γe Αe inside v → Forgettable D Δ Γe Αe inside v'

/-- A path with no mutable borrow or reserved loan on it: a write along it changes no BC side
    condition of `Forgettable` on the written child's image. -/
def Value.PlainAlong : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.PlainAlong P
  | .adt _ _ _ _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.PlainAlong P
  | .fakeMutLoan _ v, .loan :: P => v.PlainAlong P
  | .shrLoan _ _ _ v, .loan :: P => v.PlainAlong P
  | .activatedResLoan _ _ _ _ _ v, .loan :: P => v.PlainAlong P
  | .activatedResBorrow _ _ _ _ v, .loan :: P => v.PlainAlong P
  | .box v, .deref :: P => v.PlainAlong P
  | .bot (some v) _, .bot :: P => v.PlainAlong P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.PlainAlong P
  | _, _ :: _ => False

private theorem extend_anchor_frozen' (Γ : LftCtx) (ηs : List Lifetime) (ζ : Option Lifetime) :
    (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))).frozen = Γ.frozen := by
  rw [BC.LftCtx.extend_eq_extendPre_of_longer (BC.anchorConstraints_longer ζ ηs)]
  rfl

/-- A write keeps forgettability (`Value.ForgetKept`) when the written value keeps the old one's
    and lies below it in BC: the BC side conditions of the borrows and reserved loans on the
    path follow from `Write.subtype_back`, and a folded ancestor's field context is a weakening
    of `Γe` because its hidden lifetimes are live. -/
theorem WriteRead.forgetKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
    (hread : WriteRead source P old)
    (hwrite : Write source P new target)
    (hkept : old.ForgetKept D Δ Γ (Value.alphaAt Γ Α source P) new)
    (hback : source.PlainAlong P ∨ ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hsw : source.WeakWellFormed D Δ) (hHL : source.HiddenLive Γ) :
    source.ForgetKept D Δ Γ Α target := by
  induction hread generalizing Α target with
  | base hP hv =>
      subst_vars
      cases hwrite with
      | base hp hout =>
          subst_vars
          exact hkept
      | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | ifThenElse hv hP hr ih =>
      subst_vars
      cases hwrite with
      | ifThenElse hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hback' := hback.imp_left fun h => by simpa only [Value.PlainAlong] using h
          have ihk := ih hw hkept hback' (hsw.read (.ifThenElse rfl rfl (.base rfl rfl))) hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | ifThenElse hs hi hτ =>
              injection hs
              subst_vars
              exact .ifThenElse rfl (ihk hle hfr hl hcov hi) hτ
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | fieldVariants => grind
  | resLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | resLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hswc := hsw.read (.resLoan rfl rfl (.base rfl rfl))
          have ihk := ih hw hkept (hback.imp_left fun h => by simp [Value.PlainAlong] at h)
            hswc hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | resLoan hs hsub hi hbc =>
              injection hs
              subst_vars
              have hbk := hback.resolve_left (by simp [Value.PlainAlong])
              exact .resLoan rfl ((hw.subtype_back hr.toRead hbk hswc _ ∅).trans hsub)
                (ihk hle hfr hl (fun _ _ => Or.inl rfl) hi) hbc
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | activatedResLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | activatedResLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hback' := hback.imp_left fun h => by simpa only [Value.PlainAlong] using h
          have ihk := ih hw hkept hback' (hsw.read (.activatedResLoan rfl rfl (.base rfl rfl))) hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | activatedResLoan hs hbc hi =>
              injection hs
              subst_vars
              exact .activatedResLoan rfl hbc (ihk hle hfr hl hcov hi)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | activatedResBorrow hv hP hr ih =>
      subst_vars
      cases hwrite with
      | activatedResBorrow hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hback' := hback.imp_left fun h => by simpa only [Value.PlainAlong] using h
          have ihk := ih hw hkept hback'
            (hsw.read (.activatedResBorrow rfl rfl (.base rfl rfl))) hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | activatedResBorrow hs hbc hi =>
              injection hs
              subst_vars
              exact .activatedResBorrow rfl hbc (ihk hle hfr hl hcov hi)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | derefBox hv hP hr ih =>
      subst_vars
      cases hwrite with
      | derefBox hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hback' := hback.imp_left fun h => by simpa only [Value.PlainAlong] using h
          have ihk := ih hw hkept hback' (hsw.read (.derefBox rfl rfl (.base rfl rfl))) hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | box hs hi =>
              injection hs
              subst_vars
              exact .box rfl (ihk hle hfr hl (fun _ _ => Or.inl rfl) hi)
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | derefMutBorrow hv hP hr ih =>
      subst_vars
      cases hwrite with
      | derefMutBorrow hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hswc := hsw.read (.derefMutBorrow rfl rfl (.base rfl rfl))
          have ihk := ih hw hkept (hback.imp_left fun h => by simp [Value.PlainAlong] at h)
            hswc hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | mutBorrow hs hsub hi =>
              injection hs
              subst_vars
              have hbk := hback.resolve_left (by simp [Value.PlainAlong])
              exact .mutBorrow rfl ((hw.subtype_back hr.toRead hbk hswc _ ∅).trans hsub)
                (ihk hle hfr hl (fun _ _ => Or.inl rfl) hi)
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | shrLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | shrLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hback' := hback.imp_left fun h => by simpa only [Value.PlainAlong] using h
          have ihk := ih hw hkept hback' (hsw.read (.shrLoan rfl rfl (.base rfl rfl))) hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | shrLoan hs hallow hi =>
              injection hs
              subst_vars
              exact .shrLoan rfl hallow (ihk hle hfr hl (BC.LftSet.cover_ite_insert hcov) hi)
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | fakeMutLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hback' := hback.imp_left fun h => by simpa only [Value.PlainAlong] using h
          have ihk := ih hw hkept hback' (hsw.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hHL
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | fakeMutLoan hs hd hi =>
              injection hs
              subst_vars
              exact .fakeMutLoan rfl hd (ihk hle hfr hl hcov hi)
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | bot | deadMutBorrow | deadShrBorrow
      | shrLoan | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | virtualBottom hv hP hr ih =>
      subst_vars
      cases hwrite with
      | bot hv' hp' hout hw =>
          subst_vars
          intro Γe Αe inside _ _ _ _ _
          exact .bot rfl
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | deadMutBorrow hv hP hr ih =>
      subst_vars
      cases hwrite with
      | deadMutBorrow hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          intro Γe Αe inside _ _ _ _ hf
          cases hf with
          | deadMutBorrow hs hbc =>
              injection hs
              subst_vars
              exact .deadMutBorrow rfl hbc
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | deadShrBorrow hv hP hr ih =>
      subst_vars
      cases hwrite with
      | deadShrBorrow hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          intro Γe Αe inside _ _ _ _ hf
          cases hf with
          | deadShrBorrow hs =>
              injection hs
              subst_vars
              exact .deadShrBorrow rfl
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse | fieldVariants => grind
  | @fieldTuple source inner old vs i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldTuple v new out inner inner' vs i projs Pi hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hcr : Read (.tuple vs) [.field i] inner :=
            .fieldTuple rfl hget rfl (.base rfl rfl)
          have ihk := ih hw (by simpa only [Value.alphaAt, hget] using hkept)
            (hback.imp_left fun h => by
              obtain ⟨w, hw', hp⟩ := h
              rw [hget] at hw'
              cases hw'
              exact hp)
            (hsw.read hcr) (fun η hη => hHL η (hcr.hidden_subset η hη))
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | tuple hs hall =>
              injection hs with hvs
              subst hvs
              refine .tuple rfl fun j hj => ?_
              have hj' : j < vs.length := by simpa using hj
              by_cases hji : i = j
              · subst j
                simp only [List.getElem_set_self]
                exact ihk hle hfr hl hcov (hvalue ▸ hall i hi)
              · simp only [List.getElem_set_ne hji]
                exact hall j hj'
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldAdt | ifThenElse | fieldVariants => grind
  | @fieldAdt source inner old T n cons αs τs vs ηs ζ φ i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldAdt v new out inner inner' T n cons αs τs vs ηs ζ φ i projs Pi
          hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hcr : Read (.adt T n cons αs τs vs ηs ζ φ) [.field i] inner :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          have ihk := ih hw (by simpa only [Value.alphaAt, hget] using hkept)
            (hback.imp_left fun h => by
              obtain ⟨w, hw', hp⟩ := h
              rw [hget] at hw'
              cases hw'
              exact hp)
            (hsw.read hcr) (fun η hη => hHL η (hcr.hidden_subset η hη))
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | adt hs hT hcons hlenτ hn hlenvs hbc hΓh hall =>
              injection hs with h1 h2 h3 h4 h5 h6 h7 h8 h9
              subst h1 h2 h3 h4 h5 h6 h7 h8 h9 hΓh
              have hηl : ∀ η ∈ ηs, η ∈ Γe.live := fun η hη =>
                hl η (hHL η (by simp only [Value.hidden]; exact List.mem_append_left _ hη))
              refine .adt rfl hT hcons hlenτ hn (by simpa using hlenvs) hbc rfl fun j hj => ?_
              have hj' : j < vs.length := by simpa using hj
              by_cases hji : i = j
              · subst j
                simp only [List.getElem_set_self]
                exact ihk (BC.Ctx.Le.extend_anchor_of_live hle hηl)
                  (by rw [extend_anchor_frozen']; exact hfr)
                  (fun x hx => BC.LftCtx.live_extend_anchor (hl x hx))
                  (BC.LftSet.allowed_extend_anchor hcov
                    (fun η hη _ hn => absurd (hηl η hη) hn))
                  (hvalue ▸ hall i hi)
              · simp only [List.getElem_set_ne hji]
                exact hall j hj'
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | ifThenElse | fieldVariants => grind
  | @fieldVariants source inner old T n τs vs V i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldVariants v new out inner inner' T n τs vs V i projs Pi hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hcr : Read (.variants T n τs vs V) [.field i] inner :=
            .fieldVariants rfl hget rfl (.base rfl rfl)
          have ihk := ih hw (by simpa only [Value.alphaAt, hget] using hkept)
            (hback.imp_left fun h => by simp [Value.PlainAlong] at h)
            (hsw.read hcr) (fun η hη => hHL η (hcr.hidden_subset η hη))
          intro Γe Αe inside hle hfr hl hcov hf
          cases hf with
          | variants hs hall hbc =>
              injection hs with h1 h2 h3 h4 h5
              subst h1 h2 h3 h4 h5
              refine .variants rfl (fun j hj => ?_) hbc
              have hj' : j < vs.length := by simpa using hj
              by_cases hji : i = j
              · subst j
                simp only [List.getElem_set_self]
                exact ihk hle hfr hl hcov (hvalue ▸ hall i hi)
              · simp only [List.getElem_set_ne hji]
                exact hall j hj'
          | _ => simp_all only [reduceCtorEq]
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind

/-- **Node-level preservation of `Env.PhiFoldExists` by `Value.EndLifetimes`**: an ADT after
    Reorg-EndLifetimes comes from an ADT with the same constructor flag, hidden lifetimes and `φ`
    (only the anchor and the annotations change). -/
theorem Value.EndLifetimes.adt_keeps {D : BC.DeclCtx} {Γ : LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') {T : String} {n : Nat} {c : Bool} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hv' : v' = .adt T n c hdr τs υs ηs ζ φ) :
    ∃ hdr₀ τs₀ υs₀ ζ₀, v = .adt T n c hdr₀ τs₀ υs₀ ηs ζ₀ φ := by
  cases h with
  | adt hv hv₂ =>
      rw [hv'] at hv₂
      injection hv₂ with h1 h2 h3 h4 h5 h6 h7 h8 h9
      subst_vars
      exact ⟨_, _, _, _, rfl⟩
  | cons hv hv₂ =>
      rw [hv'] at hv₂
      injection hv₂ with h1 h2 h3 h4 h5 h6 h7 h8 h9
      subst_vars
      exact ⟨_, _, _, _, rfl⟩
  | lit _ hv₂ | var _ hv₂ | mutLoan _ hv₂ | cyclicMutLoan _ hv₂ | fakeMutLoan _ hv₂
  | shrLoan _ hv₂ | shrBorrow _ hv₂ | deadShrBorrowNone _ hv₂ | deadShrBorrowSome _ hv₂
  | resBorrow _ hv₂ | activatedResBorrow _ hv₂ | cyclicResBorrow _ hv₂ | resLoan _ hv₂
  | activatedResLoan _ hv₂ | cyclicResLoan _ hv₂ | box _ hv₂ | botNone _ hv₂ | botSome _ hv₂
  | tuple _ hv₂ | mutBorrow _ hv₂ | deadMutBorrowNone _ hv₂ | deadMutBorrowSome _ hv₂
  | cyclicMutBorrow _ hv₂ | pinnedMutBorrow _ hv₂
  | virtualMutLoan _ hv₂ | fnPtr _ hv₂ | ifThenElse _ hv₂ | variants _ hv₂ =>
      rw [hv'] at hv₂
      cases hv₂

/-- A fold read in `Ω` with no hidden lifetime exposes no Forget-MB fold: its `Value.HeadersOk`
    holds at every context, index and position. -/
theorem Env.PhiFoldExists.headersOk_noHidden {Ω : Env} (hφ : Ω.PhiFoldExists)
    {D : BC.DeclCtx} {Δ : TyVarCtx} {π : Path} {T : String} {n : Nat}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ζ : Option Lifetime}
    {φ : Bool} (hr : EnvRead Ω π (.adt T n false hdr τs vs [] ζ φ)) :
    ∀ Γe Αe inside, (Value.adt T n false hdr τs vs [] ζ φ).HeadersOk D Δ Γe Αe inside := by
  cases φ with
  | false => exact fun _ _ _ => by simp [Value.HeadersOk]
  | true => exact absurd rfl (hφ hr)

/-- `Value.ForgetKept` from `Value.FoldsKept`, for a new value below the old one in BC: its BC
    image stays forgettable (`BC.Subtype.forgettable_leftRecCS`), and its folded values meet
    `Value.FoldsOk` (`transportForgettableBackwardFolds`). The old value's exposed Forget-MB folds
    have BC-forgettable headers (`hhdr`): a Forget-MB fold (`φ = true`) has no BC premise on its
    header, so without `hhdr` the statement is FALSE (a new value folded with `φ = false` over the
    same view, `reports/bc3-inv-beta-prime.md` §4.1). -/
theorem Value.ForgetKept.of_foldsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v w : Value} {ad : Bool} (hD : D.WellFormed)
    (hk : v.FoldsKept D Δ Γ Α w)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet), BC.Subtype D Δ.toBC Γ' Α' w.toBC v.toBC)
    (hhdr : ∀ Γe Αe inside, v.HeadersOk D Δ Γe Αe inside)
    (hwfv : v.WellFormed D Δ Γ Α ad) (hwfw : w.WellFormed D Δ Γ Α true)
    {Γv : LftCtx} (hal : w.AllValidLifetimes Γv) (hHL : w.HiddenLive Γ) :
    v.ForgetKept D Δ Γ Α w := by
  intro Γe Αe inside hle hfr hl hcov hf
  have hHLe : w.HiddenLive Γe := fun η hη => hl η (hHL η hη)
  have hwE : w.WellFormed D Δ Γe Α true :=
    hwfw.mono hD hle hfr (fun h => nomatch h) (fun η _ h => hl η h)
  have hbc : BC.Forgettable D Δ.toBC Γe Αe inside w.toBC :=
    BC.Subtype.forgettable_leftRecCS (hback Γe Αe)
      (hf.toBC_of_headers hwfv (hhdr Γe Αe inside))
  have hfo := hk hle hl hcov hf.foldsOk
  cases inside with
  | true =>
      exact (transportForgettableBackwardFolds (Α := Α) hD hwE hal rfl
        hbc.change_alpha_inside hHLe hfo.change_alpha_inside).change_alpha_inside
  | false =>
      have hwE' : w.WellFormed D Δ Γe Αe true :=
        hwE.change_alpha_of_hidden (fun β hβ => (hcov β hβ).resolve_left (by simp))
          (fun η hη _ hn => absurd (hHLe η hη) hn)
      exact transportForgettableBackwardFolds hD hwE' hal rfl hbc hHLe hfo

/-- The nodes at which `WriteRead.subtype_write` reads the forgettability transfer of the
    written node: a reserved loan that is no longer reserved, a virtual bottom and a dead borrow
    (whose retained value is constrained as the value of a bottom). -/
def Value.KeptStop : Value → Prop
  | .resLoan false .. => True
  | .bot .. => True
  | .deadMutBorrow .. => True
  | .deadShrBorrow .. => True
  | _ => False

/-- The path `P` enters no `Value.KeptStop` node of `v`. -/
def Value.KeptFreeAlong : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => ¬ v.KeptStop ∧ ∀ c, v.childAt e = some c → c.KeptFreeAlong P

theorem Value.not_keptFreeAlong_cons {v c : Value} {e : PathElem} {Q : PathElems}
    (hc : v.childAt e = some c) (h : ¬ c.KeptFreeAlong Q) : ¬ v.KeptFreeAlong (e :: Q) :=
  fun hk => h (hk.2 c hc)

theorem Value.not_keptFreeAlong_stop {v : Value} {e : PathElem} {Q : PathElems}
    (h : v.KeptStop) : ¬ v.KeptFreeAlong (e :: Q) :=
  fun hk => hk.1 h

/-- **`WriteRead.subtype_write` with the forgettability transfer asked only where it is read**:
    the transfer `old.ForgetKept … new` is read only at the reserved loans that are no longer
    reserved and at the virtual bottoms on the write path (`Value.KeptStop`), which a pin path
    never enters (`Value.PinAlong.keptFreeAlong`, `RevealFit.lean`). -/
theorem WriteRead.subtype_write_guarded {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed) {Γv : LftCtx} (hnv : new.AllValidLifetimes Γv)
    (hread : WriteRead source P old)
    (hwrite : Write source P new target)
    (hwf : source.WellFormed D Δ Γ Α)
    (hvalid : source.loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ old new)
    (hkept : ¬ source.KeptFreeAlong P → old.ForgetKept D Δ Γ (Value.alphaAt Γ Α source P) new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hsv : source.AllValidLifetimes Γv) (hHL : source.HiddenLive Γ) :
    Subtype D Δ Γ Α Λ source target := by
  induction hread generalizing Α Λ target with
  | ifThenElse hv hP hr ih =>
      subst_vars
      cases hwrite with
      | ifThenElse hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .ifThenElse rfl rfl
            (ih hw hwf.1 (by simpa only [Value.loanSet, Value.loans] using hvalid)
              hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.1 hHL) (.reflOld rfl)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | fieldVariants => grind
  | @resLoan source inner old P Q res vis ℓ a₀ b₀ b a p f ts hv hP hr ih =>
      subst_vars
      cases hwrite with
      | @resLoan source new target c c' res vis ℓ a₀ b₀ b a p f ts P Q hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hid : ℓ ∈ Λ := hvalid (by simp [Value.loanSet, Value.loans])
          have hinnerRead : Read (.resLoan res ℓ a₀ a p c vis b₀ b f ts) [.loan] c :=
            .resLoan rfl rfl (.base rfl rfl)
          have hs := ih hw hwf.2.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback
            hsv.2.2.2.2.1 hHL
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.2.1.weak hD) Γ ∅
          refine .resLoan rfl rfl (.refl) (.refl) (.refl)
            ?_ (List.prefix_refl _) hwf.2.2.2.2.2.2.1 ?_ ?_ ?_
            hwf.2.2.2.2.2.2.2.2.1
          · simpa only [Finset.insert_eq_of_mem hid] using hs
          · intro hh
            exact (hwf.2.2.2.2.2.2.2.1 hh).1
          · intro hh
            exact hr.forgetKept hw (hkept (Value.not_keptFreeAlong_stop (by subst hh; trivial))) (Or.inr hback)
              (hwf.2.2.2.1.weak hD) hHL (BC.Ctx.Le.refl Γ)
              subset_rfl (fun _ h => h) (fun _ _ => Or.inl rfl) (hwf.2.2.2.2.2.2.2.1 hh).2.2
          · intro hh
            exact hb.trans (hwf.2.2.2.2.2.2.2.1 hh).2.1
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | @activatedResLoan source inner old P Q a b p c f hv hP hr ih =>
      subst_vars
      cases hwrite with
      | activatedResLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hs := ih hw hwf.2.2.1
            (by simpa only [Value.loanSet, Value.loans] using hvalid) hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2.2.1 hHL
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.1.weak hD) Γ Α
          exact .activatedResLoan rfl rfl (.refl) hwf.1 hs (hb.trans hwf.2.2.2)
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | @activatedResBorrow source inner old P Q a b p f hv hP hr ih =>
      subst_vars
      cases hwrite with
      | activatedResBorrow hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hs := ih hw hwf.2.1
            (by simpa only [Value.loanSet, Value.loans] using hvalid) hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2.2.1 hHL
          have hb := hw.subtype_back hr.toRead hback (hwf.2.1.weak hD) Γ Α
          exact .activatedResBorrow rfl rfl (.refl) hs (hb.trans hwf.2.2)
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | base hP hv =>
      subst_vars
      cases hwrite with
      | base hp hout =>
          subst_vars
          exact hsub
      | deadMutBorrow | deadShrBorrow
      | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @derefBox source inner old P Q hv hP hr ih =>
      subst_vars
      cases hwrite with
      | derefBox hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .box rfl rfl (ih hw hwf (by simpa [Value.loanSet, Value.loans] using hvalid)
            hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv hHL)
      | base | var | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @derefMutBorrow source inner old P Q ℓ α₀ α τ_p_0 τ_p hv hP hr ih =>
      subst_vars
      cases hwrite with
      | @derefMutBorrow v new out ℓ α₀ α τ_p_0 τ_p inner inner' projs Pi hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hid : ℓ ∈ Λ := hvalid (by simp [Value.loanSet, Value.loans])
          have hv : inner.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by simpa only [Value.loanSet_mutBorrow] using
              Finset.mem_insert_of_mem hj)
          have hs := ih hw hwf.2.2.2.1 hv hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2.2.2.2 hHL
          exact .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
            (by simpa only [Finset.insert_eq_of_mem hid] using hs)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @shrLoan source inner old P Q vis ℓ α hv hP hr ih =>
      subst_vars
      cases hwrite with
      | @shrLoan v new out inner inner' vis ℓ α projs Pi hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hid : ℓ ∈ Λ := hvalid (by simp [Value.loanSet, Value.loans])
          have hinnerRead : Read (.shrLoan vis ℓ α inner) [.loan] inner :=
            .shrLoan rfl rfl (.base rfl rfl)
          have hs := ih hw hwf.2 (hinnerRead.loanSet_subset.trans hvalid) hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2 hHL
          refine .shrLoan rfl rfl (.reflOld rfl) ?_ ?_
          · intro hhidden
            rcases hwf.1 hhidden with ⟨hfalse, hdead⟩ | ⟨β, hβ, hle, hlive⟩
            · cases hfalse
            · exact Or.inr ⟨β, hβ, hle⟩
          · simpa only [Finset.insert_eq_of_mem hid] using hs
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | fakeMutLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .fakeMutLoan rfl rfl (.reflOld rfl)
            (ih hw hwf (by simpa [Value.loanSet, Value.loans] using hvalid) hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2 hHL)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | fieldTuple
      | fieldAdt | fieldVariants | ifThenElse => grind
  | @virtualBottom source inner old P Q τ hv hP hr ih =>
      subst_vars
      cases hwrite with
      | @bot v new out inner inner' τ projs Pi hv' hp' hout hw =>
          injection hv' with hoption hτ
          injection hoption
          injection hp'
          subst_vars
          have hinnerRead : Read (.bot (some inner) τ) [.bot] inner :=
            .bot rfl rfl (.base rfl rfl)
          have hs := ih hw hwf.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv hHL
          have hwf' := hwf.2.2.1.subtype hD hs hHL
          have hf := hr.forgetKept hw
            (hkept (Value.not_keptFreeAlong_stop trivial)) (Or.inr hback) (hwf.2.2.1.weak hD) hHL (BC.Ctx.Le.refl Γ)
            subset_rfl (fun _ h => h)
            (by first
              | exact fun _ _ => Or.inl rfl
              | exact fun β hβ => Or.inr (Or.inr ⟨β, hβ, BC.LftLe.reflOld rfl⟩)) hwf.1
          have hc := CompatType.subtype hD hwf.2.1 hs hwf.2.2.1.to_allowDead hwf'
          exact .botBotValue rfl rfl (.refl) hs hf hc
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @deadMutBorrow source inner old P Q α τ_p_0 τ_p τ_c_0 τ_c hv hP hr ih =>
      /- The write lands inside the value retained by a dead borrow, entered through
         `PathElem.bot` exactly as for a virtual bottom. -/
      subst_vars
      cases hwrite with
      | @deadMutBorrow v new out inner inner' α τ_p_0 τ_p τ_c_0 τ_c projs Pi hv' hp' hout hw =>
          injection hv' with hα hτ_p_0 hτ_p hτ_c_0 hτ_c hoption
          injection hoption
          injection hp'
          subst_vars
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf₀, hct₀, hwfI⟩ := hwf
          have hinnerRead : Read (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some inner)) [.bot] inner :=
            .deadMutBorrow rfl rfl (.base rfl rfl)
          have hs := ih hw hwfI (hinnerRead.loanSet_subset.trans hvalid) hsub
            (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2.2.2.2.2 hHL
          have hwf' := hwfI.subtype hD hs hHL
          have hf := hr.forgetKept hw (hkept (Value.not_keptFreeAlong_stop trivial)) (Or.inr hback)
            (hwfI.weak hD) hHL
            (BC.Ctx.Le.refl Γ) subset_rfl (fun _ h => h)
            (by first
              | exact fun _ _ => Or.inl rfl
              | exact fun β hβ => Or.inr (Or.inr ⟨β, hβ, BC.LftLe.reflOld rfl⟩)) hf₀
          have hc := CompatType.subtype hD hct₀ hs hwfI.to_allowDead hwf'
          exact .deadMutBorrowValue rfl rfl (BC.LftLe.refl) (.refl) (.refl) hs hf hc
      | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @deadShrBorrow source inner old P Q α τ₀ τ hv hP hr ih =>
      /- The write lands inside the value retained by a dead borrow, entered through
         `PathElem.bot` exactly as for a virtual bottom. -/
      subst_vars
      cases hwrite with
      | @deadShrBorrow v new out inner inner' α τ₀ τ projs Pi hv' hp' hout hw =>
          injection hv' with hα hτ₀ hτ hoption
          injection hoption
          injection hp'
          subst_vars
          obtain ⟨h₁, h₂, h₃, h₄, hf₀, hct₀, hwfI⟩ := hwf
          have hinnerRead : Read (.deadShrBorrow α τ₀ τ (some inner)) [.bot] inner :=
            .deadShrBorrow rfl rfl (.base rfl rfl)
          have hs := ih hw hwfI (hinnerRead.loanSet_subset.trans hvalid) hsub
            (fun h => hkept (Value.not_keptFreeAlong_cons rfl h)) hback hsv.2.2.2 hHL
          have hwf' := hwfI.subtype hD hs hHL
          have hf := hr.forgetKept hw (hkept (Value.not_keptFreeAlong_stop trivial)) (Or.inr hback)
            (hwfI.weak hD) hHL
            (BC.Ctx.Le.refl Γ) subset_rfl (fun _ h => h)
            (by first
              | exact fun _ _ => Or.inl rfl
              | exact fun β hβ => Or.inr (Or.inr ⟨β, hβ, BC.LftLe.reflOld rfl⟩)) hf₀
          have hc := CompatType.subtype hD hct₀ hs hwfI.to_allowDead hwf'
          exact .deadShrBorrowValue rfl rfl (BC.LftLe.refl) (.refl) hs hf hc
      | deadMutBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @fieldTuple source inner old vs i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldTuple v new out inner inner' vs i projs Pi hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : inner.WellFormed D Δ Γ Α := hvalue ▸ Values.WellFormed.get hwf i hi
          have hsv_i : inner.AllValidLifetimes Γv := hvalue ▸ Values.AllValidLifetimes.get hsv i hi
          have hinnerRead : Read (.tuple vs) [.field i] inner :=
            .fieldTuple rfl hget rfl (.base rfl rfl)
          have hs := ih hw hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub)
            (fun h => by
              simpa only [Value.alphaAt, hget] using
                hkept (Value.not_keptFreeAlong_cons (by simpa [Value.childAt] using hget) h)) hback hsv_i
            (fun η hη => hHL η (hinnerRead.hidden_subset η hη))
          exact .tuple rfl rfl (by simp) (subtype_set_fields hget hvalid hs)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldAdt | fieldVariants | ifThenElse => grind
  | @fieldAdt source inner old T n cons αs τs vs ηs ζ φ i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldAdt v new out inner inner' T n cons αs τs vs ηs ζ φ i projs Pi
          hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : inner.WellFormed D Δ Γ Α :=
            hvalue ▸ Values.WellFormed.get hwf.adt_values i hi
          have hsv_i : inner.AllValidLifetimes Γv := by
            have hvs : Values.AllValidLifetimes Γv vs := by
              cases αs with
              | none => exact hsv.2
              | some _ => exact hsv.2.2.2.2
            exact hvalue ▸ Values.AllValidLifetimes.get hvs i hi
          have hinnerRead : Read (.adt T n cons αs τs vs ηs ζ φ) [.field i] inner :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          have hs := ih hw hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub)
            (fun h => by
              simpa only [Value.alphaAt, hget] using
                hkept (Value.not_keptFreeAlong_cons (by simpa [Value.childAt] using hget) h)) hback hsv_i
            (fun η hη => hHL η (hinnerRead.hidden_subset η hη))
          have hwf_i' := hwf_i.subtype hD hs
          have hb := hw.subtype_back hr.toRead hback (hwf_i.weak hD) (Γ.killOpt ζ) Α
          have hvalid' : (Value.tuple vs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨T_d, hT, hshape, hαs, hτs, hcBound, hcons, hnc, -, -, hhas, -, -⟩ := hwf
          have hη : ηs ≠ [] → cons = false ∧ cons = false := by
            intro hne
            cases cons with
            | false => exact ⟨rfl, rfl⟩
            | true => exact absurd (hcons rfl).1 hne
          have hφ : φ = (φ && !cons) := by
            cases cons with
            | false => simp
            | true => simp [(hcons rfl).2.2]
          have hζ : ζ = (if cons then none else ζ) := by
            cases cons with
            | false => simp
            | true => simp [(hcons rfl).2.1]
          refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl) ?_ hη hφ hζ
            (fun h => absurd rfl h) (by simp) (subtype_set_fields hget hvalid' hs) ?_
          · intro xs θ ys θ' hx hy
            have he := Option.some.inj (hx.symm.trans hy)
            cases he
            exact ⟨rfl, .reflOld rfl⟩
          · intro hconsF
            have hsome : ∃ ls, αs = some ls := by
              cases αs with
              | none =>
                  have htrue := hshape.mpr rfl
                  simp [hconsF] at htrue
              | some ls => exact ⟨ls, rfl⟩
            obtain ⟨⟨ls, θ₀⟩, rfl⟩ := hsome
            refine ⟨T_d, ls, θ₀, rfl, fun h => absurd (h.symm.trans hconsF) (by decide), hT,
              (hαs ls θ₀ rfl).1, hcBound, (hnc hconsF).1, ?_⟩
            intro σ hσ j hj hj'
            subst hσ
            simp only [hconsF, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
              at hhas
            have hjE : j < (T_d.fieldTypesExists n ls τs (ηs.map some)).length := by
              simpa [BC.TypeDecl.fieldTypesExists, BC.Constructor.types] using hj'
            have htype := hhas trivial j (by simpa using hj) hjE
            simp only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map]
              at htype
            by_cases hji : j = i
            · subst j
              rw [List.getElem_set_self]
              rw [hvalue] at htype
              exact BC.Subtype.trans hb htype
            · simpa only [HasType, List.getElem_set, if_neg (Ne.symm hji)] using htype
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldVariants | ifThenElse => grind
  | @fieldVariants source inner old T n τs vs V i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldVariants v new out inner inner' T n τs vs V i projs Pi
          hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : inner.WellFormed D Δ Γ Α :=
            hvalue ▸ Values.WellFormed.get hwf.2.2 i hi
          have hsv_i : inner.AllValidLifetimes Γv :=
            hvalue ▸ Values.AllValidLifetimes.get hsv.1 i hi
          have hinnerRead : Read (.variants T n τs vs V) [.field i] inner :=
            .fieldVariants rfl hget rfl (.base rfl rfl)
          have hs := ih hw hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub)
            (fun h => by
              simpa only [Value.alphaAt, hget] using
                hkept (Value.not_keptFreeAlong_cons (by simpa [Value.childAt] using hget) h)) hback hsv_i
            (fun η hη => hHL η (hinnerRead.hidden_subset η hη))
          have hvalid' : (Value.tuple vs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨T_dF, hdF, -, hbcF, -⟩ := hwf.2.1
          exact Subtype.variants_same hdF hbcF.toL hwf.1 (by simp)
            (subtype_set_fields hget hvalid' hs)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind

/-- Lift a chosen indexed ordinary subtype through a writable physical path.
    The reverse BC refinement supplies declared field typing (even for folded
    ancestors) and retained-bottom forgettability; neither follows from shared
    typing alone. The fixed freshness supply protects all unchanged siblings. -/
theorem WriteRead.subtype_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed) {Γv : LftCtx} (hnv : new.AllValidLifetimes Γv)
    (hread : WriteRead source P old)
    (hwrite : Write source P new target)
    (hwf : source.WellFormed D Δ Γ Α)
    (hvalid : source.loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ old new)
    (hkept : old.ForgetKept D Δ Γ (Value.alphaAt Γ Α source P) new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hsv : source.AllValidLifetimes Γv) (hHL : source.HiddenLive Γ) :
    Subtype D Δ Γ Α Λ source target :=
  hread.subtype_write_guarded hD hnv hwrite hwf hvalid hsub (fun _ => hkept) hback hsv hHL

/-- A physical write below a named root assembles a complete binding retarget,
    retaining the chosen replacement's strict local WF and actual linkage. -/
theorem EnvWrite.retargetNamed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π) Ω.loanSet old new)
    (hkept : old.ForgetKept D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π) new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π))
    (halNew : new.AllValidLifetimes (Env.hctx Γ Ω))
    (hmbNew : new.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsbNew : new.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hbotFree : PathElem.bot ∉ π.projs) (hac : old.ACKept new) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings := by
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst v
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hwfRoot := hwf.bindingsWf (b, root) (List.mem_of_getElem? hget)
      have hr := hread root hlook
      simp only [Env.alphaAt, hlook] at hsub hwfNew hkept
      have hHL : root.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
        (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
      have hs := hr.subtype_write hwf.declsWf halNew hw hwfRoot
        hrootRead.loanSet_subset hsub hkept hback (hwf.allLive_read_hctx hrootRead) hHL
      have hwfOut := hw.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hwf.declsWf hs)
        hwfNew
      have halOut := (hwf.allLive_read_hctx hrootRead).write hw halNew
      have hmbOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbNew
      have hsbOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbNew
      exact RetargetedBindings.updateNamed hwf hget (Env.binder_of_findVarPos hfind hget)
        hs halOut hwfOut hmbOut hsbOut (hw.acKept hr.toRead hbotFree hac)

/-- Full preservation for the particular physical replacement selected below a named current-frame
    root, including every global linkage and counted acyclicity obligation, for a replacement
    keeping the fields of the folded values hiding a lifetime (`Value.FoldFieldsKept`) at a
    position visible in its root: the residual kill-steps come from
    `RetargetedBindings.residualKillStepsOn` with `S = {π.pos}`
    (`reports/bc3-hcs-design-v17.md` R24.2, consumer (iii-c)). -/
theorem Write.viewKept_of_visible {Γ : LftCtx} :
    ∀ {P : PathElems} {root old new out : Value},
      Write root P new out → Read root P old → root.VisibleAlong P →
      old.ViewKept Γ new → root.ViewKept Γ out
  | [], _, _, _, _, hw, hr, _, hvk => by
      have he := Write.det hw (.base rfl rfl)
      subst he
      cases Read.det hr (.base rfl rfl)
      exact hvk
  | e :: P, root, old, new, out, hw, hr, hvis, hvk => by
      obtain ⟨c, hce, hcv⟩ := Value.visibleAlong_cons.mp hvis
      obtain ⟨c₁, hc₁, hrc⟩ := Read.cons_iff.mp hr
      cases hw with
      | base hne => cases hne
      | var h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | derefBox h1 h2 h3 hw' =>
          subst h1 h3
          cases h2
          simp only [Value.visibleChildAt, Option.some.injEq] at hce
          simp only [Value.childAt, Option.some.injEq] at hc₁
          subst hce hc₁
          exact Value.ViewKept.of_box (Write.viewKept_of_visible hw' hrc hcv hvk)
      | derefMutBorrow h1 h2 h3 hw' =>
          subst h1 h3
          cases h2
          simp only [Value.visibleChildAt, Option.some.injEq] at hce
          simp only [Value.childAt, Option.some.injEq] at hc₁
          subst hce hc₁
          exact Value.ViewKept.of_mutBorrow (Write.viewKept_of_visible hw' hrc hcv hvk)
      | cyclicMutBorrow h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | pinnedMutBorrow h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | virtualMutLoan h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | fakeMutLoan h1 h2 h3 hw' =>
          subst h1 h3
          cases h2
          simp only [Value.visibleChildAt, Option.some.injEq] at hce
          simp only [Value.childAt, Option.some.injEq] at hc₁
          subst hce hc₁
          exact Value.ViewKept.of_fakeMutLoan (Write.viewKept_of_visible hw' hrc hcv hvk)
      | bot h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | deadMutBorrow h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | deadShrBorrow h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | shrLoan h1 h2 h3 hw' =>
          subst h1 h3
          cases h2
          simp only [Value.visibleChildAt, Option.some.injEq] at hce
          simp only [Value.childAt, Option.some.injEq] at hc₁
          subst hce hc₁
          exact Value.ViewKept.of_shrLoan (Write.viewKept_of_visible hw' hrc hcv hvk)
      | activatedResBorrow h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hw' =>
          subst h1 h3
          cases h2
          cases res with
          | false => simp [Value.visibleChildAt] at hce
          | true =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hce
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hce hc₁
              exact Value.ViewKept.of_resLoanTrue (Write.viewKept_of_visible hw' hrc hcv hvk)
      | activatedResLoan h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | cyclicResLoan h1 _ _ _ =>
          subst h1; cases e with | _ => simp [Value.visibleChildAt] at hce
      | @fieldTuple _ _ _ w w' vs k _ _ h1 hget h2 h3 hw' =>
          subst h1 h3
          cases h2
          simp only [Value.visibleChildAt, hget, Option.some.injEq] at hce
          simp only [Value.childAt, hget, Option.some.injEq] at hc₁
          subst hce hc₁
          refine Value.ViewKept.of_tuple (by simp) fun j hj hj' => ?_
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem_set_self]
            have hget' : vs[j] = w := (List.getElem?_eq_some_iff.mp hget).2
            rw [hget']
            exact Write.viewKept_of_visible hw' hrc hcv hvk
          · rw [List.getElem_set_ne (Ne.symm hjk)]
            exact Value.ViewKept.refl Γ vs[j]
      | @fieldAdt _ _ _ w w' T n cons hdr τs vs ηs ζ φ k _ _ h1 hget h2 h3 hw' =>
          subst h1 h3
          cases h2
          cases cons with
          | false => simp [Value.visibleChildAt] at hce
          | true =>
              simp only [Value.visibleChildAt, hget, Option.some.injEq] at hce
              simp only [Value.childAt, hget, Option.some.injEq] at hc₁
              subst hce hc₁
              refine Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
                (fun _ => rfl) (fun _ => rfl)
                (fun e he => by cases e with | field j => exact absurd rfl (he j) | _ => rfl)
                List.length_set.symm
                (fun _ hf => by
                  rcases hf with ⟨_, _, _, _, _, _, _, _, h, -⟩
                  cases h)
                id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
                (fun _ j hj _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hj] at ho; exact ho)
                (fun _ j hj' _ _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hj']; exact ho)
                fun j hj hj' => ?_
              by_cases hjk : j = k
              · subst hjk
                rw [List.getElem_set_self]
                have hget' : vs[j] = w := (List.getElem?_eq_some_iff.mp hget).2
                rw [hget']
                exact Write.viewKept_of_visible hw' hrc hcv hvk
              · rw [List.getElem_set_ne (Ne.symm hjk)]
                exact Value.ViewKept.refl Γ vs[j]
      | @fieldVariants _ _ _ w w' T n τs vs V k _ _ h1 hget h2 h3 hw' =>
          subst h1 h3
          cases h2
          have ⟨hnl, hce'⟩ : n < V.length ∧ vs[k]? = some c := by
            simpa [Value.visibleChildAt] using hce
          rw [hget, Option.some.injEq] at hce'
          simp only [Value.childAt, hget, Option.some.injEq] at hc₁
          subst hce' hc₁
          refine Value.ViewKept.of_variants hnl (by simp) fun j hj hj' => ?_
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem_set_self]
            have hget' : vs[j] = w := (List.getElem?_eq_some_iff.mp hget).2
            rw [hget']
            exact Write.viewKept_of_visible hw' hrc hcv hvk
          · rw [List.getElem_set_ne (Ne.symm hjk)]
            exact Value.ViewKept.refl Γ vs[j]
      | ifThenElse h1 h2 h3 hw' =>
          subst h1 h3
          cases h2
          simp only [Value.visibleChildAt, Option.some.injEq] at hce
          simp only [Value.childAt, Option.some.injEq] at hc₁
          subst hce hc₁
          exact Value.ViewKept.of_ifThenElse (Write.viewKept_of_visible hw' hrc hcv hvk)

theorem BindingsViewKept.update {Γ : LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} (hget : Ω.bindings[i]? = some (b, root))
    (hvk : root.ViewKept Γ out) :
    BindingsViewKept Γ Ω.bindings (Ω.update i out).bindings := by
  unfold BindingsViewKept
  rw [Env.bindings_update Ω i out hget]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
  by_cases hji : j = i
  · subst hji
    simp only [List.get_eq_getElem, List.getElem_set_self]
    have hget' : Ω.bindings[j] = (b, root) := (List.getElem?_eq_some_iff.mp hget).2
    rw [hget']
    exact hvk
  · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hji)]
    exact Value.ViewKept.refl Γ _

theorem EnvWrite.retarget_preservesOn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π) Ω.loanSet old new)
    (hkept : old.ForgetKept D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π) new)
    (hres : old.ResKept new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π))
    (halNew : new.AllValidLifetimes (Env.hctx Γ Ω))
    (hmbNew : new.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsbNew : new.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hlft : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (hbotFree : PathElem.bot ∉ π.projs) (hac : old.ACKept new)
    (hff : old.FoldFieldsKept new)
    (hvk : old.ViewKept (Env.hctx Γ Ω) new)
    (hvis : ∀ root, Ω.lookup π.pos = some root → root.VisibleAlong π.projs) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hc : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hbindings := hwrite.retargetNamed hwf hfind hread hsub hkept hback hwfNew halNew hmbNew
    hsbNew hbotFree hac
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
    exact hfind.1
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  obtain ⟨hhid', hval, hhw'⟩ := RetargetedBindings.hiddenWf_selfref hhw hbindings
  have hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := by
    cases hwrite with
    | base hlook hw hΩ =>
        subst Ω'
        obtain ⟨⟨b, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hr
        subst r
        have hnamed := Env.binder_of_findVarPos hfind hget
        subst hnamed
        refine Env.update_namedView hhw hget fun a ha hh => ?_
        have hin : a ∈ Ω.hidden.toFinset ∩ _ :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh,
            Write.toBC_lifetimes_mono hw (hread _ hlook).toRead hlft ha⟩
        rw [hhw.2.2.1 x _ (List.mem_of_getElem? hget)] at hin
        simp at hin
  have hhw' := hhw' hview
  have hf : Env.RetargetOut_m166A Ω Ω' := by
    cases hwrite with
    | base hlook hw hΩ =>
        subst Ω'
        exact .of_outFrames fun p hp => by
          rwa [Env.outFrames_bindings_update_of_lt Ω _ _ hlt] at hp
  have heq : Ω'.hidden = Ω.hidden := hbindings.hidden_eq
  have hresB : BindingsResKept Ω.bindings Ω'.bindings := by
    cases hwrite with
    | base hlook hw hΩ =>
        subst Ω'
        obtain ⟨⟨b, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hr
        subst r
        exact BindingsResKept.update hget (Write.resKept_of_kept hw (hread _ hlook).toRead hres)
  obtain ⟨hrest, hder⟩ : (∀ j ∉ ({π.pos} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]?) ∧
      ∀ j ∈ ({π.pos} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
        Ω'.bindings[j]? = some q' → q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2 := by
    cases hwrite with
    | base hlook hw hΩ =>
        subst Ω'
        obtain ⟨⟨b, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hr
        subst r
        exact Env.update_residualOn hget
          (Write.foldFieldsKept_of_kept hw (hread _ hlook).toRead hff
            fun _ => InvisibleBorrowsAt.not_hiding_of_visible (hvis _ hlook))
          (Write.resKept_of_kept hw (hread _ hlook).toRead hres)
  -- `outer_prot_forms`: the write is in the current frame, the outer bindings are unchanged
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun hm => by
      rw [Finset.mem_singleton.mp hm] at hj
      omega
  have hoF : Ω'.outFrames = Ω.outFrames := by
    cases hwrite with
    | base _ _ hΩ =>
        subst hΩ
        exact Env.outFrames_update_of_lt_cur_kst Ω _ _ hlt
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    cases hwrite with
    | base _ _ hΩ => subst hΩ; rfl
  have hvkB : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings := by
    cases hwrite with
    | base hlook hw hΩ =>
        subst Ω'
        obtain ⟨⟨b, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hr
        subst r
        exact BindingsViewKept.update hget
          (Write.viewKept_of_visible hw (hread _ hlook).toRead (hvis _ hlook) hvk)
  have hup' : Env.UpWf Γ Ω' := by
    refine (show Env.UpWf Γ Ω by simpa only [Env.consAnonList_nil] using hinv.upWf).congr
      (by rw [hu]) (fun _ h => heq.symm ▸ h) (fun _ h => hbindings.anchors_eq ▸ h) ?_
    cases hwrite with
    | @base root _ hlook hw hΩ =>
        subst Ω'
        obtain ⟨⟨b, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hr
        subst r
        intro y v' hb β hβ
        rw [Env.bindings_update Ω π.pos _ hget] at hb
        obtain ⟨j, hgetj⟩ := List.mem_iff_getElem?.mp hb
        by_cases hjp : j = π.pos
        · subst hjp
          have hltj : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
          rw [List.getElem?_set_self hltj] at hgetj
          cases hgetj
          exact ⟨y, root, List.mem_of_getElem? hget,
            Write.toBC_lifetimes_mono hw (hread _ hlook).toRead hlft hβ⟩
        · rw [List.getElem?_set_ne (Ne.symm hjp)] at hgetj
          exact ⟨y, v', List.mem_of_getElem? hgetj, hβ⟩
  have hdo : Env.OuterProtForms D Δ Γ Ω' :=
    Env.OuterProtForms.of_outerSame (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
      hwrite.curFrame_bindings_length hout
      (fun a => by rw [heq]) (fun p => by rw [hbindings.anchors_eq]) hu
  -- the stored landing clauses likewise (no row `Env.SimKitOpen.subtypeRetarget`, round m197A)
  have hland := hinv.outerSame_m197A hwrite.curFrame_bindings_length hout
    (fun a => by rw [heq]) (fun p => by rw [hbindings.anchors_eq])
  exact hbindings.simInvariant_of_sim_resOnO hwf.declsWf hinv hhid' hval hhw' hf
    hwrite.curFrame_bindings_length
    (hinv.outerRevealedCovered.envWrite_of_lt_hctx hwrite hlt (fun a => by
      simp only [Env.consAnonList_nil, heq])
      (by simpa only [Env.consAnonList_nil] using hbindings.hctx_eq hu))
    hresB hvkB hview {π.pos} hrest hder
    (.of_curFrame hwrite.curFrame_bindings_length fun j hj => (Finset.mem_singleton.mp hj) ▸ hlt)
    hdo (hp3f := fun _ => hland.1) (hplf := fun _ => hland.2)
    (hksf := fun _ => Env.SimKitKS.of_outerSame hinv hwrite.curFrame_bindings_length hout
      (fun a => by rw [heq]) (fun p => by rw [hbindings.anchors_eq]) hu)
    /- round m248B: `outer_unexposed` (a current-frame write) -/
    (houf := fun _ => hinv.outerUnexposed_outerSame_m248B hwrite.curFrame_bindings_length hout
      (fun p => by rw [hbindings.anchors_eq]))
    /- round m354A: `outer_nf_syn` (outer bindings kept) -/
    (hnff := fun _ => hinv.outerNFSyn_outerSame_m354A hwrite.curFrame_bindings_length hout
      (fun a => by rw [heq]) (fun p => by rw [hbindings.anchors_eq]))
    (hmbf := fun _ => hinv.outerMbSyn_outerSame_m367B hwrite.curFrame_bindings_length hout
      (fun a => by rw [heq]) (fun p => by rw [hbindings.anchors_eq])) hup' hu

end BorrowCheck.LLBCA

end
