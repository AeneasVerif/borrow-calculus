module

public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.BC.Proofs.Basic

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
  | cyclicMutBorrow hv hP hout hinner ih =>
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
      have hsourceField := Values.WellFormed.get hsource.2.1 _ hi
      have htargetField := Values.WellFormed.get htarget.2.1 _ (by simpa using hi)
      rw [hvalue] at hsourceField
      rw [List.getElem_set_self (by simpa using hi)] at htargetField
      exact ⟨htarget.1, Values.WellFormed.set hsource.2.1 hi
        (ih hsourceField htargetField (by simpa only [Value.alphaAt, hget] using hnew)),
        htarget.2.2⟩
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
  | @fieldAdt source new target inner inner' T n cons αs τs vs i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step (by simpa [Value.childAt] using hget)) hback
        (Values.WeakWellFormed.get hsw.2.1 hget) Α
      cases cons with
      | false =>
          cases αs with
          | none => exact .reflOld (by simp only [Value.toBC])
          | some αs => exact .reflOld (by simp only [Value.toBC])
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

private theorem Read.loanSet_subset {v w : Value} {P : PathElems} (h : Read v P w) :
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

private theorem subtype_set_fields {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hsv : source.AllValidLifetimes Γv) :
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
              hsub hback hsv.1) (.refl)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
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
          have hs := ih hw hwf.2.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub hback
            hsv.2.2.2.2.1
          have hwf' := hwf.2.2.2.1.subtype hD hs
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.2.1.weak hD) Γ ∅
          refine .resLoan rfl rfl (.refl) (.refl) (.refl)
            ?_ (List.prefix_refl _) hwf.2.2.2.2.2.2.1 ?_ ?_ ?_
            hwf.2.2.2.2.2.2.2.2.1
          · simpa only [Finset.insert_eq_of_mem hid] using hs
          · intro hh
            exact (hwf.2.2.2.2.2.2.2.1 hh).1
          · intro hh
            have hfc := (hwf.2.2.2.2.2.2.2.1 hh).2.2.toBC hwf.2.2.2.1
            have hcv := Value.AllValidLifetimes.write hsv.2.2.2.2.1 hw hnv
            have hf := transportForgettableBackward hD hwf' hcv rfl
              (BC.Subtype.forgettable_leftRecCS
                (hb.mono_alpha (Finset.empty_subset _)) hfc.change_alpha_inside)
            exact hf.change_alpha_inside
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
            (by simpa only [Value.loanSet, Value.loans] using hvalid) hsub hback hsv.2.2.1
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
            (by simpa only [Value.loanSet, Value.loans] using hvalid) hsub hback hsv.2.2.1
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
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | @derefBox source inner old P Q hv hP hr ih =>
      subst_vars
      cases hwrite with
      | derefBox hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .box rfl rfl (ih hw hwf (by simpa [Value.loanSet, Value.loans] using hvalid)
            hsub hback hsv)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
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
          have hs := ih hw hwf.2.2.2.1 hv hsub hback hsv.2.2.2.2
          exact .mutBorrow rfl rfl (.refl) (.refl)
            (by simpa only [Finset.insert_eq_of_mem hid] using hs)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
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
          have hs := ih hw hwf.2 (hinnerRead.loanSet_subset.trans hvalid) hsub hback hsv.2
          refine .shrLoan rfl rfl (.refl) ?_ ?_
          · intro hhidden
            rcases hwf.1 hhidden with ⟨hfalse, hdead⟩ | ⟨β, hβ, hle, hlive⟩
            · cases hfalse
            · exact Or.inr ⟨β, hβ, hle⟩
          · simpa only [Finset.insert_eq_of_mem hid] using hs
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => grind
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | fakeMutLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .fakeMutLoan rfl rfl (.refl)
            (ih hw hwf (by simpa [Value.loanSet, Value.loans] using hvalid) hsub hback hsv.2)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | bot | shrLoan | fieldTuple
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
          have hs := ih hw hwf.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub hback hsv
          have hwf' := hwf.2.2.1.subtype hD hs
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.1.weak hD) Γ Α
          have hcv := Value.AllValidLifetimes.write (w := inner) hsv hw hnv
          have hf := transportForgettableBackward hD hwf' hcv rfl
            (BC.Subtype.forgettable_leftRecCS
              hb (hwf.1.toBC hwf.2.2.1))
          have hc := CompatType.subtype hD hwf.2.1 hs hwf.2.2.1.to_allowDead hwf'
          exact .botBotValue rfl rfl (.refl) hs hf hc
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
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
          have hs := ih hw hwfI (hinnerRead.loanSet_subset.trans hvalid) hsub hback hsv.2.2.2.2.2
          have hwf' := hwfI.subtype hD hs
          have hb := hw.subtype_back hr.toRead hback (hwfI.weak hD) Γ Α
          have hcv := Value.AllValidLifetimes.write (w := inner) hsv.2.2.2.2.2 hw hnv
          have hf := transportForgettableBackward hD hwf' hcv rfl
            (BC.Subtype.forgettable_leftRecCS hb (hf₀.toBC hwfI))
          have hc := CompatType.subtype hD hct₀ hs hwfI.to_allowDead hwf'
          exact .deadMutBorrowValue rfl rfl (BC.LftLe.refl) (.refl) (.refl) hs hf hc
      | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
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
          have hs := ih hw hwfI (hinnerRead.loanSet_subset.trans hvalid) hsub hback hsv.2.2.2
          have hwf' := hwfI.subtype hD hs
          have hb := hw.subtype_back hr.toRead hback (hwfI.weak hD) Γ Α
          have hcv := Value.AllValidLifetimes.write (w := inner) hsv.2.2.2 hw hnv
          have hf := transportForgettableBackward hD hwf' hcv rfl
            (BC.Subtype.forgettable_leftRecCS hb (hf₀.toBC hwfI))
          have hc := CompatType.subtype hD hct₀ hs hwfI.to_allowDead hwf'
          exact .deadShrBorrowValue rfl rfl (BC.LftLe.refl) (.refl) hs hf hc
      | deadMutBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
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
            (by simpa only [Value.alphaAt, hget] using hsub) hback hsv_i
          exact .tuple rfl rfl (by simp) (subtype_set_fields hget hvalid hs)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldAdt | fieldVariants | ifThenElse => grind
  | @fieldAdt source inner old T n cons αs τs vs i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldAdt v new out inner inner' T n cons αs τs vs i projs Pi
          hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : inner.WellFormed D Δ Γ Α :=
            hvalue ▸ Values.WellFormed.get hwf.2.1 i hi
          have hsv_i : inner.AllValidLifetimes Γv := by
            have hvs : Values.AllValidLifetimes Γv vs := by
              cases αs with
              | none => exact hsv
              | some _ => exact hsv.2.2
            exact hvalue ▸ Values.AllValidLifetimes.get hvs i hi
          have hinnerRead : Read (.adt T n cons αs τs vs) [.field i] inner :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          have hs := ih hw hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub) hback hsv_i
          have hwf_i' := hwf_i.subtype hD hs
          have hb := hw.subtype_back hr.toRead hback (hwf_i.weak hD) Γ Α
          have hvalid' : (Value.tuple vs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨T_d, hT, hshape, hαs, hτs, hcBound, hfields⟩ := hwf.1
          refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl) ?_ (by simp)
            (subtype_set_fields hget hvalid' hs) ?_
          · intro xs ys hx hy
            have he := Option.some.inj (hx.symm.trans hy)
            cases he
            exact .refl
          · intro hcons
            have hsome : ∃ ls, αs = some ls := by
              cases αs with
              | none =>
                  have htrue := hshape.mpr rfl
                  simp [hcons] at htrue
              | some ls => exact ⟨ls, rfl⟩
            obtain ⟨ls, rfl⟩ := hsome
            refine ⟨T_d, ls, rfl, hT, hαs ls rfl, hcBound, ?_⟩
            intro σ hσ j hj hj'
            simp only [Option.getD_some] at hfields
            obtain ⟨hlen, hcompat, htypes⟩ := hfields _ rfl
            have hjf : j < (T_d.fieldTypes n ls τs).length := by
              rw [BC.TypeDecl.length_fieldTypes]
              exact hj'
            have htype := htypes hcons j (by simpa using hj) hjf
            have hft : (T_d.fieldTypes n ls τs)[j] =
                BC.Ty.subst σ (T_d.ctor n).fields[j].type := by
              subst hσ
              simp [BC.TypeDecl.fieldTypes, BC.Constructor.types]
            rw [hft] at htype
            by_cases hji : j = i
            · subst j
              rw [List.getElem_set_self]
              rw [hvalue] at htype
              exact BC.Subtype.trans hb htype
            · simpa only [HasType, List.getElem_set, if_neg (Ne.symm hji)] using htype
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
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
            (by simpa only [Value.alphaAt, hget] using hsub) hback hsv_i
          have hvalid' : (Value.tuple vs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨T_dF, hdF, -, hbcF, -⟩ := hwf.2.1
          exact Subtype.variants_same hdF hbcF.toL hwf.1 (by simp)
            (subtype_set_fields hget hvalid' hs)
      | deadMutBorrow | deadShrBorrow
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind

/-- A physical write below a named root assembles a complete binding retarget,
    retaining the chosen replacement's strict local WF and actual linkage. -/
theorem EnvWrite.retargetNamed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ Γ (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ Γ (Ω.alphaAt Γ π))
    (halNew : new.AllValidLifetimes Γ)
    (hmbNew : new.MutBorrowLinked D Δ Γ Ω)
    (hsbNew : new.SharedBorrowLinked D Δ Γ Ω) :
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
      simp only [Env.alphaAt, hlook] at hsub hwfNew
      have hs := hr.subtype_write hwf.declsWf halNew hw hwfRoot
        hrootRead.loanSet_subset hsub hback (hwf.allLive_of_envRead hrootRead)
      have hwfOut := hw.wellFormed_strict hwfRoot (hwfRoot.subtype hwf.declsWf hs) hwfNew
      have halOut := (hwf.allLive_of_envRead hrootRead).write hw halNew
      have hmbOut : out.MutBorrowLinked D Δ Γ Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hrootRead) hmbNew
      have hsbOut : out.SharedBorrowLinked D Δ Γ Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hrootRead) hsbNew
      exact RetargetedBindings.updateNamed hwf hget (Env.binder_of_findVarPos hfind hget)
        hs halOut hwfOut hmbOut hsbOut

/-- Full preservation for the particular physical replacement selected below a
    named current-frame root, including every global linkage and counted
    acyclicity obligation. -/
theorem EnvWrite.retarget_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ Γ (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ Γ (Ω.alphaAt Γ π))
    (halNew : new.AllValidLifetimes Γ)
    (hmbNew : new.MutBorrowLinked D Δ Γ Ω)
    (hsbNew : new.SharedBorrowLinked D Δ Γ Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hc : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hbindings := hwrite.retargetNamed hwf hfind hread hsub hback hwfNew halNew hmbNew hsbNew
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
    exact hfind.1
  have hf : Env.OuterFramesFrozen Γ Ω' := by
    cases hwrite with
    | base hlook hw hΩ =>
        subst Ω'
        exact hinv.core.outerFrozen.update_of_lt hlt
  exact hbindings.simInvariant_of_permissive hwf.declsWf hwf.mono_allowDead
    hinv.core.anonDroppable hc hinv.borrowDepAcyclic hf

end BorrowCheck.LLBCA

end
