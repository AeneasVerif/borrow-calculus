module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic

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
      have hsourceField := Values.WellFormed.get hsource.1 _ hi
      have htargetField := Values.WellFormed.get htarget.1 _ (by simpa using hi)
      rw [hvalue] at hsourceField
      rw [List.getElem_set_self (by simpa using hi)] at htargetField
      exact ⟨Values.WellFormed.set hsource.1 hi
        (ih hsourceField htargetField (by simpa only [Value.alphaAt, hget] using hnew)),
        htarget.2⟩

private theorem Write.mutBorrow_header {source new : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {current : Value}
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
  | bot hv hp hout hinner => cases hout
  | fieldTuple hv hget hp hout hinner
  | fieldAdt hv hget hp hout hinner => cases hout

private theorem Write.sharedBorrow_no_child {source new : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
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
  | bot hv hp hout hinner => cases hout
  | fieldTuple hv hget hp hout hinner
  | fieldAdt hv hget hp hout hinner => cases hout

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
  · exact .refl (by simp [Ne.symm hji])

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
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (.refl rfl) hb
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl hb (.refl rfl)
  | @resLoan source new target c c' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.toBC])
          | true => exact .refl (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            (ih (hread.after_step rfl) hback hsw.1 _) (.refl rfl)
  | @cyclicResLoan source new target c c' vis ℓ β₀ β f ts P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      cases vis with
      | false => exact .refl (by simp only [Value.toBC])
      | true => exact .refl (by simp only [Value.toBC])
  | activatedResLoan hv hP hout hi ih | activatedResBorrow hv hP hout hi ih =>
      subst_vars
      intro Α
      exact .refl (by simp only [Value.toBC])
  | base hP hout =>
      subst_vars
      have heq := Read.det hread (.base rfl rfl)
      subst old
      exact hback
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      intro Α
      exact .refl (by simp only [Value.toBC])
  | derefBox hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .box rfl rfl (ih (hread.after_step rfl) hback hsw Α)
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (ih (hread.after_step rfl) hback hsw.2.1 _)
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (ih (hread.after_step rfl) hback hsw Α)
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step rfl) hback hsw
      cases vis with
      | false => simpa only [Value.toBC] using hb Α
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.refl rfl) (hb (insert α Α))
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
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs τ_h_0? i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hread.after_step (by simpa [Value.childAt] using hget)) hback
        (Values.WeakWellFormed.get hsw.2.1 hget) Α
      cases cons with
      | false =>
          cases αs with
          | none => exact .refl (by simp only [Value.toBC])
          | some αs => exact .refl (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (by simp) ?_
          intro j hj
          simpa only [List.getElem_map] using
            toBC_set_subtypes hget hb j (by simpa using hj)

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

private theorem LftCtx.seal_toLftCtx (Γ : LftCtx) : Γ.seal.toLftCtx = Γ.toLftCtx := rfl

private theorem LftCtx.seal_seal (Γ : LftCtx) : Γ.seal.seal = Γ.seal := rfl

private theorem subtypeSequence.of_toLftCtx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} (heq : Γ.toLftCtx = Γ'.toLftCtx) :
    ∀ {τ : BC.Value} {τs : List BC.Value},
      subtypeSequence D Δ Γ Α τ τs → subtypeSequence D Δ Γ' Α τ τs
  | _, [], _ => trivial
  | _, _ :: _, ⟨hs, hrest⟩ => ⟨heq ▸ hs, subtypeSequence.of_toLftCtx_eq heq hrest⟩

/-- Lift a chosen indexed ordinary subtype through a writable physical path.
    The reverse BC refinement supplies declared field typing (even for folded
    ancestors) and retained-bottom forgettability; neither follows from shared
    typing alone. The fixed freshness supply protects all unchanged siblings. -/
private theorem WriteRead.subtype_write_seal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed) {Γv : LftCtx} (hnv : new.AllValidLifetimes Γv)
    (hread : WriteRead source P old)
    (hwrite : Write source P new target) (hfree : target.ListsFree Γ.toLftCtx)
    (hwf : source.WellFormed D Δ Γ Α)
    (hvalid : source.loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ.seal (Value.alphaAt Γ Α source P) Λ old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hsv : source.AllValidLifetimes Γv) :
    Subtype D Δ Γ.seal Α Λ source target := by
  induction hread generalizing Α Λ target with
  | ifThenElse hv hP hr ih =>
      subst_vars
      cases hwrite with
      | ifThenElse hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .ifThenElse rfl rfl
            (ih hw (hfree.read (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1
              (by simpa only [Value.loanSet, Value.loans] using hvalid)
              hsub hback hsv.1) (.refl rfl)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt => grind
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
          have hfcl := hfree.read (.resLoan rfl rfl (.base rfl rfl))
          have hs := ih hw hfcl hwf.2.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub hback
            hsv.2.2.2.2.1
          have hwf' := hwf.2.2.2.1.subtype hD hs.unseal
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.2.1.weak hD) Γ ∅
          refine .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            ?_ (List.prefix_refl _)
            (subtypeSequence.of_toLftCtx_eq (LftCtx.seal_toLftCtx Γ).symm hwf.2.2.2.2.2.2.1)
            ?_ ?_ ?_ hwf.2.2.2.2.2.2.2.2.1
          · simpa only [Finset.insert_eq_of_mem hid, LftCtx.seal_toLftCtx] using hs
          · intro hh
            exact (hwf.2.2.2.2.2.2.2.1 hh).1
          · intro hh
            have hfc := (hwf.2.2.2.2.2.2.2.1 hh).2.2.toBC hwf.2.2.2.1
            have hcv := Value.AllValidLifetimes.write hsv.2.2.2.2.1 hw hnv
            have hf := transportForgettableBackward_of_listsFree hD hwf' hcv hfcl rfl
              (BC.Subtype.forgettable_leftRecCS
                (hb.mono_alpha (Finset.empty_subset _)) hfc.change_alpha_inside)
            exact Forgettable.of_toLftCtx_eq (LftCtx.seal_toLftCtx Γ).symm hf.change_alpha_inside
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
          have hs := ih hw (hfree.read (.activatedResLoan rfl rfl (.base rfl rfl))) hwf.2.2.1
            (by simpa only [Value.loanSet, Value.loans] using hvalid) hsub hback hsv.2.2.1
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.1.weak hD) Γ Α
          exact .activatedResLoan rfl rfl (.refl rfl) hwf.1 hs (hb.trans hwf.2.2.2)
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | @activatedResBorrow source inner old P Q a b p f hv hP hr ih =>
      subst_vars
      cases hwrite with
      | activatedResBorrow hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hs := ih hw (hfree.read (.activatedResBorrow rfl rfl (.base rfl rfl))) hwf.2.1
            (by simpa only [Value.loanSet, Value.loans] using hvalid) hsub hback hsv.2.2.1
          have hb := hw.subtype_back hr.toRead hback (hwf.2.1.weak hD) Γ Α
          exact .activatedResBorrow rfl rfl (.refl rfl) hs (hb.trans hwf.2.2)
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | base hP hv =>
      subst_vars
      cases hwrite with
      | base hp hout =>
          subst_vars
          exact hsub
      | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
  | @derefBox source inner old P Q hv hP hr ih =>
      subst_vars
      cases hwrite with
      | derefBox hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .box rfl rfl (ih hw (hfree.read (.derefBox rfl rfl (.base rfl rfl))) hwf
            (by simpa [Value.loanSet, Value.loans] using hvalid) hsub hback hsv)
      | base | var | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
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
          have hs := ih hw (hfree.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1 hv
            hsub hback hsv.2.2.2.2
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (by simpa only [Finset.insert_eq_of_mem hid, LftCtx.seal_toLftCtx] using hs)
      | base | var | derefBox
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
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
          have hs := ih hw (hfree.read (.shrLoan rfl rfl (.base rfl rfl))) hwf.2
            (hinnerRead.loanSet_subset.trans hvalid) hsub hback hsv.2
          refine .shrLoan rfl rfl (.refl rfl) ?_ ?_
          · intro hhidden
            rcases hwf.1 hhidden with ⟨hfalse, hdead⟩ | ⟨β, hβ, hle, hlive⟩
            · cases hfalse
            · exact Or.inr ⟨β, hβ, hle⟩
          · simpa only [Finset.insert_eq_of_mem hid, LftCtx.seal_seal] using hs
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | fieldTuple | fieldAdt | ifThenElse => grind
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | fakeMutLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .fakeMutLoan rfl rfl (.refl rfl)
            (ih hw (hfree.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hwf
              (by simpa [Value.loanSet, Value.loans] using hvalid) hsub hback hsv.2)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | bot | shrLoan | fieldTuple
      | fieldAdt | ifThenElse => grind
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
          have hfc := hfree.read (.bot rfl rfl (.base rfl rfl))
          have hs := ih hw hfc hwf.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub hback hsv
          have hwf' := hwf.2.2.1.subtype hD hs.unseal
          have hb := hw.subtype_back hr.toRead hback (hwf.2.2.1.weak hD) Γ Α
          have hcv := Value.AllValidLifetimes.write (w := inner) hsv hw hnv
          have hf := transportForgettableBackward_of_listsFree hD hwf' hcv hfc rfl
            (BC.Subtype.forgettable_leftRecCS
              hb (hwf.1.toBC hwf.2.2.1))
          have hc := CompatType.subtype hD hwf.2.1 hs.unseal hwf.2.2.1.to_allowDead hwf'
          exact .botBotValue rfl rfl (.refl rfl) hs
            (Forgettable.of_toLftCtx_eq (LftCtx.seal_toLftCtx Γ).symm hf) hc
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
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
          have hs := ih hw
            (hfree.read (.fieldTuple rfl (List.getElem?_set_self hi) rfl (.base rfl rfl))) hwf_i
            (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub) hback hsv_i
          exact .tuple rfl rfl (by simp) (subtype_set_fields hget hvalid hs)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldAdt | ifThenElse => grind
  | @fieldAdt source inner old T n cons αs τs vs ηs τ_h_0? i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldAdt v new out inner inner' T n cons αs τs vs ηs τ_h_0? i projs Pi
          hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : inner.WellFormed D Δ Γ Α :=
            hvalue ▸ Values.WellFormed.get hwf.1 i hi
          have hsv_i : inner.AllValidLifetimes Γv := by
            have hvs : Values.AllValidLifetimes Γv vs := by
              cases αs with
              | none => exact hsv.1
              | some _ => exact hsv.2.2.1
            exact hvalue ▸ Values.AllValidLifetimes.get hvs i hi
          have hinnerRead : Read (.adt T n cons αs τs vs ηs τ_h_0?) [.field i] inner :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          have hs := ih hw
            (hfree.read (.fieldAdt rfl (List.getElem?_set_self hi) rfl (.base rfl rfl))) hwf_i
            (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub) hback hsv_i
          have hwf_i' := hwf_i.subtype hD hs.unseal
          have hb := hw.subtype_back hr.toRead hback (hwf_i.weak hD) Γ Α
          have hvalid' : (Value.tuple vs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨-, -, T_d, hT, hshape, hn, -, hαs, hηsW, hfold, -, -, htypes, -, hpinNone⟩ := hwf
          refine .adt rfl rfl hshape hshape ?_ (fun _ hne => ⟨T_d, hT, hηsW.resolve_left hne⟩)
            rfl (fun _ _ => .refl rfl) ?_ (fun hc => hpinNone (Or.inl hc))
            (fun _ h => by rw [h.2]; rfl) (by simp) (subtype_set_fields hget hvalid' hs) ?_
          · cases cons with
            | true => exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
            | false => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · intro xs ys hx hy
            have he := Option.some.inj (hx.symm.trans hy)
            cases he
            exact .refl rfl
          · intro hcons
            have hsome : ∃ ls, αs = some ls := by
              cases αs with
              | none =>
                  have htrue := hshape.mpr rfl
                  simp [hcons] at htrue
              | some ls => exact ⟨ls, rfl⟩
            obtain ⟨ls, rfl⟩ := hsome
            have hlenη : ηs.length = (T_d.ctorExists n).length := by
              rcases hηsW with h0 | hl
              · by_cases hex : T_d.ctorExists n = []
                · rw [h0, hex]
                · exact absurd h0 (hfold ⟨hcons, hex⟩)
              · exact hl
            refine ⟨T_d, ls, rfl, hT, hαs ls rfl, hn, hlenη, ?_⟩
            intro τf hτf j hj hj'
            subst hτf
            have htype := htypes ls ⟨rfl, hcons⟩ j (by simpa using hj) hj'
            by_cases hji : j = i
            · subst j
              rw [List.getElem_set_self]
              rw [hvalue] at htype
              exact BC.Subtype.trans hb htype
            · simpa only [HasType, List.getElem_set, if_neg (Ne.symm hji),
                LftCtx.seal_toLftCtx] using htype
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | ifThenElse => grind

/-- Lift a chosen indexed ordinary subtype through a writable physical path, from a
    step derivable in the sealed context (a step below a shared loan is checked at
    `Γ.seal`, Subtype-SharedLoan). -/
theorem WriteRead.subtype_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed) {Γv : LftCtx} (hnv : new.AllValidLifetimes Γv)
    (hread : WriteRead source P old)
    (hwrite : Write source P new target) (hfree : target.ListsFree Γ.toLftCtx)
    (hwf : source.WellFormed D Δ Γ Α)
    (hvalid : source.loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ.seal (Value.alphaAt Γ Α source P) Λ old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hsv : source.AllValidLifetimes Γv) :
    Subtype D Δ Γ Α Λ source target :=
  (hread.subtype_write_seal hD hnv hwrite hfree hwf hvalid hsub hback hsv).unseal

/-- A *plain* write-read path: it only dereferences boxes and mutable borrows, enters fake
    mutable loans and reserved loans that are still reserved, and selects the fields of
    tuples and of unfolded ADT values. It enters no shared loan, virtual bottom, conditional,
    activated reservation or folded ADT value, so a write along it is lifted by the unsealed
    congruence rules of subtyping alone. Proof-only. -/
inductive PlainRead : Value → PathElems → Value → Prop where
  | base : ∀ {v out : Value} {Pi : PathElems},
      Pi = [] → out = v → PlainRead v Pi out
  | derefBox : ∀ {v inner out : Value} {Pi Q : PathElems},
      v = .box inner → Pi = .deref :: Q →
      PlainRead inner Q out → PlainRead v Pi out
  | derefMutBorrow : ∀ {v current out : Value}
      {Pi Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p current →
      Pi = .deref :: Q →
      PlainRead current Q out → PlainRead v Pi out
  | fakeMutLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {α : Option Lifetime},
      v = .fakeMutLoan α inner → Pi = .loan :: Q →
      PlainRead inner Q out → PlainRead v Pi out
  | resLoan : ∀ {v inner out : Value} {Pi Q : PathElems} {vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value},
      v = .resLoan true ℓ α₀ α p inner vis β₀ β f ts → Pi = .loan :: Q →
      PlainRead inner Q out → PlainRead v Pi out
  | fieldTuple : ∀ {v v_i out : Value} {vs : List Value}
      {i : Nat} {Pi Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i →
      Pi = .field i :: Q →
      PlainRead v_i Q out → PlainRead v Pi out
  | fieldAdt : ∀ {v v_i out : Value} {T : String} {n : Nat}
      {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
      {τ_h_0? : Option BC.Value} {i : Nat} {Pi Q : PathElems},
      v = .adt T n true αs τs vs ηs τ_h_0? → vs[i]? = some v_i →
      Pi = .field i :: Q →
      PlainRead v_i Q out → PlainRead v Pi out

theorem PlainRead.toWriteRead {v out : Value} {Pi : PathElems}
    (h : PlainRead v Pi out) : WriteRead v Pi out := by
  induction h with
  | base hPi hout => exact .base hPi hout
  | derefBox hv hPi _ ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hPi _ ih => exact .derefMutBorrow hv hPi ih
  | fakeMutLoan hv hPi _ ih => exact .fakeMutLoan hv hPi ih
  | resLoan hv hPi _ ih => exact .resLoan hv hPi ih
  | fieldTuple hv hget hPi _ ih => exact .fieldTuple hv hget hPi ih
  | fieldAdt hv hget hPi _ ih => exact .fieldAdt hv hget hPi ih

/-- Along a plain path, the index of the enclosing shared loans stays empty. -/
theorem PlainRead.alphaAt_empty {Γ : BC.LftCtx} {v out : Value} {Pi : PathElems}
    (h : PlainRead v Pi out) : Value.alphaAt Γ ∅ v Pi = ∅ := by
  induction h with
  | base hPi _ =>
      subst hPi
      rfl
  | derefBox hv hPi _ ih =>
      subst hv hPi
      exact ih
  | derefMutBorrow hv hPi _ ih =>
      subst hv hPi
      simpa [Value.alphaAt, BC.LftSet.filterLe] using ih
  | fakeMutLoan hv hPi _ ih =>
      subst hv hPi
      exact ih
  | resLoan hv hPi _ ih =>
      subst hv hPi
      simpa [Value.alphaAt, BC.LftSet.filterLe] using ih
  | fieldTuple hv hget hPi _ ih =>
      subst hv hPi
      simpa only [Value.alphaAt, hget] using ih
  | fieldAdt hv hget hPi _ ih =>
      subst hv hPi
      simpa only [Value.alphaAt, hget] using ih

/-- **Lift a chosen indexed subtype through a plain path, in the unsealed context.** Unlike
    `WriteRead.subtype_write`, the step `old ≤ new` may be one that only an unsealed context
    derives (an unfold of a constructor with existential lifetimes), and no reverse BC
    refinement `toBC(new) ≤ toBC(old)` is needed: a plain path crosses no node whose rule
    checks its content against a stored type. -/
theorem PlainRead.subtype_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hread : PlainRead source P old)
    (hwrite : Write source P new target)
    (hwf : source.WellFormed D Δ Γ Α)
    (hvalid : source.loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ old new) :
    Subtype D Δ Γ Α Λ source target := by
  induction hread generalizing Α Λ target with
  | base hP hv =>
      subst_vars
      cases hwrite with
      | base hp hout =>
          subst_vars
          exact hsub
      | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
  | @derefBox source inner old P Q hv hP hr ih =>
      subst_vars
      cases hwrite with
      | derefBox hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .box rfl rfl (ih hw hwf (by simpa [Value.loanSet, Value.loans] using hvalid)
            hsub)
      | base | var | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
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
          have hs := ih hw hwf.2.2.2.1 hv hsub
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (by simpa only [Finset.insert_eq_of_mem hid] using hs)
      | base | var | derefBox
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | fieldAdt | ifThenElse => grind
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      cases hwrite with
      | fakeMutLoan hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          exact .fakeMutLoan rfl rfl (.refl rfl)
            (ih hw hwf (by simpa [Value.loanSet, Value.loans] using hvalid) hsub)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | bot | shrLoan | fieldTuple
      | fieldAdt | ifThenElse => grind
  | @resLoan source inner old P Q vis ℓ a₀ b₀ b a p f ts hv hP hr ih =>
      subst_vars
      cases hwrite with
      | @resLoan source new target c c' res vis ℓ a₀ b₀ b a p f ts P Q hv' hp' hout hw =>
          injection hv'
          injection hp'
          subst_vars
          have hid : ℓ ∈ Λ := hvalid (by simp [Value.loanSet, Value.loans])
          have hinnerRead : Read (.resLoan true ℓ a₀ a p c vis b₀ b f ts) [.loan] c :=
            .resLoan rfl rfl (.base rfl rfl)
          have hs := ih hw hwf.2.2.2.1 (hinnerRead.loanSet_subset.trans hvalid) hsub
          refine .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            ?_ (List.prefix_refl _) hwf.2.2.2.2.2.2.1
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            hwf.2.2.2.2.2.2.2.2.1
          simpa only [Finset.insert_eq_of_mem hid] using hs
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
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
          have hinnerRead : Read (.tuple vs) [.field i] inner :=
            .fieldTuple rfl hget rfl (.base rfl rfl)
          have hs := ih hw hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub)
          exact .tuple rfl rfl (by simp) (subtype_set_fields hget hvalid hs)
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldAdt | ifThenElse => grind
  | @fieldAdt source inner old T n αs τs vs ηs τ_h_0? i P Q hv hget hP hr ih =>
      subst_vars
      cases hwrite with
      | @fieldAdt v new out inner inner' T n cons αs τs vs ηs τ_h_0? i projs Pi
          hv' hget' hp' hout hw =>
          injection hv'
          injection hp' with he htail
          injection he
          subst_vars
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : inner.WellFormed D Δ Γ Α :=
            hvalue ▸ Values.WellFormed.get hwf.1 i hi
          have hinnerRead : Read (.adt T n true αs τs vs ηs τ_h_0?) [.field i] inner :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          have hs := ih hw hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub)
          have hvalid' : (Value.tuple vs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨-, -, T_d, hT, hshape, -, -, -, hηsW, -, -, -, -, -, hpinNone⟩ := hwf
          refine .adt rfl rfl hshape hshape (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
            (fun _ hne => ⟨T_d, hT, hηsW.resolve_left hne⟩)
            rfl (fun _ _ => .refl rfl) ?_ (fun hc => hpinNone (Or.inl hc))
            (fun _ h => by cases h.2) (by simp) (subtype_set_fields hget hvalid' hs) ?_
          · intro xs ys hx hy
            have he := Option.some.inj (hx.symm.trans hy)
            cases he
            exact .refl rfl
          · intro hcons
            cases hcons
      | base | var | derefBox | derefMutBorrow
      | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | fieldTuple | ifThenElse => grind

/-- (A1) for a root after a sealed physical replacement below it: the replacement keeps the
    hidden lists of the replaced value (`Subtype.listsKept`). -/
private theorem Write.listsFree_retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω : Env} {i : Nat} {root out old new : Value}
    {P : PathElems} (hhid : Env.HiddenWf Γ Ω) (hrootRead : EnvRead Ω ⟨i, []⟩ root)
    (hr : WriteRead root P old) (hw : Write root P new out)
    (hsub : Subtype D Δ Γ.seal Α Λ old new) : out.ListsFree Γ.toLftCtx := by
  have hoRead := hr.toRead
  have hlwOld := (hhid.listsWf.2.read (hrootRead.append hoRead)).1
  have hnew := (hsub.listsKept rfl hlwOld).2
  refine (hhid.listsFree hrootRead).of_subset fun η hη => ?_
  rcases Finset.mem_union.mp (Write.hiddenLists_subset hw hη) with h | h
  · exact h
  · exact hoRead.hiddenLists_subset (hnew h)

/-- A physical write below a named root assembles a complete binding retarget,
    retaining the chosen replacement's strict local WF and actual linkage. -/
theorem EnvWrite.retargetNamed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : Env.HiddenWf Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ Γ.seal (Ω.alphaAt Γ π) Ω.loanSet old new)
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
      have hs := hr.subtype_write hwf.declsWf halNew hw
        (Write.listsFree_retarget hhid hrootRead hr hw hsub) hwfRoot
        hrootRead.loanSet_subset hsub hback (hwf.allLive_of_envRead hrootRead)
      have hwfOut := hw.wellFormed_strict hwfRoot (hwfRoot.subtype hwf.declsWf hs) hwfNew
      have halOut := (hwf.allLive_of_envRead hrootRead).write hw halNew
      have hmbOut : out.MutBorrowLinked D Δ Γ Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hrootRead) hmbNew
      have hsbOut : out.SharedBorrowLinked D Δ Γ Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hrootRead) hsbNew
      exact RetargetedBindings.updateNamed hwf hget (Env.binder_of_findVarPos hfind hget)
        hs halOut hwfOut hmbOut hsbOut

/-- `hidden_wf` after a sealed physical replacement below a named root whose BC view adds no
    lifetime to the BC view of the replaced value: the sealed retarget keeps the hidden lists
    (`Subtype.listsKept`), so no new hidden lifetime is listed, and the BC view of the root adds
    no lifetime. -/
theorem EnvWrite.retarget_hiddenWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : Env.HiddenWf Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ Γ.seal (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (halNew : new.AllValidLifetimes Γ)
    (hlft : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    Env.HiddenWf Γ Ω' ∧ Ω'.hiddenLists ⊆ Ω.hiddenLists := by
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst v
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hwfRoot := hwf.bindingsWf (b, root) (List.mem_of_getElem? hget)
      have hr := hread root hlook
      simp only [Env.alphaAt, hlook] at hsub
      have hs := hr.subtype_write_seal hwf.declsWf halNew hw
        (Write.listsFree_retarget hhid hrootRead hr hw hsub) hwfRoot
        hrootRead.loanSet_subset hsub hback (hwf.allLive_of_envRead hrootRead)
      have hsubset := hw.toBC_lifetimes_subset_of (S := ∅) hr.toRead
        (by simpa only [Finset.union_empty] using hlft)
      rw [Finset.union_empty] at hsubset
      refine ⟨hhid.update_of_subset hget (hs.listsKept rfl) hsubset, ?_⟩
      obtain ⟨hlw, -⟩ := hhid.listsWf.2.read hrootRead
      intro η hη
      rcases Finset.mem_union.mp (Env.hiddenLists_update_subset Ω π.pos out hη) with h | h
      · exact h
      · exact Env.hiddenLists_subset_of_lookup hlook ((hs.listsKept rfl hlw).2 h)

/-- Full preservation for the particular physical replacement selected below a
    named current-frame root, including every global linkage and counted
    acyclicity obligation. -/
theorem EnvWrite.retarget_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ Γ.seal (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ Γ (Ω.alphaAt Γ π))
    (halNew : new.AllValidLifetimes Γ)
    (hmbNew : new.MutBorrowLinked D Δ Γ Ω)
    (hsbNew : new.SharedBorrowLinked D Δ Γ Ω)
    (hlft : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hc : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hbindings := hwrite.retargetNamed hwf hhid hfind hread hsub hback hwfNew halNew hmbNew hsbNew
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
    exact hfind.1
  obtain ⟨hhid', hlists⟩ :=
    EnvWrite.retarget_hiddenWf hwf hhid hwrite hread hsub hback halNew hlft
  have hview : Env.OuterFramesViewFrozen Γ Ω' := by
    have h : Env.OuterFramesViewFrozen Γ (Env.consAnonList [] Ω) := hinv.core.outerView
    rw [Env.consAnonList_nil] at h
    cases hwrite with
    | base _ _ hΩ =>
        subst Ω'
        exact h.update_of_lt hlt hlists
  have hkept : Env.OuterFramesInitsKept Γ Ω' := by
    have h : Env.OuterFramesInitsKept Γ (Env.consAnonList [] Ω) := hinv.core.outerKept
    rw [Env.consAnonList_nil] at h
    cases hwrite with
    | base _ _ hΩ =>
        subst Ω'
        exact h.update_of_lt hlt hlists
  exact hbindings.simInvariant_of_permissive_hiddenWf hwf.declsWf hwf.mono_allowDead
    hinv.core.anonDroppable hc hinv.borrowDepAcyclic hview hkept
    hhid'

end BorrowCheck.LLBCA

end
