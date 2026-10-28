module

public import BorrowCheck.LLBCA.Proofs.AnnotationsWf
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Typing.BCOrigin

@[expose] public section

/-! # BC-origin steps along a write

`Value.write_origin_back` is the BC-origin counterpart of `Value.write_subtype_back`: writing a
value whose BC image is a BC-origin step below the one it replaces (`BCOriginStep`) makes the
BC image of the whole value a BC-origin step below the old one, at every index. Every rule
reassembling the image (`ExtSubtype-Box`, `-MutableBorrow`, `-MutableLoan`, `-SharedLoan`,
`-ReservedLoan`, `-Tuple`, `-Cons`, `-IfThenElse`) is covariant in the child alone; its
lifetime premises are reflexive and its forbidden checks bear on lifetimes of the endpoints,
which the consumed lifetimes avoid. -/

namespace BorrowCheck.LLBCA

/-- No BC image of a subvalue of `v` mentions a lifetime of `C` outside layout annotations
    (`lifetimes_nl`). Proof-only. -/
def Value.ImagesAvoid (C : Finset BC.Lifetime) (v : Value) : Prop :=
  ∀ (P : PathElems) (w : Value), Read v P w → ∀ c ∈ C, c ∉ w.toBC.lifetimes

theorem Value.ImagesAvoid.self {C : Finset BC.Lifetime} {v : Value} (h : v.ImagesAvoid C) :
    ∀ c ∈ C, c ∉ v.toBC.lifetimes :=
  h [] v (.base rfl rfl)

theorem Value.ImagesAvoid.child {C : Finset BC.Lifetime} {v c : Value} {e : PathElem}
    (h : v.ImagesAvoid C) (hc : v.childAt e = some c) : c.ImagesAvoid C :=
  fun P w hr => h (e :: P) w (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.ImagesAvoid.empty (v : Value) : v.ImagesAvoid ∅ :=
  fun _ _ _ c hc => absurd hc (Finset.notMem_empty c)

theorem Value.ImagesAvoid.union {C C' : Finset BC.Lifetime} {v : Value} (h : v.ImagesAvoid C)
    (h' : v.ImagesAvoid C') : v.ImagesAvoid (C ∪ C') := by
  intro P w hr c hc
  rcases Finset.mem_union.mp hc with hc | hc
  case inl => exact h P w hr c hc
  case inr => exact h' P w hr c hc

private theorem not_mem_lifetimes_getElem {α : BC.Lifetime} {τs : List BC.Value}
    (h : α ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) (i : Nat) (hi : i < τs.length) :
    α ∉ τs[i].lifetimes := fun hm =>
  h (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hi, hm⟩))

theorem Value.write_origin_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hback : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC) (hsw : source.AnnotationsWf D Δ.toBC) :
    BCOriginStep D Δ.toBC Γ Α target.toBC source.toBC := by
  revert hread hsw
  induction hwrite generalizing old Α with
  | @ifThenElse source new target current out s b τ_i_0 τ P Q hs hp ht hi ih =>
      intro hr hsw Γe C hle hCH hav
      subst hs; subst hp; subst ht
      have hsw' : current.AnnotationsWf D Δ.toBC := by
        simp only [Value.AnnotationsWf] at hsw
        exact hsw.1
      cases b with
      | false =>
          have h := fun c hc => hav c hc
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or,
            Bool.false_eq_true, if_false] at h
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl
            (.refl rfl rfl (BCOriginStep.noForbidden fun c hc => (h c hc).1.1))
            (ih hback (hr.after_child rfl) hsw' Γe C hle hCH fun c hc => ⟨(h c hc).1.2, (h c hc).2.2⟩)
      | true =>
          have h := fun c hc => hav c hc
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or, if_true] at h
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl rfl
            (ih hback (hr.after_child rfl) hsw' Γe C hle hCH fun c hc => ⟨(h c hc).1.1, (h c hc).2.1⟩)
            (.refl rfl rfl (BCOriginStep.noForbidden fun c hc => (h c hc).1.2))
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hi ih =>
      intro hr hsw Γe C hle hCH hav
      subst hs; subst hp; subst ht
      cases res with
      | false =>
          cases vis with
          | false => exact BCOriginStep.refl (by simp only [Value.toBC]) Γe C hle hCH hav
          | true => exact BCOriginStep.refl (by simp only [Value.toBC]) Γe C hle hCH hav
      | true =>
          have hsw' : current.AnnotationsWf D Δ.toBC := by
            simp only [Value.AnnotationsWf] at hsw
            exact hsw.2.2.2
          have h := fun c hc => hav c hc
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
          simp only [Value.toBC]
          refine .resLoan rfl rfl (.refl rfl) (.refl rfl)
            ⟨BCOriginStep.notForbidden fun c hc => (h c hc).1.1.1.1.1,
              BCOriginStep.notForbidden fun c hc => (h c hc).1.1.1.1.1,
              BCOriginStep.notForbidden fun c hc => (h c hc).1.1.2,
              BCOriginStep.notForbidden fun c hc => (h c hc).1.1.2⟩ ?_
            (ih hback (hr.after_child rfl) hsw' Γe C hle hCH
              fun c hc => ⟨(h c hc).1.1.1.2, (h c hc).2.1.1.2⟩) ?_
          · rw [BCOriginStep.seal_eq]
            exact .refl rfl rfl (BCOriginStep.noForbidden fun c hc => (h c hc).1.1.1.1.2)
          · rw [BCOriginStep.seal_eq]
            exact .refl rfl rfl (BCOriginStep.noForbidden fun c hc => (h c hc).1.2)
  | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      exact BCOriginStep.refl (by simp only [Value.toBC])
  | ghost hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      simpa only [Value.toBC] using ih hback (hr.after_child rfl)
        (by simpa only [Value.AnnotationsWf] using hsw)
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      cases vis with
      | false => exact BCOriginStep.refl (by simp only [Value.toBC])
      | true => exact BCOriginStep.refl (by simp only [Value.toBC])
  | @base value replacement out projs hP hout =>
      intro hread _
      subst_vars
      have hold : old = value := Read.det hread (.base rfl rfl)
      subst old
      exact hback.of_empty_alpha
  | @var source new target inner out name P Q hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact BCOriginStep.refl (by simp only [Value.toBC])
  | @derefBox source new target inner out P Q hsource hP htarget hinner ih =>
      intro hread hsw Γe C hle hCH hav
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hav' : ∀ c ∈ C, c ∉ out.toBC.lifetimes ∧ c ∉ inner.toBC.lifetimes := by
        intro c hc
        have h := hav c hc
        simp only [Value.toBC, BC.Value.lifetimes] at h
        exact h
      simpa only [Value.toBC] using BC.ExtSubtype.box rfl rfl
        (ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw) Γe C hle hCH
          hav')
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p current out P Q
      hsource hP htarget hinner ih =>
      intro hread hsw Γe C hle hCH hav
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have h := fun c hc => hav c hc
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
      simp only [Value.toBC]
      refine .mutBorrow rfl rfl (.refl rfl)
        ⟨BCOriginStep.notForbidden fun c hc => (h c hc).1.1.1,
          BCOriginStep.notForbidden fun c hc => (h c hc).1.1.1⟩ ?_
        (ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2) Γe C hle
          hCH fun c hc => ⟨(h c hc).1.2, (h c hc).2.2⟩)
      rw [BCOriginStep.seal_eq]
      exact .refl rfl rfl (BCOriginStep.noForbidden fun c hc => (h c hc).1.1.2)
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact BCOriginStep.refl (by simp only [Value.toBC])
  | @virtualMutLoan source new target inner out α₀ α τ_f τs P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact BCOriginStep.refl (by simp only [Value.toBC])
  | @fakeMutLoan source new target inner out α P Q
      hsource hP htarget hinner ih =>
      intro hread hsw Γe C hle hCH hav
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have h := fun c hc => hav c hc
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
      simp only [Value.toBC]
      refine .mutLoan rfl rfl (.refl rfl)
        ⟨BCOriginStep.notForbidden fun c hc => (h c hc).1.1,
          BCOriginStep.notForbidden fun c hc => (h c hc).1.1⟩ ?_
      rw [BCOriginStep.seal_eq]
      exact ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw) Γe C hle
        hCH fun c hc => ⟨(h c hc).1.2, (h c hc).2.2⟩
  | @bot source new target inner out τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact BCOriginStep.refl (by simp only [Value.toBC])
  | @shrLoan source new target inner out vis ℓ α P Q
      hsource hP htarget hinner ih =>
      intro hread hsw Γe C hle hCH hav
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hsw' : inner.AnnotationsWf D Δ.toBC := by
        simp only [Value.AnnotationsWf] at hsw
        exact hsw
      cases vis with
      | false =>
          have h := fun c hc => hav c hc
          simp only [Value.toBC] at h
          simp only [Value.toBC]
          exact ih hback hreadInner hsw' Γe C hle hCH h
      | true =>
          have h := fun c hc => hav c hc
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
          simp only [Value.toBC]
          refine .shrLoan rfl rfl (.refl rfl)
            ⟨BCOriginStep.notForbidden fun c hc => (h c hc).1.1,
              BCOriginStep.notForbidden fun c hc => (h c hc).1.1⟩ ?_
          rw [BCOriginStep.restrict_eq]
          exact ih hback hreadInner hsw' Γe C hle hCH fun c hc => ⟨(h c hc).1.2, (h c hc).2.2⟩
  | @fieldTuple source new target component out vs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread hsw Γe C hle hCH hav
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent := Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hsw' : component.AnnotationsWf D Δ.toBC := by
        simp only [Value.AnnotationsWf] at hsw
        exact hsw _ (List.mem_of_getElem? hlookup)
      have h := fun c hc => hav c hc
      simp only [Value.toBC, BC.Value.lifetimes] at h
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp) (BC.ExtLftCtx.split_replicate rfl vs.length) (by simp)
        (fun j hj => ?_)
      have hjv : j < (vs.map Value.toBC).length := by simpa using hj
      have hav' : ∀ c ∈ C, c ∉ ((vs.set index out).map Value.toBC)[j].lifetimes ∧
          c ∉ (vs.map Value.toBC)[j].lifetimes := fun c hc =>
        ⟨not_mem_lifetimes_getElem (h c hc).1 j hj,
          not_mem_lifetimes_getElem (h c hc).2 j hjv⟩
      simp only [List.getElem_replicate]
      by_cases hji : j = index
      case pos =>
        subst j
        have hav'' : ∀ c ∈ C, c ∉ out.toBC.lifetimes ∧ c ∉ component.toBC.lifetimes := by
          intro c hc
          have hx := hav' c hc
          simp only [List.getElem_map, List.getElem_set_self] at hx
          rw [hget] at hx
          exact hx
        simpa [List.getElem_map, List.getElem_set, hi, hget] using
          ih hback hreadInner hsw' Γe C hle hCH hav''
      case neg =>
        have he : ((vs.set index out).map Value.toBC)[j] = (vs.map Value.toBC)[j] := by
          simp [List.getElem_map, List.getElem_set_ne (fun h => hji h.symm)]
        exact .refl he rfl (BCOriginStep.noForbidden fun c hc => (hav' c hc).2)
  | @fieldAdt source new target component out T n? cons αs τs vs ηs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread hsw Γe C hle hCH hav
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent := Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases cons with
      | false =>
          cases αs with
          | none => exact BCOriginStep.refl (by simp only [Value.toBC]) Γe C hle hCH hav
          | some lfts => exact BCOriginStep.refl (by simp only [Value.toBC]) Γe C hle hCH hav
      | true =>
          have hsw' : component.AnnotationsWf D Δ.toBC := by
            simp only [Value.AnnotationsWf] at hsw
            exact hsw.2 _ (List.mem_of_getElem? hlookup)
          have h := fun c hc => hav c hc
          simp only [Value.toBC, BC.Value.lifetimes] at h
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
            (BC.ExtLftCtx.split_replicate rfl vs.length) (by simp) (fun k hk => ?_)
          have hkv : k < (vs.map Value.toBC).length := by simpa using hk
          have hav' : ∀ c ∈ C, c ∉ ((vs.set index out).map Value.toBC)[k].lifetimes ∧
              c ∉ (vs.map Value.toBC)[k].lifetimes := fun c hc =>
            ⟨not_mem_lifetimes_getElem (h c hc).1 k hk,
              not_mem_lifetimes_getElem (h c hc).2 k hkv⟩
          simp only [List.getElem_replicate]
          by_cases hki : k = index
          case pos =>
            subst k
            have hav'' : ∀ c ∈ C, c ∉ out.toBC.lifetimes ∧ c ∉ component.toBC.lifetimes := by
              intro c hc
              have hx := hav' c hc
              simp only [List.getElem_map, List.getElem_set_self] at hx
              rw [hget] at hx
              exact hx
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              ih hback hreadInner hsw' Γe C hle hCH hav''
          case neg =>
            have he : ((vs.set index out).map Value.toBC)[k] =
                (vs.map Value.toBC)[k] := by
              simp [List.getElem_map, List.getElem_set_ne (fun h => hki h.symm)]
            exact .refl he rfl (BCOriginStep.noForbidden fun c hc => (hav' c hc).2)

end BorrowCheck.LLBCA

end
