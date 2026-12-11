/-
  Building blocks for transporting LLBCα sets of variants along BC subtyping
  (proof-only): BC `Subtype-Variants` steps rebuilt from their pointwise data,
  removal of the actual constructor from a set of variants, and the LLBCα
  compositions between constructor applications and sets of variants.
-/
module

public import BorrowCheck.LLBCA.Proofs.VariantsWeak
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.VariantsPointwise
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.Declarations

@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.BC.Variants.lookup_set_none_self (V : List (Option (List BC.Ty)))
    (n : Nat) : BC.Variants.lookup (V.set n none) n = none := by
  by_cases h : n < V.length
  · exact BC.Variants.lookup_set_self h
  · simp only [BC.Variants.lookup, List.getElem?_set]
    simp [h]

theorem _root_.BorrowCheck.BC.Variants.lookup_set_none_eq_some {V : List (Option (List BC.Ty))}
    {n m : Nat} {υs : List BC.Ty} (h : BC.Variants.lookup (V.set n none) m = some υs) :
    m ≠ n ∧ BC.Variants.lookup V m = some υs := by
  by_cases hm : m = n
  · subst hm
    rw [BC.Variants.lookup_set_none_self] at h
    cases h
  · exact ⟨hm, by rwa [BC.Variants.lookup_set_ne hm] at h⟩

theorem _root_.BorrowCheck.BC.Variants.lookup_replicate_none (k m : Nat) :
    BC.Variants.lookup (List.replicate k none) m = none := by
  by_cases h : m < k
  · simp [BC.Variants.lookup, h]
  · simp [BC.Variants.lookup, h]

/-- Setting a variant of a well-formed set of variants to the declared fields of its
    constructor (at `∅` lifetimes) keeps the set well formed. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_set_decl {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (h : (BC.Ty.variants T τs V).WellFormed D Δ) (hd : D.HasTypeDecl T T_d) {n : Nat}
    (hn : n < T_d.constructors.length) :
    (BC.Ty.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormed
      D Δ := by
  cases h with
  | variants hv hτs hd' hlenτ hlenV hσ hlens hcomp hwfs =>
      injection hv with hT hτ hV
      subst hT hτ hV hσ
      obtain rfl := hd.unique hd'
      have hnV : n < V.length := hlenV ▸ hn
      have hself : BC.Variants.lookup (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs))) n =
          some (T_d.fieldTypes n T_d.emptyLftArgs τs) := BC.Variants.lookup_set_self hnV
      have hargs : ∀ v ∈ τs, v.WellFormed D Δ := fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hτs j hj
      refine .variants rfl hτs hd hlenτ (by rw [List.length_set]; exact hlenV)
        rfl ?_ ?_ ?_
      · intro m υs hm
        by_cases hmn : m = n
        · subst hmn
          rw [hself] at hm
          cases hm
          exact (BC.TypeDecl.length_fieldTypes _ _ _ _).symm
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          exact hlens m υs hm
      · intro m υs hm k hk hk'
        by_cases hmn : m = n
        · subst hmn
          rw [hself] at hm
          cases hm
          rw [BC.TypeDecl.getElem_fieldTypes hk hk']
          exact .refl
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          exact hcomp m υs hm k hk hk'
      · intro m υs hm k hk
        by_cases hmn : m = n
        · subst hmn
          rw [hself] at hm
          cases hm
          exact BC.TypeDecl.fieldTypes_wellFormed_of_args hD hd hlenτ hargs k hk
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          exact hwfs m υs hm k hk
  | lit hv | var hv | tuple hv | adt hv | cons hv | mutBorrow hv | shrBorrow hv
  | resBorrow hv | box hv | mutLoan hv | shrLoan hv | resLoan hv | bot hv | symbolic hv
  | ifThenElse hv | fnPtr hv => cases hv

/-- The other variants of a well-formed full set (the actual constructor `n` absent from
    them) form a well-formed set of variants. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_phantom {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {n : Nat} {x : Option (List BC.Ty)} (h : (BC.Ty.variants T τs (V.set n x)).WellFormed D Δ)
    (hnone : BC.Variants.lookup V n = none) :
    (BC.Ty.variants T τs V).WellFormed D Δ := by
  have hset : ∀ m υs, BC.Variants.lookup V m = some υs →
      BC.Variants.lookup (V.set n x) m = some υs := by
    intro m υs hm
    have hmn : m ≠ n := by
      rintro rfl
      rw [hnone] at hm
      cases hm
    rw [BC.Variants.lookup_set_ne hmn]
    exact hm
  cases h with
  | variants hv hτs hd hlenτ hlenV hσ hlens hcomp hwfs =>
      injection hv with hT hτ hV
      subst hT hτ
      rw [← hV] at hlenV hlens hcomp hwfs
      rw [List.length_set] at hlenV
      exact .variants rfl hτs hd hlenτ hlenV hσ (fun m υs hm => hlens m υs (hset m υs hm))
        (fun m υs hm => hcomp m υs (hset m υs hm)) (fun m υs hm => hwfs m υs (hset m υs hm))
  | lit hv | var hv | tuple hv | adt hv | cons hv | mutBorrow hv | shrBorrow hv
  | resBorrow hv | box hv | mutLoan hv | shrLoan hv | resLoan hv | bot hv | symbolic hv
  | ifThenElse hv | fnPtr hv => cases hv

/-- Type arguments of equal shapes, all well formed, are pointwise compatible. -/
theorem _root_.BorrowCheck.BC.Tys.compat_of_shape {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τs τs' : List BC.Ty} (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) (hw' : ∀ τ ∈ τs', τ.WellFormed D Δ)
    (h : τs.map BC.Ty.shape = τs'.map BC.Ty.shape) :
    ∃ hlen : τs.length = τs'.length,
      ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)) := by
  have hlen := BC.Tys.shape_map_length h
  refine ⟨hlen, fun j hj => ?_⟩
  exact BC.Compat.ofShape (hw _ (List.getElem_mem hj)) (hw' _ (List.getElem_mem _))
    (BC.Tys.shape_map_getElem h j hj (hlen ▸ hj))

/-- Well-formedness of a set of variants transported along the premises of
    `Subtype-Variants` (compatibility version): compatible type arguments, variants present
    on both sides with compatible fields, new variants with the declared layout. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_retarget {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl} {τs τs' : List BC.Ty}
    {V V' : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (hw : (BC.Ty.variants T τs V).WellFormed D Δ) (hd : D.HasTypeDecl T T_d)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hVV : V.length = V'.length)
    (hlenμ : ∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      μs.length = μs'.length)
    (hμ : ∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs.length) (hl' : l < μs'.length), BC.Compat D μs[l] μs'[l])
    (hlnew : ∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
      μs'.length = (T_d.ctor m).fields.length)
    (hcnew : ∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
        BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l])
          μs'[l]) :
    (BC.Ty.variants T τs' V').WellFormed D Δ := by
  obtain ⟨hargs, hfields⟩ := hw.variants_inv
  obtain ⟨-, ⟨T_d', hd', hτlen, hVlen, hflen, hfcomp⟩, -⟩ :=
    BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd.unique hd'
  have hargs' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ := fun j hj =>
    (hτs j (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
  have hargs'' : ∀ v ∈ τs', v.WellFormed D Δ := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact hargs' j hj
  have hFF : ∀ m l (hl' : l < (T_d.ctor m).fields.length),
      BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor m).fields[l])
        (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l]) := by
    intro m l hl'
    have hkf : l < (T_d.fieldTypes m T_d.emptyLftArgs τs).length := by
      rw [BC.TypeDecl.length_fieldTypes]
      exact hl'
    have hkf' : l < (T_d.fieldTypes m T_d.emptyLftArgs τs').length := by
      rw [BC.TypeDecl.length_fieldTypes]
      exact hl'
    have h := BC.TypeDecl.fieldTypes_compat_of_args hD hd hτlen hlenτ
      (fun v hv => (hargs v hv).toLayout) (fun v hv => (hargs'' v hv).toLayout)
      (fun j hj => hτs j hj) l hkf hkf'
    rwa [BC.TypeDecl.getElem_fieldTypes hkf hl', BC.TypeDecl.getElem_fieldTypes hkf' hl'] at h
  have hdeclWf : ∀ m l (hl' : l < (T_d.ctor m).fields.length),
      (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l]).WellFormed
        D Δ := by
    intro m l hl'
    have hkf' : l < (T_d.fieldTypes m T_d.emptyLftArgs τs').length := by
      rw [BC.TypeDecl.length_fieldTypes]
      exact hl'
    have h := BC.TypeDecl.fieldTypes_wellFormed_of_args hD hd (by omega) hargs'' l hkf'
    rwa [BC.TypeDecl.getElem_fieldTypes hkf' hl'] at h
  have hcases : ∀ m μs', BC.Variants.lookup V' m = some μs' →
      μs'.length = (T_d.ctor m).fields.length ∧
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l])
            μs'[l] := by
    intro m μs' h'
    cases h : BC.Variants.lookup V m with
    | none => exact ⟨hlnew m μs' ⟨h, h'⟩, hcnew m μs' ⟨h, h'⟩⟩
    | some μs =>
        have hl := hlenμ m μs μs' ⟨h, h'⟩
        have hlf := hflen m μs h
        refine ⟨by omega, fun l hl₁ hl' => ?_⟩
        have hl₀ : l < μs.length := by omega
        exact (hFF m l hl').symm.trans
          ((hfcomp m μs h l hl₀ hl').trans (hμ m μs μs' ⟨h, h'⟩ l hl₀ hl₁))
  refine .variants rfl hargs' hd (by omega) (by omega) rfl
    (fun m μs' h => ((hcases m μs' h).1).symm) (fun m μs' h l hl hl' => (hcases m μs' h).2 l hl hl')
    (fun m μs' h l hl => ?_)
  have hl' : l < (T_d.ctor m).fields.length := by rw [← (hcases m μs' h).1]; exact hl
  exact ((hcases m μs' h).2 l hl hl').wf_fwd hD (hdeclWf m l hl')

/-- `BC.Ty.WellFormed.variants_retarget` on the full sets of a set-of-variants value: the
    actual constructor `n` at its declared fields on both sides, the premises of
    `Subtype-Variants` on the other variants. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_retarget_set {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs τs' : List BC.Ty}
    {V V' : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (hw : (BC.Ty.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormed
      D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hVV : V.length = V'.length)
    (hlenμ : ∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      μs.length = μs'.length)
    (hμ : ∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs.length) (hl' : l < μs'.length), BC.Compat D μs[l] μs'[l])
    (hlnew : ∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
      μs'.length = (T_d.ctor m).fields.length)
    (hcnew : ∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
        BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l])
          μs'[l]) :
    (BC.Ty.variants T τs' (V'.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs')))).WellFormed
      D Δ := by
  obtain ⟨hargs, -⟩ := hw.variants_inv
  obtain ⟨-, ⟨T_d', hd', hτlen, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hVlen
  have hnV : n < V.length := by omega
  have hnV' : n < V'.length := by omega
  have hargs' : ∀ v ∈ τs', v.WellFormed D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (hτs j (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
  refine BC.Ty.WellFormed.variants_retarget hD hw hd hlenτ hτs (by simp [hVV])
    ?_ ?_ ?_ ?_
  · intro m μs μs' ⟨h, h'⟩
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV] at h
      rw [BC.Variants.lookup_set_self hnV'] at h'
      cases h
      cases h'
      simp only [BC.TypeDecl.length_fieldTypes]
    · rw [BC.Variants.lookup_set_ne hmn] at h h'
      exact hlenμ m μs μs' ⟨h, h'⟩
  · intro m μs μs' ⟨h, h'⟩ l hl hl'
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV] at h
      rw [BC.Variants.lookup_set_self hnV'] at h'
      cases h
      cases h'
      exact BC.TypeDecl.fieldTypes_compat_of_args hD hd hτlen hlenτ
        (fun v hv => (hargs v hv).toLayout) (fun v hv => (hargs' v hv).toLayout) hτs l hl hl'
    · rw [BC.Variants.lookup_set_ne hmn] at h h'
      exact hμ m μs μs' ⟨h, h'⟩ l hl hl'
  · intro m μs' ⟨h, h'⟩
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV] at h
      cases h
    · rw [BC.Variants.lookup_set_ne hmn] at h h'
      exact hlnew m μs' ⟨h, h'⟩
  · intro m μs' ⟨h, h'⟩ l hl hl'
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV] at h
      cases h
    · rw [BC.Variants.lookup_set_ne hmn] at h h'
      exact hcnew m μs' ⟨h, h'⟩ l hl hl'

/-- LLBCα `Subtype-Variants`, its new-variant premises read off the well-formed full set
    of the target (its other variants and the actual constructor at its declared fields). -/
theorem Subtype.variants_of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {τs τs' : List BC.Ty} {vs vs' : List Value} {W W' : List (Option (List BC.Ty))}
    (hd : D.HasTypeDecl T T_d) (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hlenW : W.length = W'.length)
    (hwf' : (BC.Ty.variants T τs'
      (W'.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs')))).WellFormedL D Δ.toBC)
    (hnone : BC.Variants.lookup W' n = none)
    (hcont : ∀ m, BC.Variants.lookup W m ≠ none → BC.Variants.lookup W' m ≠ none)
    (hlens : ∀ m υs υs', BC.Variants.lookup W m = some υs ∧ BC.Variants.lookup W' m = some υs' →
      υs.length = υs'.length)
    (hpt : ∀ m υs υs', BC.Variants.lookup W m = some υs ∧ BC.Variants.lookup W' m = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), BC.Subtype D Δ.toBC Γ Α υs[k] υs'[k])
    (hlen : vs.length = vs'.length)
    (hf : ∀ k (hk : k < vs.length),
      Subtype D Δ Γ Α
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k]) :
    Subtype D Δ Γ Α Λ (.variants T n τs vs W) (.variants T n τs' vs' W') := by
  obtain ⟨-, ⟨T_d', hd', hτlen', hlenW', hflen, hfcomp⟩, -⟩ :=
    BC.Ty.WellFormedL.variants_iff.mp hwf'
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenW'
  have hset : ∀ m υs', BC.Variants.lookup W' m = some υs' →
      BC.Variants.lookup (W'.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs'))) m =
        some υs' := by
    intro m υs' h
    have hmn : m ≠ n := by
      rintro rfl
      rw [hnone] at h
      cases h
    rw [BC.Variants.lookup_set_ne hmn]
    exact h
  exact .variants rfl rfl hd hlenτ hτlen'.symm hargs hlenW hlenW'.symm hnone hcont hlens
    hpt rfl (fun m υs' h => (hflen m υs' (hset m υs' h.2)).symm)
    (fun m υs' h k hk hk' => hfcomp m υs' (hset m υs' h.2) k hk hk') hlen hf

/-- LLBCα `Subtype-Variants` with unchanged type arguments and other variants. -/
theorem Subtype.variants_same {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {τs : List BC.Ty} {vs vs' : List Value} {V : List (Option (List BC.Ty))}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (BC.Ty.variants T τs
      (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormedL D Δ.toBC)
    (hnone : BC.Variants.lookup V n = none)
    (hlen : vs.length = vs'.length)
    (hf : ∀ k (hk : k < vs.length),
      Subtype D Δ Γ Α
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k]) :
    Subtype D Δ Γ Α Λ (.variants T n τs vs V) (.variants T n τs vs' V) := by
  refine Subtype.variants_of_wf hd rfl (fun _ _ => .refl) rfl hwf hnone (fun _ h => h)
    (fun m υs υs' h => ?_) (fun m υs υs' h k hk hk' => ?_) hlen hf
  · obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    cases h₂
    rfl
  · obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    cases h₂
    exact .refl

/-- Well-formedness of the full set of a set-of-variants value (the actual constructor `n`,
    absent from the other variants, at its declared fields) along the premises of LLBCα
    `Subtype-Variants`. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_subtype_retarget {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
    {n : Nat} {τs τs' : List BC.Ty} {V V' : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (hw : (BC.Ty.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormed
      D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hnone : BC.Variants.lookup V n = none)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hVV : V.length = V'.length)
    (hlenμ : ∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      μs.length = μs'.length)
    (hμ : ∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs.length) (hl' : l < μs'.length), BC.Subtype D Δ Γ Α μs[l] μs'[l])
    (hlnew : ∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
      μs'.length = (T_d.ctor m).fields.length)
    (hcnew : ∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
      ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
        BC.Compat D (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor m).fields[l])
          μs'[l]) :
    (BC.Ty.variants T τs' (V'.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs')))).WellFormed
      D Δ := by
  refine BC.Ty.WellFormed.variants_retarget_set hD hw hd hn hlenτ hτs hVV hlenμ
    (fun m μs μs' h l hl hl' => ?_) hlnew hcnew
  have hmn : m ≠ n := by
    rintro rfl
    rw [hnone] at h
    cases h.1
  have hm : BC.Variants.lookup (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs))) m =
      some μs := by
    rw [BC.Variants.lookup_set_ne hmn]
    exact h.1
  exact (hμ m μs μs' h l hl hl').toCompat hD (hw.variants_inv.2 m μs hm l hl)

/-- A constructor application is below a set of variants containing it, whose other
    variants have the declared layout: `Subtype-Cons-Variants` into the singleton set,
    then `Subtype-Variants` adding the other variants (no field change). -/
theorem _root_.BorrowCheck.BC.SubtypeM.cons_to_variants_of {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {md : BC.SubtypeMode} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {τs μs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {σ : BC.Subst} (hd : D.HasTypeDecl T T_d) (hτ : τs.length = T_d.typeVars.length)
    (hlenV : V.length = T_d.constructors.length) (hμ : BC.Variants.lookup V n = some μs)
    (hσ : σ = T_d.substParams T_d.emptyLftArgs τs)
    (hlens : ∀ m μs', m ≠ n ∧ BC.Variants.lookup V m = some μs' →
      μs'.length = (T_d.ctor m).fields.length)
    (hcomp : ∀ m μs', m ≠ n ∧ BC.Variants.lookup V m = some μs' →
      ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
        BC.Compat D (BC.Ty.subst σ (T_d.ctor m).fields[l]) μs'[l]) :
    BC.SubtypeM D Δ Γ Α md (.cons T n τs μs) (.variants T τs V) := by
  subst hσ
  have hnV : n < V.length := BC.Variants.lt_length_of_lookup hμ
  have hWn : BC.Variants.lookup ((List.replicate V.length none).set n (some μs)) n =
      some μs := BC.Variants.lookup_set_self (by simpa only [List.length_replicate] using hnV)
  have hWm : ∀ m', m' ≠ n →
      BC.Variants.lookup ((List.replicate V.length none).set n (some μs)) m' = none := by
    intro m' h
    rw [BC.Variants.lookup_set_ne h]
    exact BC.Variants.lookup_replicate_none _ _
  refine .trans (.consVariants rfl rfl hd
    (by simp only [List.length_set, List.length_replicate, hlenV]) hWn hWm) ?_
  refine .variants rfl rfl hd rfl hτ (fun _ _ => .refl)
    (by simp only [List.length_set, List.length_replicate]) hlenV
    ?_ ?_ ?_ rfl ?_ ?_
  · intro m' hm'
    by_cases h : m' = n
    · subst h
      rw [hμ]
      simp
    · exact absurd (hWm m' h) hm'
  · intro m' μs₁ μs₂ ⟨h₁, h₂⟩
    by_cases h : m' = n
    · subst h
      rw [hWn] at h₁
      rw [hμ] at h₂
      cases h₁
      cases h₂
      rfl
    · rw [hWm m' h] at h₁
      cases h₁
  · intro m' μs₁ μs₂ ⟨h₁, h₂⟩ k hk hk'
    by_cases h : m' = n
    · subst h
      rw [hWn] at h₁
      rw [hμ] at h₂
      cases h₁
      cases h₂
      exact .refl
    · rw [hWm m' h] at h₁
      cases h₁
  · intro m' μs' ⟨h₁, h₂⟩
    have h : m' ≠ n := fun h => by subst h; rw [hWn] at h₁; cases h₁
    exact hlens m' μs' ⟨h, h₂⟩
  · intro m' μs' ⟨h₁, h₂⟩ k hk hk'
    have h : m' ≠ n := fun h => by subst h; rw [hWn] at h₁; cases h₁
    exact hcomp m' μs' ⟨h, h₂⟩ k hk hk'

/-- A constructor application is below a set of variants extended with that constructor,
    whatever the constructor's entry in a well-formed version of the set:
    `Subtype-Cons-Variants` into the singleton set, then `Subtype-Variants` adding the other
    variants (no field change). -/
theorem _root_.BorrowCheck.BC.SubtypeM.cons_to_variants_set {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.SubtypeMode} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {τs υs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {x : Option (List BC.Ty)}
    (hwf : (BC.Ty.variants T τs (V.set n x)).WellFormed D Δ) (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length) :
    BC.SubtypeM D Δ Γ Α m (.cons T n τs υs) (.variants T τs (V.set n (some υs))) := by
  obtain ⟨-, ⟨T_d', hd', hτlen, hlenV, hflen, hfcomp⟩, -⟩ :=
    BC.Ty.WellFormedL.variants_iff.mp hwf.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenV
  have hnV : n < V.length := hlenV ▸ hn
  refine BC.SubtypeM.cons_to_variants_of hd hτlen.symm (by rw [List.length_set]; exact hlenV.symm)
    (BC.Variants.lookup_set_self hnV) rfl ?_ ?_
  · intro m' μs' ⟨h, h₂⟩
    rw [BC.Variants.lookup_set_ne h] at h₂
    exact (hflen m' μs' (by rw [BC.Variants.lookup_set_ne h]; exact h₂)).symm
  · intro m' μs' ⟨h, h₂⟩ k hk hk'
    rw [BC.Variants.lookup_set_ne h] at h₂
    exact hfcomp m' μs' (by rw [BC.Variants.lookup_set_ne h]; exact h₂) k hk hk'

/-- Subtyping the fields of one variant of a well-formed set of variants
    (`Subtype-Variants` with the same type arguments and the same present variants). -/
theorem _root_.BorrowCheck.BC.SubtypeM.variants_set_fields {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {md : BC.SubtypeMode} {T : String}
    {n : Nat} {τs υs υs' : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hwf : (BC.Ty.variants T τs V).WellFormed D Δ) (hlen : υs.length = υs'.length)
    (hpt : ∀ k (hk : k < υs.length) (hk' : k < υs'.length), BC.SubtypeM D Δ Γ Α md υs[k] υs'[k]) :
    BC.SubtypeM D Δ Γ Α md (.variants T τs (V.set n (some υs)))
      (.variants T τs (V.set n (some υs'))) := by
  obtain ⟨-, ⟨T_d, hd, hτlen, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwf.toL
  by_cases hn : n < V.length
  · have h₁ : BC.Variants.lookup (V.set n (some υs)) n = some υs := BC.Variants.lookup_set_self hn
    have h₂ : BC.Variants.lookup (V.set n (some υs')) n = some υs' :=
      BC.Variants.lookup_set_self hn
    refine .variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl)
      (by simp only [List.length_set]) (by simp only [List.length_set, hlenV])
      ?_ ?_ ?_ rfl ?_ ?_
    · intro m hm
      by_cases hmn : m = n
      · subst hmn
        rw [h₂]
        exact Option.some_ne_none _
      · rwa [BC.Variants.lookup_set_ne hmn] at hm ⊢
    · intro m μs μs' ⟨hμ, hμ'⟩
      by_cases hmn : m = n
      · subst hmn
        rw [h₁] at hμ
        rw [h₂] at hμ'
        cases hμ
        cases hμ'
        exact hlen
      · rw [BC.Variants.lookup_set_ne hmn] at hμ hμ'
        rw [hμ] at hμ'
        cases hμ'
        rfl
    · intro m μs μs' ⟨hμ, hμ'⟩ k hk hk'
      by_cases hmn : m = n
      · subst hmn
        rw [h₁] at hμ
        rw [h₂] at hμ'
        cases hμ
        cases hμ'
        exact hpt k hk hk'
      · rw [BC.Variants.lookup_set_ne hmn] at hμ hμ'
        rw [hμ] at hμ'
        cases hμ'
        exact .refl
    · intro m μs' ⟨hμ, hμ'⟩
      by_cases hmn : m = n
      · subst hmn
        rw [h₁] at hμ
        cases hμ
      · rw [BC.Variants.lookup_set_ne hmn] at hμ hμ'
        rw [hμ] at hμ'
        cases hμ'
    · intro m μs' ⟨hμ, hμ'⟩
      by_cases hmn : m = n
      · subst hmn
        rw [h₁] at hμ
        cases hμ
      · rw [BC.Variants.lookup_set_ne hmn] at hμ hμ'
        rw [hμ] at hμ'
        cases hμ'
  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
    exact .refl

/-- `BC.SubtypeM.variants_set_fields`, from the well-formedness of the set with any entry
    at the changed variant (e.g. the full set of a set-of-variants value). -/
theorem _root_.BorrowCheck.BC.SubtypeM.variants_set_fields_of_set {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {md : BC.SubtypeMode} {T : String}
    {n : Nat} {τs υs υs' : List BC.Ty} {V : List (Option (List BC.Ty))}
    {x : Option (List BC.Ty)}
    (hwf : (BC.Ty.variants T τs (V.set n x)).WellFormed D Δ) (hlen : υs.length = υs'.length)
    (hpt : ∀ k (hk : k < υs.length) (hk' : k < υs'.length), BC.SubtypeM D Δ Γ Α md υs[k] υs'[k]) :
    BC.SubtypeM D Δ Γ Α md (.variants T τs (V.set n (some υs)))
      (.variants T τs (V.set n (some υs'))) := by
  have h := BC.SubtypeM.variants_set_fields (md := md) (Γ := Γ) (Α := Α) (n := n) hwf hlen hpt
  rwa [List.set_set, List.set_set] at h

/-- A constructor application becomes a set of variants without its constructor:
    `Subtype-Cons-Variants` (fields evolving), then `Subtype-Variants` (no field change,
    the other variants of the well-formed target added). -/
theorem Subtype.cons_to_variants {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {τs τs' : List BC.Ty} {vs vs' : List Value} {W : List (Option (List BC.Ty))}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hWn : BC.Variants.lookup W n = none)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hwf' : (BC.Ty.variants T τs'
      (W.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs')))).WellFormedL D Δ.toBC)
    (hlen : vs.length = vs'.length)
    (hf : ∀ k (hk : k < vs.length),
      Subtype D Δ Γ Α
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k]) :
    Subtype D Δ Γ Α Λ (.adt T n true none τs vs [] none false) (.variants T n τs' vs' W) := by
  obtain ⟨-, ⟨T_d', hd', -, hlenW', -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwf'
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenW'
  refine .transRule
    (.consVariants (V := List.replicate T_d.constructors.length none) rfl rfl hd hn (by simp)
      (fun m => BC.Variants.lookup_replicate_none _ m) hlen hf)
    (Subtype.variants_of_wf hd hlenτ hargs (by simp [hlenW']) hwf' hWn
      (fun m h => absurd (BC.Variants.lookup_replicate_none _ m) h)
      (fun m _ _ h => by rw [BC.Variants.lookup_replicate_none] at h; cases h.1)
      (fun m _ _ h => by rw [BC.Variants.lookup_replicate_none] at h; cases h.1)
      rfl (fun _ _ => .refl rfl))

/-- A set of variants becomes its constructor application (the other variants are
    dropped): `Subtype-Variants-Cons` (fields evolving), then `Subtype-Adt` (type arguments). -/
theorem Subtype.variants_to_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {τs τs' : List BC.Ty} {vs vs' : List Value} {V : List (Option (List BC.Ty))}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hlenV : V.length = T_d.constructors.length)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hlen : vs.length = vs'.length)
    (hf : ∀ k (hk : k < vs.length),
      Subtype D Δ Γ Α
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k]) :
    Subtype D Δ Γ Α Λ (.variants T n τs vs V) (.adt T n true none τs' vs' [] none false) :=
  .transRule
    (.variantsCons rfl rfl hd hn hlenV hlen hf)
    (.adt rfl rfl (by simp) (by simp) hlenτ hargs (fun _ _ _ _ h => nomatch h)
      (fun h => absurd rfl h) rfl rfl (fun h => absurd rfl h) rfl
      (fun _ _ => .refl rfl) (fun h => nomatch h))

/-- Restoring the looked-up variant of a set of variants after overwriting it. -/
theorem _root_.BorrowCheck.BC.Variants.set_set_of_lookup {V : List (Option (List BC.Ty))}
    {n : Nat} {υs : List BC.Ty} (x : Option (List BC.Ty))
    (h : BC.Variants.lookup V n = some υs) : (V.set n x).set n (some υs) = V := by
  have hn := BC.Variants.lt_length_of_lookup h
  rw [List.set_set]
  rw [BC.Variants.lookup_of_lt hn] at h
  rw [← h, List.set_getElem_self]

/-- The fields of a present variant of a well-formed set of variants are compatible with
    the declared fields, instantiated at `∅` lifetimes. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormedL.variants_fields {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {T : String} {T_d : BC.TypeDecl} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {n : Nat} {μs : List BC.Ty} (h : (BC.Ty.variants T τs V).WellFormedL D Δ)
    (hd : D.HasTypeDecl T T_d) (hμ : BC.Variants.lookup V n = some μs) :
    ∃ hlen : (T_d.fieldTypes n T_d.emptyLftArgs τs).length = μs.length,
      ∀ k (hk : k < μs.length),
        BC.Compat D μs[k] ((T_d.fieldTypes n T_d.emptyLftArgs τs)[k]'(hlen ▸ hk)) := by
  obtain ⟨-, ⟨T_d', hd', -, -, hflen, hfcomp⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp h
  obtain rfl := hd.unique hd'
  have hlen : (T_d.fieldTypes n T_d.emptyLftArgs τs).length = μs.length := by
    rw [BC.TypeDecl.length_fieldTypes]
    exact hflen n μs hμ
  refine ⟨hlen, fun k hk => ?_⟩
  have hk' : k < (T_d.ctor n).fields.length := by rw [hflen n μs hμ]; exact hk
  have hc := (hfcomp n μs hμ k hk hk').symm
  simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] using hc

/-- The type arguments of two sets of variants related by subtyping are compatible. -/
theorem _root_.BorrowCheck.BC.Subtype.variants_args_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {T : String} {τs τs' : List BC.Ty}
    {V V' : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (h : BC.Subtype D Δ Γ Α (.variants T τs V) (.variants T τs' V'))
    (hw : (BC.Ty.variants T τs V).WellFormed D Δ) :
    ∃ hlen : τs.length = τs'.length,
      ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)) := by
  have hw' := h.wf_fwd hD hw
  have hsh := (h.toCompat hD hw).toShape
  simp only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] at hsh
  exact BC.Tys.compat_of_shape (BC.Ty.WellFormed.variants_inv hw).1
    (BC.Ty.WellFormed.variants_inv hw').1 hsh

/-- A constructor application is below a well-formed set of variants in which it is present
    with the same fields (`SubtypeM.cons_to_variants_set` at the looked-up variant). -/
theorem _root_.BorrowCheck.BC.SubtypeM.cons_to_variants_lookup {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.SubtypeMode} {T : String}
    {n : Nat} {τs υs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hwf : (BC.Ty.variants T τs V).WellFormed D Δ) (hυ : BC.Variants.lookup V n = some υs) :
    BC.SubtypeM D Δ Γ Α m (.cons T n τs υs) (.variants T τs V) := by
  obtain ⟨-, ⟨T_d, hd, -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwf.toL
  have hn : n < T_d.constructors.length := hlenV ▸ BC.Variants.lt_length_of_lookup hυ
  have hset := BC.Variants.set_set_of_lookup none hυ
  have h := BC.SubtypeM.cons_to_variants_set (Γ := Γ) (Α := Α) (m := m) (υs := υs)
    (V := V.set n none) (x := some υs) (by rw [hset]; exact hwf) hd hn
  rwa [hset] at h

/-- Every set of variants of `v` whose actual constructor has an entry has a well-formed BC view,
    with any entry at the actual constructor (proof-only, round m637A; given by well-formedness). -/
def Value.VariantsWf (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (v : Value) : Prop :=
  ∀ Q T n τs vs V, Read v Q (.variants T n τs vs V) → n < V.length →
    ∃ x, (BC.Ty.variants T τs (V.set n x)).WellFormed D Δ

theorem Value.VariantsWf.child {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v c : Value} {e : PathElem}
    (h : v.VariantsWf D Δ) (hc : v.childAt e = some c) : c.VariantsWf D Δ :=
  fun Q _ _ _ _ _ hr hn => h (e :: Q) _ _ _ _ _ (Read.cons_iff.mpr ⟨c, hc, hr⟩) hn

theorem Value.VariantsWf.read {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v c : Value} {P : PathElems}
    (h : v.VariantsWf D Δ) (hr : Read v P c) : c.VariantsWf D Δ :=
  fun Q _ _ _ _ _ hq hn => h (P ++ Q) _ _ _ _ _ (hr.append hq) hn

/-- `Value.VariantsWf.child`, the edge given by a read through it. -/
theorem Value.VariantsWf.step {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v c out : Value}
    {e : PathElem} {P : PathElems} (h : v.VariantsWf D Δ) (_ : Read v (e :: P) out)
    (hc : v.childAt e = some c) : c.VariantsWf D Δ :=
  h.child hc

/-- Weak well-formedness gives it. -/
theorem Value.VariantsWf.of_weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.VariantsWf D Δ.toBC := by
  intro Q T n τs vs V hr _
  have hw := h.read hr
  obtain ⟨-, ⟨T_d, -, -, hwf, -⟩, -⟩ := hw
  exact ⟨_, hwf⟩

end BorrowCheck.LLBCA
