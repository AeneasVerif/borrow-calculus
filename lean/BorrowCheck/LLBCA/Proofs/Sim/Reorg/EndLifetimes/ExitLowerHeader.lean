module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitHeaderTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsHeader
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.EndDeadSubtype

/-!
# The headers of a lowered folded value (R27.11.2 item 2, KI-d)

LOWER replaces dead header arguments of a folded value by `∅` (`Env.LowerStepAtDepthF`). A dead
lifetime and `∅` are equal in the context (`BC.LftEq`, Lft-Dead-Le both ways), so the declared
field types at the two headers are subtypes of each other (`TypeDecl.fieldTypes_subtype`, at the
same type arguments), and so are, by inversion along the structural path of a header
(`BC.SubtypeTF.structPath_inv`), the promises and the currents of the two headers. Hence a good
header stays good (`C ≤ P`, by transitivity). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The declared field types at two headers of equal lifetimes are subtypes of each other, at the
    same type arguments (`TypeDecl.fieldTypes_subtype`). -/
theorem BC.fieldTypes_subtype_of_lftEq {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hlenα : αs.length = αs'.length)
    (heq : ∀ i (hi : i < αs.length), BC.LftEq Γ αs[i] (αs'[i]'(hlenα ▸ hi))) :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      BC.Subtype D Δ Γ ∅ (T_d.fieldTypesExists n αs τs γs)[k]
        ((T_d.fieldTypesExists n αs' τs γs)[k]'(by
          simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk)) := by
  have hok : BC.SubstWfOk D T_d Δ τs τs :=
    ⟨hD, hlenτ, hlenτ, fun v hv => (hargs v hv).toL, fun v hv => (hargs v hv).toL, rfl,
      fun v hv => (hargs v hv).closed, fun v hv => (hargs v hv).closed⟩
  exact BC.TypeDecl.fieldTypesExists_subtype (Α := ∅) (γs := γs) (n := n) (hD.consistent hT)
    (hD.wfVarianceCond hT)
    (hD.wellFormedCtors hT) (hD.wfCall hT) hok hlenα
    (fun i hi => (heq i hi).lftComp _) rfl
    (fun j _ => BC.SubtypeMV.of_both (.reflOld rfl) (.reflOld rfl) _) hargs hargs

/-- **Residue (merge with `main`, TODO(merge-v?))**: no mutable borrow crossed by a structural
    path of the declared field types at two headers of equal lifetimes is related only by
    Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`). Verdict: TRUE — at every
    structural position both instantiations carry `&α mut (τ_p | τ_c)` / `&α' mut (τ'_p | τ'_c)`
    with `α`, `α'` equal in `Γ` and the components subtypes of each other in both directions
    (`fieldTypesExists_subtype` at every depth), so Subtype-MutableBorrow's premises hold and
    `OnlyDeadRight` fails. Owed: the transport of structural positions across the instantiation
    (`BC.Ty.structAt_substDecl_mutBorrow`) with the component subtypings. -/
theorem BC.fieldTypesExists_lftEq_noDeadRight_residue {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hlenα : αs.length = αs'.length)
    (heq : ∀ i (hi : i < αs.length), BC.LftEq Γ αs[i] (αs'[i]'(hlenα ▸ hi)))
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (hk' : k < (T_d.fieldTypesExists n αs' τs γs).length) (R : BC.PathElems) :
    ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ ∅ (T_d.fieldTypesExists n αs τs γs)[k]
      (T_d.fieldTypesExists n αs' τs γs)[k] R := by
  sorry

/-- The two mutable-borrow headers read along the same structural path of two field types that
    are subtypes of each other: the current of the first is below that of the second, the promise
    of the second below that of the first (trans-free inversion along the path,
    `BC.SubtypeTF.structPath_inv`, at the empty index). -/
theorem BC.header_le_of_fieldTypes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {F F' : BC.Ty} {R : BC.PathElems} {β β' : Option Lifetime}
    {P C P' C' : BC.Ty} (hwfF : F.WellFormed D Δ) (hs : BC.Subtype D Δ Γ ∅ F F')
    (hst : BC.Ty.StructAt F R (.mutBorrow β P C))
    (hst' : BC.Ty.StructAt F' R (.mutBorrow β' P' C'))
    (hndr : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ ∅ F F' R) :
    BC.Subtype D Δ Γ ∅ C C' ∧ BC.Subtype D Δ Γ ∅ P' P := by
  have htf := BC.Subtype.toTransFree hD hwfF hs
  rcases BC.SubtypeTF.structPath_inv hst hwfF htf with ⟨τu, hstu, hsub, -⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  · obtain rfl := BC.Ty.StructAt.det hstu hst'
    rw [BC.Ty.alphaS_empty] at hsub
    obtain ⟨-, hc, hp⟩ := SubtypeTF.mutBorrow_inv hsub
    simp only [BC.LftSet.filterLe_empty] at hc
    exact ⟨hc, hp⟩
  · subst hQ
    exact absurd (BC.Ty.StructAt.prefix_structHead hst' hst₁) hn
  · exact absurd hdr hndr

/-- **A good header stays good across equal header lifetimes** (R27.11.2 item 2): the BC headers
    read along the same structural path of the declared field types of a folded value at two
    headers of equal lifetimes (a dead one and `∅`) are good together. -/
theorem BC.header_good_of_lftEq {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hlenα : αs.length = αs'.length)
    (heq : ∀ i (hi : i < αs.length), BC.LftEq Γ αs[i] (αs'[i]'(hlenα ▸ hi)))
    {k : Nat} {F F' : BC.Ty} (hF : (T_d.fieldTypesExists n αs τs γs)[k]? = some F)
    (hF' : (T_d.fieldTypesExists n αs' τs γs)[k]? = some F') {R : BC.PathElems}
    {β β' : Option Lifetime} {P C P' C' : BC.Ty}
    (hst : BC.Ty.StructAt F R (.mutBorrow β P C))
    (hst' : BC.Ty.StructAt F' R (.mutBorrow β' P' C'))
    (hgood : BC.Subtype D Δ Γ ∅ C P) : BC.Subtype D Δ Γ ∅ C' P' := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hF
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hF'
  have hlenα' : αs'.length = αs.length := hlenα.symm
  have heq' : ∀ i (hi : i < αs'.length), BC.LftEq Γ αs'[i] (αs[i]'(hlenα' ▸ hi)) :=
    fun i hi => ⟨(heq i (hlenα ▸ hi)).2, (heq i (hlenα ▸ hi)).1⟩
  have hwf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs) (γs := γs) hD hT
    hlenτ hargs
  have hwf' := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs') (γs := γs) hD hT
    hlenτ hargs
  obtain ⟨hCC', hP'P⟩ := BC.header_le_of_fieldTypes hD (hwf k hk)
    (BC.fieldTypes_subtype_of_lftEq hD hT hlenτ hargs hlenα heq k hk) hst hst'
    (BC.fieldTypesExists_lftEq_noDeadRight_residue hD hT hlenτ hargs hlenα heq k hk hk' R)
  obtain ⟨hC'C, hPP'⟩ := BC.header_le_of_fieldTypes hD (hwf' k hk')
    (BC.fieldTypes_subtype_of_lftEq hD hT hlenτ hargs hlenα' heq' k hk') hst' hst
    (BC.fieldTypesExists_lftEq_noDeadRight_residue hD hT hlenτ hargs hlenα' heq' k hk' hk R)
  exact (hC'C.trans hgood).trans hPP'

/-- A structural path reaching a mutable borrow in a declared type instantiated at some lifetime
    arguments reaches one at any other lifetime arguments (`Ty.substDecl` only renames the
    lifetimes, and substitutes the same type arguments). -/
theorem BC.Ty.structAt_substDecl_mutBorrow {T_d : BC.TypeDecl}
    {αs αs' : List (Option BC.LftVar)} {τs : List BC.Ty} :
    ∀ (R : BC.PathElems) (X : BC.Ty) {β : Option BC.LftVar} {P C : BC.Ty},
      BC.Ty.StructAt (X.substDecl T_d αs τs) R (.mutBorrow β P C) →
      ∃ β' P' C', BC.Ty.StructAt (X.substDecl T_d αs' τs) R (.mutBorrow β' P' C')
  | [], X, β, P, C, h => by
      generalize hY : X.substDecl T_d αs τs = Y at h
      cases h
      cases X with
      | var a =>
          simp only [BC.Ty.substDecl] at hY ⊢
          exact ⟨_, _, _, by rw [hY]; exact .nil⟩
      | mutBorrow α τ_p τ_c =>
          exact ⟨_, _, _, by simp only [BC.Ty.substDecl]; exact .nil⟩
      | _ => simp [BC.Ty.substDecl] at hY
  | e :: R, X, β, P, C, h => by
      cases X with
      | var a =>
          simp only [BC.Ty.substDecl] at h ⊢
          exact ⟨_, _, _, h⟩
      | box τ =>
          simp only [BC.Ty.substDecl] at h ⊢
          cases h with
          | box h' =>
              obtain ⟨β', P', C', h''⟩ := BC.Ty.structAt_substDecl_mutBorrow R τ h'
              exact ⟨β', P', C', .box h''⟩
      | mutBorrow α τ_p τ_c =>
          simp only [BC.Ty.substDecl] at h ⊢
          cases h with
          | mutBorrow h' =>
              obtain ⟨β', P', C', h''⟩ := BC.Ty.structAt_substDecl_mutBorrow R τ_c h'
              exact ⟨β', P', C', .mutBorrow h''⟩
      | tuple vs =>
          simp only [BC.Ty.substDecl] at h ⊢
          cases h with
          | @tuple _ i τ _ _ hget h' =>
              rw [List.getElem?_map] at hget
              obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hget
              obtain ⟨β', P', C', h''⟩ := BC.Ty.structAt_substDecl_mutBorrow R x h'
              exact ⟨β', P', C', .tuple (by rw [List.getElem?_map, hx]; rfl) h''⟩
      | cons U n υs ws =>
          simp only [BC.Ty.substDecl] at h ⊢
          cases h with
          | @cons _ _ _ _ k υ _ _ hget h' =>
              rw [List.getElem?_map] at hget
              obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hget
              obtain ⟨β', P', C', h''⟩ := BC.Ty.structAt_substDecl_mutBorrow R x h'
              exact ⟨β', P', C', .cons (by rw [List.getElem?_map, hx]; rfl) h''⟩
      | _ =>
          simp only [BC.Ty.substDecl] at h
          cases h

/-- A structural path reaching a mutable borrow in a declared field type at some header reaches
    one at any other header (`BC.Ty.structAt_substDecl_mutBorrow`). -/
theorem BC.fieldTypes_structAt_mutBorrow {T_d : BC.TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {k : Nat}
    {F : BC.Ty} (hF : (T_d.fieldTypesExists n αs τs γs)[k]? = some F) {R : BC.PathElems}
    {β : Option BC.LftVar} {P C : BC.Ty} (hst : BC.Ty.StructAt F R (.mutBorrow β P C)) :
    ∃ F' β' P' C', (T_d.fieldTypesExists n αs' τs γs)[k]? = some F' ∧
      BC.Ty.StructAt F' R (.mutBorrow β' P' C') := by
  simp only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hF ⊢
  obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨β', P', C', h'⟩ := BC.Ty.structAt_substDecl_mutBorrow R X hst
  exact ⟨_, β', P', C', by rw [hX]; rfl, h'⟩

end BorrowCheck.LLBCA

end
