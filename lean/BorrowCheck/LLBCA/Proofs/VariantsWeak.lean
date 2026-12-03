/-
  Field retargeting for weakly well-formed constructor views (proof-only).

  A set of variants `.variants T n τs vs V` and a constructor application
  `.adt T n …` share their actual-constructor fields `vs`, typed against the
  declared field types of the folded header `T⟨αs⟩⟨τs⟩`. These lemmas transport
  that field layout along a change of header and of fields, as needed by the
  weak-well-formedness preservation of subtyping and of compatible annotation
  changes on sets of variants.
-/
module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.CompatClosed

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem Value.variants_toBC_shape (T : String) (n : Nat) (τs : List BC.Ty)
    (vs : List Value) (V : List (Option (List BC.Ty))) :
    (Value.variants T n τs vs V).toBC.shape = .adt T (τs.map BC.Ty.shape) := by
  simp only [Value.toBC, BC.Ty.shape]

/-- The folded header `T⟨∅…⟩⟨τs⟩` of a well-formed set of variants is well formed, and
    its type arguments are closed. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_header {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T :
    String}
    {T_d : BC.TypeDecl} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hV : (BC.Ty.variants T τs V).WellFormed D Δ) (hd : D.HasTypeDecl T T_d) :
    (BC.Ty.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ ∧
      ∀ t ∈ τs, t.Closed := by
  obtain ⟨hargs, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
  obtain rfl := hd.unique hd'
  refine ⟨BC.Ty.WellFormedL.adt_iff.mpr
    ⟨⟨T_d, hd, by simp [BC.TypeDecl.emptyLftArgs], hτlen⟩, hargs⟩, ?_⟩
  have hc := hV.closed
  simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
  exact BC.Tys.LC_iff.mp hc.1

/-- The BC image of a weakly well-formed set-of-variants value is a non-empty set. -/
theorem Value.WeakWellFormed.variants_toBC_ne {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String}
    {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (h : (Value.variants T n τs vs V).WeakWellFormed D Δ) :
    ∃ m, BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) m ≠ none := by
  obtain ⟨-, ⟨T_d, hd, hn, hV, -⟩, -⟩ := h
  obtain ⟨-, ⟨T_d', hd', -, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hVlen
  exact BC.Variants.exists_ne_none_set (by omega)

/-- Fields typed against the declared fields of a folded header stay typed, after
    pointwise compatible changes, against the declared fields of a header of the same
    shape. -/
theorem Values.fields_retarget {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs vs' : List Value} (hd : D.HasTypeDecl T T_d)
    (hh : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hh' : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormedL D Δ)
    (hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape)
    (hc : ∀ t ∈ τs, t.Closed) (hc' : ∀ t ∈ τs', t.Closed)
    (hf : vs.length = (T_d.fieldTypes n αs τs).length ∧
      ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypes n αs τs).length),
        CompatType D vs[k] (T_d.fieldTypes n αs τs)[k])
    (hlen : vs.length = vs'.length)
    (hch : ∀ i (hi : i < vs.length) (hi' : i < vs'.length),
      BC.Compat D vs[i].toBC vs'[i].toBC) :
    vs'.length = (T_d.fieldTypes n αs' τs').length ∧
      ∀ k (hk : k < vs'.length) (hk' : k < (T_d.fieldTypes n αs' τs').length),
        CompatType D vs'[k] (T_d.fieldTypes n αs' τs')[k] := by
  obtain ⟨hlenf, hfc⟩ := hf
  have hlens : (T_d.fieldTypes n αs τs).length = (T_d.fieldTypes n αs' τs').length := by
    simp [BC.TypeDecl.fieldTypes]
  refine ⟨by omega, fun i hi hif => ?_⟩
  have hiv : i < vs.length := by omega
  have hif' : i < (T_d.fieldTypes n αs τs).length := by omega
  have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hh hh' hshapes hc hc' i hif' hif
  exact (hch i hiv hi).symm.trans ((hfc i hiv hif').trans hfield)

end BorrowCheck.LLBCA

end
