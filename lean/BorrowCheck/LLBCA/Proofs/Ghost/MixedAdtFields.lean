/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedAdtFields — the field substitution at `∘`: the
  instantiated fields of two ADT types related at `∘` are related at `∘` (and a constructor
  below an ADT type likewise).

  The proof reads an arbitrary derivation with a well-formed source in its trans-free normal
  form: `Subtype-Adt` by `TypeDecl.fieldTypes_subtypeMixedTF`, the proof-only `adtStructAdt` by
  its own field premises, `Subtype-Cons-Adt` by its field premises. (Moved from the retired
  `MixedCircPm.lean`, RC-14 fallout; the `±` versions, H1, are `SubtypeMixed.adtFieldsPm` /
  `consAdtFieldsPm` in `Ghost/MixedAdtFieldsPm.lean`, under RC-15.)
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFree

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The instantiated fields of two ADT types related at `∘` are related at `∘`. -/
theorem SubtypeMixed.adtFieldsCirc {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.Lifetime)} {σs ρs : List BC.Value}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) σs).WellFormed D Δ.toBC)
    (h : SubtypeMixed D Δ Γ G .circ Α (.adt T (αs.map BC.LftVar.ofOpt) σs)
      (.adt T (βs.map BC.LftVar.ofOpt) ρs))
    (m k : Nat) (hk : k < (T_d.fieldTypes m αs σs).length)
    (hk' : k < (T_d.fieldTypes m βs ρs).length) :
    SubtypeMixed D Δ Γ G .circ Α (T_d.fieldTypes m αs σs)[k] (T_d.fieldTypes m βs ρs)[k] := by
  have hwf' := h.wf_fwd hD hwf
  have htf := h.toTransFree hD hwf
  cases htf with
  | refl he =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .refl rfl
  | adt he0 he1 hdB hlenα hlft hlenτ hargs =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he0 he1
      obtain ⟨rfl, rfl, rfl⟩ := he0
      obtain ⟨-, rfl, rfl⟩ := he1
      obtain rfl := hd.unique hdB
      obtain ⟨⟨T_dw, hdw, -, hlenτd⟩, hargsWf⟩ := BC.Value.WellFormedL.adt_iff.mp hwf.toL
      obtain rfl := hd.unique hdw
      obtain ⟨⟨T_dw', hdw', -, hlenτd'⟩, hargsWf'⟩ := BC.Value.WellFormedL.adt_iff.mp hwf'.toL
      obtain rfl := hd.unique hdw'
      have hok : BC.SubstWfOk D T_d Δ.toBC σs ρs :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toSubtypeV.toShape),
          fun t ht => BC.Values.LC_iff.mp hwf.closed.2 t ht,
          fun t ht => BC.Values.LC_iff.mp hwf'.closed.2 t ht⟩
      exact (BC.TypeDecl.fieldTypes_subtypeMixedTF (n := m) (hD.consistent hd)
        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) hok hlenα hlft hlenτ hargs k
        hk).toSubtype.of_empty_alpha
  | adtStructAdt he0 he1 hdB hone hlenα hlenα' hlenτ hcompat hfields =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he0 he1
      obtain ⟨rfl, rfl, rfl⟩ := he0
      obtain ⟨-, rfl, rfl⟩ := he1
      obtain rfl := hd.unique hdB
      by_cases hm : m = 0
      · subst hm
        exact (hfields k hk).toSubtype
      · exfalso
        have hnil : T_d.fieldTypes m αs σs = [] := by
          simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
            List.getElem?_eq_none (show T_d.constructors.length ≤ m by omega)]
        rw [hnil] at hk
        exact absurd hk (by simp)
  | adtVia hne => exact absurd rfl hne
  | _ => simp only [reduceCtorEq] at *

/-- A constructor below an ADT type at `∘`: its fields are related at `∘` to the
    instantiated fields. -/
theorem SubtypeMixed.consAdtFieldsCirc {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
    {m : Nat} {σs μs : List BC.Value} {βs : List (Option BC.Lifetime)} {ρs : List BC.Value}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (BC.Value.cons T m σs μs).WellFormed D Δ.toBC)
    (h : SubtypeMixed D Δ Γ G .circ Α (.cons T m σs μs) (.adt T (βs.map BC.LftVar.ofOpt) ρs))
    (k : Nat) (hk : k < μs.length) (hk' : k < (T_d.fieldTypes m βs ρs).length) :
    SubtypeMixed D Δ Γ G .circ Α μs[k] (T_d.fieldTypes m βs ρs)[k] := by
  have htf := h.toTransFree hD hwf
  cases htf with
  | consAdt he0 he1 hdB hlenα hlenτ hcompat hn hτf hlenυ hcomponents =>
      simp only [BC.Value.cons.injEq] at he0
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he0
      obtain ⟨-, rfl, rfl⟩ := he1
      obtain rfl := hd.unique hdB
      subst hτf
      exact (hcomponents k hk).toSubtype
  | adtVia hne => exact absurd rfl hne
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.LLBCA

end
