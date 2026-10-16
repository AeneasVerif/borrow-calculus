module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation

@[expose] public section

namespace BorrowCheck.BC



theorem SharedSubtype.coherent_cons_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {n : Nat} {args fields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (htl : (Value.cons T n args fields).AllValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source (.cons T n args fields)) :
    ∃ sourceArgs sourceFields,
      SharedSubtype D Δ Γ source (.cons T n sourceArgs sourceFields) ∧
      SharedSubtype D Δ Γ (.cons T n sourceArgs sourceFields) source ∧
      (Value.cons T n sourceArgs sourceFields).AllValidLifetimes Γ := by
  classical
  by_cases hm : ∃ α c, source = .mutLoan α c
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl trivial
    cases β with
    | some β =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  rcases hs.cons_source_head (by simpa only [not_exists] using hm)
    (by simpa only [not_exists] using hsl) with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ := hs.folded_cons_components hD hw.toL
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormedL.adt_iff.mp hw.toL
      cases hT.unique hd
      exact hα.symm
    have forward : SharedSubtype D Δ Γ (.adt U as ts) (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    have backward : SharedSubtype D Δ Γ (.cons U 0 ts (Td.fieldTypes 0 as ts)) (.adt U as ts) :=
      .consAdt rfl rfl hT hlen rfl (fun _ _ => .refl rfl) (by omega) rfl rfl
        (fun _ _ => .refl rfl)
    obtain ⟨hb, ht, hvalid⟩ :=
      (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ) (c := 0) hD hT (by omega) hw.toL
    exact ⟨ts, _, forward, backward, hvalid Γ hl⟩
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hs.cons_components hD hw.toL
    exact ⟨ts, fs, .refl rfl, .refl rfl, hl⟩
  · exact (hrl hreserved).elim
termination_by sizeOf source

/-- Variant of `coherent_cons_view` for a source that is only `WellFormedL`.
    A bound reserved-loan lifetime is excluded by `AllValidLifetimes` at the
    top level (no enclosing binder). -/
theorem SharedSubtype.coherent_cons_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {n : Nat} {args fields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ)
    (hl : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (htl : (Value.cons T n args fields).AllValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source (.cons T n args fields)) :
    ∃ sourceArgs sourceFields,
      SharedSubtype D Δ Γ source (.cons T n sourceArgs sourceFields) ∧
      SharedSubtype D Δ Γ (.cons T n sourceArgs sourceFields) source ∧
      (Value.cons T n sourceArgs sourceFields).AllValidLifetimes Γ := by
  classical
  by_cases hm : ∃ α c, source = .mutLoan α c
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl trivial
    cases β with
    | some β =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  rcases hs.cons_source_head (by simpa only [not_exists] using hm)
    (by simpa only [not_exists] using hsl) with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ := hs.folded_cons_components hD hw
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormedL.adt_iff.mp hw
      cases hT.unique hd
      exact hα.symm
    have forward : SharedSubtype D Δ Γ (.adt U as ts) (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    have backward : SharedSubtype D Δ Γ (.cons U 0 ts (Td.fieldTypes 0 as ts)) (.adt U as ts) :=
      .consAdt rfl rfl hT hlen rfl (fun _ _ => .refl rfl) (by omega) rfl rfl
        (fun _ _ => .refl rfl)
    obtain ⟨hb, ht, hvalid⟩ :=
      (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ) (c := 0) hD hT (by omega) hw
    exact ⟨ts, _, forward, backward, hvalid Γ hl⟩
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hs.cons_components hD hw
    exact ⟨ts, fs, .refl rfl, .refl rfl, hl⟩
  · exact (hrl hreserved).elim
termination_by sizeOf source

end BorrowCheck.BC

end
