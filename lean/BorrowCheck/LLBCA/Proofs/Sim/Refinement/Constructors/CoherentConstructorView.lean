module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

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
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hs.constructor_mutLoan_dead rfl htl trivial
    have hi : SharedSubtype D Δ Γ c (.mutLoan α c) := .mutLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.mutLoan α c) c := .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_view hD (Value.WellFormed.mutLoan_iff.mp hw).1
      hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    have hi : SharedSubtype D Δ Γ c (.shrLoan α c) := .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan α c) c := .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_view hD (Value.WellFormed.shrLoan_iff.mp hw).1
      hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl trivial
    cases β with
    | some β => exact (LftLiveOpt.not_dead hl.unfoldStep.2.1 hd).elim
    | none =>
        have hh := Value.WellFormed.resLoan_iff.mp hw
        obtain rfl := hco.resLoan_empty_observer_var hl hh.2.2.2.2.2.1
        have he : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
          (InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw
        have hi : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_view hD hh.2.2.2.2.1
          hl.unfoldStep.2.2.2.2 (hco.mono he) htl (.transRule hi hs)
        exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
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
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hs.constructor_mutLoan_dead rfl htl trivial
    have hi : SharedSubtype D Δ Γ c (.mutLoan α c) := .mutLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.mutLoan α c) c := .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Value.WellFormedL.mutLoan_iff.mp hw)
      hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    have hi : SharedSubtype D Δ Γ c (.shrLoan α c) := .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan α c) c := .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Value.WellFormedL.shrLoan_iff.mp hw)
      hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl trivial
    cases β with
    | some β => exact (LftLiveOpt.not_dead hl.unfoldStep.2.1 hd).elim
    | none =>
        have hh := Value.WellFormedL.resLoan_iff.mp hw
        have hαn : α = none := by
          rcases α with _ | ⟨α⟩ | α
          · rfl
          · exact hco.resLoan_empty_observer_var hl (LftVar.LC_free [] α)
          · exact hl.unfoldStep.1.elim
        subst hαn
        have he : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
          (InitialLoanPath.resLoan rfl .empty (.refl rfl)).toSharedRec hw
        have hi : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD hh.2.2.2.2
          hl.unfoldStep.2.2.2.2 (hco.mono he) htl (.transRule hi hs)
        exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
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
