module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC



/-- A coherent all-valid closed source of a shared view `.cons T n args fields`
    has a constructor view equivalent to it. -/
theorem SharedSubtype.coherent_cons_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {n : Nat} {args fields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hcl : source.Closed)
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
    obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    rw [LftVar.toFree?_monadLift] at hd
    have hi : SharedSubtype D Δ Γ c (.mutLoan (a >>= fun x => pure (LftVar.free x)) c) :=
      .sharedMutLoanRight rfl rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.mutLoan (a >>= fun x => pure (LftVar.free x)) c) c :=
      .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Value.WellFormed.mutLoan_iff.mp hw).1
      hcl.2 hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    have hi : SharedSubtype D Δ Γ c (.shrLoan (a >>= fun x => pure (LftVar.free x)) c) :=
      .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan (a >>= fun x => pure (LftVar.free x)) c) c :=
      .sharedShrLoanLeft rfl rfl rfl (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Value.WellFormed.shrLoan_iff.mp hw).1
      hcl.2 hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl trivial
    obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
    cases b with
    | some b => exact (LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp) hd).elim
    | none =>
        have hh := Value.WellFormed.resLoan_iff.mp hw
        obtain rfl := hco.resLoan_empty_observer_var hl hcl.1
        have he : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
          (InitialLoanPath.resLoan (α := none) (β := none) rfl .empty (.refl rfl)).toShared hw
        have hi : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
          .transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1) hh.2.2.1 hh.2.2.2.1)
        obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD hh.2.2.2.2.1 hcl.2.2.2.2
          hl.unfoldStep.2.2.2.2 (hco.mono he) htl (.transRule hi hs)
        exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  rcases hs.cons_source_head (by simpa only [not_exists] using hm)
    (by simpa only [not_exists] using hsl) with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ := hs.folded_cons_components hD hw
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormedL.adt_iff.mp hw.toL
      cases hT.unique hd
      simpa only [List.length_map] using hα.symm
    obtain ⟨⟨Td', hd', -, -, hcall⟩, hwts, -⟩ := Value.WellFormed.adt_iff.mp hw
    cases hT.unique hd'
    have forward : SharedSubtype D Δ Γ (.adt U (as.map LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) hcall
        (fun j hj => hwts _ (List.getElem_mem hj)) (fun j hj => hwts _ (List.getElem_mem hj))
        rfl rfl (fun _ _ => .refl rfl)
    obtain ⟨backward, -, hvalid⟩ :=
      SharedSubtype.constructor_common_refinement_of_subtype (.refl rfl)
        (Γ := Γ) (c := 0) hD hT (by omega) hw
    exact ⟨ts, _, forward, backward, hvalid Γ hl⟩
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hs.cons_components hD hw
    exact ⟨ts, fs, .refl rfl, .refl rfl, hl⟩
  · exact (hrl hreserved).elim
termination_by sizeOf source

end BorrowCheck.BC

end
