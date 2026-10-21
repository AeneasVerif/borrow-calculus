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
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ) (hcl : source.Closed)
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
      .mutLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.mutLoan (a >>= fun x => pure (LftVar.free x)) c) c :=
      .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Value.WellFormedL.mutLoan_iff.mp hw)
      hcl.2 hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    have hi : SharedSubtype D Δ Γ c (.shrLoan (a >>= fun x => pure (LftVar.free x)) c) :=
      .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan (a >>= fun x => pure (LftVar.free x)) c) c :=
      .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Value.WellFormedL.shrLoan_iff.mp hw)
      hcl.2 hl.unfoldStep.2 (hco.mono he) htl (.transRule hi hs)
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl trivial
    obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
    cases b with
    | some b => exact (LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp) hd).elim
    | none =>
        have hh := Value.WellFormedL.resLoan_iff.mp hw
        obtain rfl := hco.resLoan_empty_observer_var hl hcl.1
        have he : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
          (InitialLoanPath.resLoan (α := none) (β := none) rfl .empty (.refl rfl)).toSharedRec hw
        have hi : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
        obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD hh.2.2.2.2 hcl.2.2.2.2
          hl.unfoldStep.2.2.2.2 (hco.mono he) htl (.transRule hi hs)
        exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  rcases hs.cons_source_head (by simpa only [not_exists] using hm)
    (by simpa only [not_exists] using hsl) with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ := hs.folded_cons_components hD hw hcl
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormedL.adt_iff.mp hw
      cases hT.unique hd
      simpa only [List.length_map] using hα.symm
    have forward : SharedSubtype D Δ Γ (.adt U (as.map LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    obtain ⟨backward, -, hvalid⟩ :=
      (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ) (c := 0) hD hT (by omega) hw hcl
    exact ⟨ts, _, forward, backward, hvalid Γ hl⟩
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hs.cons_components hD hw hcl
    exact ⟨ts, fs, .refl rfl, .refl rfl, hl⟩
  · exact (hrl hreserved).elim
termination_by sizeOf source

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- `BC.SharedSubtype.coherent_cons_viewRec` along `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.coherent_cons_viewRec
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {source : BC.Value}
    {T : String} {n : Nat} {args fields : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC) (hcl : source.Closed)
    (hl : source.AllValidLifetimes Γ.toLftCtx) (hco : AccessCoherentMixed D Δ Γ G source ε)
    (htl : (BC.Value.cons T n args fields).AllValidLifetimes Γ.toLftCtx)
    (hs : SharedSubtypeMixed D Δ Γ G ε source (.cons T n args fields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ sourceArgs sourceFields,
      SharedSubtypeMixed D Δ Γ G ε source (.cons T n sourceArgs sourceFields) ∧
      SharedSubtypeMixed D Δ Γ G ε (.cons T n sourceArgs sourceFields) source ∧
      (BC.Value.cons T n sourceArgs sourceFields).AllValidLifetimes Γ.toLftCtx := by
  classical
  by_cases hm : ∃ α c, source = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hs.pkill.constructor_mutLoan_dead rfl htl trivial
    obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
    rw [BC.LftVar.toFree?_monadLift] at hd
    have hi : SharedSubtypeMixed D Δ Γ G ε c
        (.mutLoan (a >>= fun x => pure (BC.LftVar.free x)) c) :=
      .mutLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtypeMixed D Δ Γ G ε
        (.mutLoan (a >>= fun x => pure (BC.LftVar.free x)) c) c :=
      .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD
      (BC.Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hl.unfoldStep.2 (hco.mono he) htl
      (.transRule hi hs) hεp
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
    have hi : SharedSubtypeMixed D Δ Γ G ε c
        (.shrLoan (a >>= fun x => pure (BC.LftVar.free x)) c) :=
      .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtypeMixed D Δ Γ G ε
        (.shrLoan (a >>= fun x => pure (BC.LftVar.free x)) c) c :=
      .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD
      (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hl.unfoldStep.2 (hco.mono he) htl
      (.transRule hi hs) hεp
    exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.pkill.constructor_resLoan_dead rfl htl trivial
    obtain ⟨b, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.2.2.2.1
    cases b with
    | some b => exact (BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp) hd).elim
    | none =>
        have hh := BC.Value.WellFormedL.resLoan_iff.mp hw
        obtain rfl := hco.resLoan_empty_observer_var hl hcl.1 hεp
        have he : SharedSubtypeMixed D Δ Γ G ε (.resLoan none p c none f) f :=
          .of_bc_le_pol hεp ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
            (.refl rfl)).toSharedRec hw) (BC.Ctx.Le.refl _)
        have hi : SharedSubtypeMixed D Δ Γ G ε f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
        obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD hh.2.2.2.2 hcl.2.2.2.2
          hl.unfoldStep.2.2.2.2 (hco.mono he) htl (.transRule hi hs) hεp
        exact ⟨as, fs, .transRule he hf, .transRule hb hi, hl⟩
  rcases hs.pkill.toKill.cons_source_head (by simpa only [not_exists] using hm)
    (by simpa only [not_exists] using hsl) with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hT, hone, rfl, -, -⟩ := hs.pkill.toKill.folded_cons_components hD hw hcl
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := BC.Value.WellFormedL.adt_iff.mp hw
      cases hT.unique hd
      simpa only [List.length_map] using hα.symm
    have forward : SharedSubtypeMixed D Δ Γ G ε (.adt U (as.map BC.LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    obtain ⟨backward, -, hvalid⟩ :=
      (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ.toLftCtx) (c := 0) hD hT (by omega) hw hcl
    exact ⟨ts, _, forward, .of_bc_le_pol hεp backward (BC.Ctx.Le.refl _), hvalid Γ.toLftCtx hl⟩
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, -, -⟩ := hs.pkill.cons_components hD hw hcl
    exact ⟨ts, fs, .refl rfl, .refl rfl, hl⟩
  · exact (hrl hreserved).elim
termination_by sizeOf source

end BorrowCheck.LLBCA

end
