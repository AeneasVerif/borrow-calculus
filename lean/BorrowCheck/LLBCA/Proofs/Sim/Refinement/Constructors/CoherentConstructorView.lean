module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC



private theorem variants_header_of_wf {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} (h : (Ty.variants T τs V).WellFormed D Δ) :
    ∃ Td, D.HasTypeDecl T Td ∧ Td.constructors.length = V.length := by
  cases h with
  | variants hv _ hd _ hlen _ _ _ =>
      injection hv with hT hτ hV
      subst hT hτ hV
      exact ⟨_, hd, hlen⟩
  | lit hv => cases hv
  | var hv => cases hv
  | tuple hv => cases hv
  | adt hv => cases hv
  | cons hv => cases hv
  | box hv => cases hv
  | mutBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | mutLoan hv => cases hv
  | shrLoan hv => cases hv
  | resBorrow hv => cases hv
  | resLoan hv => cases hv
  | bot hv => cases hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv

/-- A coherent all-valid closed source of a shared view `.cons T n args fields`
    has a constructor view equivalent to it. -/
theorem SharedSubtype.coherent_cons_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty}
    {T : String} {n : Nat} {args fields : List Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hcl : source.Closed)
    (hl : source.ValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (htl : (Ty.cons T n args fields).ValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source (.cons T n args fields)) :
    ∃ sourceArgs sourceFields,
      SharedSubtype D Δ Γ source (.cons T n sourceArgs sourceFields) ∧
      SharedSubtype D Δ Γ (.cons T n sourceArgs sourceFields) source ∧
      (Ty.cons T n sourceArgs sourceFields).ValidLifetimes Γ := by
  classical
  have hne : ¬ source.EmptyChoiceHead := SubtypeM.not_emptyChoiceHead hs trivial
  have htlc : (Ty.cons T n args fields).Closed := (hs.closed_iff hD).mp hcl
  by_cases hm : ∃ α c, source = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hs.constructor_mutLoan_dead rfl htl htlc trivial
    obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    rw [LftVar.toFree?_monadLift] at hd
    have hi : SharedSubtype D Δ Γ c (.mutLoan (a >>= fun x => pure (LftVar.free x)) c) :=
      .sharedMutLoanRightOld rfl rfl rfl (.refl)
    have he : SharedSubtype D Δ Γ (.mutLoan (a >>= fun x => pure (LftVar.free x)) c) c :=
      .mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Ty.WellFormed.mutLoan_iff.mp hw).1
      hcl.2 hl.unfoldStep.2 (hco.mono he) htl (SubtypeM.trans hi hs)
    exact ⟨as, fs, SubtypeM.trans he hf, SubtypeM.trans hb hi, hl⟩
  by_cases hsl : ∃ α c, source = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
    have hi : SharedSubtype D Δ Γ c (.shrLoan (a >>= fun x => pure (LftVar.free x)) c) :=
      .shrLoanRightOld rfl rfl (.refl)
    have he : SharedSubtype D Δ Γ (.shrLoan (a >>= fun x => pure (LftVar.free x)) c) c :=
      .sharedShrLoanLeftOld rfl rfl rfl (.refl)
    obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD (Ty.WellFormed.shrLoan_iff.mp hw).1
      hcl.2 hl.unfoldStep.2 (hco.mono he) htl (SubtypeM.trans hi hs)
    exact ⟨as, fs, SubtypeM.trans he hf, SubtypeM.trans hb hi, hl⟩
  by_cases hrl : ∃ α p c β f, source = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hs.constructor_resLoan_dead rfl htl htlc trivial
    obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
    cases b with
    | some b =>
        exact (LftValidV.not_dead_toFree hl.unfoldStep.2.1 (fun h => by cases h) hd).elim
    | none =>
        have hh := Ty.WellFormed.resLoan_iff.mp hw
        obtain rfl := hco.resLoan_empty_observer_var hl hcl.1
        have he : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
          (InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl) (.refl rfl)).toShared hw
        have hi : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
          SubtypeM.trans (.sharedMutLoanRightOld (α := none) rfl rfl rfl .refl)
            (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.emptyDead rfl) hh.1
              (hh.1.symm.trans hh.2.1))
        obtain ⟨as, fs, hf, hb, hl⟩ := coherent_cons_viewRec hD hh.2.2.2.2.1 hcl.2.2.2.2
          hl.unfoldStep.2.2.2.2 (hco.mono he) htl (SubtypeM.trans hi hs)
        exact ⟨as, fs, SubtypeM.trans he hf, SubtypeM.trans hb hi, hl⟩
  rcases hs.cons_source_head (by simpa only [not_exists] using hm)
    (by simpa only [not_exists] using hsl) with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ := hs.folded_cons_components hD hw
    obtain ⟨⟨Td', hd, hα, hτ⟩, -⟩ := Ty.WellFormedL.adt_iff.mp hw.toL
    cases hT.unique hd
    have hlen : as.length = Td.lifetimes.length := by
      simpa only [List.length_map] using hα.symm
    have forward : SharedSubtype D Δ Γ (.adt U (as.map LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStructOld rfl rfl hT hlen hone rfl (fun _ _ => .refl) rfl rfl (fun _ _ => .refl)
        hτ.symm
    obtain ⟨backward, -, hvalid⟩ :=
      SharedSubtype.constructor_common_refinement_of_subtype (.refl)
        (Γ := Γ) (c := 0) hD hT (by omega) hw
    exact ⟨ts, _, forward, backward, hvalid Γ hl⟩
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hs.cons_components hD hw
    exact ⟨ts, fs, .refl, .refl, hl⟩
  · rcases hreserved with hres | ⟨U, τs, V, rfl⟩
    · exact (hrl hres).elim
    · have hsh := hs.toShape
      simp only [Ty.shape, Shape.adt.injEq] at hsh
      obtain ⟨rfl, -⟩ := hsh
      have hch := SharedSubtype.consChoice_back hs hD hw.toV n (by simp only [Ty.ConsChoice])
      simp only [Ty.ConsChoice] at hch
      simp only [Ty.EmptyChoiceHead, not_forall] at hne
      obtain ⟨m, hm⟩ := hne
      have hmn := hch m hm
      subst hmn
      obtain ⟨υs, hυs⟩ := Option.ne_none_iff_exists'.mp hm
      have hother : ∀ k, k ≠ m → Variants.lookup V k = none := by
        intro k hk
        by_contra hk'
        exact hk (hch k hk')
      obtain ⟨Td, hd, hlenV⟩ := variants_header_of_wf hw
      refine ⟨τs, υs, .variantsCons rfl rfl hd hlenV.symm rfl (fun _ _ => .refl) hυs hother rfl
        (fun _ _ => .refl), .consVariants rfl rfl hd hlenV.symm hυs hother, ?_⟩
      exact Ty.ValidLifetimes_cons.mpr fun υ hυ =>
        Ty.ValidLifetimes_variants.mp hl υs (Variants.lookup_mem hυs) υ hυ
termination_by sizeOf source

end BorrowCheck.BC

end
