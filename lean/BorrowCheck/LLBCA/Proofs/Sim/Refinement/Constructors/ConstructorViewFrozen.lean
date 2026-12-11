module

public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.EndCongr

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem frozen_substLftVar {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {α : Option BC.LftVar}
    (hnone : α ≠ none) (hcl : BC.LftVar.Closed α)
    (hlft : ∀ a ∈ BC.LftVar.freeLifetimes α,
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.lftArg αs a))) :
    BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.substLftVar αs α)) := by
  match α with
  | none => exact (hnone rfl).elim
  | some (.bound b) => simp [BC.LftVar.Closed, BC.LftVar.ClosedIn] at hcl
  | some (.free a) => exact hlft a (by simp)

private theorem frozen_substLftVars {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.LftVar)}
    (hnone : ∀ β ∈ βs, β ≠ none) (hcl : ∀ β ∈ βs, BC.LftVar.ClosedIn [] β)
    (hlft : ∀ b ∈ (βs.flatMap (fun β => (BC.LftVar.toFree? β).toList)).toFinset,
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.lftArg αs b))) :
    ∀ β ∈ βs.map (T_d.substLftVar αs), BC.LftFrozenOpt Γ (BC.LftVar.toFree? β) := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  refine frozen_substLftVar (hnone b hb) (hcl b hb) (fun a ha => hlft a ?_)
  simp only [List.mem_toFinset, List.mem_flatMap]
  exact ⟨b, hb, by simpa [BC.LftVar.freeLifetimes] using ha⟩

/-- Opening a binder at nonempty lifetimes creates no empty lifetime. -/
private theorem noEmptyLifetime_openLft (βs : List Lifetime) :
    ∀ (τ : BC.Ty) (k : Nat), τ.noEmptyLifetime →
      (τ.open (βs.map some) k).noEmptyLifetime := by
  have hopt : ∀ {α : Option BC.LftVar} {k : Nat}, α ≠ none →
      α.bind (BC.LftVar.open (βs.map some) k) ≠ none := by
    intro α k h
    rcases α with _ | (a | ⟨d, i⟩)
    · exact absurd rfl h
    · simp [BC.LftVar.open]
    · simp only [Option.bind_some, BC.LftVar.open]
      split
      · split
        · rename_i β hβ
          simp only [List.getElem?_map] at hβ
          rcases hβ' : βs[i]? with _ | b
          · rw [hβ'] at hβ; cases hβ
          · rw [hβ'] at hβ
            cases hβ
            simp [BC.LftVar.ofOpt]
        · simp
      · simp
  intro τ
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => intro _ _; simp only [BC.Ty.open, BC.Ty.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ⟨ih₀ k h.1, ih₁ k h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp k h.2.2.1, ihc k h.2.2.2.1, ihf k h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp k h.2.2.1, ihf k h.2.2.2⟩
  | tuple vs ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime, List.mem_map] at h ⊢
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv k (h v hv)
  | mutBorrow _ _ _ ihp ihc =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ihp k h.2.1, ihc k h.2.2⟩
  | shrBorrow _ _ ih | mutLoan _ _ ih | shrLoan _ _ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih k h.2⟩
  | box _ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ih k h
  | adt _ αs vs ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact hopt (h.1 α hα)
      · rintro _ ⟨v, hv, rfl⟩
        exact ih v hv k (h.2 v hv)
  | cons _ _ τs υs ihτ ihυ =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv k (h.1 v hv)
      · rintro _ ⟨v, hv, rfl⟩
        exact ihυ v hv k (h.2 v hv)
  | bot _ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      exact ih k h
  | fnPtr _ C vs v ihs ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.noEmptyLifetime] at h ⊢
      refine ⟨fun c hc => ?_, fun w hw => ?_, ih (k + 1) h.2.2⟩
      · simp only [BC.LftVarConstraint.open, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        exact ⟨hopt (h.1 c₀ hc₀).1, hopt (h.1 c₀ hc₀).2⟩
      · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        exact ihs w₀ hw₀ (k + 1) (h.2.1 w₀ hw₀)
  | variants _ τs V ihτ ihV =>
      intro k h
      rw [BC.Ty.open_variants]
      simp only [BC.Ty.noEmptyLifetime] at h ⊢
      refine ⟨?_, BC.Variants.forall_map_optMap_of
        (fun υs hυs υ hυ hu => ihV υs hυs υ hυ k hu) h.2⟩
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact ihτ u hu k (h.1 u hu)

/-- Field instantiation introduces no non-frozen lifetime when declared fields
    contain no empty lifetimes and every substituted binder is frozen. -/
theorem BCValueAllFrozenDeep.substDecl {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty} {ρ : BC.Ty}
    (hnone : ρ.noEmptyLifetime) (hcl : ρ.Closed)
    (hlft : ∀ a ∈ ρ.lifetimes, BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.lftArg αs a)))
    (hty : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (ρ.substDecl T_d αs τs) := by
  cases ρ with
  | lit l => simp only [BC.Ty.substDecl, BCValueAllFrozenDeep]
  | symbolic s l => simp only [BC.Ty.substDecl, BCValueAllFrozenDeep]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hcl hlft ⊢
      exact ⟨BCValueAllFrozenDeep.substDecl hnone.1 hcl.1
        (fun a ha => hlft a (Finset.mem_union_left _ ha)) hty,
        BCValueAllFrozenDeep.substDecl hnone.2 hcl.2
          (fun a ha => hlft a (Finset.mem_union_right _ ha)) hty⟩
  | var x =>
      cases hi : T_d.typeVars.findIdx? (fun b => b.name = x) with
      | none =>
          simp only [BC.Ty.substDecl, BC.TypeDecl.tyArg, hi, Option.getD_none,
            BCValueAllFrozenDeep]
      | some i =>
          cases hg : τs[i]? with
          | none =>
              simp only [BC.Ty.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_none,
                BCValueAllFrozenDeep]
          | some τ =>
              simpa only [BC.Ty.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_some]
                using hty τ (List.mem_of_getElem? hg)
  | tuple σs =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Tys.LC_iff, BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hcl hlft ⊢
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := BC.Tys.size_lt_of_mem hσ
      exact BCValueAllFrozenDeep.substDecl (hnone σ hσ) (hcl σ hσ)
        (fun a ha => hlft a (BC.Tys.mem_foldl_lifetimes hσ ha)) hty
  | mutBorrow β σ_p σ_c =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes, Finset.mem_union] at hnone hcl hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 hcl.1 (fun a ha => hlft a (.inl (.inl ha))),
        BCValueAllFrozenDeep.substDecl hnone.2.1 hcl.2.1
          (fun a ha => hlft a (.inl (.inr ha))) hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2 hcl.2.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | shrBorrow β σ | mutLoan β σ | shrLoan β σ =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes, Finset.mem_union] at hnone hcl hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 hcl.1 (fun a ha => hlft a (.inl ha)),
        BCValueAllFrozenDeep.substDecl hnone.2 hcl.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | box σ =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hcl hlft ⊢
      exact BCValueAllFrozenDeep.substDecl hnone hcl hlft hty
  | resLoan α σ_p σ_c β σ_f =>
      simp only [BC.Ty.noEmptyLifetime] at hnone
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hcl
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substLftVar hnone.1 hcl.1 ?_, frozen_substLftVar hnone.2.1 hcl.2.2.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 hcl.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2.1 hcl.2.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2.2 hcl.2.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
  | resBorrow α σ_p β σ_f =>
      simp only [BC.Ty.noEmptyLifetime] at hnone
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hcl
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substLftVar hnone.1 hcl.1 ?_, frozen_substLftVar hnone.2.1 hcl.2.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 hcl.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2 hcl.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
  | adt U βs σs =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Tys.LC_iff, BC.Ty.noEmptyLifetime, BC.Ty.lifetimes,
        Finset.mem_union] at hnone hcl hlft ⊢
      refine ⟨frozen_substLftVars hnone.1 hcl.1 (fun a ha => hlft a (.inl ha)), ?_⟩
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := BC.Tys.size_lt_of_mem hσ
      exact BCValueAllFrozenDeep.substDecl (hnone.2 σ hσ) (hcl.2 σ hσ)
        (fun a ha => hlft a (.inr (BC.Tys.mem_foldl_lifetimes hσ ha))) hty
  | cons U c σs υs =>
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep, BC.Ty.Closed, BC.Ty.ClosedIn,
        BC.Tys.LC_iff, BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hcl hlft ⊢
      intro η hη
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
      have hsize := BC.Tys.size_lt_of_mem hυ
      exact BCValueAllFrozenDeep.substDecl (hnone.2 υ hυ) (hcl.2 υ hυ)
        (fun a ha => hlft a (BC.Tys.mem_foldl_lifetimes hυ ha)) hty
  | variants U σs V =>
      simp only [BC.Ty.noEmptyLifetime] at hnone
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff] at hcl
      rw [BC.Ty.substDecl_variants]
      simp only [BCValueAllFrozenDeep]
      intro υs' hυs' υ' hυ'
      obtain ⟨υs, hυs, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      have hsize := BC.Tys.size_lt_of_mem hυ
      have hsizeV := BC.Variants.size_lt_of_mem hυs
      exact BCValueAllFrozenDeep.substDecl (hnone.2 υs hυs υ hυ) (hcl.2 υs hυs υ hυ)
        (fun a ha => hlft a (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, ha⟩)) hty
  | bot σ => simp only [BC.Ty.substDecl, BCValueAllFrozenDeep]
  | fnPtr m C σs σ =>
      have hnb : ∀ a, a ∉ T_d.boundLifetimes → T_d.lftArg αs a = none := by
        intro a ha
        simp only [BC.TypeDecl.lftArg]
        rw [show T_d.lifetimes.findIdx? (fun b => b.name = a) = none by
          simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not]
          intro b hb heq
          exact ha (by simpa [BC.TypeDecl.boundLifetimes] using ⟨b, hb, heq⟩)]
      obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪
        ((BC.Ty.fnPtr m C σs σ).substDecl T_d αs τs).lifetimes ∪ T_d.boundLifetimes ∪
        (BC.Ty.fnPtr m C σs σ).fullLifetimes) m
      have hβT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes := fun β hb hm =>
        hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hβP : ∀ β ∈ βs, β ∉ (BC.Ty.fnPtr m C σs σ).fullLifetimes := fun β hb hm =>
        hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
      obtain ⟨hlC, hlσs, hlσ⟩ := BC.Ty.lifetimes_fnPtr_components (n := m) (C := C)
        (τs := σs) (τ := σ)
      obtain ⟨-, hlσsf, hlσf⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := m) (C := C)
        (τs := σs) (τ := σ)
      have hlen : (βs.map some).length = m := by simp [hfr.1]
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hcl
      simp only [BC.Ty.noEmptyLifetime] at hnone
      -- the opened lifetimes are frozen, through the extended declaration
      have hfzArg : ∀ a, (a ∈ (BC.Ty.fnPtr m C σs σ).lifetimes ∨ a ∈ βs) →
          BC.LftFrozenOpt (Γ.addFrozen βs) (BC.LftVar.toFree?
            ((T_d.extendLfts βs).lftArg (T_d.extendArgs (αs.map (·.map (BC.LftVar.shift 0))) βs)
              a)) := by
        rintro a (ha | ha)
        · by_cases hb : a ∈ T_d.boundLifetimes
          · rw [BC.TypeDecl.lftArg_extend_of_bound hb,
              ← BC.TypeDecl.lftArg_map (f := Option.map (BC.LftVar.shift 0)) rfl,
              BC.LftVar.toFree?_map_shift]
            have := hlft a ha
            rcases hx : BC.LftVar.toFree? (T_d.lftArg αs a) with _ | x
            · rw [hx] at this; exact this.elim
            · rw [hx] at this; exact Finset.mem_union_left _ this
          · have := hlft a ha
            rw [hnb a hb] at this
            exact this.elim
        · rw [BC.TypeDecl.lftArg_extend_of_fresh (hβT a ha) ha]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha)
      have hτs' : ∀ τ ∈ τs.map (BC.Ty.shiftLft 0), BCValueAllFrozenDeep (Γ.addFrozen βs) τ := by
        intro τ' hτ'
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
        have hd := hty τ hτ
        have hc := BCValueAllFrozenDeep.closed_eraseLayout τ hd
        rw [← BCValueAllFrozenDeep.eraseLayout_iff, BC.Ty.eraseLayout_shiftLft,
          BC.Ty.shiftLft_of_LC _ [] 0 hc (by simp)]
        exact BCValueAllFrozenDeep.mono_core _ (Γ := Γ) (fun x hx => Finset.mem_union_left _ hx)
          ((BCValueAllFrozenDeep.eraseLayout_iff τ).mpr hd)
      have hcomp : ∀ w : BC.Ty, w.size < (BC.Ty.fnPtr m C σs σ).size →
          w.noEmptyLifetime → w.ClosedIn [m] →
          (∀ x ∈ w.lifetimes, x ∈ (BC.Ty.fnPtr m C σs σ).lifetimes) →
          (∀ x ∈ w.fullLifetimes, x ∈ (BC.Ty.fnPtr m C σs σ).fullLifetimes) →
          BCValueAllFrozenDeep (Γ.addFrozen βs)
            ((w.substDecl T_d (αs.map (·.map (BC.LftVar.shift 0)))
              (τs.map (BC.Ty.shiftLft 0))).open (βs.map some)) := by
        intro w hsz hwn hwc hw hwf
        rw [BC.Ty.substDecl_openLft_extend hβT w 0 αs τs
          (fun β hb hm => hβP β hb (hwf β hm))]
        exact BCValueAllFrozenDeep.substDecl (noEmptyLifetime_openLft βs w 0 hwn)
          (BC.Ty.LC_openBody hlen hwc)
          (fun a ha => hfzArg a ((BC.Ty.mem_lifetimes_openBody ha).imp_left (hw a)))
          hτs'
      have hCeq := BC.TypeDecl.substConstraints_openLft_extend hβT 0 αs (C := C)
        (fun β hb hm => hβP β hb (BC.Ty.lifetimes_subset_fullLifetimes _ (hlC β hm)))
      simp only [BC.Ty.substDecl, BCValueAllFrozenDeep]
      have hendpt : ∀ c ∈ BC.LftVarConstraint.open (βs.map some) 0 C,
          ∀ e ∈ [c.shorter, c.longer],
          BC.LftFrozenOpt (Γ.addFrozen βs) (BC.LftVar.toFree?
            ((T_d.extendLfts βs).substLftVar
              (T_d.extendArgs (αs.map (·.map (BC.LftVar.shift 0))) βs) e)) := by
        intro c hc e he
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hne : ∀ x ∈ [c₀.shorter, c₀.longer], x ≠ none := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact (hnone.1 c₀ hc₀).1
          · exact (hnone.1 c₀ hc₀).2
        have hcl₀ : ∀ x ∈ [c₀.shorter, c₀.longer], BC.LftVar.ClosedIn [m] x := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact (hcl.1 c₀ hc₀).1
          · exact (hcl.1 c₀ hc₀).2
        have hfree : ∀ x ∈ [c₀.shorter, c₀.longer],
            ∀ a ∈ BC.LftVar.freeLifetimes x, a ∈ (BC.Ty.fnPtr m C σs σ).lifetimes := by
          intro x hx a ha
          refine hlC a (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl ha
          · exact Or.inr ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have key : ∀ x ∈ [c₀.shorter, c₀.longer],
            BC.LftFrozenOpt (Γ.addFrozen βs) (BC.LftVar.toFree?
              ((T_d.extendLfts βs).substLftVar
                (T_d.extendArgs (αs.map (·.map (BC.LftVar.shift 0))) βs)
                (x.bind (BC.LftVar.open (βs.map some) 0)))) := by
          intro x hx
          rcases x with _ | (a | ⟨d, i⟩)
          · exact absurd rfl (hne _ hx)
          · simp only [Option.bind_some, BC.LftVar.open, BC.TypeDecl.substLftVar]
            exact hfzArg a (Or.inl (hfree _ hx a (by simp [BC.LftVar.freeLifetimes,
              BC.LftVar.toFree?])))
          · have hc' := hcl₀ _ hx
            simp only [BC.LftVar.ClosedIn] at hc'
            obtain ⟨hd, hi⟩ : d = 0 ∧ i < m := by
              rcases d with _ | d
              · simp at hc'; exact ⟨rfl, hc'⟩
              · simp at hc'
            subst hd
            have hi' : i < βs.length := by rw [← hfr.1] at hi; exact hi
            simp only [Option.bind_some, BC.LftVar.open, if_true, List.getElem?_map,
              List.getElem?_eq_getElem hi', Option.map_some, BC.LftVar.ofOpt,
              BC.TypeDecl.substLftVar]
            exact hfzArg _ (Or.inr (List.getElem_mem hi'))
        rcases he with rfl | rfl
        · exact key _ (by simp)
        · exact key _ (by simp)
      refine ⟨βs, _, ?_, (BC.LftVarConstraint.map_toFree_toVar_of_closed ?_).symm, ?_, ?_, ?_⟩
      · exact hfr.mono fun x hx => by
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            simpa only [BC.Ty.substDecl] using hx
      · rw [hCeq]
        intro c hc
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc
        have hs := hendpt c₁ hc₁ _ (List.mem_cons_self ..)
        have hl := hendpt c₁ hc₁ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨BC.LftFrozenOpt.toFree_closed hs, BC.LftFrozenOpt.toFree_closed hl⟩
      · intro α hα
        rw [hCeq, BC.LftVarConstraint.mem_lifetimes_iff] at hα
        obtain ⟨c, hc, hα⟩ := hα
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc
        have hfz' : ∀ e ∈ [c₁.shorter, c₁.longer],
            α ∈ BC.LftVar.freeLifetimes ((T_d.extendLfts βs).substLftVar
              (T_d.extendArgs (αs.map (·.map (BC.LftVar.shift 0))) βs) e) →
            α ∈ (Γ.addFrozen βs).frozen := by
          intro e he hαe
          have := hendpt c₁ hc₁ e he
          simp only [BC.LftVar.freeLifetimes, List.mem_toFinset, Option.mem_toList] at hαe
          rw [hαe] at this
          exact this
        rcases hα with hα | hα
        · exact hfz' _ (List.mem_cons_self ..) hα
        · exact hfz' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hα
      · intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact hcomp w (by have := BC.Tys.size_lt_of_mem hw; simp only [BC.Ty.size]; omega)
          (hnone.2.1 w hw) (hcl.2.1 w hw) (hlσs w hw) (hlσsf w hw)
      · exact hcomp σ (by simp only [BC.Ty.size]; omega) hnone.2.2 hcl.2.2 hlσ hlσf
termination_by ρ.size
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
  all_goals
    simp only [BC.Ty.size, BC.Ty.size_openLft] at *
    omega

/-- The field types of a constructor instantiated at strongly frozen arguments of
    the declared arity are themselves strongly frozen. -/
theorem BCValueAllFrozenDeep.fieldTypes
    {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Ty}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hα : T_d.lifetimes.length = αs.length) (hex : T_d.ctorExists c = [])
    (hf : BCValueAllFrozenDeep Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    ∀ υ ∈ T_d.fieldTypes c αs τs, BCValueAllFrozenDeep Γ υ := by
  simp only [BCValueAllFrozenDeep] at hf
  intro υ hυ
  rw [BC.TypeDecl.fieldTypes_eq_substDecl] at hυ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hυ
  have hbound : ρ.lifetimes ⊆ T_d.boundLifetimes := by
    have h := ((hD.consistent hT).1 _ (BC.TypeDecl.ctor_mem hc) _ hρ).1
    rwa [show (T_d.ctor c).exists = [] from hex, List.toFinset_nil,
      Finset.union_empty] at h
  have hnone := (hD.consistent hT).2.2.1 _ (BC.TypeDecl.ctor_mem hc) _ hρ
  have hcl : ρ.Closed := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
    exact ((hD.wellFormedCtors hT).types (BC.TypeDecl.ctor_mem hc) i hi).closed
  exact BCValueAllFrozenDeep.substDecl hnone hcl
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) (by simpa using hα))) hf.2

/-- Constructor fields chosen at the original frozen arguments are themselves
    strongly frozen. Declaration consistency rules out empty or unbound field
    lifetimes; no arbitrary target arguments are substituted. -/
theorem BCValueAllFrozenDeep.constructor
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Ty}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hf : BCValueAllFrozenDeep Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    BCValueAllFrozenDeep Γ (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  simp only [BCValueAllFrozenDeep] at hf ⊢
  obtain ⟨⟨T_d', hT', hα, hτ⟩, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hwf
  have heq := hT.unique hT'
  subst T_d'
  intro υ hυ
  rw [BC.TypeDecl.fieldTypes_eq_substDecl] at hυ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hυ
  have hbound : ρ.lifetimes ⊆ T_d.boundLifetimes := by
    have h := ((hD.consistent hT).1 _ (BC.TypeDecl.ctor_mem hc) _ hρ).1
    rwa [show (T_d.ctor c).exists = [] from hex, List.toFinset_nil,
      Finset.union_empty] at h
  have hnone := (hD.consistent hT).2.2.1 _ (BC.TypeDecl.ctor_mem hc) _ hρ
  have hcl : ρ.Closed := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
    exact ((hD.wellFormedCtors hT).types (BC.TypeDecl.ctor_mem hc) i hi).closed
  exact BCValueAllFrozenDeep.substDecl hnone hcl
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) (by simpa using hα))) hf.2

/-- A shared-loan erasure keeps strong frozenness: it only drops shared loans and
    unfolds single-constructor ADTs at their own arguments. -/
theorem BCValueAllFrozenDeep.snapErasure
    {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {F : BC.LftSet} {x x' : BC.Ty}
    (hD : D.WellFormed) (h : BC.SnapErasure D Γ F x x') :
    BCValueAllFrozenDeep Γ' x → BCValueAllFrozenDeep Γ' x' := by
  induction h with
  | refl => exact id
  | tuple hlen _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) (hf _ (List.getElem_mem _))
  | mutBorrow _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, hf.2.1, ih hf.2.2⟩
  | mutLoan _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, ih hf.2⟩
  | shrLoanKeep _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, ih hf.2⟩
  | shrLoanDrop _ _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf
      exact ih hf.2
  | resBorrow _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, hf.2.1, ih hf.2.2.1, hf.2.2.2⟩
  | resLoan _ _ ihc ihf =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, hf.2.1, hf.2.2.1, ihc hf.2.2.2.1, ihf hf.2.2.2.2⟩
  | box _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ih hf
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hf
      have hfields := BCValueAllFrozenDeep.fieldTypes (c := 0) hD hd (by omega) hlenα.symm hex hf
      simp only [BCValueAllFrozenDeep]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) (hfields _ (List.getElem_mem _))
  | cons hlen _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) (hf _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨ih₀ hf.1, ih₁ hf.2⟩
  | variants _ hnone hlen _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact BC.Variants.forall_of_pointwise hnone (fun n υs υs' h => hlen n υs υs' h.1 h.2)
        (fun n υs υs' h k hk hk' hx => ih n υs υs' h.1 h.2 k hk hk' hx) hf

end BorrowCheck.LLBCA

end
