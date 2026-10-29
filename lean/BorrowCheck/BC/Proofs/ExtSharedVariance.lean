/-
  BorrowCheck.BC.Proofs.ExtSharedVariance — lowering shared-covariant lifetimes.

  `SharedVariance.lower`: if the lifetimes `Α` are used shared-covariantly in a declared
  type `τ` (`sv(𝒟, Α, ς, τ)`, the mode state written `m` in the reference being named `ς`
  here, `m` being the extended-subtyping mode; `doc/BC/15-adt.typ`, § Shared-covariant existential
  lifetimes), then instantiating them with lifetimes `η⃗` that outlive `ρ^?` gives a subtype,
  in `ext(Γ)`, of the instantiation with `ρ^?`, in every mode matching the mode state `ς`
  (`E⁺`: `shared-exists(μ)` with `μ ≤ ρ^?`; `E`: any `shared-exists(μ)`; `S`: any shared mode).

  `TypeDecl.fieldTypes_lowerExists`: the consequence for the field types of a constructor of
  a declaration of a well-formed declaration context, whose existential lifetimes are
  shared-covariant (`exists_shared_covariant(𝒟, T_d, n)`, part of `wf_decl`).
  Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtFieldTypes

@[expose] public section

namespace BorrowCheck.BC

/-- The modes in which a mode state `ς` of the shared variance judgement is read, for the
    view lifetime `ρ^?`: `E⁺` is `shared-exists(μ)` with `μ ≤ ρ^?`, `E` is any
    `shared-exists(μ)`, and `S` is any shared mode. -/
def SvState.Fits (Γ : LftCtx) (ρ : Option Lifetime) : SvState → ExtSubtypeMode → Prop
  | .exLe, m => ∃ μ, m = .sharedExists μ ∧ LftLe Γ μ ρ
  | .ex, m => ∃ μ, m = .sharedExists μ
  | .strict, m => m.IsShared

theorem SvState.Fits.isShared {Γ : LftCtx} {ρ : Option Lifetime} {ς : SvState}
    {m : ExtSubtypeMode} (h : ς.Fits Γ ρ m) : m.IsShared := by
  cases ς with
  | exLe =>
      obtain ⟨μ, rfl, -⟩ := h
      exact ExtSubtypeMode.isShared_sharedExists μ
  | ex =>
      obtain ⟨μ, rfl⟩ := h
      exact ExtSubtypeMode.isShared_sharedExists μ
  | strict => exact h

/-- `Value.substDecl` only reads the lifetime-argument lookup at the free lifetimes of the
    instantiated type. -/
theorem Value.substDecl_congr_on {T_d : TypeDecl} (τ : Value) :
    ∀ (αs₁ αs₂ : List (Option LftVar)) (τs : List Value),
      (∀ α ∈ τ.allLifetimes, T_d.lftArg αs₁ α = T_d.lftArg αs₂ α) →
      τ.substDecl T_d αs₁ τs = τ.substDecl T_d αs₂ τs := by
  have hlv : ∀ (αs₁ αs₂ : List (Option LftVar)) (a : Option LftVar),
      (∀ α ∈ LftVar.freeLifetimes a, T_d.lftArg αs₁ α = T_d.lftArg αs₂ α) →
      T_d.substLftVar αs₁ a = T_d.substLftVar αs₂ a := by
    intro αs₁ αs₂ a h
    rcases a with _ | ⟨α⟩ | ⟨b⟩
    · rfl
    · exact h α (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · rfl
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs₁ αs₂ : List (Option LftVar)) (τs : List Value),
      (∀ α ∈ τ.allLifetimes, T_d.lftArg αs₁ α = T_d.lftArg αs₂ α) →
      τ.substDecl T_d αs₁ τs = τ.substDecl T_d αs₂ τs)
    (motive_2 := fun vs => ∀ (αs₁ αs₂ : List (Option LftVar)) (τs : List Value),
      (∀ α ∈ vs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅,
        T_d.lftArg αs₁ α = T_d.lftArg αs₂ α) →
      vs.map (Value.substDecl T_d αs₁ τs) = vs.map (Value.substDecl T_d αs₂ τs))
    (t := τ)
  case lit => intros; simp only [Value.substDecl]
  case symbolic => intros; simp only [Value.substDecl]
  case var => intros; simp only [Value.substDecl]
  case tuple =>
    intro vs ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h]
  case mutBorrow =>
    intro α p q ihp ihq αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ihp αs₁ αs₂ τs (fun a ha => h a (.inl (.inr ha))),
      ihq αs₁ αs₂ τs (fun a ha => h a (.inr ha)),
      hlv αs₁ αs₂ α (fun a ha => h a (.inl (.inl ha)))]
  case shrBorrow =>
    intro α p ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs (fun a ha => h a (.inr ha)),
      hlv αs₁ αs₂ α (fun a ha => h a (.inl ha))]
  case mutLoan =>
    intro α p ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs (fun a ha => h a (.inr ha)),
      hlv αs₁ αs₂ α (fun a ha => h a (.inl ha))]
  case shrLoan =>
    intro α p ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs (fun a ha => h a (.inr ha)),
      hlv αs₁ αs₂ α (fun a ha => h a (.inl ha))]
  case box =>
    intro p ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h]
  case bot =>
    intro p ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h]
  case resBorrow =>
    intro α p β f ihp ihf αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ihp αs₁ αs₂ τs (fun a ha => h a (.inl (.inl (.inr ha)))),
      ihf αs₁ αs₂ τs (fun a ha => h a (.inr ha)),
      hlv αs₁ αs₂ α (fun a ha => h a (.inl (.inl (.inl ha)))),
      hlv αs₁ αs₂ β (fun a ha => h a (.inl (.inr ha)))]
  case resLoan =>
    intro α p q β f ihp ihq ihf αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ihp αs₁ αs₂ τs (fun a ha => h a (.inl (.inl (.inl (.inr ha))))),
      ihq αs₁ αs₂ τs (fun a ha => h a (.inl (.inl (.inr ha)))),
      ihf αs₁ αs₂ τs (fun a ha => h a (.inr ha)),
      hlv αs₁ αs₂ α (fun a ha => h a (.inl (.inl (.inl (.inl ha))))),
      hlv αs₁ αs₂ β (fun a ha => h a (.inl (.inr ha)))]
  case adt =>
    intro T βs vs ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    have hβs : βs.map (T_d.substLftVar αs₁) = βs.map (T_d.substLftVar αs₂) := by
      refine List.map_congr_left fun b hb => hlv αs₁ αs₂ b fun a ha => h a (.inl ?_)
      simp only [List.mem_toFinset, List.mem_flatMap]
      refine ⟨b, hb, ?_⟩
      simpa [LftVar.freeLifetimes] using ha
    simp only [Value.substDecl, ih αs₁ αs₂ τs (fun a ha => h a (.inr ha)), hβs]
  case cons =>
    intro T n vs υs ih ihυ αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ih αs₁ αs₂ τs (fun a ha => h a (.inl ha)),
      ihυ αs₁ αs₂ τs (fun a ha => h a (.inr ha))]
  case fnPtr =>
    intro n C vs τ ihs ih αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    have h' : ∀ α ∈ (Value.fnPtr n C vs τ).allLifetimes,
        T_d.lftArg (αs₁.map (·.map (LftVar.shift 0))) α =
          T_d.lftArg (αs₂.map (·.map (LftVar.shift 0))) α := by
      intro α hα
      simp only [Value.allLifetimes, Finset.mem_union] at hα
      rw [← TypeDecl.lftArg_map (f := (·.map (LftVar.shift 0))) rfl,
        ← TypeDecl.lftArg_map (f := (·.map (LftVar.shift 0))) rfl, h α hα]
    have hC : T_d.substConstraints (αs₁.map (·.map (LftVar.shift 0))) C =
        T_d.substConstraints (αs₂.map (·.map (LftVar.shift 0))) C := by
      unfold TypeDecl.substConstraints
      refine List.map_congr_left fun c hc => ?_
      have hs := hlv _ _ c.shorter fun a ha =>
        h' a (by
          simp only [Value.allLifetimes, Finset.mem_union]
          exact .inl (.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inl ha⟩)))
      have hl := hlv _ _ c.longer fun a ha =>
        h' a (by
          simp only [Value.allLifetimes, Finset.mem_union]
          exact .inl (.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inr ha⟩)))
      rw [hs, hl]
    simp only [Value.allLifetimes, Finset.mem_union] at h'
    simp only [Value.substDecl, hC, ihs _ _ _ (fun a ha => h' a (.inl (.inr ha))),
      ih _ _ _ (fun a ha => h' a (.inr ha))]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs₁ αs₂ τs h
    simp only [Value.allLifetimes, Finset.mem_union] at h
    simp only [Value.substDecl, ih₀ αs₁ αs₂ τs (fun a ha => h a (.inl ha)),
      ih₁ αs₁ αs₂ τs (fun a ha => h a (.inr ha))]
  case nil => intros; rfl
  case cons =>
    intro τ vs ih ihs αs₁ αs₂ τs h
    simp only [List.foldl_cons] at h
    have h₁ : ∀ α ∈ τ.allLifetimes, T_d.lftArg αs₁ α = T_d.lftArg αs₂ α := fun α hα =>
      h α (Values.mem_foldl_allLifetimes_iff.mpr (.inl (by simpa using hα)))
    have h₂ : ∀ α ∈ vs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅,
        T_d.lftArg αs₁ α = T_d.lftArg αs₂ α := fun α hα => by
      rcases Values.mem_foldl_allLifetimes_iff.mp hα with h₀ | ⟨v, hv, hαv⟩
      · simp at h₀
      · exact h α (Values.mem_foldl_allLifetimes_iff.mpr (.inr ⟨v, hv, hαv⟩))
    simp only [List.map_cons, ih αs₁ αs₂ τs h₁, ihs αs₁ αs₂ τs h₂]

section Lower

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : Finset Lifetime} {B : TypeDecl}
  {as bs : List (Option Lifetime)} {τs : List Value} {ρ : Option Lifetime}

private theorem lftArg_ofOpt (B : TypeDecl) (as : List (Option Lifetime)) (a : Lifetime) :
    B.lftArg (as.map LftVar.ofOpt) a = LftVar.ofOpt (B.lftArg as a) :=
  (TypeDecl.lftArg_map rfl).symm

/-- Both instantiations agree on a type that does not mention `Α`. -/
private theorem substDecl_eq_of_disjoint
    (hout : ∀ a, a ∉ Α → B.lftArg as a = B.lftArg bs a) {σ : Value}
    (hσ : Α ∩ σ.allLifetimes = ∅) :
    σ.substDecl B (as.map LftVar.ofOpt) τs = σ.substDecl B (bs.map LftVar.ofOpt) τs := by
  refine Value.substDecl_congr_on σ _ _ τs fun a ha => ?_
  have haX : a ∉ Α := fun haX => by
    have hmem : a ∈ Α ∩ σ.allLifetimes := Finset.mem_inter.mpr ⟨haX, ha⟩
    rw [hσ] at hmem
    simp at hmem
  rw [lftArg_ofOpt, lftArg_ofOpt, hout a haX]

/-- Instantiating an optional lifetime not in `Α` gives the same lifetime on both sides. -/
private theorem bind_eq_of_notIn
    (hout : ∀ a, a ∉ Α → B.lftArg as a = B.lftArg bs a) {α : Option Lifetime}
    (hα : LftOptNotIn α Α) : α.bind (B.lftArg as) = α.bind (B.lftArg bs) := by
  rcases α with _ | a
  · rfl
  · exact hout a (hα a rfl)

/-- Instantiating an optional lifetime: the left instantiation outlives the right one. -/
private theorem bind_ge
    (hout : ∀ a, a ∉ Α → B.lftArg as a = B.lftArg bs a)
    (hge : ∀ a ∈ Α, LftGe Γ (B.lftArg as a) (B.lftArg bs a)) (α : Option Lifetime) :
    LftGe Γ (α.bind (B.lftArg as)) (α.bind (B.lftArg bs)) := by
  rcases α with _ | a
  · exact LftLe.refl rfl
  · by_cases ha : a ∈ Α
    case pos => exact hge a ha
    case neg => exact LftLe.refl (hout a ha).symm

private theorem notIn_of_not_in {α : Option Lifetime} (h : ¬ LftOptIn α Α) : LftOptNotIn α Α :=
  fun a ha haX => h ⟨a, ha, haX⟩

private theorem nf' (α : Option Lifetime) : (ExtLftCtx.ext Γ).NotForbidden α :=
  ExtLftCtx.notForbidden_ext Γ α

private theorem nF' (τ : Value) : (ExtLftCtx.ext Γ).NoForbidden τ :=
  ExtLftCtx.noForbidden_ext Γ τ

/-- **Lowering shared-covariant lifetimes.** If the lifetimes `Α` are used
    shared-covariantly in `τ` in the mode state `ς`, and are instantiated on the left with
    lifetimes outliving their instantiation `ρ^?` on the right (the other lifetimes being
    instantiated identically), then the left instantiation of `τ` is an extended subtype of
    the right one in `ext(Γ)`, in every mode matching `ς`. -/
theorem SharedVariance.lower
    (hout : ∀ a, a ∉ Α → B.lftArg as a = B.lftArg bs a)
    (hge : ∀ a ∈ Α, LftGe Γ (B.lftArg as a) (B.lftArg bs a))
    (hρ : ∀ a ∈ Α, B.lftArg bs a = ρ)
    (hC : ∀ σ : Value, σ.WellFormed D B.tyVarCtx →
      Compat D (σ.substDecl B (as.map LftVar.ofOpt) τs) (σ.substDecl B (bs.map LftVar.ofOpt) τs))
    {ς : SvState} {τ : Value} (h : SharedVariance D Α ς τ) :
    τ.WellFormed D B.tyVarCtx → ∀ {m : ExtSubtypeMode}, ς.Fits Γ ρ m →
    ExtSubtype D Δ (.ext Γ) ∅ m (τ.substDecl B (as.map LftVar.ofOpt) τs)
      (τ.substDecl B (bs.map LftVar.ofOpt) τs) := by
  induction h with
  | free hX =>
      intro _ m _
      rw [substDecl_eq_of_disjoint hout hX]
      exact ExtSubtype.refl_ext _
  | @tuple ς τ vs heq _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.tuple_iff] at hw
      simp only [Value.substDecl]
      refine .tuple rfl rfl (by simp) (ExtLftCtx.split_replicate rfl vs.length) (by simp)
        fun i hi => ?_
      have hi' : i < vs.length := by simpa using hi
      rw [List.getElem_replicate]
      simp only [List.getElem_map]
      exact ih i hi' (hw _ (List.getElem_mem hi')) hfit
  | @box ς v τ heq _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.box_iff] at hw
      simp only [Value.substDecl]
      exact .box rfl rfl (ih hw hfit)
  | @cons ς τ U n ts υs heq _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.cons_iff] at hw
      simp only [Value.substDecl]
      refine .cons rfl rfl (by simp) (fun j hj => ?_) (by simp)
        (ExtLftCtx.split_replicate rfl υs.length) (by simp) fun k hk => ?_
      · have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact hC _ (hw.1 _ (List.getElem_mem hj'))
      · have hk' : k < υs.length := by simpa using hk
        rw [List.getElem_replicate]
        simp only [List.getElem_map]
        exact ih k hk' (hw.2.2 _ (List.getElem_mem hk')) hfit
  | @shrBorrow ς v α τ heq _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.shrBorrow_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .shrBorrow rfl rfl (bind_ge hout hge α) ⟨nf' _, nf' _⟩ ?_
      rw [ExtLftCtx.seal_ext, hfit.isShared.share_eq]
      by_cases hin : LftOptIn α Α
      case pos =>
        obtain ⟨a, rfl, haX⟩ := hin
        have hρa : (some a).bind (B.lftArg bs) = ρ := hρ a haX
        rw [hρa]
        refine ih hw.1 ?_
        rw [if_pos ⟨a, rfl, haX⟩]
        exact ⟨ρ, rfl, LftLe.refl rfl⟩
      case neg =>
        refine ih hw.1 ?_
        rw [if_neg hin]
        exact ⟨_, rfl⟩
  | @mutBorrowExists ς v α τ_p τ_c heq hς _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.mutBorrow_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      have hμ : ∃ μ, m = .sharedExists μ := by
        rcases hς with rfl | rfl
        · obtain ⟨μ, rfl, -⟩ := hfit
          exact ⟨μ, rfl⟩
        · exact hfit
      obtain ⟨μ, rfl⟩ := hμ
      refine .mutBorrowExists rfl rfl rfl (bind_ge hout hge α) ⟨nf' _, nf' _⟩
        (hC _ hw.2.1) ?_
      rw [LftSet.filterLe_empty]
      refine ih hw.2.2.1 ?_
      by_cases hc : ς = .exLe ∧ LftOptIn α Α
      case pos =>
        rw [if_pos hc]
        obtain ⟨rfl, a, rfl, haX⟩ := hc
        obtain ⟨μ', hμ', hle⟩ := hfit
        obtain rfl : μ = μ' := by injection hμ'
        have hρa : (some a).bind (B.lftArg bs) = ρ := hρ a haX
        rw [hρa]
        refine ⟨μ, ?_, hle⟩
        simp only [ExtSubtypeMode.cross, ExtLftCtx.ext, hle, ↓reduceIte]
      case neg =>
        rw [if_neg hc]
        exact (ExtSubtypeMode.isShared_sharedExists μ).cross_isShared _ _
  | @mutBorrowStrict ς v α τ_p τ_c heq hς hp _ ih =>
      subst heq hς
      intro hw m hfit
      rw [Value.WellFormed.mutBorrow_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      have hm : m.IsShared := hfit
      refine .mutBorrow rfl rfl (bind_ge hout hge α) ⟨nf' _, nf' _⟩ ?_ ?_
      · rw [ExtLftCtx.seal_ext, substDecl_eq_of_disjoint hout hp]
        exact ExtSubtype.refl_ext _
      · rw [LftSet.filterLe_empty, hm.strict_eq]
        exact ih hw.2.2.1 ExtSubtypeMode.isShared_sharedStrict
  | @mutLoan ς v α τ heq hα _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.mutLoan_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      by_cases hn : LftOptNotIn α Α
      case pos =>
        rw [bind_eq_of_notIn hout hn]
        refine .mutLoan rfl rfl (LftLe.refl rfl) ⟨nf' _, nf' _⟩ ?_
        rw [ExtLftCtx.seal_ext, hfit.isShared.strict_eq]
        exact ih hw.1 ExtSubtypeMode.isShared_sharedStrict
      case neg =>
        have hςe : ς = .exLe := hα.resolve_right hn
        subst hςe
        obtain ⟨μ, rfl, hle⟩ := hfit
        have hin : LftOptIn α Α := by
          by_contra hin
          exact hn (notIn_of_not_in hin)
        obtain ⟨a, rfl, haX⟩ := hin
        have hρa : (some a).bind (B.lftArg bs) = ρ := hρ a haX
        rw [hρa]
        refine .sharedMutLoanExists rfl rfl rfl hle ⟨nf' _, nf' _, nf' _⟩ ?_
        rw [ExtLftCtx.seal_ext]
        exact ih hw.1 ExtSubtypeMode.isShared_sharedStrict
  | @shrLoan ς v α τ heq _ ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.shrLoan_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      have hm := hfit.isShared
      refine .shrLoanRight rfl rfl (nf' _) ?_
      rw [ExtLftCtx.restrict_ext]
      refine .sharedShrLoanLeft rfl rfl hm ?_
      rw [ExtLftCtx.restrict_ext]
      exact ExtSubtype.shared_change_alpha hm (ih hw.1 hfit) _
  | @adt ς τ U U_d αs ts heq hd hlenα hlenτ hα hcov hfree ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.adt_iff] at hw
      have hm := hfit.isShared
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl rfl hd (by simp) (by simp) (fun i hi => ?_) (fun i _ => ⟨nf' _, nf' _⟩)
        (fun j _ => ⟨nF' _, nF' _⟩) fun j hj => ?_
      · have hi' : i < αs.length := by simpa using hi
        simp only [List.getElem_map]
        rw [bind_eq_of_notIn hout (hα i hi')]
        exact LftComp.refl_self
      · have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        rw [ExtLftCtx.seal_ext, hm.strict_eq]
        by_cases hc : U_d.tyVarVariance j = .covariant ∧ ¬ U_d.callable[j]? = some true
        case pos =>
          unfold TypeDecl.extAdtMode
          rw [if_neg hc.2, hc.1]
          exact .covariant (ih j hj' hc (hw.2.1 _ (List.getElem_mem hj'))
            ExtSubtypeMode.isShared_sharedStrict)
        case neg =>
          rw [substDecl_eq_of_disjoint hout (hfree j hj' hc)]
          exact ExtSubtypeV.refl_ext _
  | @lit ς τ τ_lit heq =>
      subst heq
      intro _ m _
      rw [substDecl_eq_of_disjoint hout (by simp [Value.allLifetimes])]
      exact ExtSubtype.refl_ext _
  | @var ς τ a heq =>
      subst heq
      intro _ m _
      rw [substDecl_eq_of_disjoint hout (by simp [Value.allLifetimes])]
      exact ExtSubtype.refl_ext _
  | @fnPtr ς v n C ts τ heq hΑ =>
      subst heq
      intro _ m _
      rw [substDecl_eq_of_disjoint hout hΑ]
      exact ExtSubtype.refl_ext _
  | @bot ς v τ heq =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.bot_iff] at hw
      simp only [Value.substDecl]
      exact .sharedBot rfl rfl hfit.isShared (.bot rfl (hC _ hw))
  | @resBorrow ς τ α β τ_p τ_f heq hα _ hf ih =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      have hm := hfit.isShared
      refine .resBorrow rfl rfl (LftLe.refl (bind_eq_of_notIn hout hα))
        (bind_ge hout hge β) ⟨nf' _, nf' _, nf' _, nf' _⟩ ?_ ?_
      · rw [ExtLftCtx.seal_ext, LftSet.filterLe_empty, hm.strict_eq]
        exact ih hw.2.1 ExtSubtypeMode.isShared_sharedStrict
      · rw [ExtLftCtx.seal_ext, substDecl_eq_of_disjoint hout hf]
        exact ExtSubtype.refl_ext _
  | @resBorrowExists ς τ α β τ_p τ_f heq hς hα =>
      subst heq hς
      intro hw m hfit
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      obtain ⟨μ, rfl, hle⟩ := hfit
      obtain ⟨a, rfl, haΑ⟩ := hα
      have hρa : (some a).bind (B.lftArg bs) = ρ := hρ a haΑ
      rw [hρa]
      exact .sharedResBorrowExists rfl rfl rfl hle (bind_ge hout hge β)
        ⟨nf' _, nf' _, nf' _, nf' _, nf' _⟩ (hC _ hw.2.1) (hC _ hw.2.2.1)
  | @resLoan ς τ α β τ_p τ_c τ_f heq hβ _ _ ihc ihf =>
      subst heq
      intro hw m hfit
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .sharedResLoan rfl rfl hfit.isShared (bind_ge hout hge α)
        (LftLe.refl (bind_eq_of_notIn hout hβ)) ⟨nf' _, nf' _, nf' _, nf' _⟩
        (hC _ hw.2.2.1) ?_ ?_
      · rw [LftSet.filterLe_empty]
        exact ihc hw.2.2.2.1 ExtSubtypeMode.isShared_sharedStrict
      · rw [ExtLftCtx.seal_ext]
        exact ihf hw.2.2.2.2.1 ExtSubtypeMode.isShared_sharedStrict
  | @resLoanExists ς τ α β τ_p τ_c τ_f heq hς hβ _ _ ihc ihf =>
      subst heq hς
      intro hw m hfit
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      obtain ⟨μ, rfl, hle⟩ := hfit
      obtain ⟨b, rfl, hbΑ⟩ := hβ
      have hρb : (some b).bind (B.lftArg bs) = ρ := hρ b hbΑ
      rw [hρb]
      refine .sharedResLoanExists rfl rfl rfl (bind_ge hout hge α) hle
        ⟨nf' _, nf' _, nf' _, nf' _, nf' _⟩ (hC _ hw.2.2.1) ?_ ?_
      · rw [LftSet.filterLe_empty]
        refine ihc hw.2.2.2.1 ?_
        by_cases hin : LftOptIn α Α
        case pos =>
          rw [if_pos hin]
          obtain ⟨a, rfl, haΑ⟩ := hin
          have hρa : (some a).bind (B.lftArg bs) = ρ := hρ a haΑ
          rw [hρa]
          refine ⟨μ, ?_, hle⟩
          simp only [ExtSubtypeMode.cross, ExtLftCtx.ext, hle, ↓reduceIte]
        case neg =>
          rw [if_neg hin]
          exact (ExtSubtypeMode.isShared_sharedExists μ).cross_isShared _ _
      · rw [ExtLftCtx.seal_ext]
        exact ihf hw.2.2.2.2.1 ExtSubtypeMode.isShared_sharedStrict

end Lower

/-- The lifetime-argument lookup of the binders of a constructor, at padded arguments
    followed by the instantiation `γs` of the existential lifetimes: a name that is not an
    existential lifetime does not read `γs`. -/
private theorem lftArg_ctorBinders_notExists {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {γs γs' : List (Option Lifetime)} {a : Lifetime}
    (ha : a ∉ (T_d.ctorExists n).toFinset) :
    (T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) a =
      (T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs')
        a := by
  unfold TypeDecl.lftArg
  cases hidx : (T_d.ctorBinders n).lifetimes.findIdx? (fun b => b.name = a) with
  | none => rfl
  | some i =>
      obtain ⟨hi, hname, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
      simp only
      by_cases hiL : i < T_d.lifetimes.length
      case pos =>
        rw [List.getElem?_append_left (by simpa using hiL),
          List.getElem?_append_left (by simpa using hiL)]
      case neg =>
        exfalso
        apply ha
        have hname' : ((T_d.ctorBinders n).lifetimes[i]).name = a := by simpa using hname
        simp only [TypeDecl.ctorBinders] at hname' hi
        rw [List.getElem_append_right (by omega)] at hname'
        simp only [List.getElem_map] at hname'
        rw [← hname']
        exact List.mem_toFinset.mpr (List.getElem_mem _)

/-- The lifetime-argument lookup of the binders of a constructor at an existential
    lifetime reads the instantiation `γs`. -/
private theorem lftArg_ctorBinders_exists {T_d : TypeDecl} {n : Nat}
    (hdisj : ∀ γ ∈ T_d.ctorExists n, γ ∉ T_d.boundLifetimes)
    {αs : List (Option Lifetime)} {γs : List (Option Lifetime)} {a : Lifetime}
    (ha : a ∈ (T_d.ctorExists n).toFinset) :
    ∃ l, ∃ _ : l < (T_d.ctorExists n).length,
      (T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) a =
        (γs[l]?).getD none := by
  have hmem : ∃ b ∈ (T_d.ctorBinders n).lifetimes, b.name = a := by
    refine ⟨⟨a, .invariant⟩, ?_, rfl⟩
    simp only [TypeDecl.ctorBinders, List.mem_append, List.mem_map]
    exact .inr ⟨a, List.mem_toFinset.mp ha, rfl⟩
  have hsome : ((T_d.ctorBinders n).lifetimes.findIdx? (fun b => b.name = a)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    obtain ⟨b, hb, hba⟩ := hmem
    exact ⟨b, hb, by simp [hba]⟩
  obtain ⟨i, hidx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hi, hname, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  have hname' : ((T_d.ctorBinders n).lifetimes[i]).name = a := by simpa using hname
  have hiL : T_d.lifetimes.length ≤ i := by
    by_contra hlt
    have hlt' : i < T_d.lifetimes.length := by omega
    simp only [TypeDecl.ctorBinders] at hname'
    rw [List.getElem_append_left hlt'] at hname'
    apply hdisj a (List.mem_toFinset.mp ha)
    rw [← hname']
    simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
    exact ⟨_, List.getElem_mem hlt', rfl⟩
  have hl : i - T_d.lifetimes.length < (T_d.ctorExists n).length := by
    simp only [TypeDecl.ctorBinders, List.length_append, List.length_map] at hi
    omega
  refine ⟨i - T_d.lifetimes.length, hl, ?_⟩
  unfold TypeDecl.lftArg
  rw [hidx]
  simp only
  rw [List.getElem?_append_right (by simpa using hiL)]
  simp

/-- The existential lifetimes of every constructor of a declaration of a well-formed
    declaration context are shared-covariant. -/
theorem DeclCtx.WellFormed.existsSharedCovariant {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) :
    T_d.ExistsSharedCovariant D n := by
  obtain ⟨-, -, -, -, -, -, -, hsv⟩ := hD.1 T T_d hd
  exact hsv n

/-- **Lowering the existential lifetimes of a constructor.** As they are shared-covariant,
    the field types of the `n`-th constructor of a declared type with its existential
    lifetimes instantiated with lifetimes `η?⃗` outliving `ρ^?` are extended subtypes, in
    `ext(Γ)` and `shared-exists(μ)` with `μ ≤ ρ^?`, of the field types with these lifetimes
    instantiated with `ρ^?`. -/
theorem TypeDecl.fieldTypes_lowerExists {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} {ηs : List (Option Lifetime)}
    {ρ : Option Lifetime}
    (hηρ : ∀ l (hl : l < ηs.length), LftGe Γ ηs[l] ρ)
    (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    {μ : Option Lifetime} (hμ : LftLe Γ μ ρ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs ηs).length),
      ExtSubtype D Δ (.ext Γ) ∅ (.sharedExists μ) (T_d.fieldTypes n αs τs ηs)[k]
        ((T_d.fieldTypes n αs τs (T_d.existsArgs n ρ))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  intro k hk
  obtain ⟨hcons, hctors, -, -, -, -, -⟩ := hD.1 T T_d hd
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hmem := TypeDecl.ctor_mem hn
  have hdisj : ∀ γ ∈ T_d.ctorExists n, γ ∉ T_d.boundLifetimes := (hcons.2.2.2.1 _ hmem).2
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx := hctors _ hmem k hk
  have hok : SubstWfOk D (T_d.ctorBinders n) Δ τs τs :=
    ⟨hD, hlen, hlen, fun v hv => (hargs v hv).toL, fun v hv => (hargs v hv).toL, rfl,
      fun v hv => (hargs v hv).toLayout.closed _, fun v hv => (hargs v hv).toLayout.closed _⟩
  have hρl : ∀ l (hl : l < (T_d.ctorExists n).length),
      ((T_d.existsArgs n ρ)[l]?).getD none = ρ := by
    intro l hl
    simp [TypeDecl.existsArgs, hl]
  have hηl : ∀ l (hl : l < (T_d.ctorExists n).length),
      LftGe Γ ((ηs[l]?).getD none) ((((T_d.existsArgs n ρ))[l]?).getD none) := by
    intro l hl
    rw [hρl l hl, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hηρ l (by omega)
  refine SharedVariance.lower (Α := (T_d.ctorExists n).toFinset) (ρ := ρ)
    (fun a ha => lftArg_ctorBinders_notExists ha)
    (fun a ha => ?_) (fun a ha => ?_)
    (fun σ hσ => Value.compat_substDecl hok hσ.toLayout.toBound)
    (hD.existsSharedCovariant hd n k hk) hwff ⟨μ, rfl, hμ⟩
  · obtain ⟨l, hl, h₁⟩ := lftArg_ctorBinders_exists (αs := αs) (γs := ηs) hdisj ha
    obtain ⟨l', hl', h₂⟩ := lftArg_ctorBinders_exists (αs := αs)
      (γs := T_d.existsArgs n ρ) hdisj ha
    rw [h₁, h₂, hρl l' hl', ← hρl l hl]
    exact hηl l hl
  · obtain ⟨l, hl, h₂⟩ := lftArg_ctorBinders_exists (αs := αs)
      (γs := T_d.existsArgs n ρ) hdisj ha
    rw [h₂, hρl l hl]

end BorrowCheck.BC
