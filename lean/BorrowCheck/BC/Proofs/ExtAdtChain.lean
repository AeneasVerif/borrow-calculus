module

public import BorrowCheck.BC.Proofs.ExtAdtSpine
public import BorrowCheck.BC.Proofs.ExtSharedVariance
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

@[expose] public section

/-!
# Constructor views along extended subtyping towards an ADT spine

In a plain context (`ext(Γ)`), in a shared mode `m₀` whose lifetime is not dead, an extended
subtyping derivation `τ ≤ τ'` towards an ADT spine carries a constructor view of the core of `τ`
(`CtorAt`: the constructor type `T::c` itself, or, at an ADT core `T⟨α⃗, τ⃗⟩`, the constructor
type of `c` with the field types instantiated at `α⃗, τ⃗` and existential arguments `γ⃗`, above
`ρ^?` in `shared-exists(ρ^?)`) to a constructor view of the core of `τ'`, related by extended
subtyping in `m₀`: ExtSubtype-Adt moves the field types monotonically
(`TypeDecl.fieldTypes_extSubtype`), ExtSubtype-Cons-Adt and -Adt-Struct bind no lifetime in
`ext(Γ)` (so the constructor has no existential lifetime), -Shared-Adt-Struct-View lowers the
existential arguments to `ρ^?` (`TypeDecl.fieldTypes_lowerExists`) and -Shared-Cons-Adt-View
instantiates them with `ρ^?`; the steps found in `shared-strict` below dead loans are steps in
`m₀` (`ExtSubtype.strict_to_shared`). Proof-only.
-/

namespace BorrowCheck.BC

/-- A constructor view `X` of the constructor `c` of an ADT or constructor core: the constructor
    type `T::c` itself, or, at an ADT core `T⟨α⃗, τ⃗⟩`, the constructor type of `c` whose field
    types are instantiated at `α⃗, τ⃗` and existential arguments `γ⃗` (above `ρ^?` when
    `m₀ = shared-exists(ρ^?)`). Proof-only. -/
def CtorAt (D : DeclCtx) (Γ : LftCtx) (m₀ : ExtSubtypeMode) (c : Nat) (core X : Value) :
    Prop :=
  (∃ T τs F, core = .cons T c τs F ∧ X = .cons T c τs F) ∨
  (∃ (T : String) (αs : List (Option Lifetime)) (τs : List Value) (T_d : TypeDecl)
      (γs : List (Option Lifetime)),
    core = .adt T (αs.map LftVar.ofOpt) τs ∧ D.HasTypeDecl T T_d ∧
    c < T_d.constructors.length ∧ γs.length = (T_d.ctorExists c).length ∧
    (∀ ρ, m₀ = .sharedExists ρ → ∀ l (hl : l < γs.length), LftGe Γ γs[l] ρ) ∧
    X = .cons T c τs (T_d.fieldTypes c αs τs γs))

/-- The constructor type `Y` has the name of the constructor type `X`. Proof-only. -/
def NameKept (c : Nat) (X Y : Value) : Prop :=
  ∀ T τs F, X = .cons T c τs F → ∃ τs' F', Y = .cons T c τs' F'

theorem NameKept.refl {c : Nat} {X : Value} : NameKept c X X :=
  fun _ _ _ h => ⟨_, _, h⟩

theorem NameKept.trans {c : Nat} {X Y Z : Value} (h₁ : NameKept c X Y) (h₂ : NameKept c Y Z) :
    NameKept c X Z := fun T τs F h => by
  obtain ⟨τs', F', h'⟩ := h₁ T τs F h
  exact h₂ T τs' F' h'

theorem NameKept.cons {c : Nat} {T : String} {τs F τs' F' : List Value} :
    NameKept c (.cons T c τs F) (.cons T c τs' F') := fun T₀ _ _ h => by
  injection h with h₁
  subst h₁
  exact ⟨_, _, rfl⟩

namespace CtorAt

variable {D : DeclCtx} {Γ : LftCtx} {m₀ : ExtSubtypeMode} {c : Nat} {X : Value}

theorem cons_inv {T : String} {n : Nat} {τs υs : List Value}
    (h : CtorAt D Γ m₀ c (.cons T n τs υs) X) : n = c ∧ X = .cons T c τs υs := by
  rcases h with ⟨T', τs', F, he, rfl⟩ | ⟨_, _, _, _, _, he, -⟩
  · injection he with h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    exact ⟨rfl, rfl⟩
  · cases he

theorem adt_inv {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (h : CtorAt D Γ m₀ c (.adt T (αs.map LftVar.ofOpt) τs) X) :
    ∃ (T_d : TypeDecl) (γs : List (Option Lifetime)), D.HasTypeDecl T T_d ∧
      c < T_d.constructors.length ∧ γs.length = (T_d.ctorExists c).length ∧
      (∀ ρ, m₀ = .sharedExists ρ → ∀ l (hl : l < γs.length), LftGe Γ γs[l] ρ) ∧
      X = .cons T c τs (T_d.fieldTypes c αs τs γs) := by
  rcases h with ⟨_, _, _, he, -⟩ | ⟨T', αs', τs', T_d, γs, he, hT, hc, hγ, hb, rfl⟩
  · cases he
  · injection he with h₁ h₂ h₃
    rw [LftVar.map_ofOpt_inj] at h₂
    subst h₁ h₂ h₃
    exact ⟨T_d, γs, hT, hc, hγ, hb, rfl⟩

end CtorAt

/-- A componentwise step between constructor types, in `ext(Γ)` at `Α = ∅`. -/
private theorem consStep {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}
    {T : String} {c : Nat} {τs τs' F F' : List Value} (hlenτ : τs.length = τs'.length)
    (hcompat : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenF : F.length = F'.length)
    (hF : ∀ k (hk : k < F.length) (hk' : k < F'.length), ExtSubtype D Δ (.ext Γ) ∅ m F[k] F'[k]) :
    ExtSubtype D Δ (.ext Γ) ∅ m (.cons T c τs F) (.cons T c τs' F') :=
  .cons rfl rfl hlenτ hcompat hlenF (ExtLftCtx.split_replicate (Γ := .ext Γ) rfl F.length)
    (by simp) (fun k hk => by
      simp only [List.getElem_replicate]
      exact hF k hk (by omega))

private theorem mode_live {Γ : LftCtx} {m m₀ : ExtSubtypeMode}
    (hm : m = m₀ ∨ m = .sharedStrict) (hρ : ∀ ρ, m₀ = .sharedExists ρ → ¬ LftDead Γ ρ) :
    ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ := by
  rcases hm with rfl | rfl
  · exact hρ
  · intro ρ h
    cases h

private theorem mode_strict {m m₀ : ExtSubtypeMode} (hm₀ : m₀.IsShared)
    (hm : m = m₀ ∨ m = .sharedStrict) : m.strict = m₀ ∨ m.strict = .sharedStrict := by
  rcases hm with rfl | rfl
  · exact Or.inr hm₀.strict_eq
  · exact Or.inr rfl

private theorem mode_shared {m m₀ : ExtSubtypeMode} (hm₀ : m₀.IsShared)
    (hm : m = m₀ ∨ m = .sharedStrict) : m.IsShared := by
  rcases hm with rfl | rfl
  · exact hm₀
  · exact ExtSubtypeMode.isShared_sharedStrict

private theorem toM₀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m m₀ : ExtSubtypeMode}
    (hm₀ : m₀.IsShared) (hm : m = m₀ ∨ m = .sharedStrict) {a b : Value}
    (h : ExtSubtype D Δ (.ext Γ) ∅ m a b) : ExtSubtype D Δ (.ext Γ) ∅ m₀ a b := by
  rcases hm with rfl | rfl
  · exact h
  · exact h.strict_to_shared hm₀

private theorem fields_length {T_d : TypeDecl} {c : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {γs γs' : List (Option Lifetime)} :
    (T_d.fieldTypes c αs τs γs).length = (T_d.fieldTypes c αs' τs' γs').length := by
  simp only [TypeDecl.fieldTypes, List.length_map]

/-- **A constructor view of the source core is carried to a constructor view of the target
    core** along extended subtyping towards an ADT spine, in a plain context, in a mode which is
    `m₀` or `shared-strict`, `m₀` being a shared mode whose lifetime is not dead. -/
theorem ExtSubtype.ctorAt_forward {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {m₀ : ExtSubtypeMode} (hm₀ : m₀.IsShared) {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain)
    (hρ₀ : ∀ ρ, m₀ = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hm : m = m₀ ∨ m = .sharedStrict)
    (hw : τ.WellFormed D Δ) (hs : τ'.AdtSpine Γ.ctx) {c : Nat} {X : Value}
    (hX : CtorAt D Γ.ctx m₀ c τ.shrCore X) :
    ∃ Y, NameKept c X Y ∧ CtorAt D Γ.ctx m₀ c τ'.shrCore Y ∧
      ExtSubtype D Δ (.ext Γ.ctx) ∅ m₀ X Y := by
  revert hP hρ₀ hm hw hs c X
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain →
      (∀ ρ, m₀ = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) → (m = m₀ ∨ m = .sharedStrict) →
      τ.WellFormed D Δ → τ'.AdtSpine Γ.ctx → ∀ {c : Nat} {X : Value},
      CtorAt D Γ.ctx m₀ c τ.shrCore X →
      ∃ Y, NameKept c X Y ∧ CtorAt D Γ.ctx m₀ c τ'.shrCore Y ∧
        ExtSubtype D Δ (.ext Γ.ctx) ∅ m₀ X Y)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ _ _ c X hX
    subst he₀ he₁
    exact ⟨X, NameKept.refl, hX, ExtSubtype.refl_ext X⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀₁ h₁₂ ih₀ ih₁ hP hρ₀ hm hw hs c X hX
    have hs₁ := h₁₂.adtSpine_back (mode_live hm hρ₀) hs
    obtain ⟨Y₁, k₁, hY₁, s₁⟩ := ih₀ hP.sealed hρ₀ hm hw hs₁ hX
    obtain ⟨Y, k₂, hY, s₂⟩ := ih₁ hP.sealed hρ₀ hm (h₀₁.wf_fwd hD hw) hs hY₁
    exact ⟨Y, k₁.trans k₂, hY, s₁.trans_ext s₂⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    rw [Value.WellFormed.mutLoan_iff] at hw
    exact ih hP.sealed hρ₀ (mode_strict hm₀ hm) hw.1 hs.2 hX
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hP hρ₀ hm
      hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    rw [Value.WellFormed.resLoan_iff] at hw
    exact ihf hP.sealed hρ₀ (mode_strict hm₀ hm) hw.2.2.2.2.1 hs.2 hX
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    rw [Value.WellFormed.resLoan_iff] at hw
    exact ih hP.sealed hρ₀ (mode_strict hm₀ hm) hw.2.2.2.2.1 hs.2 hX
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ c X hX
    subst he₀ he₁
    exact ⟨X, NameKept.refl, hX, ExtSubtype.refl_ext X⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    exact ih (hP.restrict α) hρ₀ hm hw.1 hs hX
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    exact ih (hP.restrict α) hρ₀ hm hw.1 hs hX
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    rw [Value.WellFormed.mutLoan_iff] at hw
    exact ih hP hρ₀ (mode_strict hm₀ hm) hw.1 hs hX
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    exact ih (hP.restrict α) hρ₀ hm hw.1 hs hX
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    exact ih (hP.restrict α) hρ₀ hm hw.1 hs hX
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (hP.sealKill α) hρ₀ (mode_strict hm₀ hm) hw hs.2 hX
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    exact ih hP.sealed hρ₀ (mode_strict hm₀ hm) hw hs.2 hX
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ₀ hm hw hs c X hX
    subst he₀ he₁
    exact ih (hP.restrict α) hρ₀ hm hw hs hX
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ₀ _ hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (hP.sealKill α) hρ₀ (Or.inr rfl) hw hs.2 hX
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hP hρ₀ _
      hw hs c X hX
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    rw [Value.WellFormed.resLoan_iff] at hw
    exact ihf hP.sealed hρ₀ (Or.inr rfl) hw.2.2.2.2.1 hs.2 hX
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ c X hX
    subst he₀ he₁
    exact ⟨X, NameKept.refl, hX, ExtSubtype.refl_ext X⟩
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hmρ hle _ _ _ _ hρ₀ hm _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (mode_live hm hρ₀ ρ hmρ)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hmρ _ hle _ _ _ _ _ _ _ hρ₀
      hm _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (mode_live hm hρ₀ ρ hmρ)
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hT hlenα hlenτ hcomp hnf hnofb hargs _ hP hρ₀
      hm hw _ c X hX
    have hwhole : ExtSubtype D Δ Γ Α m v₀ v₁ :=
      .adt he₀ he₁ hT hlenα hlenτ hcomp hnf hnofb hargs
    have hw' := hwhole.wf_fwd hD hw
    subst he₀ he₁
    obtain ⟨T_d₁, γs, hT₁, hc, hγ, hb, rfl⟩ := CtorAt.adt_inv hX
    cases hT₁.unique hT
    obtain ⟨⟨T_d₂, hT₂, -, hlenTV⟩, hargsW, -⟩ := Value.WellFormed.adt_iff.mp hw
    cases hT₂.unique hT
    obtain ⟨-, hargsW', -⟩ := Value.WellFormed.adt_iff.mp hw'
    have hstrict : m.strict = .sharedStrict := (mode_shared hm₀ hm).strict_eq
    have hτ : ∀ j (hj : j < τs.length),
        ExtSubtypeV D Δ (.ext Γ.ctx) (T_d.extAdtMode j .sharedStrict) (T_d.tyVarVariance j)
          τs[j] τs'[j] := by
      intro j hj
      have := hargs j hj
      rw [hP.seal_eq, hP.eq_ext, hstrict] at this
      exact this
    refine ⟨.cons T c τs' (T_d.fieldTypes c αs' τs' γs), NameKept.cons,
      Or.inr ⟨T, αs', τs', T_d, γs, rfl, hT, hc, hγ, hb, rfl⟩, ?_⟩
    refine consStep hlenτ (fun j hj => ?_) fields_length (fun k hk _ => ?_)
    · exact Compat.ofShape (hargsW _ (List.getElem_mem hj))
        (hargsW' _ (List.getElem_mem (by omega))) (hargs j hj).toShape
    · exact TypeDecl.fieldTypes_extSubtype hD hT γs hlenα hcomp hlenTV hlenτ hτ hargsW hargsW'
        hm₀ k hk
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ hsub _ hP _
      hm _ _ c X hX
    have hwhole : ExtSubtype D Δ Γ Α m v₀ v₁ :=
      .cons he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ hsub
    subst he₀ he₁
    obtain ⟨rfl, rfl⟩ := CtorAt.cons_inv hX
    refine ⟨_, NameKept.cons, Or.inl ⟨T, τs', υs', rfl, rfl⟩, toM₀ hm₀ hm ?_⟩
    rw [hP.eq_ext] at hwhole
    exact hwhole.shared_change_alpha (mode_shared hm₀ hm) ∅
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hT hαlen hlenτ hcompat hn hγlen
      hγsub _ _ _ hfield hυlen hsplit hlenΓ hsub _ hP _ hm _ _ c X hX
    subst he₀ he₁
    obtain ⟨rfl, rfl⟩ := CtorAt.cons_inv hX
    have hγnil : γs = [] := by
      rw [hP.1] at hγsub
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      exact Finset.notMem_empty x (hγsub (List.mem_toFinset.mpr hx))
    subst hγnil
    have hP' := hP.withExists_diff ([] : List Lifetime).toFinset
    refine ⟨.cons T n τs' τf, NameKept.cons, Or.inr ⟨T, αs', τs', T_d, [], rfl, hT, hn, hγlen,
      fun _ _ l hl => absurd hl (Nat.not_lt_zero _), by rw [← hfield]; rfl⟩, toM₀ hm₀ hm ?_⟩
    have hstep : ExtSubtype D Δ (Γ.withExists (Γ.exists \ ([] : List Lifetime).toFinset)) Α m
        (.cons T n τs υs) (.cons T n τs' τf) :=
      .cons rfl rfl hlenτ hcompat (by rw [hυlen, ← hfield]; simp [TypeDecl.fieldTypes])
        hsplit hlenΓ (fun k hk => hsub k hk (by
          rw [← hfield]
          simp only [TypeDecl.fieldTypes, List.length_map]
          omega))
    rw [hP'.eq_ext] at hstep
    exact hstep.shared_change_alpha (mode_shared hm₀ hm) ∅
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hT hαlen hone hlenτ hcompat hγlen hγsub
      _ _ _ hfield hυlen hsplit hlenΓ hsub _ hP _ hm _ _ c X hX
    subst he₀ he₁
    obtain ⟨T_d₁, γs₁, hT₁, hc, -, -, rfl⟩ := CtorAt.adt_inv hX
    cases hT₁.unique hT
    obtain rfl : c = 0 := by omega
    have hγnil : γs = [] := by
      rw [hP.1] at hγsub
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      exact Finset.notMem_empty x (hγsub (List.mem_toFinset.mpr hx))
    subst hγnil
    have hex : T_d.ctorExists 0 = [] := List.eq_nil_of_length_eq_zero hγlen.symm
    have hP' := hP.withExists_diff ([] : List Lifetime).toFinset
    have hF : T_d.fieldTypes 0 αs τs γs₁ = τf := by
      rw [← hfield, TypeDecl.fieldTypes_of_ctorExists_nil hex,
        TypeDecl.fieldTypes_of_ctorExists_nil hex]
    refine ⟨.cons T 0 τs' υs, NameKept.cons, Or.inl ⟨T, τs', υs, rfl, rfl⟩, toM₀ hm₀ hm ?_⟩
    rw [hF]
    have hstep : ExtSubtype D Δ (Γ.withExists (Γ.exists \ ([] : List Lifetime).toFinset)) Α m
        (.cons T 0 τs τf) (.cons T 0 τs' υs) :=
      .cons rfl rfl hlenτ hcompat (by rw [hυlen, ← hfield]; simp [TypeDecl.fieldTypes])
        hsplit (by rw [hlenΓ, hυlen, ← hfield]; simp [TypeDecl.fieldTypes])
        (fun k hk => by
          have hk' : k < υs.length := by
            rw [hυlen, ← hfield] at *
            simp only [TypeDecl.fieldTypes, List.length_map] at hk ⊢
            exact hk
          have := hsub k hk' hk
          simpa using this)
    rw [hP'.eq_ext] at hstep
    exact hstep.shared_change_alpha (mode_shared hm₀ hm) ∅
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ T T_d αs τs τf he₀ he₁ hmρ hT hone hαlen hτlen _ _ _ hfield _ hρ₀ hm hw _
      c X hX
    subst he₀ he₁
    obtain ⟨T_d₁, γs, hT₁, hc, hγ, hb, rfl⟩ := CtorAt.adt_inv hX
    cases hT₁.unique hT
    obtain rfl : c = 0 := by omega
    have hmm : m = m₀ := by
      rcases hm with h | h
      · exact h
      · rw [hmρ] at h
        cases h
    subst hmm
    obtain ⟨-, hargsW, -⟩ := Value.WellFormed.adt_iff.mp hw
    refine ⟨.cons T 0 τs τf, NameKept.cons, Or.inl ⟨T, τs, τf, rfl, rfl⟩, ?_⟩
    rw [← hfield]
    refine consStep rfl (fun j _ => Compat.refl rfl) fields_length (fun k hk _ => ?_)
    rw [hmρ]
    exact TypeDecl.fieldTypes_lowerExists hD hT (hb ρ hmρ) hγ hτlen.symm hargsW (LftLe.refl rfl)
      k hk
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hmρ hT hn hαlen hlenτ hcompat _ _ _
      hfield hυlen hsplit hlenΓ hsub _ hP _ hm _ _ c X hX
    subst he₀ he₁
    obtain ⟨rfl, rfl⟩ := CtorAt.cons_inv hX
    have hmm : m = m₀ := by
      rcases hm with h | h
      · exact h
      · rw [hmρ] at h
        cases h
    subst hmm
    refine ⟨.cons T n τs' τf, NameKept.cons, Or.inr ⟨T, αs', τs', T_d, T_d.existsArgs n ρ, rfl,
      hT, hn,
      by simp [TypeDecl.existsArgs], fun ρ' hρ' l hl => ?_, by rw [← hfield]⟩, ?_⟩
    · rw [hmρ] at hρ'
      cases hρ'
      simp only [TypeDecl.existsArgs, List.getElem_replicate]
      exact LftLe.refl rfl
    · have hstep : ExtSubtype D Δ Γ Α m (.cons T n τs υs) (.cons T n τs' τf) :=
        .cons rfl rfl hlenτ hcompat (by rw [hυlen, ← hfield]; simp [TypeDecl.fieldTypes])
          hsplit hlenΓ (fun k hk => hsub k hk (by
            rw [← hfield]
            simp only [TypeDecl.fieldTypes, List.length_map]
            omega))
      rw [hP.eq_ext] at hstep
      exact hstep.shared_change_alpha hm₀ ∅
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
  | box | bot | tuple | symbolicElim | symbolicSubtype | ifThenElse | sharedBot
  | mutBorrowExists | sharedResBorrowExists =>
    intros
    rename_i hs _ _ _
    subst_vars
    simp [Value.AdtSpine, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ _ _ _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.AdtSpine] at hs
  case covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
  | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fConsExists | fStruct | fSymbolic
  | fIfThenElse =>
    intros
    trivial

end BorrowCheck.BC

end
