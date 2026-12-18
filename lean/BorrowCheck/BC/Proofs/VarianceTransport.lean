/-
  BorrowCheck.BC.Proofs.VarianceTransport — composing a derivation with an ADT
  header's variance transport.

  `WfVariance.substDeclShared` says that the two instantiations of a declared
  type are related at the polarity the declaration demands. The main result
  here, `SharedSubtype.substDeclTrans`, composes that transport onto *either*
  side of an *arbitrary* shared-subtyping derivation.

  Primitive shared transitivity composes the manufactured variance comparison
  with the arbitrary derivation. The declaration-variance composition lemmas
  remain available for transporting properties of instantiated field types.

  The header's type-argument premises are taken in *already-composed*,
  Γ-generalized form (`SubstHdr.post`/`pre`), which makes the `.var` case
  immediate. The raw comparisons are recovered from these composed forms by
  feeding them reflexivity.
-/
module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.VarianceRename
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.FillEmpty

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}


/-- A lifetime of `T_d` accepted by `wf_var_lft` is a binder of `T_d` at an
    admissible variance (`wf_var_lft` also accepts every lifetime that is not a
    binder of `T_d`: the fresh lifetimes opening a function-pointer binder). -/
theorem LftVariance.free_of_LC {T_d : TypeDecl} {ℓ : Lifetime} {q : Variance}
    (h : LftVariance T_d (some ℓ) q) (hb : ℓ ∈ T_d.boundLifetimes) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      ℓ = (T_d.lifetimes[i]).name ∧ q ≤ (T_d.lifetimes[i]).variance := by
  rcases LftVariance.some_iff_old.mp h with hn | ⟨i, hi, hname, hle⟩
  · exact absurd hb hn
  · exact ⟨i, hi, hname.symm, hle⟩


/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDeclShared`
    reads it. -/
def tyD (T_d : TypeDecl) (τs : List Ty) (j : Nat)
    (hj : j < T_d.typeVars.length) : Ty :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-! ### No empty lifetime in an instantiated declared type -/

theorem Ty.noEmptyLifetime_shiftLft :
    ∀ τ : Ty, ∀ c, τ.noEmptyLifetime → (τ.shiftLft c).noEmptyLifetime := by
  have hopt : ∀ {α : Option LftVar} {c : Nat}, α ≠ none → α.map (LftVar.shift c) ≠ none := by
    intro α c h
    simpa using h
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => intro _ _; simp only [Ty.shiftLft, Ty.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp c h.2.2.1, ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp c h.2.2.1, ihf c h.2.2.2⟩
  | tuple vs ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime, List.mem_map] at h ⊢
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (h v hv)
  | mutBorrow _ _ _ ihp ihc =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ihp c h.2.1, ihc c h.2.2⟩
  | shrBorrow _ _ ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | mutLoan _ _ ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | shrLoan _ _ ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | box _ ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ih c h
  | bot _ ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime] at h ⊢
      exact ih c h
  | adt _ βs vs ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt (h.1 β hβ)
      · rintro _ ⟨v, hv, rfl⟩
        exact ih v hv c (h.2 v hv)
  | cons _ _ vs ws ihv ihw =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihv v hv c (h.1 v hv)
      · rintro _ ⟨w, hw, rfl⟩
        exact ihw w hw c (h.2 w hw)
  | fnPtr _ C vs τ ihs ih =>
      intro c h
      simp only [Ty.shiftLft, Ty.noEmptyLifetime, List.mem_map,
        LftVarConstraint.shift] at h ⊢
      refine ⟨?_, ?_, ih (c + 1) h.2.2⟩
      · rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨hopt (h.1 γ hγ).1, hopt (h.1 γ hγ).2⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihs v hv (c + 1) (h.2.1 v hv)
  | variants _ τs V ihτ ihV =>
      intro c h
      rw [Ty.shiftLft_variants]
      simp only [Ty.noEmptyLifetime] at h ⊢
      refine ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
        exact ihτ τ hτ c (h.1 τ hτ)
      · intro υs' hυs' υ' hυ'
        obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs h₀ υ hυ c (h.2 υs h₀ υ hυ)

theorem Ty.noEmptyLifetime_substDecl {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Ty}
    (hlen : T_d.lifetimes.length = αs.length)
    (hαs : ∀ α ∈ αs, α ≠ none)
    (hτs : ∀ τ ∈ τs, τ.noEmptyLifetime) :
    ∀ {f : Ty}, f.noEmptyLifetime →
      (∀ a ∈ f.fullLifetimes, a ∈ T_d.boundLifetimes) →
      (f.substDecl T_d αs τs).noEmptyLifetime := by
  have hopt : ∀ {αs : List (Option LftVar)}, T_d.lifetimes.length = αs.length →
      (∀ α ∈ αs, α ≠ none) → ∀ {β : Option LftVar}, β ≠ none →
      (∀ a, β = some (.free a) → a ∈ T_d.boundLifetimes) →
      T_d.substLftVar αs β ≠ none := by
    intro αs hlen hαs β hne hb
    rcases β with _ | (a | b)
    · exact (hne rfl).elim
    · exact hαs _ (TypeDecl.lftArg_mem (hb a rfl) hlen)
    · simp [TypeDecl.substLftVar]
  intro f
  induction f using Ty.induct generalizing αs τs with
  | symbolic => intro hn hb; simp only [Ty.substDecl, Ty.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hn hb
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      exact ⟨ih₀ hlen hαs hτs hn.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        ih₁ hlen hαs hτs hn.2 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro hn hb
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      exact ⟨hopt hlen hαs hn.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        hopt hlen hαs hn.2.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        ihp hlen hαs hτs hn.2.2.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        ihc hlen hαs hτs hn.2.2.2.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        ihf hlen hαs hτs hn.2.2.2.2 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro hn hb
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      exact ⟨hopt hlen hαs hn.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        hopt hlen hαs hn.2.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        ihp hlen hαs hτs hn.2.2.1 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha])),
        ihf hlen hαs hτs hn.2.2.2 (fun a ha => hb a (by simp [Ty.fullLifetimes, ha]))⟩
  | lit => intro hne hb; simp only [Ty.substDecl, Ty.noEmptyLifetime]
  | var a =>
      intro hne hb
      simp only [Ty.substDecl, TypeDecl.tyArg]
      split
      · rename_i i hi
        cases hτ : τs[i]? with
        | none => trivial
        | some τ => exact hτs τ (List.mem_of_getElem? hτ)
      · trivial
  | tuple fs ih =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime, List.mem_map]
      rintro _ ⟨f, hf, rfl⟩
      exact ih f hf hlen hαs hτs (hne f hf)
        (fun a ha => hb a (Tys.mem_foldl_fullLifetimes hf ha))
  | fnPtr n C fs f ihs ih =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime, List.mem_map,
        TypeDecl.substConstraints]
      have hlen' : T_d.lifetimes.length = (αs.map (·.map (LftVar.shift 0))).length := by
        simpa using hlen
      have hαs' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), α ≠ none := by
        intro α hα
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        simpa using hαs β hβ
      have hτs' : ∀ τ ∈ τs.map (Ty.shiftLft 0), τ.noEmptyLifetime := by
        intro τ hτ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
        exact Ty.noEmptyLifetime_shiftLft v 0 (hτs v hv)
      have hbC : ∀ c ∈ C, ∀ a, (c.shorter = some (.free a) ∨ c.longer = some (.free a)) →
          a ∈ T_d.boundLifetimes := fun c hc a ha =>
        hb a (Finset.mem_union_left _ (Finset.mem_union_left _
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, by simpa using ha⟩)))
      refine ⟨?_, ?_, ih hlen' hαs' hτs' hne.2.2
        (fun a ha => hb a (Finset.mem_union_right _ ha))⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨hopt hlen' hαs' (hne.1 c hc).1 (fun a ha => hbC c hc a (.inl ha)),
          hopt hlen' hαs' (hne.1 c hc).2 (fun a ha => hbC c hc a (.inr ha))⟩
      · rintro _ ⟨g, hg, rfl⟩
        exact ihs g hg hlen' hαs' hτs' (hne.2.1 g hg)
          (fun a ha => hb a (Finset.mem_union_left _
            (Finset.mem_union_right _ (Tys.mem_foldl_fullLifetimes hg ha))))
  | mutBorrow β p c ihp ihc =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ihp hlen hαs hτs hne.2.1 ?_, ihc hlen hαs hτs hne.2.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · exact fun a ha => hb a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrBorrow β τ ih =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | mutLoan β τ ih =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrLoan β τ ih =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | box τ ih =>
      simpa only [Ty.substDecl, Ty.noEmptyLifetime, Ty.fullLifetimes] using
        ih hlen hαs hτs
  | adt U βs fs ih =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt hlen hαs (hne.1 β hβ) (fun a ha => hb a (Finset.mem_union_left _ (by
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨β, hβ, by simp [ha, LftVar.toFree?]⟩)))
      · rintro _ ⟨f, hf, rfl⟩
        exact ih f hf hlen hαs hτs (hne.2 f hf)
          (fun a ha => hb a (Finset.mem_union_right _ (Tys.mem_foldl_fullLifetimes hf ha)))
  | cons U n fs gs ihf ihg =>
      intro hne hb
      simp only [Ty.noEmptyLifetime, Ty.fullLifetimes] at hne hb
      simp only [Ty.substDecl, Ty.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact ihf f hf hlen hαs hτs (hne.1 f hf)
          (fun a ha => hb a (Finset.mem_union_left _ (Tys.mem_foldl_fullLifetimes hf ha)))
      · rintro _ ⟨g, hg, rfl⟩
        exact ihg g hg hlen hαs hτs (hne.2 g hg)
          (fun a ha => hb a (Finset.mem_union_right _ (Tys.mem_foldl_fullLifetimes hg ha)))
  | bot τ ih =>
      simpa only [Ty.substDecl, Ty.noEmptyLifetime, Ty.fullLifetimes] using
        ih hlen hαs hτs
  | variants _ τs₀ V ihτ ihV =>
      intro hne hb
      simp only [Ty.noEmptyLifetime] at hne
      rw [Ty.substDecl_variants]
      simp only [Ty.noEmptyLifetime]
      refine ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
        exact ihτ τ hτ hlen hαs hτs (hne.1 τ hτ) (fun a ha =>
          hb a (Ty.mem_fullLifetimes_variants.mpr (.inl (Tys.mem_foldl_fullLifetimes hτ ha))))
      · intro υs' hυs' υ' hυ'
        obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs h₀ υ hυ hlen hαs hτs (hne.2 υs h₀ υ hυ) (fun a ha =>
          hb a (Ty.mem_fullLifetimes_variants.mpr (.inr ⟨υs, h₀, υ, hυ, ha⟩)))

/-- An instantiated field has no empty lifetime outside its layout annotations, at
    nonempty lifetime arguments and type arguments without empty lifetime. (Inside the
    layout annotations, a lifetime of the declared field unbound by the declaration is
    instantiated by `∅`.) The constructor has no existential lifetime, which would
    be instantiated by `∅` too. -/
theorem TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : BC.TypeDecl} (hd : D.HasTypeDecl U U_d)
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hlen : U_d.lifetimes.length = βs.length)
    (hβ : ∀ β ∈ βs, β ≠ none) (hυ : ∀ υ ∈ υs, υ.noEmptyLifetime)
    {n : Nat} (hex : U_d.ctorExists n = []) {f : Ty} (hf : f ∈ U_d.fieldTypes n βs υs) :
    f.eraseLayout.noEmptyLifetime := by
  rw [TypeDecl.fieldTypes_eq_substDecl] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hctor : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hg ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hg; simp at hg
    | some Ctor => simpa using List.mem_of_getElem? hn
  rw [← Ty.eraseLayout_substDecl_eraseLayout]
  refine Ty.noEmptyLifetime_eraseLayout _ (Ty.noEmptyLifetime_substDecl
    (by simpa using hlen) (fun b hb => ?_) hυ
    (Ty.noEmptyLifetime_eraseLayout _ ((hD.typeDecl hd).1.2.2.1 _ hctor g hg))
    (fun x hx => by
      have hx' := ((hD.typeDecl hd).1.1 _ hctor g hg).1 (Ty.fullLifetimes_eraseLayout g x hx)
      simp only [TypeDecl.ctorExists] at hex
      simpa [hex] using hx'))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  simpa using hβ a ha

/-- Shifting the bound lifetimes does not change the type variables. -/
theorem Ty.typeVars_shiftLft_eq (c : Nat) : ∀ v : Ty, (v.shiftLft c).typeVars = v.typeVars := by
  have hlist : ∀ {vs : List Ty}, (∀ v ∈ vs, ∀ c : Nat, (v.shiftLft c).typeVars = v.typeVars) →
      ∀ c : Nat, (vs.map (Ty.shiftLft c)).foldl (fun acc τ => acc ∪ τ.typeVars) ∅ =
        vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ := by
    intro vs ih c
    ext x
    simp only [foldl_union_mem, List.mem_map]
    constructor
    · rintro (hx | ⟨τ, ⟨v, hv, rfl⟩, hx⟩)
      · exact .inl hx
      · exact .inr ⟨v, hv, by rwa [ih v hv c] at hx⟩
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact .inl hx
      · exact .inr ⟨_, ⟨v, hv, rfl⟩, by rwa [ih v hv c]⟩
  intro v
  revert c
  refine Ty.induct (motive := fun v => ∀ c, (v.shiftLft c).typeVars = v.typeVars)
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow
    ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants v
  case lit => intro _ _; simp only [Ty.shiftLft]
  case var => intro _ _; simp only [Ty.shiftLft]
  case tuple => intro _ ih c; simp only [Ty.shiftLft, Ty.typeVars]; exact hlist ih c
  case mutBorrow => intro _ _ _ ihp ihc c; simp only [Ty.shiftLft, Ty.typeVars, ihp, ihc]
  case shrBorrow => intro _ _ ih c; simp only [Ty.shiftLft, Ty.typeVars, ih]
  case mutLoan => intro _ _ ih c; simp only [Ty.shiftLft, Ty.typeVars, ih]
  case shrLoan => intro _ _ ih c; simp only [Ty.shiftLft, Ty.typeVars, ih]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf c; simp only [Ty.shiftLft, Ty.typeVars, ihp, ihc, ihf]
  case resBorrow => intro _ _ _ _ ihp ihf c; simp only [Ty.shiftLft, Ty.typeVars, ihp, ihf]
  case box => intro _ ih c; simp only [Ty.shiftLft, Ty.typeVars, ih]
  case adt => intro _ _ _ ih c; simp only [Ty.shiftLft, Ty.typeVars]; exact hlist ih c
  case cons => intro _ _ _ _ _ ih c; simp only [Ty.shiftLft, Ty.typeVars]; exact hlist ih c
  case bot => intro _ _ _; simp only [Ty.shiftLft, Ty.typeVars]
  case fnPtr =>
    intro _ _ _ _ ihs ih c
    simp only [Ty.shiftLft, Ty.typeVars, ih, hlist ihs (c + 1)]
  case symbolic => intro _ _ _; simp only [Ty.shiftLft]
  case ifThenElse => intro _ _ _ ih₀ ih₁ c; simp only [Ty.shiftLft, Ty.typeVars, ih₀, ih₁]
  case variants =>
    intro _ _ V _ ihV c
    rw [Ty.shiftLft_variants]
    ext x
    simp only [Ty.mem_typeVars_variants]
    constructor
    · rintro ⟨υs', hυs', υ', hυ', hx⟩
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ⟨υs, h₀, υ, hυ, by rwa [ihV υs h₀ υ hυ c] at hx⟩
    · rintro ⟨υs, h₀, υ, hυ, hx⟩
      exact ⟨_, Variants.some_mem_map_optMap.mpr ⟨υs, h₀, rfl⟩, _, List.mem_map_of_mem hυ,
        by rwa [ihV υs h₀ υ hυ c]⟩

/-- A type variable of an instantiated type comes from a type variable `b` of the type:
    either from the argument of `b`, or `b` itself when it has none. -/
theorem Ty.mem_tyvars_substDecl {T_d : TypeDecl} (g : Ty) :
    ∀ (αs : List (Option LftVar)) (τs : List Ty) {a : String},
      a ∈ (g.substDecl T_d αs τs).typeVars →
      ∃ b ∈ g.typeVars, (∃ τ, T_d.tyArg τs b = some τ ∧ a ∈ τ.typeVars) ∨
        (T_d.tyArg τs b = none ∧ a = b) := by
  have hlist : ∀ {vs : List Ty},
      (∀ v ∈ vs, ∀ (αs : List (Option LftVar)) (τs : List Ty) {a : String},
        a ∈ (v.substDecl T_d αs τs).typeVars →
        ∃ b ∈ v.typeVars, (∃ τ, T_d.tyArg τs b = some τ ∧ a ∈ τ.typeVars) ∨
          (T_d.tyArg τs b = none ∧ a = b)) →
      ∀ (αs : List (Option LftVar)) (τs : List Ty) {a : String},
        a ∈ (vs.map (Ty.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.typeVars) ∅ →
        ∃ b ∈ vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅,
          (∃ τ, T_d.tyArg τs b = some τ ∧ a ∈ τ.typeVars) ∨ (T_d.tyArg τs b = none ∧ a = b) := by
    intro vs ih αs τs a ha
    simp only [foldl_union_mem, Finset.notMem_empty, false_or, List.mem_map] at ha
    obtain ⟨_, ⟨v, hv, rfl⟩, ha⟩ := ha
    obtain ⟨b, hb, h⟩ := ih v hv αs τs ha
    exact ⟨b, foldl_union_mem.mpr (.inr ⟨v, hv, hb⟩), h⟩
  have hunion : ∀ {X Y : Finset String} {P : String → Prop},
      (∃ b ∈ X, P b) ∨ (∃ b ∈ Y, P b) → ∃ b ∈ X ∪ Y, P b := by
    intro X Y P h
    rcases h with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
    · exact ⟨b, Finset.mem_union_left _ hb, h⟩
    · exact ⟨b, Finset.mem_union_right _ hb, h⟩
  refine Ty.induct (motive := fun g => ∀ (αs : List (Option LftVar)) (τs : List Ty)
      {a : String}, a ∈ (g.substDecl T_d αs τs).typeVars →
      ∃ b ∈ g.typeVars, (∃ τ, T_d.tyArg τs b = some τ ∧ a ∈ τ.typeVars) ∨
        (T_d.tyArg τs b = none ∧ a = b))
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan
    ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants g
  case lit => intro _ _ _ _ ha; simp [Ty.substDecl, Ty.typeVars] at ha
  case var =>
    intro b αs τs a ha
    simp only [Ty.substDecl] at ha
    refine ⟨b, by simp [Ty.typeVars], ?_⟩
    cases h : T_d.tyArg τs b with
    | none =>
        rw [h] at ha
        simp only [Option.getD_none, Ty.typeVars, Finset.mem_singleton] at ha
        exact .inr ⟨rfl, ha⟩
    | some τ =>
        rw [h] at ha
        exact .inl ⟨τ, rfl, ha⟩
  case tuple =>
    intro _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact hlist ih αs τs ha
  case mutBorrow =>
    intro _ _ _ ihp ihc αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars, Finset.mem_union] at ha
    simp only [Ty.typeVars]
    rcases ha with ha | ha
    · exact hunion (.inl (ihp αs τs ha))
    · exact hunion (.inr (ihc αs τs ha))
  case shrBorrow =>
    intro _ _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact ih αs τs ha
  case mutLoan =>
    intro _ _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact ih αs τs ha
  case shrLoan =>
    intro _ _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact ih αs τs ha
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars, Finset.mem_union] at ha
    simp only [Ty.typeVars]
    rcases ha with (ha | ha) | ha
    · exact hunion (.inl (hunion (.inl (ihp αs τs ha))))
    · exact hunion (.inl (hunion (.inr (ihc αs τs ha))))
    · exact hunion (.inr (ihf αs τs ha))
  case resBorrow =>
    intro _ _ _ _ ihp ihf αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars, Finset.mem_union] at ha
    simp only [Ty.typeVars]
    rcases ha with ha | ha
    · exact hunion (.inl (ihp αs τs ha))
    · exact hunion (.inr (ihf αs τs ha))
  case box =>
    intro _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact ih αs τs ha
  case adt =>
    intro _ _ _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact hlist ih αs τs ha
  case cons =>
    intro _ _ _ _ _ ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars] at ha ⊢
    exact hlist ih αs τs ha
  case bot => intro _ _ _ _ _ ha; simp [Ty.substDecl, Ty.typeVars] at ha
  case fnPtr =>
    intro _ _ _ _ ihs ih αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars, Finset.mem_union] at ha ⊢
    have hshift : ∀ {b : String},
        ((∃ τ, T_d.tyArg (τs.map (Ty.shiftLft 0)) b = some τ ∧ a ∈ τ.typeVars) ∨
          (T_d.tyArg (τs.map (Ty.shiftLft 0)) b = none ∧ a = b)) →
        (∃ τ, T_d.tyArg τs b = some τ ∧ a ∈ τ.typeVars) ∨ (T_d.tyArg τs b = none ∧ a = b) := by
      intro b h
      rw [TypeDecl.tyArg_map_ext] at h
      rcases h with ⟨τ, hτ, ha⟩ | ⟨hτ, hab⟩
      · cases h' : T_d.tyArg τs b with
        | none => rw [h'] at hτ; cases hτ
        | some τ₀ =>
            rw [h'] at hτ
            cases hτ
            exact .inl ⟨τ₀, rfl, by rwa [Ty.typeVars_shiftLft_eq] at ha⟩
      · cases h' : T_d.tyArg τs b with
        | none => exact .inr ⟨rfl, hab⟩
        | some τ₀ => rw [h'] at hτ; cases hτ
    rcases ha with ha | ha
    · obtain ⟨b, hb, h⟩ := hlist ihs _ _ ha
      exact ⟨b, .inl hb, hshift h⟩
    · obtain ⟨b, hb, h⟩ := ih _ _ ha
      exact ⟨b, .inr hb, hshift h⟩
  case symbolic => intro _ _ _ _ _ ha; simp [Ty.substDecl, Ty.typeVars] at ha
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ αs τs a ha
    simp only [Ty.substDecl, Ty.typeVars, Finset.mem_union] at ha
    simp only [Ty.typeVars]
    rcases ha with ha | ha
    · exact hunion (.inl (ih₀ αs τs ha))
    · exact hunion (.inr (ih₁ αs τs ha))
  case variants =>
    intro _ _ V _ ihV αs τs a ha
    rw [Ty.substDecl_variants, Ty.mem_typeVars_variants] at ha
    obtain ⟨υs', hυs', υ', hυ', ha⟩ := ha
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    obtain ⟨b, hb, h⟩ := ihV υs h₀ υ hυ αs τs ha
    exact ⟨b, Ty.mem_typeVars_variants.mpr ⟨υs, h₀, υ, hυ, hb⟩, h⟩

/-- No type variable is compared in the `fnptr` mode by a type variable. -/
theorem Ty.InFnVars.not_var {b a : String} : ¬ Ty.InFnVars D (.var b) a := by
  intro h
  cases h with
  | tuple hv | box hv | shrBorrow hv | mutLoan hv | shrLoan hv | mutBorrowPromised hv
  | mutBorrowCurrent hv | resBorrowPromised hv | resBorrowFuture hv | resLoanPromised hv
  | resLoanCurrent hv | resLoanFuture hv | ifThenElseLeft hv | ifThenElseRight hv
  | adtCall hv | adtNotCall hv | cons hv | fnPtr hv | variants hv => cases hv

/-- The argument of a type variable of a declaration is at the index of the variable. -/
theorem TypeDecl.tyArg_some_getElem {T_d : TypeDecl} {τs : List Ty} {b : String}
    {τ : Ty} (h : T_d.tyArg τs b = some τ) : ∃ j, ∃ hj : j < τs.length, τs[j] = τ := by
  unfold TypeDecl.tyArg at h
  split at h
  · rename_i j _
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨j, hj, he⟩
  · cases h

/-- A `Call`-marked type variable of a declaration is instantiated by the argument at
    its index. -/
theorem TypeDecl.tyArg_call {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs : List Ty}
    (hlen : τs.length = T_d.typeVars.length) {b : String} (hb : b ∈ T_d.callVars) :
    ∃ j, ∃ hj : j < τs.length, T_d.tyArg τs b = some τs[j] ∧ T_d.varIsCall j = true := by
  obtain ⟨j, hj, hname, hc⟩ := hb
  subst hname
  refine ⟨j, by omega, ?_, hc⟩
  rw [TypeDecl.tyArg_getElem hnd hj, List.getElem?_eq_getElem]

/-- The ADT instance compares in the `fnptr` mode a type variable of the argument of a
    `Call`-marked variable. -/
theorem Ty.InFnVars.adt_of_call {U : String} {U_d : TypeDecl}
    (hd : D.HasTypeDecl U U_d) (hnd : (U_d.typeVars.map TyVarBinder.name).Nodup)
    {βs : List (Option Lifetime)} {υs : List Ty} (hlen : υs.length = U_d.typeVars.length)
    {a b : String} (hb : b ∈ U_d.callVars)
    (h : (∃ τ, U_d.tyArg υs b = some τ ∧ a ∈ τ.typeVars) ∨ (U_d.tyArg υs b = none ∧ a = b)) :
    Ty.InFnVars D (.adt U (βs.map LftVar.ofOpt) υs) a := by
  obtain ⟨j, hj, harg, hc⟩ := TypeDecl.tyArg_call hnd hlen hb
  rcases h with ⟨τ, hτ, ha⟩ | ⟨hτ, -⟩
  · rw [harg] at hτ
    cases hτ
    exact .adtCall rfl hd hj hc ha
  · rw [harg] at hτ
    cases hτ

private theorem exists_ofOpt_of_substLftVar {T_d : TypeDecl} {αs : List (Option LftVar)}
    {γ : Option LftVar} {x : Option Lifetime} (h : T_d.substLftVar αs γ = LftVar.ofOpt x) :
    ∃ y : Option Lifetime, γ = LftVar.ofOpt y := by
  rcases γ with _ | γ
  · exact ⟨none, rfl⟩
  · rcases γ with y | b
    · exact ⟨some y, rfl⟩
    · simp only [TypeDecl.substLftVar] at h
      rcases x with _ | z
      · cases h
      · simp [LftVar.ofOpt] at h

/-- The type variables compared in the `fnptr` mode by an instantiated field of an ADT
    `U<β⃗, υ⃗>` are compared in the `fnptr` mode by the ADT itself, when the field only
    compares `Call`-marked type variables of `U` in that mode. -/
theorem Ty.InFnVars.substDecl_adt {U : String} {U_d : TypeDecl}
    (hd : D.HasTypeDecl U U_d) (hnd : (U_d.typeVars.map TyVarBinder.name).Nodup)
    {βs : List (Option Lifetime)} {υs : List Ty} (hlen : υs.length = U_d.typeVars.length)
    {g : Ty} (hg : ∀ b, Ty.InFnVars D g b → b ∈ U_d.callVars) {a : String}
    (ha : Ty.InFnVars D (g.substDecl U_d (βs.map LftVar.ofOpt) υs) a) :
    Ty.InFnVars D (.adt U (βs.map LftVar.ofOpt) υs) a := by
  have hcl : ∀ {g : Ty} {b a : String}, Ty.InFnVars D g b →
      ((∃ τ, U_d.tyArg υs b = some τ ∧ a ∈ τ.typeVars) ∨ (U_d.tyArg υs b = none ∧ a = b)) →
      (∀ b, Ty.InFnVars D g b → b ∈ U_d.callVars) →
      Ty.InFnVars D (.adt U (βs.map LftVar.ofOpt) υs) a :=
    fun hb h hg => Ty.InFnVars.adt_of_call hd hnd hlen (hg _ hb) h
  revert hg a
  refine Ty.induct (motive := fun g => (∀ b, Ty.InFnVars D g b → b ∈ U_d.callVars) →
      ∀ {a : String}, Ty.InFnVars D (g.substDecl U_d (βs.map LftVar.ofOpt) υs) a →
      Ty.InFnVars D (.adt U (βs.map LftVar.ofOpt) υs) a)
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan
    ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants g
  case lit =>
    intro _ _ a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | _ => contradiction
  case var =>
    intro b _ a ha
    simp only [Ty.substDecl] at ha
    cases h : U_d.tyArg υs b with
    | none =>
        rw [h] at ha
        exact absurd ha Ty.InFnVars.not_var
    | some υ =>
        rw [h] at ha
        obtain ⟨j, hj, rfl⟩ := TypeDecl.tyArg_some_getElem h
        by_cases hc : U_d.varIsCall j = true
        · exact .adtCall rfl hd hj hc ha.mem_tyvars
        · exact .adtNotCall rfl hd hj hc ha
  case tuple =>
    intro ws ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | tuple hv hi h =>
        injection hv with hv
        subst hv
        simp only [List.getElem_map] at h
        have hi' := hi
        simp only [List.length_map] at hi'
        exact ih _ (List.getElem_mem hi') (fun b hb => hg b (.tuple rfl hi' hb)) h
    | _ => contradiction
  case mutBorrow =>
    intro α p c ihp ihc hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | mutBorrowPromised hv h =>
        injection hv with hα hp
        subst hp
        rw [LftVar.monadLift_eq_ofOpt] at hα
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        exact ihp (fun b hb => hg b (.mutBorrowPromised (α := y) (τ_c := c) (by simp) hb)) h
    | mutBorrowCurrent hv h =>
        injection hv with hα _ hc
        subst hc
        rw [LftVar.monadLift_eq_ofOpt] at hα
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        exact ihc (fun b hb => hg b (.mutBorrowCurrent (α := y) (τ_p := p) (by simp) hb)) h
    | _ => contradiction
  case shrBorrow =>
    intro α τ ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | shrBorrow hv h =>
        injection hv with hα hτ
        subst hτ
        rw [LftVar.monadLift_eq_ofOpt] at hα
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        exact ih (fun b hb => hg b (.shrBorrow (α := y) (by simp) hb)) h
    | _ => contradiction
  case mutLoan =>
    intro α τ ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | mutLoan hv h =>
        injection hv with hα hτ
        subst hτ
        rw [LftVar.monadLift_eq_ofOpt] at hα
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        exact ih (fun b hb => hg b (.mutLoan (α := y) (by simp) hb)) h
    | _ => contradiction
  case shrLoan =>
    intro α τ ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | shrLoan hv h =>
        injection hv with hα hτ
        subst hτ
        rw [LftVar.monadLift_eq_ofOpt] at hα
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        exact ih (fun b hb => hg b (.shrLoan (α := y) (by simp) hb)) h
    | _ => contradiction
  case resLoan =>
    intro α p c β f ihp ihc ihf hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | resLoanPromised hv h =>
        injection hv with hα hp _ hβ
        subst hp
        rw [LftVar.monadLift_eq_ofOpt] at hα hβ
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        obtain ⟨z, rfl⟩ := exists_ofOpt_of_substLftVar hβ
        exact ihp (fun b hb => hg b (.resLoanPromised (α := y) (β := z) (τ_c := c) (τ_f := f) (by
            simp) hb)) h
    | resLoanCurrent hv h =>
        injection hv with hα _ hc hβ
        subst hc
        rw [LftVar.monadLift_eq_ofOpt] at hα hβ
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        obtain ⟨z, rfl⟩ := exists_ofOpt_of_substLftVar hβ
        exact ihc (fun b hb => hg b (.resLoanCurrent (α := y) (β := z) (τ_p := p) (τ_f := f) (by
            simp) hb)) h
    | resLoanFuture hv h =>
        injection hv with hα _ _ hβ hf
        subst hf
        rw [LftVar.monadLift_eq_ofOpt] at hα hβ
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        obtain ⟨z, rfl⟩ := exists_ofOpt_of_substLftVar hβ
        exact ihf (fun b hb => hg b (.resLoanFuture (α := y) (β := z) (τ_p := p) (τ_c := c) (by
            simp) hb)) h
    | _ => contradiction
  case resBorrow =>
    intro α p β f ihp ihf hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | resBorrowPromised hv h =>
        injection hv with hα hp hβ
        subst hp
        rw [LftVar.monadLift_eq_ofOpt] at hα hβ
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        obtain ⟨z, rfl⟩ := exists_ofOpt_of_substLftVar hβ
        exact ihp (fun b hb => hg b (.resBorrowPromised (α := y) (β := z) (τ_f := f) (by simp) hb))
            h
    | resBorrowFuture hv h =>
        injection hv with hα _ hβ hf
        subst hf
        rw [LftVar.monadLift_eq_ofOpt] at hα hβ
        obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hα
        obtain ⟨z, rfl⟩ := exists_ofOpt_of_substLftVar hβ
        exact ihf (fun b hb => hg b (.resBorrowFuture (α := y) (β := z) (τ_p := p) (by simp) hb)) h
    | _ => contradiction
  case box =>
    intro τ ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | box hv h =>
        injection hv with hτ
        subst hτ
        exact ih (fun b hb => hg b (.box rfl hb)) h
    | _ => contradiction
  case adt =>
    intro V γs ws ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | adtCall hv hV hj hc hmem =>
        injection hv with hV' hγ hws
        subst hV' hws
        obtain ⟨γs', rfl⟩ : ∃ γs' : List (Option Lifetime), γs = γs'.map LftVar.ofOpt := by
          refine LftVar.exists_map_ofOpt_of_closed fun γ hγm => ?_
          have hm : U_d.substLftVar (βs.map LftVar.ofOpt) γ ∈ _ :=
            hγ ▸ List.mem_map_of_mem hγm
          obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
          obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hx.symm
          exact LftVar.closed_ofOpt y
        have hj' := hj
        simp only [List.length_map] at hj'
        simp only [List.getElem_map] at hmem
        obtain ⟨b, hb, h⟩ := Ty.mem_tyvars_substDecl _ _ _ hmem
        exact hcl (.adtCall rfl hV hj' hc hb) h hg
    | adtNotCall hv hV hj hc h =>
        injection hv with hV' hγ hws
        subst hV' hws
        obtain ⟨γs', rfl⟩ : ∃ γs' : List (Option Lifetime), γs = γs'.map LftVar.ofOpt := by
          refine LftVar.exists_map_ofOpt_of_closed fun γ hγm => ?_
          have hm : U_d.substLftVar (βs.map LftVar.ofOpt) γ ∈ _ :=
            hγ ▸ List.mem_map_of_mem hγm
          obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
          obtain ⟨y, rfl⟩ := exists_ofOpt_of_substLftVar hx.symm
          exact LftVar.closed_ofOpt y
        have hj' := hj
        simp only [List.length_map] at hj'
        simp only [List.getElem_map] at h
        exact ih _ (List.getElem_mem hj') (fun b hb => hg b (.adtNotCall rfl hV hj' hc hb)) h
    | _ => contradiction
  case cons =>
    intro V n τs ws _ ih hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | cons hv hk h =>
        injection hv with _ _ _ hws
        subst hws
        simp only [List.getElem_map] at h
        have hk' := hk
        simp only [List.length_map] at hk'
        exact ih _ (List.getElem_mem hk') (fun b hb => hg b (.cons rfl hk' hb)) h
    | _ => contradiction
  case bot =>
    intro _ _ _ a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | _ => contradiction
  case fnPtr =>
    intro n C ws w _ _ hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | fnPtr hv hmem =>
        have hmem' : a ∈ ((Ty.fnPtr n C ws w).substDecl U_d (βs.map LftVar.ofOpt) υs).typeVars :=
            by
          simp only [Ty.substDecl]
          rw [hv]
          exact hmem
        obtain ⟨b, hb, h⟩ := Ty.mem_tyvars_substDecl _ _ _ hmem'
        exact hcl (.fnPtr rfl hb) h hg
    | _ => contradiction
  case symbolic =>
    intro _ _ _ a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | _ => contradiction
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ hg a ha
    simp only [Ty.substDecl] at ha
    cases ha with
    | ifThenElseLeft hv h =>
        injection hv with _ h₀
        subst h₀
        exact ih₀ (fun b hb => hg b (.ifThenElseLeft rfl hb)) h
    | ifThenElseRight hv h =>
        injection hv with _ _ h₁
        subst h₁
        exact ih₁ (fun b hb => hg b (.ifThenElseRight rfl hb)) h
    | _ => contradiction
  case variants =>
    intro _ _ V _ ihV hg a ha
    rw [Ty.substDecl_variants] at ha
    cases ha with
    | variants hv hn hk h =>
        injection hv with _ _ hV
        subst hV
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        rw [List.getElem_map] at h
        rw [List.length_map] at hk
        exact ihV υs₀ (Variants.lookup_mem h₀) _ (List.getElem_mem hk)
          (fun b hb => hg b (.variants rfl h₀ hk hb)) h
    | _ => contradiction

/-- A *declared* type together with the side conditions every declared field
    type satisfies: it is well varianced for `T_d`'s binders and well formed at
    those binders (whence, by `Ty.WellFormed.arityOk`, the ADT arity
    invariant). Bundling the two lets the transport inductions below thread a
    single hypothesis. -/
structure WfDeclTy (D : DeclCtx) (p : Variance) (T_d : TypeDecl)
    (f : Ty) : Prop where
  /-- the type is well varianced for `T_d` -/
  variance : WfVariance D p T_d f
  /-- the type is well formed at `T_d`'s own binders -/
  wf : f.WellFormed D T_d.tyVarCtx
  /-- no empty lifetime occurs in the type (`TypeDecl.Consistent`) -/
  noEmpty : f.noEmptyLifetime
  /-- every lifetime of the type is a binder of `T_d` (`TypeDecl.Consistent`) -/
  lftScoped : ∀ a ∈ f.lifetimes, a ∈ T_d.boundLifetimes
  /-- the type variables compared in the `fnptr` mode are `Call`-marked
      (`TypeDecl.WfCall`) -/
  fnv : ∀ a, Ty.InFnVars D f a → a ∈ T_d.callVars

/-- A binder of `T_d`, as a lifetime, is bound by `T_d`. -/
theorem TypeDecl.freeLifetimes_binder {T_d : TypeDecl} {j : Nat} (hj : j < T_d.lifetimes.length) :
    ∀ x ∈ LftVar.freeLifetimes (some (.free (T_d.lifetimes[j]).name)), x ∈ T_d.boundLifetimes := by
  intro x hx
  simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx
  subst hx
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
  exact ⟨_, List.getElem_mem hj, rfl⟩

/-- The scoping of a `WfDeclTy` type holds for any type with fewer lifetimes. -/
theorem WfDeclTy.scoped_sub {p} {T_d : TypeDecl} {f g : Ty}
    (h : WfDeclTy D p T_d f) (hsub : ∀ a ∈ g.lifetimes, a ∈ f.lifetimes) :
    ∀ a ∈ g.lifetimes, a ∈ T_d.boundLifetimes :=
  fun a ha => h.lftScoped a (hsub a ha)

theorem WfDeclTy.arity {p} {T_d : TypeDecl} {f : Ty}
    (h : WfDeclTy D p T_d f) : f.ArityOk D :=
  Ty.WellFormed.arityOk h.wf

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, with the type-argument premises already composed and Γ-generalized. -/
structure SubstHdr (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) : Prop where
  wf : SubstWfOkC D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  /- `M` at the `j`-th type argument: available when the declared variance
     supplies the forward transport. -/
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w (tyD T_d τs j hj) →
      SharedSubtype D Δ Γ' w (tyD T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w (tyD T_d τs' j hj) →
      SharedSubtype D Δ Γ' w (tyD T_d τs j hj)
  /- `N` at the `j`-th type argument. -/
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' (tyD T_d τs' j hj) w →
      SharedSubtype D Δ Γ' (tyD T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' (tyD T_d τs j hj) w →
      SharedSubtype D Δ Γ' (tyD T_d τs' j hj) w
  /- the arguments at `Call` type variables, compared in the `fnptr` mode -/
  fn : ∀ j (hj : j < T_d.typeVars.length), T_d.varIsCall j = true →
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' →
      SubtypeMV D Δ Γ' .fnptr (T_d.typeVars[j]).variance (tyD T_d τs j hj) (tyD T_d τs' j hj)

/-- The *raw* variance-indexed header premises, as `WfVariance.substDeclShared`
    wants them, recovered by feeding `SubtypeM.reflOld` to the composed forms.
    These supply the variance comparison composed by `substDeclTrans`. -/
theorem SubstHdr.tyV {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        (tyD T_d τs j hj) (tyD T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl))

/-- The two argument lists have equal shapes: this is what
    `WfVariance.substDeclShared` asks for. -/
theorem SubstHdr.shape {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    τs.map Ty.shape = τs'.map Ty.shape :=
  hdr.wf.shape

/-- **Two instantiations of the same declared type are compatible.**  This is the
    `Compat` companion of `SubstHdr.shape`: since the `Compat` rules compare a
    constructor application against the field types its declaration prescribes,
    shape equality alone does not suffice — well-formedness of the declared
    type supplies the missing premises. -/
theorem SubstHdr.compat {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') {g : Ty}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Ty.compat_substDecl hdr.wf.toSubstWfOk hg.toLayoutBound

/-- Either instantiation of a well-formed declared type is recursively well
    formed in the ambient context. -/
theorem SubstHdr.wfInst {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {g : Ty} (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  Ty.WellFormedL.substDecl hdr.wf.decls g αs τs hdr.wf.len hdr.wf.args hg.toLayoutBound.toL
    hdr.wf.closed (hg.closed g)

/-- `SubstHdr.wfInst` for the second instantiation. -/
theorem SubstHdr.wfInst' {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {g : Ty} (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ :=
  Ty.WellFormedL.substDecl hdr.wf.decls g αs' τs' hdr.wf.len' hdr.wf.args' hg.toLayoutBound.toL
    hdr.wf.closed' (hg.closed g)

/-- The header's variance transport itself: the two instantiations of any
    well-varianced declared type are related at the polarity `p`. -/
theorem SubstHdr.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Ty} (hf : WfDeclTy D p T_d f) :
    SharedSubtypeV D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclShared hf.fnv hdr.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj _ => by
      unfold TypeDecl.adtMode
      by_cases hc : T_d.varIsCall j = true
      · rw [ite_eq_left hc]
        exact hdr.fn j hj hc hΓ
      · rw [ite_eq_right hc]
        exact (hdr.tyV j hj).mono hΓ)
    hdr.wf hf.wf hf.arity hf.noEmpty

/-! ### Inverting `WfVariance` at a known head

`WfVariance` states each constructor with an explicit `τ = …` equation, so
inverting it at a concrete head is a `cases` plus an `injection`. The
inversions also expose the contravariant variance derivations. Constructor
inversion exposes field variance, never a folded-header variance premise. -/

private theorem WfVariance.box_inv {p} {T_d : TypeDecl} {g : Ty}
    (h : WfVariance D p T_d (.box g)) : WfVariance D p T_d g := by
  cases h with
  | box heq h => injection heq with hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.tuple_inv {p} {T_d : TypeDecl} {gs : List Ty}
    (h : WfVariance D p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfVariance D p T_d gs[i] := by
  cases h with
  | tuple heq h => injection heq with hg; subst hg; exact h
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutBorrow_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Ty}
    (h : WfVariance D p T_d (.mutBorrow α gp gc)) :
    LftVariance T_d α p ∧ WfVariance D p T_d gc := by
  cases h with
  | mutBorrow heq hℓ _ h =>
      injection heq with hα _ hc
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hc
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.shrBorrow_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Ty}
    (h : WfVariance D p T_d (.shrBorrow α g)) :
    LftVariance T_d α p ∧ WfVariance D p T_d g := by
  cases h with
  | shrBorrow heq hℓ h =>
      injection heq with hα hg
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hg
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutLoan_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Ty}
    (h : WfVariance D p T_d (.mutLoan α g)) :
    LftVariance T_d α p.reverse ∧ WfVariance D p T_d g := by
  cases h with
  | mutLoan heq hℓ h =>
      injection heq with hα hg
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hg
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

/-- The inner type of a shared loan. -/
private theorem WfVariance.shrLoan_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Ty}
    (h : WfVariance D p T_d (.shrLoan α g)) : WfVariance D p T_d g := by
  cases h with
  | shrLoan heq _ h => injection heq with _ hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

/-- The promise type of a mutable borrow is checked at the reversed polarity.
    `mutBorrow_inv` drops that premise; `Subtype-MutableBorrow` and
    `SharedSubtype-MutableBorrow` have a real contravariant premise and need it. -/
private theorem WfVariance.mutBorrow_inv_promise {p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Ty}
    (h : WfVariance D p T_d (.mutBorrow α gp gc)) :
    WfVariance D p.reverse T_d gp := by
  cases h with
  | mutBorrow heq _ hprom _ =>
      injection heq with _ hp _
      subst hp
      exact hprom
  | _ => simp only [reduceCtorEq] at *

/-- A shared loan carries the same lifetime condition as a mutable loan. -/
private theorem WfVariance.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Ty}
    (h : WfVariance D p T_d (.shrLoan α g)) :
    LftVariance T_d α p.reverse ∧ WfVariance D p T_d g := by
  cases h with
  | shrLoan heq hℓ h =>
      injection heq with hα hg
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hg
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.adt_inv {p} {T_d : TypeDecl} {U : String}
    {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (h : WfVariance D p T_d (.adt U (cs.map LftVar.ofOpt) gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), LftVariance T_d cs[i] (p.compose (U_d.lftVariance i))) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfVariance D (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  cases h with
  | adt heq hd' hlα hl hlτ hg =>
      injection heq with hU hc hgs
      rw [LftVar.map_ofOpt_inj] at hc
      subst hU; subst hc; subst hgs
      have he := hd.unique hd'
      subst he
      exact ⟨hlα.symm, hlτ, hl.symm, hg⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.cons_inv {p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Ty}
    (h : WfVariance D p T_d (.cons U n gs ws)) :
    ∀ k (hk : k < ws.length), WfVariance D p T_d ws[k] := by
  cases h with
  | cons heq hw =>
      injection heq with hU hn hgs hws
      subst hU; subst hn; subst hgs; subst hws
      exact hw
  | _ => simp only [reduceCtorEq] at *

/-! ### The same inversions, bundled with well-formedness

`Compat` does not follow from shape equality alone, so the transport
inductions below must carry the well-formedness of the declared type they walk
down. `WfDeclTy` bundles the two, and these are the inversions at each head. -/

theorem WfDeclTy.box_inv {p} {T_d : TypeDecl} {g : Ty}
    (h : WfDeclTy D p T_d (.box g)) : WfDeclTy D p T_d g :=
  ⟨h.variance.box_inv, Ty.WellFormed.box_iff.mp h.wf,
    (by have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne),
    h.scoped_sub (fun x hx => by simpa only [Ty.lifetimes] using hx),
    fun a ha => h.fnv a (.box rfl ha)⟩

theorem WfDeclTy.tuple_inv {p} {T_d : TypeDecl} {gs : List Ty}
    (h : WfDeclTy D p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTy D p T_d gs[i] := fun i hi =>
  ⟨h.variance.tuple_inv i hi,
    Ty.WellFormed.tuple_iff.mp h.wf gs[i] (List.getElem_mem hi),
    (by have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne gs[i] (List.getElem_mem hi)),
    h.scoped_sub (fun x hx => by
      simp only [Ty.lifetimes]; exact Tys.mem_foldl_lifetimes (List.getElem_mem hi) hx),
    fun a ha => h.fnv a (.tuple rfl hi ha)⟩

/-- The promise side of a mutable borrow is well formed. -/
private theorem WfDeclTy.promise_wf {p} {T_d : TypeDecl} {α : Option LftVar}
    {gp gc : Ty} (h : WfDeclTy D p T_d (.mutBorrow α gp gc)) :
    gp.WellFormed D T_d.tyVarCtx :=
  (Ty.WellFormed.mutBorrow_iff.mp h.wf).2.1

/-- A non-empty optional free lifetime is a lifetime. -/
theorem exists_of_ofOpt_ne_none {α : Option Lifetime}
    (h : LftVar.ofOpt α ≠ none) : ∃ ℓ, α = some ℓ := by
  cases α with
  | none => exact absurd rfl h
  | some ℓ => exact ⟨ℓ, rfl⟩

/-- A lifetime of a well-formed type at a borrow or loan, accepted by
    `wf_var_lft` and non-empty, is a binder of `T_d` (`LftVariance.free_of_LC`). -/
theorem LftVariance.binder_of_ofOpt {T_d : TypeDecl} {a : Option Lifetime} {q : Variance}
    (hℓ : LftVariance T_d a q) (hne : LftVar.ofOpt a ≠ none)
    (hb : ∀ ℓ ∈ LftVar.freeLifetimes (LftVar.ofOpt a), ℓ ∈ T_d.boundLifetimes) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      LftVar.ofOpt a = some (T_d.lifetimes[i]).name ∧ q ≤ (T_d.lifetimes[i]).variance := by
  obtain ⟨ℓ, rfl⟩ := exists_of_ofOpt_ne_none hne
  obtain ⟨i, hi, rfl, hle⟩ := hℓ.free_of_LC (hb _ (by simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]))
  exact ⟨i, hi, rfl, hle⟩

theorem WfDeclTy.mutBorrow_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Ty}
    (h : WfDeclTy D p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D p T_d gc := by
  have hw := Ty.WellFormed.mutBorrow_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.mutBorrow_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.2.2.1, hne.2.2,
    h.scoped_sub (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢; tauto),
    fun x hx => h.fnv x (.mutBorrowCurrent (α := a) (τ_p := gp) (by simp) hx)⟩⟩

theorem WfDeclTy.shrBorrow_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Ty}
    (h : WfDeclTy D p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D p T_d g := by
  have hw := Ty.WellFormed.shrBorrow_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.shrBorrow_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢; tauto),
    fun x hx => h.fnv x (.shrBorrow (α := a) (by simp) hx)⟩⟩

theorem WfDeclTy.mutLoan_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Ty}
    (h : WfDeclTy D p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D p T_d g := by
  have hw := Ty.WellFormed.mutLoan_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.mutLoan_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢; tauto),
    fun x hx => h.fnv x (.mutLoan (α := a) (by simp) hx)⟩⟩

theorem WfDeclTy.shrLoan_inv {p} {T_d : TypeDecl} {α : Option LftVar} {g : Ty}
    (h : WfDeclTy D p T_d (.shrLoan α g)) : WfDeclTy D p T_d g := by
  have hw := Ty.WellFormed.shrLoan_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  exact ⟨hv.shrLoan_inv, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢; tauto),
    fun x hx => h.fnv x (.shrLoan (α := a) (by simp) hx)⟩

theorem WfDeclTy.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Ty}
    (h : WfDeclTy D p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D p T_d g := by
  have hw := Ty.WellFormed.shrLoan_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.shrLoanRegular_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢; tauto),
    fun x hx => h.fnv x (.shrLoan (α := a) (by simp) hx)⟩⟩

theorem WfDeclTy.mutBorrow_inv_promise {p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Ty}
    (h : WfDeclTy D p T_d (.mutBorrow α gp gc)) :
    WfDeclTy D p.reverse T_d gp := by
  have hw := Ty.WellFormed.mutBorrow_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  exact ⟨hv.mutBorrow_inv_promise, hw.2.1, hne.2.1,
    h.scoped_sub (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢; tauto),
    fun x hx => h.fnv x (.mutBorrowPromised (α := a) (τ_c := gc) (by simp) hx)⟩

theorem WfDeclTy.adt_inv {p} {T_d : TypeDecl} {U : String}
    {U_d : TypeDecl}
    {cs : List (Option LftVar)} {gs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTy D p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfDeclTy D (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  have hw := Ty.WellFormed.adt_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  have hcs := LftVar.map_ofOpt_toFree?_of_closed hw.2.2
  have hv := h.variance
  rw [← hcs] at hv
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hv.adt_inv hd
  simp only [List.length_map] at hlα hcl
  have hfj : ∀ j (hj : j < gs.length) a, Ty.InFnVars D gs[j] a → a ∈ T_d.callVars := by
    intro j hj a ha
    apply h.fnv a
    rw [← hcs]
    by_cases hc : U_d.varIsCall j = true
    · exact .adtCall rfl hd hj hc ha.mem_tyvars
    · exact .adtNotCall rfl hd hj hc ha
  refine ⟨hlα, fun i hi => ?_, hlτ, fun j hj =>
    ⟨hgl j hj, hw.2.1 gs[j] (List.getElem_mem hj), hne.2 gs[j] (List.getElem_mem hj),
      h.scoped_sub (fun x hx => by
        simp only [Ty.lifetimes, Finset.mem_union]
        exact .inr (Tys.mem_foldl_lifetimes (List.getElem_mem hj) hx)),
    hfj j hj⟩⟩
  have hi' : i < (cs.map LftVar.toFree?).length := by simpa using hi
  have heq : cs[i] = LftVar.ofOpt (cs.map LftVar.toFree?)[i] := by
    rw [List.getElem_map]
    exact (LftVar.Closed.ofOpt_toFree? (hw.2.2 _ (List.getElem_mem hi))).symm
  obtain ⟨l, hl, hα, hle⟩ := (hcl i hi).binder_of_ofOpt
    (heq ▸ hne.1 _ (List.getElem_mem hi)) (fun x hx => h.lftScoped x (by
      rw [← heq] at hx
      simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact .inl ⟨cs[i], List.getElem_mem hi, by simpa [LftVar.freeLifetimes] using hx⟩))
  exact ⟨l, hl, heq.trans hα, hle⟩

theorem WfDeclTy.cons_inv {p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Ty}
    (h : WfDeclTy D p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormedLayout D T_d.tyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTy D p T_d ws[k] := by
  obtain ⟨hargs, -, hυ⟩ := Ty.WellFormed.cons_iff.mp h.wf
  exact ⟨fun g hg => (hargs g hg).toLayout, fun k hk => ⟨h.variance.cons_inv k hk, hυ ws[k] (List.getElem_mem hk),
    (by have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2 ws[k] (List.getElem_mem hk)),
    h.scoped_sub (fun x hx => by
      simp only [Ty.lifetimes]
      exact Tys.mem_foldl_lifetimes (List.getElem_mem hk) hx),
    fun a ha => h.fnv a (.cons rfl hk ha)⟩⟩

theorem WfDeclTy.resLoan_invTF {D : DeclCtx} {T_d : TypeDecl} {p : Variance}
    {α β : Option LftVar} {gp gc gf : Ty}
    (h : WfDeclTy D p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (.free (T_d.lifetimes[i]).name) ∧ β = some (.free (T_d.lifetimes[j]).name) ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTy D p.reverse T_d gp ∧ WfDeclTy D p T_d gc ∧ WfDeclTy D p T_d gf := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h
  cases hv with
  | resLoan he hℓ hℓ' hp hc hf =>
      injection he
      subst_free
      rw [Ty.WellFormed.resLoan_iff] at hw
      simp only [Ty.noEmptyLifetime, ne_eq, LftVar.monadLift_eq_none] at hne
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hne.1
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hne.2.1
      obtain ⟨i, hi, rfl, hαle⟩ := hℓ.free_of_LC
        (hsc _ (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      obtain ⟨j, hj, rfl, hβle⟩ := hℓ'.free_of_LC
        (hsc _ (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle,
        ⟨hp, hw.2.2.1, hne.2.2.1,
          fun x hx => hsc x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto),
          fun a ha => hocs a (.resLoanPromised rfl ha)⟩, ⟨hc, hw.2.2.2.1, hne.2.2.2.1,
          fun x hx => hsc x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto),
          fun a ha => hocs a (.resLoanCurrent rfl ha)⟩,
        ⟨hf, hw.2.2.2.2.1, hne.2.2.2.2,
          fun x hx => hsc x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto),
          fun a ha => hocs a (.resLoanFuture rfl ha)⟩⟩
  | _ => simp only [reduceCtorEq] at *

theorem WfDeclTy.resBorrow_invTF {D : DeclCtx} {T_d : TypeDecl} {p : Variance}
    {α β : Option LftVar} {gp gf : Ty}
    (h : WfDeclTy D p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (.free (T_d.lifetimes[i]).name) ∧ β = some (.free (T_d.lifetimes[j]).name) ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTy D p T_d gp ∧ WfDeclTy D p.reverse T_d gf := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h
  cases hv with
  | resBorrow he hℓ hℓ' hp hf =>
      injection he
      subst_free
      rw [Ty.WellFormed.resBorrow_iff] at hw
      simp only [Ty.noEmptyLifetime, ne_eq, LftVar.monadLift_eq_none] at hne
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hne.1
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hne.2.1
      obtain ⟨i, hi, rfl, hαle⟩ := hℓ.free_of_LC
        (hsc _ (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      obtain ⟨j, hj, rfl, hβle⟩ := hℓ'.free_of_LC
        (hsc _ (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle, ⟨hp, hw.2.1, hne.2.2.1,
          fun x hx => hsc x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto),
          fun a ha => hocs a (.resBorrowPromised rfl ha)⟩,
        ⟨hf, hw.2.2.1, hne.2.2.2,
          fun x hx => hsc x (by simp only [Ty.lifetimes, Finset.mem_union]; tauto),
          fun a ha => hocs a (.resBorrowFuture rfl ha)⟩⟩
  | _ => simp only [reduceCtorEq] at *

/-- A lifetime bound by `U_d` is the name of one of `U_d`'s binders. -/
private theorem TypeDecl.exists_binder_of_mem_boundLifetimes {U_d : TypeDecl} {α : Lifetime}
    (hα : α ∈ U_d.boundLifetimes) :
    ∃ i, ∃ _ : i < U_d.lifetimes.length, (U_d.lifetimes[i]).name = α := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨b, hb, hbname⟩ := hα
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
  exact ⟨i, hi, by rw [hbi]; exact hbname⟩

/-! ### Variance composition

A declared type of `U` that is well varianced for `U`'s binders becomes well
varianced for `T_d`'s binders once `U`'s binders are instantiated by arguments
well varianced for `T_d`. Under a function-pointer binder the instantiation is
taken at the extension of `U` by the fresh lifetimes opening the binder
(`TypeDecl.extendLfts`), which are neither binders of `U` nor of `T_d`. -/

private theorem LftVariance.of_le' {T_d : TypeDecl} {α : Option Lifetime} {p q : Variance}
    (h : LftVariance T_d α q) (hpq : p ≤ q) : LftVariance T_d α p := by
  rcases α with _ | a
  · trivial
  · rw [LftVariance.some_iff_old] at h ⊢
    rcases h with ha | ⟨i, hi, hname, hle⟩
    · exact .inl ha
    · exact .inr ⟨i, hi, hname, Variance.le_trans hpq hle⟩

/-- **`WfVariance` is antitone in the polarity.** -/
private theorem WfVariance.of_le' {T_d : TypeDecl} {q : Variance} :
    ∀ {τ : Ty}, WfVariance D q T_d τ →
      ∀ {p : Variance}, p ≤ q → WfVariance D p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact fun _ => .lit heq
  | var hi heq hname hle => exact fun hpq => .varOld hi heq hname (Variance.le_trans hpq hle)
  | tuple heq _ ih => exact fun hpq => .tuple heq (fun i hi => ih i hi hpq)
  | mutBorrow heq hℓ _ _ ihp ihc =>
      exact fun hpq => .mutBorrow heq (hℓ.of_le' hpq)
        (ihp (Variance.reverse_le_reverse hpq)) (ihc hpq)
  | shrBorrow heq hℓ _ ih =>
      exact fun hpq => .shrBorrow heq (hℓ.of_le' hpq) (ih hpq)
  | mutLoan heq hℓ _ ih =>
      exact fun hpq => .mutLoan heq (hℓ.of_le' (Variance.reverse_le_reverse hpq)) (ih hpq)
  | resBorrow heq hℓ hℓ' _ _ ihp ihf =>
      exact fun hpq => .resBorrow heq (hℓ.of_le' (Variance.reverse_le_reverse hpq))
        (hℓ'.of_le' hpq) (ihp hpq) (ihf (Variance.reverse_le_reverse hpq))
  | resLoan heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      exact fun hpq => .resLoan heq (hℓ.of_le' hpq)
        (hℓ'.of_le' (Variance.reverse_le_reverse hpq))
        (ihp (Variance.reverse_le_reverse hpq)) (ihc hpq) (ihf hpq)
  | shrLoan heq hℓ _ ih =>
      exact fun hpq => .shrLoan heq (hℓ.of_le' (Variance.reverse_le_reverse hpq))
        (ih hpq)
  | box heq _ ih => exact fun hpq => .box heq (ih hpq)
  | adt heq hd hlenα hlenτ hl _ ih =>
      exact fun hpq => .adt heq hd hlenα hlenτ
        (fun i hi => (hl i hi).of_le' (Variance.compose_le_compose hpq _))
        (fun j hj => ih j hj (Variance.compose_le_compose hpq _))
  | cons heq _ ihw => exact fun hpq => .cons heq (fun k hk => ihw k hk hpq)
  | fnPtr heq hfr _ _ hcl hC ihs ih =>
      exact fun hpq => .fnPtrOld heq hfr (fun k hk => ihs k hk (Variance.reverse_le_reverse hpq))
        (ih hpq) hcl (fun c hc => ⟨(hC c hc).1.of_le' (Variance.reverse_le_reverse hpq),
          (hC c hc).2.of_le' hpq⟩)
  | bot heq => exact fun _ => .bot heq

private theorem TypeDecl.extendLfts_append (U : TypeDecl) (e f : List Lifetime) :
    (U.extendLfts e).extendLfts f = U.extendLfts (e ++ f) := by
  simp [TypeDecl.extendLfts, List.append_assoc]

private theorem TypeDecl.extendLfts_nil (U : TypeDecl) : U.extendLfts [] = U := by
  simp [TypeDecl.extendLfts]

private theorem TypeDecl.mem_boundLifetimes_extendLfts {U : TypeDecl} {e : List Lifetime}
    {x : Lifetime} :
    x ∈ (U.extendLfts e).boundLifetimes ↔ x ∈ U.boundLifetimes ∨ x ∈ e := by
  simp [TypeDecl.boundLifetimes, TypeDecl.extendLfts]

private theorem List.range_map_getD_none {xs : List (Option Lifetime)} {n : Nat}
    (h : xs.length = n) : (List.range n).map (fun i => (xs[i]?).getD none) = xs := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

private theorem TypeDecl.extendArgsOpt_nil {U : TypeDecl} {βs : List (Option Lifetime)}
    (h : βs.length = U.lifetimes.length) : U.extendArgsOpt βs [] = βs := by
  simp [TypeDecl.extendArgsOpt, List.range_map_getD_none h]

private theorem TypeDecl.extendArgsOpt_append (U : TypeDecl) (βs : List (Option Lifetime))
    (e f : List Lifetime) :
    (U.extendLfts e).extendArgsOpt (U.extendArgsOpt βs e) f = U.extendArgsOpt βs (e ++ f) := by
  have hlen : (U.extendArgsOpt βs e).length = (U.extendLfts e).lifetimes.length := by
    simp [TypeDecl.extendArgsOpt, TypeDecl.extendLfts]
  conv_lhs => rw [TypeDecl.extendArgsOpt, List.range_map_getD_none hlen]
  simp [TypeDecl.extendArgsOpt, List.append_assoc]

/-- The lifetime arguments of the extended instantiation. -/
private theorem TypeDecl.lftArg_extendOpt {U : TypeDecl} {βs : List (Option Lifetime)}
    {ext : List Lifetime} {a : Lifetime} :
    (U.extendLfts ext).lftArg (U.extendArgsOpt βs ext) a =
      if a ∈ U.boundLifetimes then U.lftArg βs a else if a ∈ ext then some a else none := by
  have key := TypeDecl.lftArg_map (T_d := U.extendLfts ext) (αs := U.extendArgsOpt βs ext)
    (f := LftVar.ofOpt) rfl (α := a)
  rw [← TypeDecl.extendArgs_map_ofOpt] at key
  split_ifs with hb he
  · rw [TypeDecl.lftArg_extend_of_bound hb, ← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl] at key
    exact LftVar.ofOpt_inj.mp key
  · rw [TypeDecl.lftArg_extend_of_fresh hb he] at key
    exact LftVar.ofOpt_inj.mp (by rw [key]; rfl)
  · rw [TypeDecl.lftArg_extend_none hb he] at key
    exact LftVar.ofOpt_inj.mp (by rw [key]; rfl)

/-- **Variance composition.** -/
private theorem WfVariance.substDecl_comp {T_d U_d : TypeDecl} {p : Variance}
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hlα : βs.length = U_d.lifetimes.length)
    (hcl : ∀ i (hi : i < βs.length), LftVariance T_d βs[i] (p.compose (U_d.lftVariance i)))
    (hlτ : υs.length = U_d.typeVars.length)
    (hυ : ∀ j (hj : j < υs.length),
      WfVariance D (p.compose (U_d.tyVarVariance j)) T_d υs[j])
    (hυc : ∀ v ∈ υs, v.Closed) :
    ∀ (N : Nat) (g : Ty), g.nodes < N → ∀ {q : Variance} {ext : List Lifetime},
      WfVariance D q U_d g →
      (∀ x ∈ ext, x ∉ T_d.boundLifetimes) → (∀ x ∈ ext, x ∉ U_d.boundLifetimes) →
      WfVariance D (p.compose q) T_d
        (g.substDecl (U_d.extendLfts ext) ((U_d.extendArgsOpt βs ext).map LftVar.ofOpt) υs) := by
  have hυs0 : υs.map (Ty.shiftLft 0) = υs := by
    conv_rhs => rw [← List.map_id υs]
    exact List.map_congr_left fun v hv => Ty.shiftLft_of_LC v [] 0 (hυc v hv) (by simp)
  have hatom : ∀ {ext : List Lifetime} {q : Variance} {α : Option Lifetime},
      (∀ x ∈ ext, x ∉ T_d.boundLifetimes) → LftVariance U_d α q →
      LftVariance T_d (α.bind ((U_d.extendLfts ext).lftArg (U_d.extendArgsOpt βs ext)))
        (p.compose q) := by
    intro ext q α hT h
    rcases α with _ | a
    · trivial
    · simp only [Option.bind_some, TypeDecl.lftArg_extendOpt]
      rw [LftVariance.some_iff_old] at h
      rcases h with ha | ⟨i, hi, rfl, hle⟩
      · rw [ite_eq_right ha]
        split_ifs with he
        · simp only [LftVariance]
          exact Or.inl (hT _ he)
        · trivial
      · have hb : (U_d.lifetimes[i]).name ∈ U_d.boundLifetimes := by
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hi, rfl⟩
        have hiβ : i < βs.length := by omega
        rw [ite_eq_left hb, TypeDecl.lftArg_getElem hnd hi, List.getElem?_eq_getElem hiβ,
          Option.getD_some]
        exact (hcl i hiβ).of_le' (Variance.compose_le_compose_right
          (by rwa [TypeDecl.lftVariance_getElem hi]) p)
  intro N
  induction N with
  | zero => intro g hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro g hN q ext h hT hU
  cases h with
  | lit heq => subst heq; simp only [Ty.substDecl]; exact .lit rfl
  | @var _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      simp only [Ty.substDecl, TypeDecl.extendLfts_tyArg, TypeDecl.tyArg_getElem hndt hi]
      have hiυ : i < υs.length := by omega
      rw [List.getElem?_eq_getElem hiυ, Option.getD_some]
      have h₀ := (hυ i hiυ).of_le' (Variance.compose_le_compose_right
        (by rwa [TypeDecl.tyVarVariance_getElem hi]) p)
      exact h₀
  | @tuple _ _ _ vs heq hvs =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact IH vs[i] (by have := Tys.nodes_getElem_le vs i hi; omega) (hvs i hi) hT hU
  | mutBorrow heq hα hp hc =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .mutBorrow rfl (hatom hT hα) ?_ (IH _ (by omega) hc hT hU)
      rw [Variance.compose_reverse]
      exact IH _ (by omega) hp hT hU
  | shrBorrow heq hα h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl (hatom hT hα) (IH _ (by omega) h₀ hT hU)
  | mutLoan heq hα h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .mutLoan rfl ?_ (IH _ (by omega) h₀ hT hU)
      rw [Variance.compose_reverse]
      exact hatom hT hα
  | resBorrow heq hα hβ hp hf =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .resBorrow rfl ?_ (hatom hT hβ) (IH _ (by omega) hp hT hU) ?_
      · rw [Variance.compose_reverse]; exact hatom hT hα
      · rw [Variance.compose_reverse]; exact IH _ (by omega) hf hT hU
  | resLoan heq hα hβ hp hc hf =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .resLoan rfl (hatom hT hα) ?_ ?_ (IH _ (by omega) hc hT hU)
        (IH _ (by omega) hf hT hU)
      · rw [Variance.compose_reverse]; exact hatom hT hβ
      · rw [Variance.compose_reverse]; exact IH _ (by omega) hp hT hU
  | shrLoan heq hα h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .shrLoan rfl ?_ (IH _ (by omega) h₀ hT hU)
      rw [Variance.compose_reverse]
      exact hatom hT hα
  | box heq h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl]
      exact .box rfl (IH _ (by omega) h₀ hT hU)
  | @adt _ _ _ U V cs ts heq hd hlenα hlenτ hcs hts =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact hatom hT (hcs i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact IH ts[j] (by have := Tys.nodes_getElem_le ts j hj; omega) (hts j hj) hT hU
  | @cons _ _ _ U n ts ws heq hws =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact IH ws[k] (by have := Tys.nodes_getElem_le ws k hk; omega) (hws k hk) hT hU
  | bot heq => subst heq; simp only [Ty.substDecl]; exact .bot rfl
  | @fnPtr _ _ _ n C fs f₀ βs₀ heq hfr hfs hf₀ hcl₀ hC₀ =>
      subst heq
      have hwv : WfVariance D q U_d (.fnPtr n C fs f₀) := .fnPtrOld rfl hfr hfs hf₀ hcl₀ hC₀
      simp only [Ty.nodes] at hN
      set U := U_d.extendLfts ext with hUdef
      set A := (U_d.extendArgsOpt βs ext).map LftVar.ofOpt with hAdef
      obtain ⟨γs, hγ⟩ := Fresh.exists (T_d.boundLifetimes ∪
        ((Ty.fnPtr n C fs f₀).substDecl U A υs).lifetimes ∪ U_d.boundLifetimes ∪
        (Ty.fnPtr n C fs f₀).fullLifetimes ∪ ext.toFinset) n
      have hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγU : ∀ γ ∈ γs, γ ∉ U_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγE : ∀ γ ∈ γs, γ ∉ ext := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union, List.mem_toFinset]; tauto)
      have hγP : ∀ γ ∈ γs, γ ∉ (Ty.fnPtr n C fs f₀).fullLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγUx : ∀ γ ∈ γs, γ ∉ U.boundLifetimes := fun γ hb hm =>
        (TypeDecl.mem_boundLifetimes_extendLfts.mp hm).elim (hγU γ hb) (hγE γ hb)
      obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := γs)
        (hγ.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · tauto
          · exact Or.inl (Or.inr (Ty.lifetimes_subset_fullLifetimes _ hx)))
      obtain ⟨hCv, hfsv, hf₀v⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
        (τs := fs) (τ := f₀)
      have hT' : ∀ x ∈ ext ++ γs, x ∉ T_d.boundLifetimes := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hT x h
        · exact hγT x h
      have hU' : ∀ x ∈ ext ++ γs, x ∉ U_d.boundLifetimes := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hU x h
        · exact hγU x h
      have hargs : U.extendArgs (A.map (·.map (LftVar.shift 0))) γs =
          (U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt := by
        rw [hAdef, LftVar.map_map_ofOpt_shift, TypeDecl.extendArgs_map_ofOpt, hUdef,
          TypeDecl.extendArgsOpt_append]
      have hopen : ∀ w : Ty,
          (∀ x ∈ w.fullLifetimes, x ∈ (Ty.fnPtr n C fs f₀).fullLifetimes) →
          (w.substDecl U (A.map (·.map (LftVar.shift 0))) (υs.map (Ty.shiftLft 0))).open
            (γs.map some) =
          (w.open (γs.map some)).substDecl (U_d.extendLfts (ext ++ γs))
            ((U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt) υs := by
        intro w hw
        have := Ty.substDecl_openLft_extend (T_d := U) (βs := γs) hγUx w 0 A υs
          (fun γ hb hm => hγP γ hb (hw γ hm))
        rw [this, hargs, hυs0, hUdef, TypeDecl.extendLfts_append]
      have hconstr : LftVarConstraint.open (γs.map some) 0
            (U.substConstraints (A.map (·.map (LftVar.shift 0))) C) =
          (U_d.extendLfts (ext ++ γs)).substConstraints
            ((U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt)
            (LftVarConstraint.open (γs.map some) 0 C) := by
        have := TypeDecl.substConstraints_openLft_extend (T_d := U) (βs := γs) hγUx 0 A (C := C)
          (fun γ hb hm => hγP γ hb (hCv γ hm))
        rw [this, hargs, hUdef, TypeDecl.extendLfts_append]
      have hfrR : Fresh n γs (T_d.boundLifetimes ∪
          ((Ty.fnPtr n C fs f₀).substDecl U A υs).lifetimes) :=
        hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
      simp only [Ty.substDecl] at hfrR ⊢
      refine .fnPtrOld rfl hfrR (fun k hk => ?_) ?_ ?_ ?_
      · have hk' : k < fs.length := by simpa using hk
        simp only [List.getElem_map]
        rw [hopen _ (hfsv _ (List.getElem_mem hk')), Variance.compose_reverse]
        exact IH _ (by
            rw [Ty.nodes_openBody]
            have := Tys.nodes_getElem_le fs k hk'
            omega) (hfs' k hk') hT' hU'
      · rw [hopen _ hf₀v]
        exact IH _ (by rw [Ty.nodes_openBody]; omega) hf₀' hT' hU'
      · rw [hconstr]
        intro c hc
        simp only [TypeDecl.substConstraints, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).1
        obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).2
        simp only [ha, hb, TypeDecl.substLftVar_ofOpt]
        exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩
      · intro c hc
        rw [LftVarConstraint.openFree, hconstr] at hc
        simp only [TypeDecl.substConstraints, List.map_map, List.mem_map,
          Function.comp_apply] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).1
        obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).2
        have hmem : (⟨a, b⟩ : LftOptConstraint) ∈
            LftVarConstraint.openFree (γs.map some) C := by
          simp only [LftVarConstraint.openFree, List.mem_map]
          exact ⟨c₀, hc₀, by simp [LftVarConstraint.toFree, ha, hb]⟩
        have hab := hC' _ hmem
        simp only [LftVarConstraint.toFree, ha, hb, TypeDecl.substLftVar_ofOpt,
          LftVar.toFree?_ofOpt]
        refine ⟨?_, hatom hT' hab.2⟩
        rw [Variance.compose_reverse]
        exact hatom hT' hab.1

/-- The declared field types of any constructor index are well-varianced. -/
theorem DeclCtx.WellFormed.ctor_wfVariance (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    WfVariance D .covariant U_d τ := by
  refine (hD.typeDecl hd).2.2.1.types ?_ hτ
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

theorem DeclCtx.WellFormed.lookup_nodup (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) :
    (U_d.lifetimes.map LftBinder.name).Nodup ∧
      (U_d.typeVars.map TyVarBinder.name).Nodup :=
  ⟨(hD.typeDecl hd).1.2.2.2.2.1, (hD.typeDecl hd).1.2.2.2.2.2.1⟩

/-- The declared field types of any constructor index contain no empty lifetime. -/
theorem DeclCtx.WellFormed.ctor_noEmptyLifetime (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) : τ.noEmptyLifetime := by
  have hC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  exact (hD.consistent hd).2.2.1 _ hC τ hτ




/-- The well-formed callability conditions at the declared field types of any
    constructor index. -/
theorem DeclCtx.WellFormed.ctor_fnVars (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    Ty.fnVars D τ ⊆ U_d.callVars :=
  hD.fieldFnVars hd (by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn) hτ

/-- The instantiated field types of an ADT occurring in a `WfDeclTy` type are `WfDeclTy`
    (`WfVariance.substDecl_comp`) once their empty lifetimes are filled: an instantiated
    field may carry `∅` in its layout annotations (`TypeDecl.Consistent` only binds the
    lifetimes outside them), which filling replaces by a lifetime not bound by `T_d`, so
    that every instantiation of `T_d` is unchanged (`Ty.substDecl_fillEmpty`). -/
theorem WfDeclTy.fieldType (hD : D.WellFormed) {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {n k : Nat}
    (hex : U_d.ctorExists n = []) (hk : k < (U_d.fieldTypes n βs υs).length) :
    ∃ f, WfDeclTy D p T_d f ∧ ∀ (αs : List (Option LftVar)) (τs : List Ty),
      f.substDecl T_d αs τs = ((U_d.fieldTypes n βs υs)[k]).substDecl T_d αs τs := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  obtain ⟨hlα, hcl, hlτ, hυ⟩ := WfVariance.adt_inv hd hadt.variance
  have hwadt := Ty.WellFormed.adt_iff.mp hadt.wf
  have hυc : ∀ v ∈ υs, v.Closed := fun v hv => (hwadt.2.1 v hv).closed
  have hk' : k < (U_d.ctor n).types.length := by simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
  have hg := hD.ctor_wfVariance hd n (List.getElem_mem hk')
  have hne := hadt.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  have hneL := TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout hD hd hlα.symm
    (fun β hβ hnone => hne.1 _ (List.mem_map_of_mem hβ) (by rw [hnone]; rfl)) hne.2 hex
    (List.getElem_mem hk)
  obtain ⟨η, hη⟩ := Infinite.exists_notMem_finset T_d.boundLifetimes
  refine ⟨((U_d.fieldTypes n βs υs)[k]).fillEmpty η, ⟨?_,
    (TypeDecl.fieldTypes_wellFormed hD hd hadt.wf k hk).fillEmpty hD η,
    Ty.noEmptyLifetime_fillEmpty η _, ?_, ?_⟩, fun αs τs => Ty.substDecl_fillEmpty hη _ αs τs⟩
  · have hres := WfVariance.substDecl_comp hnd hndt hlα hcl hlτ hυ hυc _ _
      (Nat.lt_succ_self _) hg (ext := []) (by simp) (by simp)
    rw [TypeDecl.extendLfts_nil, TypeDecl.extendArgsOpt_nil hlα, Variance.compose_covariant]
      at hres
    exact WfVariance.of_eraseLayout_eq (by simpa [TypeDecl.fieldTypes_eq_substDecl] using hres)
      (Ty.eraseLayout_fillEmpty hneL)
  · intro a ha
    rw [Ty.lifetimes_fillEmpty hneL] at ha
    by_contra hnot
    have hsub : ∀ x ∈ (Ty.adt U (βs.map LftVar.ofOpt) υs).lifetimes,
        x ∈ T_d.boundLifetimes := hadt.lftScoped
    refine Ty.not_mem_lifetimes_substDecl (T_d := U_d) (αs := βs.map LftVar.ofOpt)
      (τs := υs) (b := a) ((U_d.ctor n).types[k]) ?_ ?_ (by simpa [TypeDecl.fieldTypes_eq_substDecl] using ha)
    · intro α hα hmem
      exact hnot (hsub a (by
        simp only [Ty.lifetimes, Finset.mem_union]
        left
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
          ⟨α, hα, by simpa [LftVar.freeLifetimes] using hmem⟩)))
    · intro v hv hmem
      exact hnot (hsub a (by
        simp only [Ty.lifetimes, Finset.mem_union]
        right
        exact Tys.mem_foldl_lifetimes hv hmem))
  · intro a ha
    have ha' := Ty.InFnVars.of_mapOptLifetimes _ ha
    simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] at ha'
    exact hadt.fnv a (Ty.InFnVars.substDecl_adt hd hndt hlτ
      (fun b hb => hD.ctor_fnVars hd n (List.getElem_mem hk') hb) ha')

/-- The lifetimes of the declared field types of a constructor without existential
    lifetimes are binders of the declaration. -/
theorem DeclCtx.WellFormed.ctor_lftScoped (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    (hex : U_d.ctorExists n = [])
    {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    ∀ a ∈ τ.lifetimes, a ∈ U_d.boundLifetimes := fun a ha => by
  have h := ((hD.consistent hd).1 _ (by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn) τ hτ).1 ha
  simp only [TypeDecl.ctorExists] at hex
  simpa [hex] using h

/-- Every declared field type of every constructor is a `WfDeclTy` of its own
    declaration, at covariant polarity. -/
theorem DeclCtx.WellFormed.ctor_wfDeclTy (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    (hex : U_d.ctorExists n = []) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    WfDeclTy D .covariant U_d τ :=
  ⟨hD.ctor_wfVariance hd n hτ, hD.ctor_wellFormed hd n hτ,
    hD.ctor_noEmptyLifetime hd n hτ, hD.ctor_lftScoped hd n hex hτ, hD.ctor_fnVars hd n hτ⟩

/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
theorem SubstHdr.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- The list of shapes is determined by any list of variance-indexed
    comparisons: each `SharedSubtypeV` implies `Compat`, hence equal shapes. -/
theorem SharedSubtypeV.map_shape {Γ : LftCtx} {ps : Nat → Variance}
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), SharedSubtypeV D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Ty.shape = τs'.map Ty.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toShape

/-- A comparison in the `fnptr` mode in a larger context. -/
theorem SubtypeMV.ctxLe_fnptr {Γ Γ' : LftCtx} {p : Variance} {a b : Ty}
    (h : SubtypeMV D Δ Γ .fnptr p a b) (hΓ : Ctx.Le Γ Γ') : SubtypeMV D Δ Γ' .fnptr p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h h' => exact .invariant (h.mono hΓ) (h'.mono hΓ)

/-- **Building a `SubstHdr` from the *positional* premises of `SharedSubtype-Adt`.**

The subtyping rules compare the argument lists positionally, while `SubstHdr`
reads them by binder name; `TypeDecl.lftArg_bridge` and `TypeDecl.tyArg_getElem`
mediate. A binder whose position is out of range of the supplied arguments
receives `.var` on both sides, where all four transports are the identity. -/
theorem SubstHdr.ofPositional {Γ : LftCtx} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' w τs[j] → SharedSubtype D Δ Γ' w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' w (τs'[j]'(by omega)) → SharedSubtype D Δ Γ' w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w → SharedSubtype D Δ Γ' τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Ty}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' τs[j] w → SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w)
    (hfn : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    SubstHdr D Δ Γ T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyD T_d τs j hj = τs[j] ∧ tyD T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyD, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyD, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyD T_d τs j hj = tyD T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyD, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨SubstWfOkC.of_positional hwf hargs hargs' hndt, TypeDecl.lftArg_bridge hndl hlenα hα,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hc Γ' hΓ
    exact (TypeDecl.tyArg_bridgeAtM hndt hlenτ (fun _ => .fnptr) hj
      (fun hlt => hfn j hlt hc)).ctxLe_fnptr hΓ

/-- **The `f = .var a` case of `substDeclTrans`.**  It needs no recursion at all:
    the composed header hypotheses are exactly the four statements, and the
    `WfVariance-Var` premise `p ≤ variance` upgrades the polarity side condition
    to the declared variance the header is stated at. -/
private theorem SubstHdr.varTrans {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D p T_d (.var a))
    {v w : Ty} (d : SharedSubtype D Δ Γ' v w) :
    (.covariant ≤ p → w = (Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       SharedSubtype D Δ Γ' v ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       SharedSubtype D Δ Γ' v ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       SharedSubtype D Δ Γ' ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       SharedSubtype D Δ Γ' ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Ty),
          (Ty.var a).substDecl T_d βs ρs = tyD T_d ρs i hi := by
        intro _ _
        simp only [Ty.substDecl, tyD, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- **Composing an arbitrary derivation with an ADT header's variance transport.**

Writing `A = σ(f)` and `B = σ'(f)` for the two instantiations of a well-varianced
declared type `f`, `WfVariance.substDeclShared` gives `SharedSubtypeV p A B`. The
four conjuncts below are the four ways of composing that transport onto one side
of an arbitrary derivation; `.covariant ≤ p` is exactly "the transport supplies
`A ≤ B`" and `.contravariant ≤ p` is "it supplies `B ≤ A`" (`Variance.Le` has
invariance at the top). At the variance-indexed level the two conditions become
`q ≤ p` and `q.reverse ≤ p`.

The existing variance-soundness theorem supplies the comparison; primitive
shared transitivity supplies all four compositions without inspecting the
arbitrary derivation. -/
theorem SharedSubtype.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Ty} (d : SharedSubtype D Δ Γ₀ v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         SharedSubtype D Δ Γ₀ v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         SharedSubtype D Δ Γ₀ v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         SharedSubtype D Δ Γ₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         SharedSubtype D Δ Γ₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀) := by
  let hdr := { hdr with wf := { hdr.wf with decls := hD } }
  intro hΓ p f hf
  have ht := hdr.transport hΓ hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp he
    rw [he] at d
    exact SubtypeM.trans d (ht.of_le hp).out_cov
  · intro hp he
    rw [he] at d
    exact SubtypeM.trans d (ht.of_le hp).out_contra
  · intro hp he
    rw [he] at d
    exact SubtypeM.trans (ht.of_le hp).out_cov d
  · intro hp he
    rw [he] at d
    exact SubtypeM.trans (ht.of_le hp).out_contra d

end BorrowCheck.BC

end
