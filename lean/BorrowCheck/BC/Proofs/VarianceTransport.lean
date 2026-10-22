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

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}


/-- A lifetime of `T_d` accepted by `wf_var_lft` is a binder of `T_d` at an
    admissible variance (`wf_var_lft` also accepts every lifetime that is not a
    binder of `T_d`: the fresh lifetimes opening a function-pointer binder). -/
theorem WfVarLft.free_of_LC {T_d : TypeDecl} {ℓ : Lifetime} {q : Variance}
    (h : WfVarLft T_d (some ℓ) q) (hb : ℓ ∈ T_d.boundLifetimes) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      ℓ = (T_d.lifetimes[i]).name ∧ q ≤ (T_d.lifetimes[i]).variance := by
  rcases h with hn | ⟨i, hi, hname, hle⟩
  · exact absurd hb hn
  · exact ⟨i, hi, hname.symm, hle⟩


/-- **`WfVariance` is monotone in the `shared` flag.**  Only the two shared-loan
    rules are flag-sensitive: a `false` derivation ending in
    `WfVariance-SharedLoan-Regular` is reproduced at `true` by
    `WfVariance-SharedLoan-Shared`, whose lifetime premise is simply absent. -/
private theorem WfVariance.shared_mono {T_d : TypeDecl} {p : Variance} {sh : Bool} :
    ∀ {τ : Value}, WfVariance D sh p T_d τ → WfVariance D true p T_d τ := by
  intro τ h
  induction h with
  | lit he => exact .lit he
  | var hi he hn hle => exact .var hi he hn hle
  | tuple he _ ih => exact .tuple he ih
  | mutBorrow he hℓ _ _ ihp ihc => exact .mutBorrow he hℓ ihp ihc
  | shrBorrow he hℓ h _ => exact .shrBorrow he hℓ h
  | mutLoan he hℓ _ ih => exact .mutLoan he hℓ ih
  | resBorrow he hα hβ _ _ ihp ihf => exact .resBorrow he hα hβ ihp ihf
  | resLoan he hα hβ _ _ _ ihp ihc ihf =>
      exact .resLoan he hα hβ (fun h => Bool.noConfusion h) ihc ihf
  | shrLoanRegular he _ _ ih => exact .shrLoanShared he ih
  | shrLoanShared he h _ => exact .shrLoanShared he h
  | box he _ ih => exact .box he ih
  | adt he hd hlα hlτ hα _ ih => exact .adt he hd hlα hlτ hα ih
  | cons he _ ih => exact .cons he ih
  | fnPtr he hfr _ _ hcl hC ihs ih => exact .fnPtr he hfr ihs ih hcl hC
  | bot he => exact .bot he

/-- A `shared = false` derivation is available at any flag. -/
private theorem WfVariance.any_flag {T_d : TypeDecl} {p : Variance} {τ : Value}
    (h : WfVariance D false p T_d τ) : ∀ {sh : Bool}, WfVariance D sh p T_d τ := by
  intro sh
  cases sh with
  | false => exact h
  | true => exact h.shared_mono

/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDeclShared`
    reads it. -/
def tyD (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-! ### No empty lifetime in an instantiated declared type -/

theorem Value.noEmptyLifetime_shiftLft :
    ∀ τ : Value, ∀ c, τ.noEmptyLifetime → (τ.shiftLft c).noEmptyLifetime := by
  have hopt : ∀ {α : Option LftVar} {c : Nat}, α ≠ none → α.map (LftVar.shift c) ≠ none := by
    intro α c h
    simpa using h
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => intro _ _; simp only [Value.shiftLft, Value.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp c h.2.2.1, ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp c h.2.2.1, ihf c h.2.2.2⟩
  | tuple vs ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (h v hv)
  | mutBorrow _ _ _ ihp ihc =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ihp c h.2.1, ihc c h.2.2⟩
  | shrBorrow _ _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | mutLoan _ _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | shrLoan _ _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | box _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ih c h
  | bot _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ih c h
  | adt _ βs vs ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt (h.1 β hβ)
      · rintro _ ⟨v, hv, rfl⟩
        exact ih v hv c (h.2 v hv)
  | cons _ _ vs ws ihv ihw =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihv v hv c (h.1 v hv)
      · rintro _ ⟨w, hw, rfl⟩
        exact ihw w hw c (h.2 w hw)
  | fnPtr _ C vs τ ihs ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map,
        LftVarConstraint.shift] at h ⊢
      refine ⟨?_, ?_, ih (c + 1) h.2.2⟩
      · rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨hopt (h.1 γ hγ).1, hopt (h.1 γ hγ).2⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihs v hv (c + 1) (h.2.1 v hv)

theorem Value.noEmptyLifetime_substDecl {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hlen : T_d.lifetimes.length = αs.length)
    (hαs : ∀ α ∈ αs, α ≠ none)
    (hτs : ∀ τ ∈ τs, τ.noEmptyLifetime) :
    ∀ {f : Value}, f.noEmptyLifetime →
      (∀ a ∈ f.allLifetimes, a ∈ T_d.boundLifetimes) →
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
  induction f using Value.induct generalizing αs τs with
  | symbolic => intro hn hb; simp only [Value.substDecl, Value.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨ih₀ hlen hαs hτs hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ih₁ hlen hαs hτs hn.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨hopt hlen hαs hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        hopt hlen hαs hn.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihp hlen hαs hτs hn.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihc hlen hαs hτs hn.2.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihf hlen hαs hτs hn.2.2.2.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨hopt hlen hαs hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        hopt hlen hαs hn.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihp hlen hαs hτs hn.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihf hlen hαs hτs hn.2.2.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | lit => intro hne hb; simp only [Value.substDecl, Value.noEmptyLifetime]
  | var a =>
      intro hne hb
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i i hi
        cases hτ : τs[i]? with
        | none => trivial
        | some τ => exact hτs τ (List.mem_of_getElem? hτ)
      · trivial
  | tuple fs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      rintro _ ⟨f, hf, rfl⟩
      exact ih f hf hlen hαs hτs (hne f hf)
        (fun a ha => hb a (Values.mem_foldl_allLifetimes hf ha))
  | fnPtr n C fs f ihs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map,
        TypeDecl.substConstraints]
      have hlen' : T_d.lifetimes.length = (αs.map (·.map (LftVar.shift 0))).length := by
        simpa using hlen
      have hαs' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), α ≠ none := by
        intro α hα
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        simpa using hαs β hβ
      have hτs' : ∀ τ ∈ τs.map (Value.shiftLft 0), τ.noEmptyLifetime := by
        intro τ hτ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
        exact Value.noEmptyLifetime_shiftLft v 0 (hτs v hv)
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
            (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hg ha))))
  | mutBorrow β p c ihp ihc =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ihp hlen hαs hτs hne.2.1 ?_, ihc hlen hαs hτs hne.2.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · exact fun a ha => hb a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrBorrow β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | mutLoan β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrLoan β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | box τ ih =>
      simpa only [Value.substDecl, Value.noEmptyLifetime, Value.allLifetimes] using
        ih hlen hαs hτs
  | adt U βs fs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt hlen hαs (hne.1 β hβ) (fun a ha => hb a (Finset.mem_union_left _ (by
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨β, hβ, by simp [ha, LftVar.toFree?]⟩)))
      · rintro _ ⟨f, hf, rfl⟩
        exact ih f hf hlen hαs hτs (hne.2 f hf)
          (fun a ha => hb a (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hf ha)))
  | cons U n fs gs ihf ihg =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact ihf f hf hlen hαs hτs (hne.1 f hf)
          (fun a ha => hb a (Finset.mem_union_left _ (Values.mem_foldl_allLifetimes hf ha)))
      · rintro _ ⟨g, hg, rfl⟩
        exact ihg g hg hlen hαs hτs (hne.2 g hg)
          (fun a ha => hb a (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hg ha)))
  | bot τ ih =>
      simpa only [Value.substDecl, Value.noEmptyLifetime, Value.allLifetimes] using
        ih hlen hαs hτs

theorem TypeDecl.fieldTypes_noEmptyLifetime {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlen : U_d.lifetimes.length = βs.length)
    (hβ : ∀ β ∈ βs, β ≠ none) (hυ : ∀ υ ∈ υs, υ.noEmptyLifetime)
    {n : Nat} {f : Value} (hf : f ∈ U_d.fieldTypes n βs υs) :
    f.noEmptyLifetime := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hctor : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hg ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hg; simp at hg
    | some Ctor => simpa using List.mem_of_getElem? hn
  refine Value.noEmptyLifetime_substDecl (by simpa using hlen) (fun b hb => ?_) hυ
    ((hD.1 U U_d hd).1.2.1 _ hctor g hg) ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    simpa using hβ a ha
  · exact fun a ha => ((hD.1 U U_d hd).1.1 _ hctor g hg).1 ha

/-- A *declared* type together with the side conditions every declared field
    type satisfies: it is well varianced for `T_d`'s binders and well formed at
    those binders (whence, by `Value.WellFormed.arityOk`, the ADT arity
    invariant). Bundling the two lets the transport inductions below thread a
    single hypothesis. -/
structure WfDeclTy (D : DeclCtx) (shared : Bool) (p : Variance) (T_d : TypeDecl)
    (f : Value) : Prop where
  /-- the type is well varianced for `T_d` -/
  variance : WfVariance D shared p T_d f
  /-- the type is well formed at `T_d`'s own binders -/
  wf : f.WellFormed D T_d.tyVarCtx
  /-- no empty lifetime occurs in the type (`TypeDecl.Consistent`) -/
  noEmpty : f.noEmptyLifetime
  /-- every lifetime of the type is a binder of `T_d` (`TypeDecl.Consistent`) -/
  lftScoped : ∀ a ∈ f.allLifetimes, a ∈ T_d.boundLifetimes
  /-- the well-formed callability conditions (i′) at the type -/
  outerCS : f.OutermostCS D T_d.tyVarCtx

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
theorem WfDeclTy.scoped_sub {shared p} {T_d : TypeDecl} {f g : Value}
    (h : WfDeclTy D shared p T_d f) (hsub : ∀ a ∈ g.allLifetimes, a ∈ f.allLifetimes) :
    ∀ a ∈ g.allLifetimes, a ∈ T_d.boundLifetimes :=
  fun a ha => h.lftScoped a (hsub a ha)

theorem WfDeclTy.arity {shared p} {T_d : TypeDecl} {f : Value}
    (h : WfDeclTy D shared p T_d f) : f.ArityOk D :=
  Value.WellFormed.arityOk h.wf

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, with the type-argument premises already composed and Γ-generalized. -/
structure SubstHdr (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  wf : SubstWfOkC D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  /- `M` at the `j`-th type argument: available when the declared variance
     supplies the forward transport. -/
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w (tyD T_d τs j hj) →
      SharedSubtype D Δ Γ' w (tyD T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w (tyD T_d τs' j hj) →
      SharedSubtype D Δ Γ' w (tyD T_d τs j hj)
  /- `N` at the `j`-th type argument. -/
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' (tyD T_d τs' j hj) w →
      SharedSubtype D Δ Γ' (tyD T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' (tyD T_d τs j hj) w →
      SharedSubtype D Δ Γ' (tyD T_d τs' j hj) w

/-- The *raw* variance-indexed header premises, as `WfVariance.substDeclShared`
    wants them, recovered by feeding `SharedSubtype.refl` to the composed forms.
    These supply the variance comparison composed by `substDeclTrans`. -/
theorem SubstHdr.tyV {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        (tyD T_d τs j hj) (tyD T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))

/-- The two argument lists have equal shapes: this is what
    `WfVariance.substDeclShared` asks for. -/
theorem SubstHdr.shape {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.wf.shape

/-- **Two instantiations of the same declared type are compatible.**  This is the
    `Compat` companion of `SubstHdr.shape`: since the `Compat` rules compare a
    constructor application against the field types its declaration prescribes,
    shape equality alone does not suffice — well-formedness of the declared
    type supplies the missing premises. -/
theorem SubstHdr.compat {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Value.compat_substDecl hdr.wf.toSubstWfOk hg.toLayoutBound

/-- Either instantiation of a well-formed declared type is recursively well
    formed in the ambient context. -/
theorem SubstHdr.wfInst {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {g : Value} (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs τs hdr.wf.len hdr.wf.args hg.toLayoutBound.toL
    hdr.wf.closed (hg.closed g)

/-- `SubstHdr.wfInst` for the second instantiation. -/
theorem SubstHdr.wfInst' {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {g : Value} (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs' τs' hdr.wf.len' hdr.wf.args' hg.toLayoutBound.toL
    hdr.wf.closed' (hg.closed g)

/-- The header's variance transport itself: the two instantiations of any
    well-varianced declared type are related at the polarity `p`. -/
theorem SubstHdr.transport [CoreRD D] {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D true p T_d f) :
    SharedSubtypeV D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclShared hf.outerCS hdr.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj _ => (hdr.tyV j hj).mono hΓ)
    hdr.wf hf.wf hf.arity hf.noEmpty

/-! ### Inverting `WfVariance` at a known head

`WfVariance` states each constructor with an explicit `τ = …` equation, so
inverting it at a concrete head is a `cases` plus an `injection`. At
`shared = true`, mutable-borrow promises need only structural WF; the regular
inversions also expose their contravariant variance derivation. Constructor
inversion exposes field variance, never a folded-header variance premise. -/

private theorem WfVariance.box_inv {shared p} {T_d : TypeDecl} {g : Value}
    (h : WfVariance D shared p T_d (.box g)) : WfVariance D shared p T_d g := by
  cases h with
  | box heq h => injection heq with hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.tuple_inv {shared p} {T_d : TypeDecl} {gs : List Value}
    (h : WfVariance D shared p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfVariance D shared p T_d gs[i] := by
  cases h with
  | tuple heq h => injection heq with hg; subst hg; exact h
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Value}
    (h : WfVariance D shared p T_d (.mutBorrow α gp gc)) :
    WfVarLft T_d α p ∧ WfVariance D shared p T_d gc := by
  cases h with
  | mutBorrow heq hℓ _ h =>
      injection heq with hα _ hc
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hc
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.shrBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D shared p T_d (.shrBorrow α g)) :
    WfVarLft T_d α p ∧ WfVariance D true p T_d g := by
  cases h with
  | shrBorrow heq hℓ h =>
      injection heq with hα hg
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hg
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutLoan_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D shared p T_d (.mutLoan α g)) :
    WfVarLft T_d α p.reverse ∧ WfVariance D shared p T_d g := by
  cases h with
  | mutLoan heq hℓ h =>
      injection heq with hα hg
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hg
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = true` a shared loan carries no lifetime condition at all. -/
private theorem WfVariance.shrLoan_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D true p T_d (.shrLoan α g)) : WfVariance D true p T_d g := by
  cases h with
  | shrLoanShared heq h => injection heq with _ hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

/-- The promise type of a mutable borrow is checked at the reversed polarity.
    `mutBorrow_inv` drops that premise; `Subtype-MutableBorrow` and
    `SharedSubtype-MutableBorrow` have a real contravariant premise and need it. -/
private theorem WfVariance.mutBorrow_inv_promise {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Value}
    (h : WfVariance D shared p T_d (.mutBorrow α gp gc)) :
    WfVariance D shared p.reverse T_d gp := by
  cases h with
  | mutBorrow heq _ hprom _ =>
      injection heq with _ hp _
      subst hp
      exact hprom
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = false` a shared loan carries the same lifetime condition as a
    mutable loan. -/
private theorem WfVariance.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D false p T_d (.shrLoan α g)) :
    WfVarLft T_d α p.reverse ∧ WfVariance D false p T_d g := by
  cases h with
  | shrLoanRegular heq hℓ h =>
      injection heq with hα hg
      rw [LftVar.monadLift_inj] at hα
      subst hα; subst hg
      exact ⟨hℓ, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.adt_inv {shared p} {T_d : TypeDecl} {U : String}
    {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (h : WfVariance D shared p T_d (.adt U (cs.map LftVar.ofOpt) gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), WfVarLft T_d cs[i] (p.compose (U_d.lftVariance i))) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfVariance D shared (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  cases h with
  | adt heq hd' hlα hl hlτ hg =>
      injection heq with hU hc hgs
      rw [LftVar.map_ofOpt_inj] at hc
      subst hU; subst hc; subst hgs
      have he := hd.unique hd'
      subst he
      exact ⟨hlα.symm, hlτ, hl.symm, hg⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Value}
    (h : WfVariance D shared p T_d (.cons U n gs ws)) :
    ∀ k (hk : k < ws.length), WfVariance D shared p T_d ws[k] := by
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

theorem WfDeclTy.box_inv {shared p} {T_d : TypeDecl} {g : Value}
    (h : WfDeclTy D shared p T_d (.box g)) : WfDeclTy D shared p T_d g :=
  ⟨h.variance.box_inv, Value.WellFormed.box_iff.mp h.wf,
    (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne),
    h.scoped_sub (fun x hx => by simpa only [Value.allLifetimes] using hx),
    h.outerCS.child (by simp [Value.outermostChildren])⟩

theorem WfDeclTy.tuple_inv {shared p} {T_d : TypeDecl} {gs : List Value}
    (h : WfDeclTy D shared p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTy D shared p T_d gs[i] := fun i hi =>
  ⟨h.variance.tuple_inv i hi,
    Value.WellFormed.tuple_iff.mp h.wf gs[i] (List.getElem_mem hi),
    (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne gs[i] (List.getElem_mem hi)),
    h.scoped_sub (fun x hx => by
      simp only [Value.allLifetimes]; exact Values.mem_foldl_allLifetimes (List.getElem_mem hi) hx),
    h.outerCS.child (by simp [Value.outermostChildren])⟩

/-- The promise side of a mutable borrow is well formed. -/
private theorem WfDeclTy.promise_wf {shared p} {T_d : TypeDecl} {α : Option LftVar}
    {gp gc : Value} (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    gp.WellFormed D T_d.tyVarCtx :=
  (Value.WellFormed.mutBorrow_iff.mp h.wf).2.1

/-- A non-empty optional free lifetime is a lifetime. -/
theorem exists_of_ofOpt_ne_none {α : Option Lifetime}
    (h : LftVar.ofOpt α ≠ none) : ∃ ℓ, α = some ℓ := by
  cases α with
  | none => exact absurd rfl h
  | some ℓ => exact ⟨ℓ, rfl⟩

/-- A lifetime of a well-formed type at a borrow or loan, accepted by
    `wf_var_lft` and non-empty, is a binder of `T_d` (`WfVarLft.free_of_LC`). -/
theorem WfVarLft.binder_of_ofOpt {T_d : TypeDecl} {a : Option Lifetime} {q : Variance}
    (hℓ : WfVarLft T_d a q) (hne : LftVar.ofOpt a ≠ none)
    (hb : ∀ ℓ ∈ LftVar.freeLifetimes (LftVar.ofOpt a), ℓ ∈ T_d.boundLifetimes) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      LftVar.ofOpt a = some (T_d.lifetimes[i]).name ∧ q ≤ (T_d.lifetimes[i]).variance := by
  obtain ⟨ℓ, rfl⟩ := exists_of_ofOpt_ne_none hne
  obtain ⟨i, hi, rfl, hle⟩ := hℓ.free_of_LC (hb _ (by simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]))
  exact ⟨i, hi, rfl, hle⟩

theorem WfDeclTy.mutBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D shared p T_d gc := by
  have hw := Value.WellFormed.mutBorrow_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.mutBorrow_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.2.2.1, hne.2.2,
    h.scoped_sub (fun x hx => by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
    h.outerCS.child (by simp [Value.outermostChildren])⟩⟩

theorem WfDeclTy.shrBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfDeclTy D shared p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D true p T_d g := by
  have hw := Value.WellFormed.shrBorrow_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.shrBorrow_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
    h.outerCS.child (by simp [Value.outermostChildren])⟩⟩

theorem WfDeclTy.mutLoan_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfDeclTy D shared p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D shared p T_d g := by
  have hw := Value.WellFormed.mutLoan_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.mutLoan_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
    h.outerCS.child (by simp [Value.outermostChildren])⟩⟩

theorem WfDeclTy.shrLoan_inv {p} {T_d : TypeDecl} {α : Option LftVar} {g : Value}
    (h : WfDeclTy D true p T_d (.shrLoan α g)) : WfDeclTy D true p T_d g := by
  have hw := Value.WellFormed.shrLoan_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  exact ⟨hv.shrLoan_inv, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
    h.outerCS.child (by simp [Value.outermostChildren])⟩

theorem WfDeclTy.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfDeclTy D false p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D false p T_d g := by
  have hw := Value.WellFormed.shrLoan_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  obtain ⟨hℓ, hg⟩ := hv.shrLoanRegular_inv
  obtain ⟨i, hi, hα, hle⟩ := hℓ.binder_of_ofOpt hne.1
    (fun x hx => h.lftScoped x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
  exact ⟨i, hi, hα, hle, ⟨hg, hw.1, hne.2,
    h.scoped_sub (fun x hx => by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
    h.outerCS.child (by simp [Value.outermostChildren])⟩⟩

theorem WfDeclTy.mutBorrow_inv_promise {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    WfDeclTy D shared p.reverse T_d gp := by
  have hw := Value.WellFormed.mutBorrow_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2
  have hv := h.variance
  rw [← LftVar.monadLift_eq_ofOpt] at hv
  exact ⟨hv.mutBorrow_inv_promise, hw.2.1, hne.2.1,
    h.scoped_sub (fun x hx => by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
    h.outerCS.child (by simp [Value.outermostChildren])⟩

theorem WfDeclTy.adt_inv {shared p} {T_d : TypeDecl} {U : String}
    {U_d : TypeDecl}
    {cs : List (Option LftVar)} {gs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTy D shared p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfDeclTy D shared (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  have hw := Value.WellFormed.adt_iff.mp h.wf
  have hne := h.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  have hcs := LftVar.map_ofOpt_toFree?_of_closed hw.2.2
  have hv := h.variance
  rw [← hcs] at hv
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hv.adt_inv hd
  simp only [List.length_map] at hlα hcl
  refine ⟨hlα, fun i hi => ?_, hlτ, fun j hj =>
    ⟨hgl j hj, hw.2.1 gs[j] (List.getElem_mem hj), hne.2 gs[j] (List.getElem_mem hj),
      h.scoped_sub (fun x hx => by
        simp only [Value.allLifetimes, Finset.mem_union]
        exact .inr (Values.mem_foldl_allLifetimes (List.getElem_mem hj) hx)),
    h.outerCS.child (by simp [Value.outermostChildren])⟩⟩
  have hi' : i < (cs.map LftVar.toFree?).length := by simpa using hi
  have heq : cs[i] = LftVar.ofOpt (cs.map LftVar.toFree?)[i] := by
    rw [List.getElem_map]
    exact (LftVar.Closed.ofOpt_toFree? (hw.2.2 _ (List.getElem_mem hi))).symm
  obtain ⟨l, hl, hα, hle⟩ := (hcl i hi).binder_of_ofOpt
    (heq ▸ hne.1 _ (List.getElem_mem hi)) (fun x hx => h.lftScoped x (by
      rw [← heq] at hx
      simp only [Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact .inl ⟨cs[i], List.getElem_mem hi, by simpa [LftVar.freeLifetimes] using hx⟩))
  exact ⟨l, hl, heq.trans hα, hle⟩

theorem WfDeclTy.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Value}
    (h : WfDeclTy D shared p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormedLayout D T_d.tyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTy D shared p T_d ws[k] := by
  obtain ⟨hargs, -, hυ⟩ := Value.WellFormed.cons_iff.mp h.wf
  exact ⟨fun g hg => (hargs g hg).toLayout, fun k hk => ⟨h.variance.cons_inv k hk, hυ ws[k] (List.getElem_mem hk),
    (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2 ws[k] (List.getElem_mem hk)),
    h.scoped_sub (fun x hx => by
      simp only [Value.allLifetimes, Finset.mem_union]
      exact .inr (Values.mem_foldl_allLifetimes (List.getElem_mem hk) hx)),
    h.outerCS.child (by simp [Value.outermostChildren])⟩⟩

theorem WfDeclTy.resLoan_invTF {D : DeclCtx} {T_d : TypeDecl} {p : Variance}
    {α β : Option LftVar} {gp gc gf : Value}
    (h : WfDeclTy D false p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (.free (T_d.lifetimes[i]).name) ∧ β = some (.free (T_d.lifetimes[j]).name) ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTy D false p.reverse T_d gp ∧ WfDeclTy D false p T_d gc ∧ WfDeclTy D false p T_d gf := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h
  cases hv with
  | resLoan he hℓ hℓ' hp hc hf =>
      injection he
      subst_free
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.noEmptyLifetime, ne_eq, LftVar.monadLift_eq_none] at hne
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hne.1
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hne.2.1
      obtain ⟨i, hi, rfl, hαle⟩ := hℓ.free_of_LC
        (hsc _ (by simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      obtain ⟨j, hj, rfl, hβle⟩ := hℓ'.free_of_LC
        (hsc _ (by simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle,
        ⟨hp trivial, hw.2.2.1, hne.2.2.1,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩, ⟨hc, hw.2.2.2.1, hne.2.2.2.1,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩,
        ⟨hf, hw.2.2.2.2.1, hne.2.2.2.2,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩⟩
  | _ => simp only [reduceCtorEq] at *

theorem WfDeclTy.resBorrow_invTF {D : DeclCtx} {T_d : TypeDecl} {p : Variance}
    {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTy D false p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (.free (T_d.lifetimes[i]).name) ∧ β = some (.free (T_d.lifetimes[j]).name) ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTy D false p T_d gp ∧ WfDeclTy D false p.reverse T_d gf := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h
  cases hv with
  | resBorrow he hℓ hℓ' hp hf =>
      injection he
      subst_free
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.noEmptyLifetime, ne_eq, LftVar.monadLift_eq_none] at hne
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hne.1
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hne.2.1
      obtain ⟨i, hi, rfl, hαle⟩ := hℓ.free_of_LC
        (hsc _ (by simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      obtain ⟨j, hj, rfl, hβle⟩ := hℓ'.free_of_LC
        (hsc _ (by simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle, ⟨hp, hw.2.1, hne.2.2.1,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩,
        ⟨hf, hw.2.2.1, hne.2.2.2,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩⟩
  | _ => simp only [reduceCtorEq] at *

/-- The `shared = true` weakening, lifted to the bundle. -/
theorem WfDeclTy.shared_mono {shared p} {T_d : TypeDecl} {f : Value}
    (h : WfDeclTy D shared p T_d f) : WfDeclTy D true p T_d f :=
  ⟨h.variance.shared_mono, h.wf, h.noEmpty, h.lftScoped, h.outerCS⟩

/-- A lifetime bound by `U_d` is the name of one of `U_d`'s binders. -/
private theorem TypeDecl.exists_binder_of_mem_boundLifetimes {U_d : TypeDecl} {α : Lifetime}
    (hα : α ∈ U_d.boundLifetimes) :
    ∃ i, ∃ _ : i < U_d.lifetimes.length, (U_d.lifetimes[i]).name = α := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨b, hb, hbname⟩ := hα
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
  exact ⟨i, hi, by rw [hbi]; exact hbname⟩

/-- The side condition under which instantiating a declared type `g` of `U_d`
    keeps the `shared` flag `sh` of its variance derivation, when the type
    arguments of `U_d` are well varianced at the flag `sh₀` of an ADT
    derivation (`WfVariance-Adt`): at `sh = false`, every type variable of `g`
    is instantiated by an argument well varianced at `false` (`sh₀ = false`). -/
private def SubstFlagCond (U_d : TypeDecl) (sh₀ sh : Bool) (g : Value) : Prop :=
  sh = false → ∀ j (hj : j < U_d.typeVars.length),
    (U_d.typeVars[j]).name ∈ g.tyvars → sh₀ = false

private theorem SubstFlagCond.child {U_d : TypeDecl} {sh₀ sh : Bool} {g c : Value}
    (h : SubstFlagCond U_d sh₀ sh g) (hT : c.tyvars ⊆ g.tyvars) :
    SubstFlagCond U_d sh₀ sh c :=
  fun hs j hj hm => h hs j hj (hT hm)

private theorem SubstFlagCond.ofTrue {U_d : TypeDecl} {sh₀ : Bool} {c : Value} :
    SubstFlagCond U_d sh₀ true c :=
  fun hs => Bool.noConfusion hs






/-! ### Variance composition

A declared type of `U` that is well varianced for `U`'s binders becomes well
varianced for `T_d`'s binders once `U`'s binders are instantiated by arguments
well varianced for `T_d`. Under a function-pointer binder the instantiation is
taken at the extension of `U` by the fresh lifetimes opening the binder
(`TypeDecl.extendLfts`), which are neither binders of `U` nor of `T_d`. -/

private theorem WfVarLft.of_le' {T_d : TypeDecl} {α : Option Lifetime} {p q : Variance}
    (h : WfVarLft T_d α q) (hpq : p ≤ q) : WfVarLft T_d α p := by
  rcases α with _ | a
  · trivial
  · simp only [WfVarLft] at h ⊢
    rcases h with ha | ⟨i, hi, hname, hle⟩
    · exact .inl ha
    · exact .inr ⟨i, hi, hname, Variance.le_trans hpq hle⟩

/-- **`WfVariance` is antitone in the polarity.** -/
private theorem WfVariance.of_le' {shared : Bool} {T_d : TypeDecl} {q : Variance} :
    ∀ {τ : Value}, WfVariance D shared q T_d τ →
      ∀ {p : Variance}, p ≤ q → WfVariance D shared p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact fun _ => .lit heq
  | var hi heq hname hle => exact fun hpq => .var hi heq hname (Variance.le_trans hpq hle)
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
        (fun hs => ihp hs (Variance.reverse_le_reverse hpq)) (ihc hpq) (ihf hpq)
  | shrLoanRegular heq hℓ _ ih =>
      exact fun hpq => .shrLoanRegular heq (hℓ.of_le' (Variance.reverse_le_reverse hpq))
        (ih hpq)
  | shrLoanShared heq _ ih => exact fun hpq => .shrLoanShared heq (ih hpq)
  | box heq _ ih => exact fun hpq => .box heq (ih hpq)
  | adt heq hd hlenα hlenτ hl _ ih =>
      exact fun hpq => .adt heq hd hlenα hlenτ
        (fun i hi => (hl i hi).of_le' (Variance.compose_le_compose hpq _))
        (fun j hj => ih j hj (Variance.compose_le_compose hpq _))
  | cons heq _ ihw => exact fun hpq => .cons heq (fun k hk => ihw k hk hpq)
  | fnPtr heq hfr _ _ hcl hC ihs ih =>
      exact fun hpq => .fnPtr heq hfr (fun k hk => ihs k hk (Variance.reverse_le_reverse hpq))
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
private theorem WfVariance.substDecl_comp {T_d U_d : TypeDecl} {p : Variance} {sh₀ : Bool}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hlα : βs.length = U_d.lifetimes.length)
    (hcl : ∀ i (hi : i < βs.length), WfVarLft T_d βs[i] (p.compose (U_d.lftVariance i)))
    (hlτ : υs.length = U_d.typeVars.length)
    (hυ : ∀ j (hj : j < υs.length),
      WfVariance D sh₀ (p.compose (U_d.tyVarVariance j)) T_d υs[j])
    (hυc : ∀ v ∈ υs, v.Closed) :
    ∀ (N : Nat) (g : Value), g.nodes < N → ∀ {sh : Bool} {q : Variance} {ext : List Lifetime},
      WfVariance D sh q U_d g →
      (∀ x ∈ ext, x ∉ T_d.boundLifetimes) → (∀ x ∈ ext, x ∉ U_d.boundLifetimes) →
      (sh = false → sh₀ = false) →
      WfVariance D sh (p.compose q) T_d
        (g.substDecl (U_d.extendLfts ext) ((U_d.extendArgsOpt βs ext).map LftVar.ofOpt) υs) := by
  have hυs0 : υs.map (Value.shiftLft 0) = υs := by
    conv_rhs => rw [← List.map_id υs]
    exact List.map_congr_left fun v hv => Value.shiftLft_of_LC v [] 0 (hυc v hv) (by simp)
  have hatom : ∀ {ext : List Lifetime} {q : Variance} {α : Option Lifetime},
      (∀ x ∈ ext, x ∉ T_d.boundLifetimes) → WfVarLft U_d α q →
      WfVarLft T_d (α.bind ((U_d.extendLfts ext).lftArg (U_d.extendArgsOpt βs ext)))
        (p.compose q) := by
    intro ext q α hT h
    rcases α with _ | a
    · trivial
    · simp only [Option.bind_some, TypeDecl.lftArg_extendOpt]
      simp only [WfVarLft] at h
      rcases h with ha | ⟨i, hi, rfl, hle⟩
      · rw [if_neg ha]
        split_ifs with he
        · simp only [WfVarLft]
          exact Or.inl (hT _ he)
        · trivial
      · have hb : (U_d.lifetimes[i]).name ∈ U_d.boundLifetimes := by
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hi, rfl⟩
        have hiβ : i < βs.length := by omega
        rw [if_pos hb, TypeDecl.lftArg_getElem hnd hi, List.getElem?_eq_getElem hiβ,
          Option.getD_some]
        exact (hcl i hiβ).of_le' (Variance.compose_le_compose_right
          (by rwa [TypeDecl.lftVariance_getElem hi]) p)
  intro N
  induction N with
  | zero => intro g hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro g hN sh q ext h hT hU hflag
  cases h with
  | lit heq => subst heq; simp only [Value.substDecl]; exact .lit rfl
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      simp only [Value.substDecl, TypeDecl.extendLfts_tyArg, TypeDecl.tyArg_getElem hndt hi]
      have hiυ : i < υs.length := by omega
      rw [List.getElem?_eq_getElem hiυ, Option.getD_some]
      have h₀ := (hυ i hiυ).of_le' (Variance.compose_le_compose_right
        (by rwa [TypeDecl.tyVarVariance_getElem hi]) p)
      cases sh with
      | false => rwa [hflag rfl] at h₀
      | true => exact h₀.shared_mono
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (hvs i hi) hT hU hflag
  | mutBorrow heq hα hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .mutBorrow rfl (hatom hT hα) ?_ (IH _ (by omega) hc hT hU hflag)
      rw [Variance.compose_reverse]
      exact IH _ (by omega) hp hT hU hflag
  | shrBorrow heq hα h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl (hatom hT hα) (IH _ (by omega) h₀ hT hU (fun h => by cases h))
  | mutLoan heq hα h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .mutLoan rfl ?_ (IH _ (by omega) h₀ hT hU hflag)
      rw [Variance.compose_reverse]
      exact hatom hT hα
  | resBorrow heq hα hβ hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .resBorrow rfl ?_ (hatom hT hβ) (IH _ (by omega) hp hT hU hflag) ?_
      · rw [Variance.compose_reverse]; exact hatom hT hα
      · rw [Variance.compose_reverse]; exact IH _ (by omega) hf hT hU hflag
  | resLoan heq hα hβ hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .resLoan rfl (hatom hT hα) ?_ (fun hs => ?_) (IH _ (by omega) hc hT hU hflag)
        (IH _ (by omega) hf hT hU hflag)
      · rw [Variance.compose_reverse]; exact hatom hT hβ
      · rw [Variance.compose_reverse]; exact IH _ (by omega) (hp hs) hT hU hflag
  | shrLoanRegular heq hα h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      refine .shrLoanRegular rfl ?_ (IH _ (by omega) h₀ hT hU hflag)
      rw [Variance.compose_reverse]
      exact hatom hT hα
  | shrLoanShared heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .shrLoanShared rfl (IH _ (by omega) h₀ hT hU (fun h => by cases h))
  | box heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl]
      exact .box rfl (IH _ (by omega) h₀ hT hU hflag)
  | @adt _ _ _ _ U V cs ts heq hd hlenα hlenτ hcs hts =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact hatom hT (hcs i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (hts j hj) hT hU hflag
  | @cons _ _ _ _ U n ts ws heq hws =>
      subst heq
      simp only [Value.nodes] at hN
      simp only [Value.substDecl]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact IH ws[k] (by have := Values.nodes_getElem_le ws k hk; omega) (hws k hk) hT hU hflag
  | bot heq => subst heq; simp only [Value.substDecl]; exact .bot rfl
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr hfs hf₀ hcl₀ hC₀ =>
      subst heq
      have hwv : WfVariance D sh q U_d (.fnPtr n C fs f₀) := .fnPtr rfl hfr hfs hf₀ hcl₀ hC₀
      simp only [Value.nodes] at hN
      set U := U_d.extendLfts ext with hUdef
      set A := (U_d.extendArgsOpt βs ext).map LftVar.ofOpt with hAdef
      obtain ⟨γs, hγ⟩ := Fresh.exists (T_d.boundLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl U A υs).allLifetimes ∪ U_d.boundLifetimes ∪
        (Value.fnPtr n C fs f₀).allLifetimes ∪ ext.toFinset) n
      have hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγU : ∀ γ ∈ γs, γ ∉ U_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγE : ∀ γ ∈ γs, γ ∉ ext := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union, List.mem_toFinset]; tauto)
      have hγP : ∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγUx : ∀ γ ∈ γs, γ ∉ U.boundLifetimes := fun γ hb hm =>
        (TypeDecl.mem_boundLifetimes_extendLfts.mp hm).elim (hγU γ hb) (hγE γ hb)
      obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := γs)
        (hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
      obtain ⟨hCv, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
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
      have hopen : ∀ w : Value, (∀ x ∈ w.allLifetimes, x ∈ (Value.fnPtr n C fs f₀).allLifetimes) →
          (w.substDecl U (A.map (·.map (LftVar.shift 0))) (υs.map (Value.shiftLft 0))).openBody
            (γs.map some) =
          (w.openBody (γs.map some)).substDecl (U_d.extendLfts (ext ++ γs))
            ((U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt) υs := by
        intro w hw
        have := Value.substDecl_openLft_extend (T_d := U) (βs := γs) hγUx w 0 A υs
          (fun γ hb hm => hγP γ hb (hw γ hm))
        rw [Value.openBody, this, hargs, hυs0, hUdef, TypeDecl.extendLfts_append]
        rfl
      have hconstr : LftVarConstraint.openBody (γs.map some)
            (U.substConstraints (A.map (·.map (LftVar.shift 0))) C) =
          (U_d.extendLfts (ext ++ γs)).substConstraints
            ((U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt)
            (LftVarConstraint.openBody (γs.map some) C) := by
        have := TypeDecl.substConstraints_openLft_extend (T_d := U) (βs := γs) hγUx 0 A (C := C)
          (fun γ hb hm => hγP γ hb (hCv γ hm))
        rw [LftVarConstraint.openBody, this, hargs, hUdef, TypeDecl.extendLfts_append]
        rfl
      have hfrR : Fresh n γs (T_d.boundLifetimes ∪
          ((Value.fnPtr n C fs f₀).substDecl U A υs).allLifetimes) :=
        hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
      simp only [Value.substDecl] at hfrR ⊢
      refine .fnPtr rfl hfrR (fun k hk => ?_) ?_ ?_ ?_
      · have hk' : k < fs.length := by simpa using hk
        simp only [List.getElem_map]
        rw [hopen _ (hfsv _ (List.getElem_mem hk')), Variance.compose_reverse]
        exact IH _ (by
            rw [Value.nodes_openBody]
            have := Values.nodes_getElem_le fs k hk'
            omega) (hfs' k hk') hT' hU' hflag
      · rw [hopen _ hf₀v]
        exact IH _ (by rw [Value.nodes_openBody]; omega) hf₀' hT' hU' hflag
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
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    WfVariance D false .covariant U_d τ := by
  refine (hD.1 U U_d hd).2.2.1 (U_d.ctor n) ?_ τ hτ
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

theorem DeclCtx.WellFormed.lookup_nodup (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) :
    (U_d.lifetimes.map LftBinder.name).Nodup ∧
      (U_d.typeVars.map TyVarBinder.name).Nodup :=
  ⟨(hD.1 U U_d hd).1.2.2.2.1, (hD.1 U U_d hd).1.2.2.2.2.1⟩

/-- The declared field types of any constructor index contain no empty lifetime. -/
theorem DeclCtx.WellFormed.ctor_noEmptyLifetime (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) : τ.noEmptyLifetime := by
  have hC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  exact (hD.consistent hd).2.1 _ hC τ hτ




/-- The well-formed callability conditions (i′) at the declared field types of any
    constructor index. -/
theorem DeclCtx.WellFormed.ctor_outermostCS (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.OutermostCS D U_d.tyVarCtx :=
  hD.fieldOutermostCS hd (by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn) hτ

/-- The instantiated field types of an ADT occurring in a `WfDeclTy` type are
    `WfDeclTy` (`WfVariance.substDecl_comp`), at any flag `sh` reachable from the
    flag `shared` of the ADT. -/
private theorem WfDeclTy.fieldType_aux (hD : D.WellFormed) {shared sh : Bool} {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D shared p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) (hflag : sh = false → shared = false)
    (hvar : ∀ g ∈ (U_d.ctor n).fields, WfVariance D sh .covariant U_d g) :
    WfDeclTy D sh p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  obtain ⟨hlα, hcl, hlτ, hυ⟩ := WfVariance.adt_inv hd hadt.variance
  have hwadt := Value.WellFormed.adt_iff.mp hadt.wf
  have hυc : ∀ v ∈ υs, v.Closed := fun v hv => (hwadt.2.1 v hv).closed
  have hk' : k < (U_d.ctor n).fields.length := by simpa [TypeDecl.fieldTypes] using hk
  have hg := hvar _ (List.getElem_mem hk')
  have hne := hadt.noEmpty
  simp only [Value.noEmptyLifetime] at hne
  refine ⟨?_, TypeDecl.fieldTypes_wellFormed hD hd hadt.wf k hk,
    TypeDecl.fieldTypes_noEmptyLifetime hD hd hlα.symm ?_ hne.2 (List.getElem_mem hk), ?_, ?_⟩
  · have hres := WfVariance.substDecl_comp hnd hndt hlα hcl hlτ hυ hυc _ _
      (Nat.lt_succ_self _) hg (ext := []) (by simp) (by simp) hflag
    rw [TypeDecl.extendLfts_nil, TypeDecl.extendArgsOpt_nil hlα, Variance.compose_covariant]
      at hres
    simpa [TypeDecl.fieldTypes] using hres
  · intro β hβ hnone
    exact hne.1 _ (List.mem_map_of_mem hβ) (by rw [hnone]; rfl)
  · intro a ha
    by_contra hnot
    have hsub : ∀ x ∈ (Value.adt U (βs.map LftVar.ofOpt) υs).allLifetimes,
        x ∈ T_d.boundLifetimes := hadt.lftScoped
    refine Value.not_mem_allLifetimes_substDecl (T_d := U_d) (αs := βs.map LftVar.ofOpt)
      (τs := υs) (b := a) ((U_d.ctor n).fields[k]) ?_ ?_ (by simpa [TypeDecl.fieldTypes] using ha)
    · intro α hα hmem
      exact hnot (hsub a (by
        simp only [Value.allLifetimes, Finset.mem_union]
        left
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
          ⟨α, hα, by simpa [LftVar.freeLifetimes] using hmem⟩)))
    · intro v hv hmem
      exact hnot (hsub a (by
        simp only [Value.allLifetimes, Finset.mem_union]
        right
        exact Values.mem_foldl_allLifetimes hv hmem))
  · simp only [TypeDecl.fieldTypes, List.getElem_map]
    exact Value.OutermostCS.substDecl βs hυc
      (VarCallableHyp.of_positional hndt (le_of_eq hlτ.symm)
        (fun j hj hc => hadt.outerCS.adt hd hj hc))
      (fun v hv => hadt.outerCS.child hv) _ _ (Nat.lt_succ_self _)
      (hD.ctor_outermostCS hd n (List.getElem_mem hk'))

/-- The bundled companion of `WfVariance.fieldType_wf`: an instantiated field
    type is well formed at `T_d`'s binders because the ADT it comes from is. -/
theorem WfDeclTy.fieldType (hD : D.WellFormed) {shared : Bool} {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D shared p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTy D true p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  WfDeclTy.fieldType_aux hD hd hadt hk (sh := true) (fun h => by cases h)
    (fun _ hg => (hD.ctor_wfVariance hd n hg).shared_mono)
/-- The lifetimes of the declared field types are binders of the declaration. -/
theorem DeclCtx.WellFormed.ctor_lftScoped (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    ∀ a ∈ τ.allLifetimes, a ∈ U_d.boundLifetimes :=
  fun _ ha => ((hD.consistent hd).1 _ (by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn) τ hτ).1 ha

/-- Every declared field type of every constructor is a `WfDeclTy` of its own
    declaration, at covariant polarity and `shared = true`. -/
theorem DeclCtx.WellFormed.ctor_wfDeclTy (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    WfDeclTy D true .covariant U_d τ :=
  ⟨(hD.ctor_wfVariance hd n hτ).shared_mono, hD.ctor_wellFormed hd n hτ,
    hD.ctor_noEmptyLifetime hd n hτ, hD.ctor_lftScoped hd n hτ, hD.ctor_outermostCS hd n hτ⟩

/-- The `shared = false` companion of `WfDeclTy.fieldType`. -/
theorem WfDeclTy.fieldType_false (hD : D.WellFormed) {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D false p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTy D false p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  WfDeclTy.fieldType_aux hD hd hadt hk (sh := false) (fun _ => rfl)
    (fun _ hg => hD.ctor_wfVariance hd n hg)
/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
theorem SubstHdr.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- The list of shapes is determined by any list of variance-indexed
    comparisons: each `SharedSubtypeV` implies `Compat`, hence equal shapes. -/
theorem SharedSubtypeV.map_shape {Γ : LftCtx} {ps : Nat → Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), SharedSubtypeV D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toShape

/-- **Building a `SubstHdr` from the *positional* premises of `SharedSubtype-Adt`.**

The subtyping rules compare the argument lists positionally, while `SubstHdr`
reads them by binder name; `TypeDecl.lftArg_bridge` and `TypeDecl.tyArg_getElem`
mediate. A binder whose position is out of range of the supplied arguments
receives `.var` on both sides, where all four transports are the identity. -/
theorem SubstHdr.ofPositional {Γ : LftCtx} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' w τs[j] → SharedSubtype D Δ Γ' w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' w (τs'[j]'(by omega)) → SharedSubtype D Δ Γ' w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w → SharedSubtype D Δ Γ' τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' τs[j] w → SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w)
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ (τs'[j]'(by omega)).Callable D Δ)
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
  refine ⟨SubstWfOkC.of_positional hndt hwf hlenτ hcall hargs hargs', TypeDecl.lftArg_bridge hndl hlenα hα,
    ?_, ?_, ?_, ?_⟩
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

/-- **The `f = .var a` case of `substDeclTrans`.**  It needs no recursion at all:
    the composed header hypotheses are exactly the four statements, and the
    `WfVariance-Var` premise `p ≤ variance` upgrades the polarity side condition
    to the declared variance the header is stated at. -/
private theorem SubstHdr.varTrans {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D true p T_d (.var a))
    {v w : Value} (d : SharedSubtype D Δ Γ' v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       SharedSubtype D Δ Γ' v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       SharedSubtype D Δ Γ' v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       SharedSubtype D Δ Γ' ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       SharedSubtype D Δ Γ' ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyD T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyD, hname]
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
theorem SharedSubtype.substDeclTrans [CoreRD D] (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (d : SharedSubtype D Δ Γ₀ v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D true p T_d f →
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
    exact SharedSubtype.transRule d (ht.of_le hp).out_cov
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule d (ht.of_le hp).out_contra
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule (ht.of_le hp).out_cov d
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule (ht.of_le hp).out_contra d

end BorrowCheck.BC

end
