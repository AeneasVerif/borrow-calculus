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

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

private theorem WfVarLft.of_le {T_d : TypeDecl} {ℓ : LftVar} {p q : Variance}
    (h : WfVarLft T_d ℓ q) (hpq : p ≤ q) : WfVarLft T_d ℓ p := by
  rcases h with hb | ⟨i, hi, hname, hle⟩
  · exact .inl hb
  · exact .inr ⟨i, hi, hname, Variance.le_trans hpq hle⟩

/-- A locally closed lifetime accepted by `wf_var_lft` is a binder of `T_d`. -/
theorem WfVarLft.free_of_LC {T_d : TypeDecl} {ℓ : LftVar} {q : Variance}
    (h : WfVarLft T_d ℓ q) (hlc : LftVar.LC [] (some ℓ)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      ℓ = (T_d.lifetimes[i]).name ∧ q ≤ (T_d.lifetimes[i]).variance := by
  rcases h with ⟨d, i, rfl⟩ | ⟨i, hi, hname, hle⟩
  · simp [LftVar.LC] at hlc
  · exact ⟨i, hi, hname.symm, hle⟩

/-- **`WfVariance` is antitone in the polarity.**  Every side condition has the
    shape `<polarity expression> ≤ <declared variance>`, and each polarity
    expression is monotone, so weakening the polarity only weakens the demands. -/
private theorem WfVariance.of_le {shared : Bool} {T_d : TypeDecl} {q : Variance} :
    ∀ {τ : Value}, WfVariance D shared q T_d τ →
      ∀ {p : Variance}, p ≤ q → WfVariance D shared p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact fun _ => .lit heq
  | var hi heq hname hle => exact fun hpq => .var hi heq hname (Variance.le_trans hpq hle)
  | tuple heq _ ih => exact fun hpq => .tuple heq (fun i hi => ih i hi hpq)
  | mutBorrow heq hℓ _ _ ihp ihc =>
      exact fun hpq => .mutBorrow heq (hℓ.of_le hpq)
        (ihp (Variance.reverse_le_reverse hpq)) (ihc hpq)
  | shrBorrow heq hℓ _ ih =>
      exact fun hpq => .shrBorrow heq (hℓ.of_le hpq) (ih hpq)
  | mutLoan heq hℓ _ ih =>
      exact fun hpq => .mutLoan heq (hℓ.of_le (Variance.reverse_le_reverse hpq)) (ih hpq)
  | resLoan heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      exact fun hpq => .resLoan heq (hℓ.of_le hpq)
        (hℓ'.of_le (Variance.reverse_le_reverse hpq))
        (fun hs => ihp hs (Variance.reverse_le_reverse hpq)) (ihc hpq) (ihf hpq)
  | resBorrow heq hℓ hℓ' _ _ ihp ihf =>
      exact fun hpq => .resBorrow heq
        (hℓ.of_le (Variance.reverse_le_reverse hpq))
        (hℓ'.of_le hpq) (ihp hpq)
        (ihf (Variance.reverse_le_reverse hpq))
  | shrLoanRegular heq hℓ _ ih =>
      exact fun hpq => .shrLoanRegular heq
        (hℓ.of_le (Variance.reverse_le_reverse hpq)) (ih hpq)
  | shrLoanShared heq _ ih => exact fun hpq => .shrLoanShared heq (ih hpq)
  | box heq _ ih => exact fun hpq => .box heq (ih hpq)
  | adt heq hd hlenα hl hlenτ _ ih =>
      refine fun hpq => .adt heq hd hlenα (fun i hi => ?_) hlenτ
        (fun j hj => ih j hj (Variance.compose_le_compose hpq _))
      obtain ⟨ℓ, hℓs, hℓ⟩ := hl i hi
      exact ⟨ℓ, hℓs, hℓ.of_le (Variance.compose_le_compose hpq _)⟩
  | cons heq _ ihw =>
      exact fun hpq => .cons heq (fun k hk => ihw k hk hpq)
  | fnPtr heq _ _ hC ihs ih =>
      exact fun hpq => .fnPtr heq (fun k hk => ihs k hk (Variance.reverse_le_reverse hpq))
        (ih hpq) (fun c hc ℓ ℓ' hs hl =>
          ⟨(hC c hc ℓ ℓ' hs hl).1.of_le (Variance.reverse_le_reverse hpq),
            (hC c hc ℓ ℓ' hs hl).2.of_le hpq⟩)
  | bot heq => exact fun _ => .bot heq

/-- **`WfVariance` is monotone in the `shared` flag.**  Only the two shared-loan
    rules are flag-sensitive: a `false` derivation ending in
    `WfVariance-SharedLoan-Regular` is reproduced at `true` by
    `WfVariance-SharedLoan-Shared`, whose lifetime premise is simply absent. -/
private theorem WfVariance.shared_mono {T_d : TypeDecl} {p : Variance} {sh : Bool} :
    ∀ {τ : Value}, WfVariance D sh p T_d τ → WfVariance D true p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact .lit heq
  | var hi heq hname hle => exact .var hi heq hname hle
  | tuple heq _ ih => exact .tuple heq ih
  | mutBorrow heq hℓ _ _ ihp ihc =>
      exact .mutBorrow heq hℓ ihp ihc
  | shrBorrow heq hℓ _ ih => exact .shrBorrow heq hℓ ih
  | mutLoan heq hℓ _ ih => exact .mutLoan heq hℓ ih
  | resLoan heq hℓ hℓ' _ _ _ _ ihc ihf =>
      exact .resLoan heq hℓ hℓ'
        (fun hs => Bool.noConfusion hs) ihc ihf
  | resBorrow heq hℓ hℓ' _ _ ihp ihf =>
      exact .resBorrow heq hℓ hℓ' ihp ihf
  | shrLoanRegular heq _ _ ih => exact .shrLoanShared heq ih
  | shrLoanShared heq _ ih => exact .shrLoanShared heq ih
  | box heq _ ih => exact .box heq ih
  | adt heq hd hlenα hl hlenτ _ ih => exact .adt heq hd hlenα hl hlenτ ih
  | cons heq _ ihw => exact .cons heq ihw
  | fnPtr heq _ _ hC ihs ih => exact .fnPtr heq ihs ih hC
  | bot heq => exact .bot heq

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
    {βs : List (Option LftVar)} {υs : List Value}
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
  exact Value.noEmptyLifetime_substDecl hlen hβ hυ
    ((hD.1 U U_d hd).1.2.1 _ hctor g hg)
    (fun a ha => ((hD.1 U U_d hd).1.1 _ hctor g hg).1 ha)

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
  wf : f.WellFormed D T_d.boundTyVarCtx
  /-- no empty lifetime occurs in the type (`TypeDecl.Consistent`) -/
  noEmpty : f.noEmptyLifetime

theorem WfDeclTy.arity {shared p} {T_d : TypeDecl} {f : Value}
    (h : WfDeclTy D shared p T_d f) : f.ArityOk D :=
  Value.WellFormed.arityOk h.wf

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, with the type-argument premises already composed and Γ-generalized. -/
structure SubstHdr (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option LftVar)) (τs τs' : List Value) : Prop where
  wf : SubstWfOk D T_d Δ τs τs'
  /-- the lifetime arguments of one side are locally closed (`SubstArgsLC`) -/
  lc : SubstArgsLC αs αs'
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.wf.shape

/-- **Two instantiations of the same declared type are compatible.**  This is the
    `Compat` companion of `SubstHdr.shape`: since the `Compat` rules compare a
    constructor application against the field types its declaration prescribes,
    shape equality alone does not suffice — well-formedness of the declared
    type supplies the missing premises. -/
theorem SubstHdr.compat {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d αs τs) (g.substDecl T_d αs' τs') :=
  Value.compat_substDecl hdr.wf hg (Value.WellFormed.arityOk hg)

/-- Either instantiation of a well-formed declared type is recursively well
    formed in the ambient context. -/
theorem SubstHdr.wfInst {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {g : Value} (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs τs).WellFormedRec D Δ :=
  Value.WellFormedRec.substDecl hdr.wf.decls g αs τs hdr.wf.len hdr.wf.args hg.2
    (Value.WellFormed.arityOk hg)

/-- `SubstHdr.wfInst` for the second instantiation. -/
theorem SubstHdr.wfInst' {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {g : Value} (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs' τs').WellFormedRec D Δ :=
  Value.WellFormedRec.substDecl hdr.wf.decls g αs' τs' hdr.wf.len' hdr.wf.args' hg.2
    (Value.WellFormed.arityOk hg)

/-- The header's variance transport itself: the two instantiations of any
    well-varianced declared type are related at the polarity `p`. -/
theorem SubstHdr.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D true p T_d f) :
    SharedSubtypeV D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.variance.substDeclShared hdr.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    hdr.wf hdr.lc hf.wf hf.arity hf.noEmpty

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
    {α : Option LftVar} {gp gc : Value}
    (h : WfVariance D shared p T_d (.mutBorrow α gp gc)) :
    ∃ ℓ, α = some ℓ ∧ WfVarLft T_d ℓ p ∧ WfVariance D shared p T_d gc := by
  cases h with
  | mutBorrow heq hℓ _ h =>
      injection heq with hα hp hc
      exact ⟨_, hα, hℓ, hc ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.shrBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfVariance D shared p T_d (.shrBorrow α g)) :
    ∃ ℓ, α = some ℓ ∧ WfVarLft T_d ℓ p ∧ WfVariance D true p T_d g := by
  cases h with
  | shrBorrow heq hℓ h =>
      injection heq with hα hg
      exact ⟨_, hα, hℓ, hg ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutLoan_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfVariance D shared p T_d (.mutLoan α g)) :
    ∃ ℓ, α = some ℓ ∧ WfVarLft T_d ℓ p.reverse ∧ WfVariance D shared p T_d g := by
  cases h with
  | mutLoan heq hℓ h =>
      injection heq with hα hg
      exact ⟨_, hα, hℓ, hg ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = true` a shared loan carries no lifetime condition at all. -/
private theorem WfVariance.shrLoan_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfVariance D true p T_d (.shrLoan α g)) : WfVariance D true p T_d g := by
  cases h with
  | shrLoanShared heq h => injection heq with _ hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

/-- The promise type of a mutable borrow is checked at the reversed polarity.
    `mutBorrow_inv` drops that premise; `Subtype-MutableBorrow` and
    `SharedSubtype-MutableBorrow` have a real contravariant premise and need it. -/
private theorem WfVariance.mutBorrow_inv_promise {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Value}
    (h : WfVariance D shared p T_d (.mutBorrow α gp gc)) :
    WfVariance D shared p.reverse T_d gp := by
  cases h with
  | mutBorrow heq _ hprom _ =>
      injection heq with _ hp _
      exact hp ▸ hprom
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = false` a shared loan carries the same lifetime condition as a
    mutable loan. -/
private theorem WfVariance.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfVariance D false p T_d (.shrLoan α g)) :
    ∃ ℓ, α = some ℓ ∧ WfVarLft T_d ℓ p.reverse ∧ WfVariance D false p T_d g := by
  cases h with
  | shrLoanRegular heq hℓ h =>
      injection heq with hα hg
      exact ⟨_, hα, hℓ, hg ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.adt_inv {shared p} {T_d : TypeDecl} {U : String}
    {U_d : TypeDecl}
    {cs : List (Option LftVar)} {gs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (h : WfVariance D shared p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length),
        ∃ ℓ, cs[i] = some ℓ ∧ WfVarLft T_d ℓ (p.compose (U_d.lftVariance i))) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfVariance D shared (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  cases h with
  | adt heq hd' hlα hl hlτ hg =>
      injection heq with hU hcs hgs
      subst hU; subst hcs; subst hgs
      have heq := hd.unique hd'
      subst U_d
      exact ⟨hlα, hl, hlτ, hg⟩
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
  ⟨h.variance.box_inv, Value.WellFormed.box_iff.mp h.wf, (by
      have hne := h.noEmpty
      simp only [Value.noEmptyLifetime] at hne
      exact hne)⟩

theorem WfDeclTy.tuple_inv {shared p} {T_d : TypeDecl} {gs : List Value}
    (h : WfDeclTy D shared p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTy D shared p T_d gs[i] := fun i hi =>
  ⟨h.variance.tuple_inv i hi,
    Value.WellFormed.tuple_iff.mp h.wf gs[i] (List.getElem_mem hi),
    (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne gs[i] (List.getElem_mem hi))⟩

/-- The promise side of a mutable borrow is well formed. -/
private theorem WfDeclTy.promise_wf {shared p} {T_d : TypeDecl} {α : Option LftVar}
    {gp gc : Value} (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    gp.WellFormed D T_d.boundTyVarCtx :=
  (Value.WellFormed.mutBorrow_iff.mp h.wf).2.1

theorem WfDeclTy.mutBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D shared p T_d gc := by
  obtain ⟨ℓ, rfl, hℓ, hg⟩ := h.variance.mutBorrow_inv
  have hw := Value.WellFormed.mutBorrow_iff.mp h.wf
  obtain ⟨i, hi, rfl, hle⟩ := hℓ.free_of_LC hw.2.2.2
  exact ⟨i, hi, rfl, hle, ⟨hg, hw.2.2.1, (by
      have hne := h.noEmpty
      simp only [Value.noEmptyLifetime] at hne
      exact hne.2.2)⟩⟩

theorem WfDeclTy.shrBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfDeclTy D shared p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D true p T_d g := by
  obtain ⟨ℓ, rfl, hℓ, hg⟩ := h.variance.shrBorrow_inv
  have hw := Value.WellFormed.shrBorrow_iff.mp h.wf
  obtain ⟨i, hi, rfl, hle⟩ := hℓ.free_of_LC hw.2
  exact ⟨i, hi, rfl, hle, ⟨hg, hw.1, (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2)⟩⟩

theorem WfDeclTy.mutLoan_inv {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfDeclTy D shared p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D shared p T_d g := by
  obtain ⟨ℓ, rfl, hℓ, hg⟩ := h.variance.mutLoan_inv
  have hw := Value.WellFormed.mutLoan_iff.mp h.wf
  obtain ⟨i, hi, rfl, hle⟩ := hℓ.free_of_LC hw.2
  exact ⟨i, hi, rfl, hle, ⟨hg, hw.1, (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2)⟩⟩

theorem WfDeclTy.shrLoan_inv {p} {T_d : TypeDecl} {α : Option LftVar} {g : Value}
    (h : WfDeclTy D true p T_d (.shrLoan α g)) : WfDeclTy D true p T_d g :=
  ⟨h.variance.shrLoan_inv, (Value.WellFormed.shrLoan_iff.mp h.wf).1,
    (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2)⟩

theorem WfDeclTy.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option LftVar} {g : Value}
    (h : WfDeclTy D false p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D false p T_d g := by
  obtain ⟨ℓ, rfl, hℓ, hg⟩ := h.variance.shrLoanRegular_inv
  have hw := Value.WellFormed.shrLoan_iff.mp h.wf
  obtain ⟨i, hi, rfl, hle⟩ := hℓ.free_of_LC hw.2
  exact ⟨i, hi, rfl, hle, ⟨hg, hw.1, (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2)⟩⟩

theorem WfDeclTy.mutBorrow_inv_promise {shared p} {T_d : TypeDecl}
    {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    WfDeclTy D shared p.reverse T_d gp :=
  ⟨h.variance.mutBorrow_inv_promise, h.promise_wf, (by
      have hne := h.noEmpty
      simp only [Value.noEmptyLifetime] at hne
      exact hne.2.1)⟩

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
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.variance.adt_inv hd
  have hw := Value.WellFormed.adt_iff.mp h.wf
  refine ⟨hlα, fun i hi => ?_, hlτ, fun j hj =>
    ⟨hgl j hj, hw.2.1 gs[j] (List.getElem_mem hj), (by
        have hne := h.noEmpty
        simp only [Value.noEmptyLifetime] at hne
        exact hne.2 gs[j] (List.getElem_mem hj))⟩⟩
  obtain ⟨ℓ, hcs, hℓ⟩ := hcl i hi
  obtain ⟨l, hl, rfl, hle⟩ := hℓ.free_of_LC (hcs ▸ hw.2.2 _ (List.getElem_mem hi))
  exact ⟨l, hl, hcs, hle⟩

theorem WfDeclTy.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Value}
    (h : WfDeclTy D shared p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormed D T_d.boundTyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTy D shared p T_d ws[k] := by
  obtain ⟨hargs, -, hυ⟩ := Value.WellFormed.cons_iff.mp h.wf
  exact ⟨hargs, fun k hk => ⟨h.variance.cons_inv k hk, hυ ws[k] (List.getElem_mem hk),
    (by have hne := h.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2 ws[k] (List.getElem_mem hk))⟩⟩

/-- The `shared = true` weakening, lifted to the bundle. -/
theorem WfDeclTy.shared_mono {shared p} {T_d : TypeDecl} {f : Value}
    (h : WfDeclTy D shared p T_d f) : WfDeclTy D true p T_d f :=
  ⟨h.variance.shared_mono, h.wf, h.noEmpty⟩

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

private theorem WfVarLft.shift {T_d : TypeDecl} {ℓ : LftVar} {q : Variance}
    (h : WfVarLft T_d ℓ q) (c : Nat) : WfVarLft T_d (ℓ.shift c) q := by
  rcases h with ⟨d, i, rfl⟩ | ⟨i, hi, hname, hle⟩
  · simp only [LftVar.shift]
    split
    · exact .inl ⟨_, _, rfl⟩
    · exact .inl ⟨_, _, rfl⟩
  · subst hname
    exact .inr ⟨i, hi, rfl, hle⟩

/-- Shifting the bound lifetimes preserves well-formed variance: bound lifetimes
    stay bound and the binders of `T_d` are unchanged. -/
private theorem WfVariance.shiftLft {sh : Bool} {p : Variance} {T_d : TypeDecl}
    {τ : Value} (h : WfVariance D sh p T_d τ) :
    ∀ c, WfVariance D sh p T_d (τ.shiftLft c) := by
  induction h with
  | lit heq =>
      intro c; subst heq; simp only [Value.shiftLft]; exact .lit rfl
  | var hi heq hname hle =>
      intro c; subst heq; simp only [Value.shiftLft]; exact .var hi rfl hname hle
  | @tuple _ _ _ _ τs heq _ ih =>
      intro c; subst heq; simp only [Value.shiftLft]
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hi' c
  | mutBorrow heq hℓ _ _ ihp ihc =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .mutBorrow rfl (hℓ.shift c) (ihp c) (ihc c)
  | shrBorrow heq hℓ _ ih =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .shrBorrow rfl (hℓ.shift c) (ih c)
  | mutLoan heq hℓ _ ih =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .mutLoan rfl (hℓ.shift c) (ih c)
  | resBorrow heq hℓ hℓ' _ _ ihp ihf =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .resBorrow rfl (hℓ.shift c) (hℓ'.shift c) (ihp c) (ihf c)
  | resLoan heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .resLoan rfl (hℓ.shift c) (hℓ'.shift c) (fun hs => ihp hs c) (ihc c) (ihf c)
  | shrLoanRegular heq hℓ _ ih =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .shrLoanRegular rfl (hℓ.shift c) (ih c)
  | shrLoanShared heq _ ih =>
      intro c; subst heq; simp only [Value.shiftLft, Option.map_some]
      exact .shrLoanShared rfl (ih c)
  | box heq _ ih =>
      intro c; subst heq; simp only [Value.shiftLft]; exact .box rfl (ih c)
  | @adt _ _ _ _ _ _ cs τs heq hd hlenα hl hlenτ _ ih =>
      intro c; subst heq; simp only [Value.shiftLft]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα) (fun i hi => ?_)
        (by simpa only [List.length_map] using hlenτ) (fun j hj => ?_)
      · have hi' : i < cs.length := by simpa only [List.length_map] using hi
        obtain ⟨ℓ, hcs, hℓ⟩ := hl i hi'
        exact ⟨ℓ.shift c, by simp only [List.getElem_map, hcs, Option.map_some],
          hℓ.shift c⟩
      · have hj' : j < τs.length := by simpa only [List.length_map] using hj
        simpa only [List.getElem_map] using ih j hj' c
  | @cons _ _ _ _ _ _ _ υs heq _ ihw =>
      intro c; subst heq; simp only [Value.shiftLft]
      refine .cons rfl (fun k hk => ?_)
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using ihw k hk' c
  | @fnPtr _ _ _ _ _ _ τs _ heq _ _ hC ihs ih =>
      intro c; subst heq; simp only [Value.shiftLft]
      refine .fnPtr rfl (fun k hk => ?_) (ih (c + 1)) (fun γ hγ ℓ ℓ' hs hl => ?_)
      · have hk' : k < τs.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_map] using ihs k hk' (c + 1)
      · simp only [LftVarConstraint.shift, List.mem_map] at hγ
        obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
        simp only [Option.map_eq_some_iff] at hs hl
        obtain ⟨ℓ₀, hs₀, rfl⟩ := hs
        obtain ⟨ℓ₀', hl₀, rfl⟩ := hl
        exact ⟨(hC γ₀ hγ₀ ℓ₀ ℓ₀' hs₀ hl₀).1.shift (c + 1),
          (hC γ₀ hγ₀ ℓ₀ ℓ₀' hs₀ hl₀).2.shift (c + 1)⟩
  | bot heq =>
      intro c; subst heq; simp only [Value.shiftLft]; exact .bot rfl

/-- Instantiating a lifetime of `U_d` accepted by `wf_var_lft` with arguments
    accepted by `wf_var_lft` for `T_d` gives a lifetime accepted for `T_d`. -/
private theorem WfVarLft.substDecl {T_d U_d : TypeDecl} {p q : Variance}
    {βs : List (Option LftVar)} {ℓ : LftVar}
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hlα : βs.length = U_d.lifetimes.length)
    (hcl : ∀ i (hi : i < βs.length),
      ∃ ℓ, βs[i] = some ℓ ∧ WfVarLft T_d ℓ (p.compose (U_d.lftVariance i)))
    (h : WfVarLft U_d ℓ q) :
    ∃ ℓ', U_d.substLftVar βs (some ℓ) = some ℓ' ∧ WfVarLft T_d ℓ' (p.compose q) := by
  rcases h with ⟨d, i, rfl⟩ | ⟨i, hi, hname, hle⟩
  · exact ⟨_, rfl, .inl ⟨d, i, rfl⟩⟩
  · subst hname
    have hiβ : i < βs.length := by omega
    obtain ⟨ℓ', hβ, hℓ'⟩ := hcl i hiβ
    refine ⟨ℓ', ?_, hℓ'.of_le (Variance.compose_le_compose_right ?_ p)⟩
    · simp only [TypeDecl.substLftVar, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
    · rw [TypeDecl.lftVariance_getElem hi]
      exact hle

/-- **Variance composition.**  A declared type of `U` that is well-varianced for
    `U`'s own binders becomes well-varianced for `T_d`'s binders once `U`'s binders
    are instantiated by arguments that are themselves well-varianced for `T_d`,
    at the same `shared` flag under the side conditions `SubstFlagCond`.

    Together with `TypeDecl.fieldTypes_substDecl`, this transports variance
    into instantiated field types when an explicit folded-ADT variance
    derivation is available. -/
private theorem WfVariance.substDecl_flag_aux {T_d U_d : TypeDecl} {p : Variance}
    {sh₀ : Bool}
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup) :
    ∀ {sh : Bool} {q : Variance} {g : Value}, WfVariance D sh q U_d g →
      ∀ {βs : List (Option LftVar)} {υs : List Value},
      βs.length = U_d.lifetimes.length →
      (∀ i (hi : i < βs.length),
        ∃ ℓ, βs[i] = some ℓ ∧ WfVarLft T_d ℓ (p.compose (U_d.lftVariance i))) →
      υs.length = U_d.typeVars.length →
      (∀ j (hj : j < υs.length),
        WfVariance D sh₀ (p.compose (U_d.tyVarVariance j)) T_d υs[j]) →
      (∀ a ∈ g.allLifetimes, a ∈ U_d.boundLifetimes) →
      SubstFlagCond U_d sh₀ sh g →
      WfVariance D sh (p.compose q) T_d (g.substDecl U_d βs υs) := by
  intro sh q g h
  induction h with
  | resLoan heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
      obtain ⟨ℓ₂, h₂, hw₂⟩ := hℓ'.substDecl hnd hlα hcl
      simp only [Value.substDecl, h₁, h₂]
      refine .resLoan rfl hw₁ (by rw [Variance.compose_reverse]; exact hw₂) ?_ ?_ ?_
      · intro hs
        rw [Variance.compose_reverse]
        exact ihp hs hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
          (hc.child (fun x hm => by simp [Value.tyvars, hm]))
      · exact ihc hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
          (hc.child (fun x hm => by simp [Value.tyvars, hm]))
      · exact ihf hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
          (hc.child (fun x hm => by simp [Value.tyvars, hm]))
  | resBorrow heq hℓ hℓ' _ _ ihp ihf =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
      obtain ⟨ℓ₂, h₂, hw₂⟩ := hℓ'.substDecl hnd hlα hcl
      simp only [Value.substDecl, h₁, h₂]
      refine .resBorrow rfl (by rw [Variance.compose_reverse]; exact hw₁) hw₂ ?_ ?_
      · exact ihp hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
          (hc.child (fun x hm => by simp [Value.tyvars, hm]))
      · rw [Variance.compose_reverse]
        exact ihf hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
          (hc.child (fun x hm => by simp [Value.tyvars, hm]))
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact .lit rfl
  | @var sh _ _ _ _ i hi heq hname hle =>
      subst heq; subst hname
      intro βs υs _ _ hlτ hgl _ hc
      have hiυ : i < υs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg_getElem hndt hi,
        List.getElem?_eq_getElem hiυ, Option.getD_some]
      have harg := (hgl i hiυ).of_le (Variance.compose_le_compose_right (by
        rw [TypeDecl.tyVarVariance_getElem hi]
        exact hle) p)
      cases sh with
      | true => exact harg.shared_mono
      | false =>
          rw [hc rfl i hi (by simp [Value.tyvars])] at harg
          exact harg
  | @tuple _ _ _ _ τs heq _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      simp only [Value.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hi' hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Values.mem_foldl_allLifetimes (List.getElem_mem hi') ha))
          (hc.child (Value.tyvars_tuple_sub (List.getElem_mem hi')))
  | mutBorrow heq hℓ _ _ ihp ihc =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
      simp only [Value.substDecl, h₁]
      refine .mutBorrow rfl hw₁
        (by
          rw [Variance.compose_reverse]
          exact ihp hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
            simpa only [Value.allLifetimes] using
              Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
            (hc.child (fun x hm => by simp [Value.tyvars, hm])))
        (ihc hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha))
          (hc.child (fun x hm => by simp [Value.tyvars, hm])))
  | shrBorrow heq hℓ _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb _
      obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
      simp only [Value.substDecl, h₁]
      exact .shrBorrow rfl hw₁
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha))
          SubstFlagCond.ofTrue)
  | mutLoan heq hℓ _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
      simp only [Value.substDecl, h₁]
      exact .mutLoan rfl (by rw [Variance.compose_reverse]; exact hw₁)
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha))
          (hc.child (fun x hm => by simpa [Value.tyvars] using hm)))
  | shrLoanRegular heq hℓ _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
      simp only [Value.substDecl, h₁]
      exact .shrLoanRegular rfl (by rw [Variance.compose_reverse]; exact hw₁)
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha))
          (hc.child (fun x hm => by simpa [Value.tyvars] using hm)))
  | @shrLoanShared _ Ud _ ℓ τ₀ heq _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      /- `WfVariance-SharedLoan-Shared` puts no condition on the loan's lifetime,
         so its boundedness has to come from the hypothesis: without it the
         substituted lifetime could be `∅`, for which the rule does not apply. -/
      have hsome : ∃ ℓ', Ud.substLftVar βs (some ℓ) = some ℓ' := by
        rcases ℓ with α | b
        · have hα := hb α (by simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?])
          obtain ⟨i, hi, hname⟩ := TypeDecl.exists_binder_of_mem_boundLifetimes hα
          subst hname
          have hiβ : i < βs.length := by omega
          obtain ⟨ℓ', hβ, -⟩ := hcl i hiβ
          exact ⟨ℓ', by simp only [TypeDecl.substLftVar, TypeDecl.lftArg_getElem hnd hi,
            List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]⟩
        · exact ⟨_, rfl⟩
      obtain ⟨ℓ', hℓ'⟩ := hsome
      simp only [Value.substDecl, hℓ']
      exact .shrLoanShared rfl
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha))
          (hc.child (fun x hm => by simpa [Value.tyvars] using hm)))
  | box heq _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      simp only [Value.substDecl]
      exact .box rfl (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
        simpa only [Value.allLifetimes] using ha))
        (hc.child (fun x hm => by simpa [Value.tyvars] using hm)))
  | @adt sh _ Ud _ U' U'_d cs gs heq hd' hlenα hl hlenτ _ ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      simp only [Value.substDecl]
      refine .adt rfl hd' (by simpa only [List.length_map] using hlenα) ?_
        (by simpa only [List.length_map] using hlenτ) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨ℓ, hcs, hℓ⟩ := hl i hi
        obtain ⟨ℓ₁, h₁, hw₁⟩ := hℓ.substDecl hnd hlα hcl
        refine ⟨ℓ₁, by rw [List.getElem_map, hcs, h₁], ?_⟩
        rw [Variance.compose_assoc]
        exact hw₁
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        have hcj : SubstFlagCond Ud sh₀ sh gs[j] :=
          hc.child (Value.tyvars_adt_sub (List.getElem_mem hj))
        exact ih j hj hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_right _ (Values.mem_foldl_allLifetimes
              (List.getElem_mem hj) ha))) hcj
  | @cons _ _ _ _ _ _ _ υs' heq _ ihw =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      simp only [Value.substDecl]
      refine .cons rfl (fun k hk => ?_)
      have hk' : k < υs'.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using
        ihw k hk' hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_right _ (Values.mem_foldl_allLifetimes
              (List.getElem_mem hk') ha)))
          (hc.child (Value.tyvars_cons_sub (List.getElem_mem hk')))
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact .bot rfl
  | @fnPtr _ _ Ud _ _ _ gs g₀ heq _ _ hC ihs ih =>
      subst heq
      intro βs υs hlα hcl hlτ hgl hb hc
      /- Under the binder, the arguments are shifted: shifting keeps bound
         lifetimes bound and binders of `T_d` unchanged. -/
      have hlα' : (βs.map (·.map (LftVar.shift 0))).length = Ud.lifetimes.length := by
        simpa only [List.length_map] using hlα
      have hcl' : ∀ i (hi : i < (βs.map (·.map (LftVar.shift 0))).length),
          ∃ ℓ, (βs.map (·.map (LftVar.shift 0)))[i] = some ℓ ∧
            WfVarLft T_d ℓ (p.compose (Ud.lftVariance i)) := by
        intro i hi
        have hi' : i < βs.length := by simpa only [List.length_map] using hi
        obtain ⟨ℓ, hβ, hℓ⟩ := hcl i hi'
        exact ⟨ℓ.shift 0, by simp only [List.getElem_map, hβ, Option.map_some], hℓ.shift 0⟩
      have hlτ' : (υs.map (Value.shiftLft 0)).length = Ud.typeVars.length := by
        simpa only [List.length_map] using hlτ
      have hgl' : ∀ j (hj : j < (υs.map (Value.shiftLft 0)).length),
          WfVariance D sh₀ (p.compose (Ud.tyVarVariance j)) T_d
            (υs.map (Value.shiftLft 0))[j] := by
        intro j hj
        have hj' : j < υs.length := by simpa only [List.length_map] using hj
        simpa only [List.getElem_map] using (hgl j hj').shiftLft 0
      simp only [Value.substDecl]
      refine .fnPtr rfl (fun k hk => ?_)
        (ih hnd hndt hlα' hcl' hlτ' hgl' (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha))
          (hc.child Value.tyvars_fnPtr_out_sub)) (fun γ hγ ℓ ℓ' hs hl => ?_)
      · have hk' : k < gs.length := by simpa only [List.length_map] using hk
        simp only [List.getElem_map]
        rw [Variance.compose_reverse]
        exact ihs k hk' hnd hndt hlα' hcl' hlτ' hgl' (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_left _ (Finset.mem_union_right _
              (Values.mem_foldl_allLifetimes (List.getElem_mem hk') ha))))
          (hc.child (Value.tyvars_fnPtr_in_sub (List.getElem_mem hk')))
      · simp only [TypeDecl.substConstraints, List.mem_map] at hγ
        obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
        rcases hs₀ : γ₀.shorter with _ | ℓ₀
        · simp [hs₀, TypeDecl.substLftVar] at hs
        rcases hl₀ : γ₀.longer with _ | ℓ₀'
        · simp [hl₀, TypeDecl.substLftVar] at hl
        obtain ⟨hw, hw'⟩ := hC γ₀ hγ₀ ℓ₀ ℓ₀' hs₀ hl₀
        obtain ⟨ℓ₁, h₁, hw₁⟩ := hw.substDecl hnd hlα' hcl'
        obtain ⟨ℓ₂, h₂, hw₂⟩ := hw'.substDecl hnd hlα' hcl'
        simp only [hs₀, h₁, Option.some.injEq] at hs
        simp only [hl₀, h₂, Option.some.injEq] at hl
        subst hs hl
        rw [Variance.compose_reverse]
        exact ⟨hw₁, hw₂⟩

private theorem WfVariance.substDecl_flag {T_d U_d : TypeDecl} {p : Variance} {U : String}
    {βs : List (Option LftVar)} {υs : List Value} {sh₀ : Bool}
    (hU : D.HasTypeDecl U U_d)
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hadt : WfVariance D sh₀ p T_d (.adt U βs υs)) :
    ∀ {sh : Bool} {q : Variance} {g : Value}, WfVariance D sh q U_d g →
      (∀ a ∈ g.allLifetimes, a ∈ U_d.boundLifetimes) →
      SubstFlagCond U_d sh₀ sh g →
      WfVariance D sh (p.compose q) T_d (g.substDecl U_d βs υs) := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hadt.adt_inv hU
  intro sh q g h
  exact WfVariance.substDecl_flag_aux hnd hndt h hlα hcl hlτ hgl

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

/-- Every lifetime of a declared field type is bound by the declaration: this is
    the first conjunct of `TypeDecl.Consistent`, and it is what
    `WfVariance.substDecl_flag` needs, since `WfVariance-SharedLoan-Shared` imposes
    no condition of its own on a shared loan's lifetime. -/
private theorem DeclCtx.WellFormed.ctor_field_bound (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    ∀ a ∈ τ.allLifetimes, a ∈ U_d.boundLifetimes := by
  have hC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  exact fun a ha => ((hD.1 U U_d hd).1.1 _ hC τ hτ).1 ha

/-- **An instantiated field type inherits the variance of the ADT it comes from.**
    This applies `WfVariance.substDecl_flag` to declared fields using the supplied
    folded-ADT variance derivation. -/
private theorem WfVariance.fieldType_wf (hD : D.WellFormed) {T_d : TypeDecl} {p : Variance}
    {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfVariance D true p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfVariance D true p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hg := (hD.ctor_wfVariance hd n (List.getElem_mem hk)).shared_mono
  have hres := WfVariance.substDecl_flag hd hnd hndt hadt hg
    (hD.ctor_field_bound hd n (List.getElem_mem hk))
    SubstFlagCond.ofTrue
  rwa [Variance.compose_covariant] at hres

/-- The `shared = false` companion of `fieldType_wf`, for the full subtyping
    transport. No `shared_mono` is needed: `ctor_wfVariance` already delivers a
    `false` derivation. -/
private theorem WfVariance.fieldType_wf_false (hD : D.WellFormed) {T_d : TypeDecl} {p : Variance}
    {U : String} {U_d : TypeDecl} {βs : List (Option LftVar)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfVariance D false p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfVariance D false p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hg := hD.ctor_wfVariance hd n (List.getElem_mem hk)
  have hres := WfVariance.substDecl_flag hd hnd hndt hadt hg
    (hD.ctor_field_bound hd n (List.getElem_mem hk))
    (fun _ _ _ _ => rfl)
  rwa [Variance.compose_covariant] at hres

/-- The bundled companion of `WfVariance.fieldType_wf`: an instantiated field
    type is well formed at `T_d`'s binders because the ADT it comes from is. -/
theorem WfDeclTy.fieldType (hD : D.WellFormed) {shared : Bool} {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option LftVar)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D shared p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTy D true p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  ⟨WfVariance.fieldType_wf hD hd hadt.variance.shared_mono hk,
    TypeDecl.fieldTypes_wellFormed hD hd hadt.wf k hk,
    TypeDecl.fieldTypes_noEmptyLifetime hD hd (hadt.variance.adt_inv hd).1.symm
      (by have hne := hadt.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.1)
      (by have hne := hadt.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2) (List.getElem_mem hk)⟩

/-- Every declared field type of every constructor is a `WfDeclTy` of its own
    declaration, at covariant polarity and `shared = true`. -/
theorem DeclCtx.WellFormed.ctor_wfDeclTy (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    WfDeclTy D true .covariant U_d τ :=
  ⟨(hD.ctor_wfVariance hd n hτ).shared_mono, hD.ctor_wellFormed hd n hτ,
    hD.ctor_noEmptyLifetime hd n hτ⟩

/-- The `shared = false` companion of `WfDeclTy.fieldType`. -/
theorem WfDeclTy.fieldType_false (hD : D.WellFormed) {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option LftVar)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D false p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTy D false p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  ⟨WfVariance.fieldType_wf_false hD hd hadt.variance hk,
    TypeDecl.fieldTypes_wellFormed hD hd hadt.wf k hk,
    TypeDecl.fieldTypes_noEmptyLifetime hD hd (hadt.variance.adt_inv hd).1.symm
      (by have hne := hadt.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.1)
      (by have hne := hadt.noEmpty; simp only [Value.noEmptyLifetime] at hne; exact hne.2) (List.getElem_mem hk)⟩

/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
theorem SubstHdr.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs') (hlc : SubstArgsLC αs αs')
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
        SharedSubtype D Δ Γ' τs[j] w → SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w) :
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
  refine ⟨hwf, hlc, TypeDecl.lftArg_bridge hndl hlenα hα, ?_, ?_, ?_, ?_⟩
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D true p T_d (.var a))
    {v w : Value} (d : SharedSubtype D Δ Γ' v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       SharedSubtype D Δ Γ' v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       SharedSubtype D Δ Γ' v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       SharedSubtype D Δ Γ' ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       SharedSubtype D Δ Γ' ((Value.var a).substDecl T_d αs' τs') w) := by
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
theorem SharedSubtype.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (d : SharedSubtype D Δ Γ₀ v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D true p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
         SharedSubtype D Δ Γ₀ v₀ (f.substDecl T_d αs' τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
         SharedSubtype D Δ Γ₀ v₀ (f.substDecl T_d αs τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
         SharedSubtype D Δ Γ₀ (f.substDecl T_d αs τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
         SharedSubtype D Δ Γ₀ (f.substDecl T_d αs' τs') w₀) := by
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
