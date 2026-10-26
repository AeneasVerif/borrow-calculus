module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExistsFields

@[expose] public section

/-!
# Extended subtyping: re-instantiating existential lifetimes at equivalent lifetimes

The `-View` rules of extended subtyping instantiate the existential lifetimes of a
constructor with the lifetime `ρ^?` of the mode `shared-exists(ρ^?)`. This file relates
the field types of a constructor instantiated at two *equivalent* lifetimes
(`Γ ⊢ ρ^? ≡ ρ'^?`): the existential lifetimes are invariant binders of the constructor
(`TypeDecl.ctorBinders`), so the declared variance relates both instantiations.
-/

namespace BorrowCheck.BC

/-- `SubstWfOk` for one well-formed argument list compared with itself. -/
theorem SubstWfOk.self_of_wf {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) : SubstWfOk D T_d Δ τs τs :=
  ⟨hD, hlen, hlen, fun v hv => (hargs v hv).toL, fun v hv => (hargs v hv).toL, rfl,
    fun v hv => (hargs v hv).toLayout.closed _, fun v hv => (hargs v hv).toLayout.closed _⟩

/-! ### Contexts with no bindable and no consumed lifetime -/

/-- A context `ext(Γ.ctx)`: nothing may be bound and nothing is consumed. Proof-only. -/
def ExtLftCtx.Plain (Γ : ExtLftCtx) : Prop := Γ.exists = ∅ ∧ Γ.consumed = ∅

namespace ExtLftCtx.Plain

variable {Γ : ExtLftCtx}

theorem eq_ext (h : Γ.Plain) : Γ = .ext Γ.ctx := by
  obtain ⟨ctx, X, Y⟩ := Γ
  obtain ⟨hX, hY⟩ := h
  simp only at hX hY
  subst hX hY
  rfl

theorem seal_eq (h : Γ.Plain) : Γ.seal = Γ := by
  rw [h.eq_ext, ExtLftCtx.seal_ext]

theorem sealed (h : Γ.Plain) : Γ.seal.Plain := by
  rw [h.seal_eq]
  exact h

theorem restrict (h : Γ.Plain) (α : Option Lifetime) : (Γ.restrict α).Plain := by
  refine ⟨?_, ?_⟩
  · simp [ExtLftCtx.restrict, h.1]
  · simp [ExtLftCtx.restrict, h.1, h.2]

theorem withExists_diff (h : Γ.Plain) (X : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ X)).Plain :=
  ⟨by simp [ExtLftCtx.withExists, h.1], by simp [ExtLftCtx.withExists, h.2]⟩

theorem split (h : Γ.Plain) {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : Γs[k].Plain := by
  have hsub : ∀ j : Fin Γs.length, Γs[j].exists = ∅ := by
    intro j
    apply Finset.subset_empty.mp
    intro y hy
    rw [← h.1, hs.2.1]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
  refine ⟨hsub ⟨k, hk⟩, ?_⟩
  have hc := hs.2.2.2 ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hc
  rw [hc, h.2, Finset.empty_union]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
  have hj' := hsub j
  simp only [Fin.getElem_fin] at hj'
  rw [hj'] at hj
  simp at hj

theorem notForbidden (h : Γ.Plain) (α : Option Lifetime) : Γ.NotForbidden α := by
  intro a _ ha
  simp [ExtLftCtx.forbidden, h.1, h.2] at ha

end ExtLftCtx.Plain

theorem ExtLftCtx.Split.ctx_eq {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (hs : Γ.Split Γs)
    (k : Nat) (hk : k < Γs.length) : Γs[k].ctx = Γ.ctx :=
  hs.1 ⟨k, hk⟩

/-! ### Inverting well-formedness -/

private theorem wf_box {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : (Value.box τ).WellFormed D Δ) : τ.WellFormed D Δ := by
  cases h with
  | box hv hτ =>
      cases hv
      exact hτ
  | lit hv | var hv | tuple hv | adt hv | cons hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv | bot hv | symbolic hv
  | ifThenElse hv | fnPtr hv => cases hv

private theorem wf_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar} {τ : Value}
    (h : (Value.shrLoan α τ).WellFormed D Δ) : τ.WellFormed D Δ := by
  cases h with
  | shrLoan hv hτ =>
      cases hv
      exact hτ
  | lit hv | var hv | tuple hv | adt hv | cons hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | box hv | resBorrow hv | resLoan hv | bot hv | symbolic hv
  | ifThenElse hv | fnPtr hv => cases hv

private theorem wf_tuple {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : (Value.tuple τs).WellFormed D Δ) : ∀ τ ∈ τs, τ.WellFormed D Δ := by
  cases h with
  | tuple hv hτ =>
      cases hv
      exact hτ
  | lit hv | var hv | shrLoan hv | adt hv | cons hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | box hv | resBorrow hv | resLoan hv | bot hv | symbolic hv
  | ifThenElse hv | fnPtr hv => cases hv

private theorem wf_ifThenElse {D : DeclCtx} {Δ : TyVarCtx} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ) :
    τ₀.WellFormed D Δ ∧ τ₁.WellFormed D Δ := by
  cases h with
  | ifThenElse hv _ h₀ h₁ =>
      cases hv
      exact ⟨h₀, h₁⟩
  | lit hv | var hv | shrLoan hv | adt hv | cons hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | box hv | resBorrow hv | resLoan hv | bot hv | symbolic hv
  | tuple hv | fnPtr hv => cases hv

private theorem wf_mutBorrow_current {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Value} (h : (Value.mutBorrow α τ_p τ_c).WellFormed D Δ) :
    τ_c.WellFormed D Δ := by
  cases h with
  | mutBorrow hv _ _ hc =>
      cases hv
      exact hc
  | lit hv | var hv | shrLoan hv | adt hv | cons hv | ifThenElse hv | shrBorrow hv
  | mutLoan hv | box hv | resBorrow hv | resLoan hv | bot hv | symbolic hv
  | tuple hv | fnPtr hv => cases hv

private theorem wf_resLoan_current {D : DeclCtx} {Δ : TyVarCtx} {α β : Option LftVar}
    {τ_p τ_c τ_f : Value} (h : (Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ) :
    τ_c.WellFormed D Δ := by
  cases h with
  | resLoan hv _ _ _ hc _ =>
      cases hv
      exact hc
  | lit hv | var hv | shrLoan hv | adt hv | cons hv | ifThenElse hv | shrBorrow hv
  | mutLoan hv | box hv | resBorrow hv | mutBorrow hv | bot hv | symbolic hv
  | tuple hv | fnPtr hv => cases hv

/-- **Re-instantiating the existential lifetimes of a constructor at an equivalent
    lifetime** (`doc/BC/07-extended-subtyping.typ`, the `-View` rules): in `ext(Γ)`, the
    field types of the `n`-th constructor of a well-formed declaration with the existential
    lifetimes instantiated at `ρ^?` are below those instantiated at `ρ'^?`, in any shared
    mode, when `Γ ⊢ ρ^? ≡ ρ'^?` and the type arguments are well formed. -/
theorem TypeDecl.fieldTypes_extSubtype_equiv {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)} {τs : List Value}
    {ρ ρ' : Option Lifetime} (heq : LftEq Γ ρ ρ')
    (hlen : T_d.typeVars.length = τs.length) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    {m : ExtSubtypeMode} (hm : m.IsShared) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs (T_d.existsArgs n ρ)).length),
      ExtSubtype D Δ (.ext Γ) Α m (T_d.fieldTypes n αs τs (T_d.existsArgs n ρ))[k]
        ((T_d.fieldTypes n αs τs (T_d.existsArgs n ρ'))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  obtain ⟨hcons, hctors, hvar, -, hcall, -, -⟩ := hD.1 T T_d hd
  intro k hk
  have hsub := TypeDecl.fieldTypes_subtype_exists_equiv (Α := Α) (Γ := Γ) (n := n)
    (αs := αs) (αs' := αs) hcons hvar hctors hcall
    (γs := T_d.existsArgs n ρ) (γs' := T_d.existsArgs n ρ') (by simp [TypeDecl.existsArgs])
    (fun j hj => by simpa [TypeDecl.existsArgs] using heq) (SubstWfOk.self_of_wf hD hlen hargs) rfl
    (fun _ _ => LftComp.refl_self) rfl (fun _ _ => SubtypeMV.refl_self) hargs hargs k hk
  exact ExtSubtype.regular_to_shared hm hsub.toExt

/-- **Changing the mode of extended subtyping to a relaxed mode** in a context `ext(Γ₀)`,
    for a well-formed source: `shared-strict` may become any shared mode, and
    `shared-exists(ρ^?)` may become `shared-exists(ρ'^?)` with `Γ₀ ⊢ ρ^? ≡ ρ'^?`.

    The `-View` rules instantiate the existential lifetimes at the lifetime of the mode;
    a field-wise step between the instantiations at `ρ^?` and `ρ'^?`
    (`TypeDecl.fieldTypes_extSubtype_equiv`), composed by ExtSubtype-Trans (every
    premise context is `ext(Γ₀)`, hence sealed), re-anchors them. That step needs
    well-formed type arguments, which the well-formedness of the source provides. -/
theorem ExtSubtype.relax_mode {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m m' : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain) (hrel : ExtSubtypeMode.Relax Γ.ctx m m')
    (hw : τ.WellFormed D Δ) :
    ExtSubtype D Δ Γ Α m' τ τ' := by
  suffices H : Γ.Plain → ∀ {m' : ExtSubtypeMode}, ExtSubtypeMode.Relax Γ.ctx m m' →
      τ.WellFormed D Δ → ExtSubtype D Δ Γ Α m' τ τ' from H hP hrel hw
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m τ τ' _ => Γ.Plain → ∀ {m' : ExtSubtypeMode},
      ExtSubtypeMode.Relax Γ.ctx m m' → τ.WellFormed D Δ → ExtSubtype D Δ Γ Α m' τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ _ _
    exact .refl he₀ he₁ hnf
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hP _ hrel hw
    exact .transRule (ih₀ hP.sealed hrel hw) (ih₁ hP.sealed hrel (h₀.wf_fwd hD hw))
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf hp hc _ _ _ _ hrel _
    exact .mutBorrow he₀ he₁ hge hnf (by rw [hrel.strict_eq]; exact hp)
      (by rw [hrel.strict_eq]; exact hc)
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf hp _ _ _ hrel _
    exact .shrBorrow he₀ he₁ hge hnf (by rw [hrel.share_eq β]; exact hp)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf hp _ _ _ hrel _
    exact .mutLoan he₀ he₁ hle hnf (by rw [hrel.strict_eq]; exact hp)
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf hp hf _ _ _ _ hrel _
    exact .resBorrow he₀ he₁ hle hge hnf (by rw [hrel.strict_eq]; exact hp)
      (by rw [hrel.strict_eq]; exact hf)
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _ hrel _
    exact .resBorrowActivate he₀ he₁ (hrel.ne_fnptr hne) hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ _ _
    exact .resBorrowRight he₀ he₁ hnf
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf hp hc hf _ _ _ _ _ hrel _
    exact .resLoan he₀ he₁ hge hle hnf (by rw [hrel.strict_eq]; exact hp)
      (by rw [hrel.strict_eq]; exact hc) (by rw [hrel.strict_eq]; exact hf)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hcf hforget _ _ hrel _
    exact .resLoanActivate he₀ he₁ (hrel.ne_fnptr hne) hdead hnf hcf hforget
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ _ hrel _
    exact .resLoanDeadRight he₀ he₁ (hrel.ne_fnptr hne) hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hP _ hrel hw
    subst he₀
    exact .shrLoan rfl he₁ hle hnf (ih (hP.restrict _) hrel (wf_shrLoan hw))
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hβ hle hnf _ ih hP _ hrel hw
    subst he₀
    exact .shrLoanSubsumed rfl he₁ (hrel.ne_fnptr hne) hβ hle hnf
      (ih (hP.restrict _) hrel (wf_shrLoan hw))
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hP _ hrel hw
    subst he₀
    exact .box rfl he₁ (ih hP hrel (wf_box hw))
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hforget hc hfn _ _ hrel _
    exact .bot he₀ he₁ hforget hc (fun h => hfn (hrel.eq_fnptr h))
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hp _ _ _ hrel _
    exact .mutLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) hdead (by rw [hrel.strict_eq]; exact hp)
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hP _ hrel hw
    subst he₀
    exact .shrLoanDeadLeft rfl he₁ (hrel.ne_fnptr hne) hdead
      (ih (hP.restrict _) hrel (wf_shrLoan hw))
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hnf hp hforget _ _ _ hrel _
    exact .mutLoanRight he₀ he₁ (hrel.ne_fnptr hne) hnf (by rw [hrel.strict_eq]; exact hp)
      hforget
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf hp _ _ _ hrel _
    exact .mutLoanSame he₀ he₁ hnf (by rw [hrel.strict_eq]; exact hp)
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hP _ hrel hw
    subst he₀
    exact .shrLoanRight rfl he₁ hnf (ih (hP.restrict _) hrel hw)
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen hsplit hlenΓ _ ih hP _ hrel hw
    subst he₀
    exact .tuple rfl he₁ hlen hsplit hlenΓ (fun i hi =>
      ih i hi (hP.split hsplit i (by omega)) ((hsplit.ctx_eq i (by omega)).symm ▸ hrel)
        (wf_tuple hw _ (List.getElem_mem hi)))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps _ _ _ hrel _
    exact .adt he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ (by rw [hrel.strict_eq]; exact hps)
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hP _ hrel hw
    subst he₀
    have hυ := (Value.WellFormed.cons_iff.mp hw).2.2
    exact .cons rfl he₁ hlenτ hc hlenυ hsplit hlenΓ (fun k hk =>
      ih k hk (hP.split hsplit k (by omega)) ((hsplit.ctx_eq k (by omega)).symm ▸ hrel)
        (hυ _ (List.getElem_mem hk)))
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hP _ hrel hw
    subst he₀
    have hυ := (Value.WellFormed.cons_iff.mp hw).2.2
    exact .consAdt rfl he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα hnfτ hf hlenυ hsplit
      hlenΓ (fun k hk hk' =>
        ih k hk hk' ((hP.withExists_diff _).split hsplit k (by omega))
          ((hsplit.ctx_eq k (by omega)).symm ▸ hrel) (hυ _ (List.getElem_mem hk)))
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ γs _ he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hP _ hrel hw
    subst he₀
    have hτf := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := γs.map some) hD hd hw
    rw [hf] at hτf
    exact .adtStruct rfl he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ hf hlenυ
      hsplit hlenΓ (fun k hk hk' =>
        ih k hk hk' ((hP.withExists_diff _).split hsplit k (by omega))
          ((hsplit.ctx_eq k (by omega)).symm ▸ hrel) (hτf k hk'))
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ''
      hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _ _ _ _
    exact .fnPtr hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat
      hargs hret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _ hrel _
    exact .symbolicElim he₀ he₁ (hrel.ne_fnptr hne)
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih hP _ hrel _
    exact .symbolicSubtype he₀ he₁ (hrel.ne_fnptr hne) (ih hP hrel (.lit rfl))
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hP _ hrel hw
    subst he₀
    exact .ifThenElse rfl he₁ (ih₀ hP hrel (wf_ifThenElse hw).1)
      (ih₁ hP hrel (wf_ifThenElse hw).2)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh _ ih hP _ hrel hw
    subst he₀
    exact .sharedShrLoanLeft rfl he₁ (hrel.isShared hsh)
      (ih (hP.restrict _) hrel (wf_shrLoan hw))
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc _ _ hrel _
    exact .sharedBot he₀ he₁ (hrel.isShared hsh) hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh hnf hp _ _ _ hrel _
    exact .sharedMutLoanRight he₀ he₁ (hrel.isShared hsh) hnf hp
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp hc hf _ _ _ _ hrel _
    exact .sharedResLoan he₀ he₁ (hrel.isShared hsh) hge hle hnf hp hc hf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ _ hrel _
    exact .sharedResLoanActivate he₀ he₁ (hrel.isShared hsh) hdead hnf hpc hcf
  case mutBorrowExists =>
    intro Γ _ _ _ _ _ _ β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hP _ hrel hw
    subst he₀ hmρ
    obtain ⟨ρ', rfl, -⟩ := hrel.of_sharedExists
    exact .mutBorrowExists rfl he₁ rfl hge hnf hcp
      (ihc hP (hrel.cross β) (wf_mutBorrow_current hw))
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hnf hp _ hP _ hrel _
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedMutLoanExists he₀ he₁ rfl (.trans heq.2 hle)
      ⟨hnf.1, hP.notForbidden _, hnf.2.2⟩ hp
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ _ α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ hf ihc _ hP _ hrel hw
    subst he₀ hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedResLoanExists rfl he₁ rfl hge (.trans heq.2 hle)
      ⟨hnf.1, hnf.2.1, hP.notForbidden _, hnf.2.2.2⟩ hcp
      (ihc hP (hrel.cross α') (wf_resLoan_current hw)) hf
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf hP _ hrel _
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedResBorrowExists he₀ he₁ rfl (.trans heq.2 hle) hge
      ⟨hnf.1, hP.notForbidden _, hnf.2.2⟩ hcp hcf
  case sharedAdtStructView =>
    intro Γ Α _ _ _ ρ T T_d αs τs τf he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf hP _
      hrel hw
    subst he₀ he₁ hmρ hf
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    have hargs := (Value.WellFormed.adt_iff.mp hw).2.1
    have hstep₁ : ExtSubtype D Δ Γ.seal Α (.sharedExists ρ')
        (.adt T (αs.map LftVar.ofOpt) τs)
        (.cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ'))) :=
      .sharedAdtStructView rfl rfl rfl hd hctor hlenα hlenτ
        (fun i _ => hP.sealed.notForbidden _) (fun j _ => by
          simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, hP.sealed.2])
        (hP.sealed.notForbidden _) rfl
    have hlenf : (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')).length =
        (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length := by
      simp [TypeDecl.fieldTypes]
    have hstep₂ : ExtSubtype D Δ Γ.seal Α (.sharedExists ρ')
        (.cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')))
        (.cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ))) := by
      refine .cons rfl rfl rfl (fun j _ => .refl rfl) hlenf
        (ExtLftCtx.split_replicate hP.sealed.1
          (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')).length) (by simp) (fun k hk => ?_)
      simp only [List.getElem_replicate]
      rw [hP.sealed.eq_ext]
      exact TypeDecl.fieldTypes_extSubtype_equiv hD hd ⟨heq.2, heq.1⟩ hlenτ.symm hargs
        (ExtSubtypeMode.isShared_sharedExists ρ') k hk
    exact .transRule hstep₁ hstep₂
  case sharedConsAdtView =>
    intro Γ Α _ _ _ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ
      hnfρ hf hlenυ hsplit hlenΓ hfields ih hP _ hrel hw
    have horig := ExtSubtype.sharedConsAdtView (Α := Α) he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα
      hnfτ hnfρ hf hlenυ hsplit hlenΓ hfields
    have hw' := horig.wf_fwd hD hw
    subst he₀ he₁ hmρ hf
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    obtain ⟨⟨T_d', hd', -, hlenτ'⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw'
    obtain rfl := hd.unique hd'
    have hυ := (Value.WellFormed.cons_iff.mp hw).2.2
    refine .sharedConsAdtView rfl rfl rfl hd hn hlenα hlenτ hc hnfα hnfτ
      (hP.notForbidden _) rfl hlenυ hsplit hlenΓ (fun k hk hk' => ?_)
    have hk'' : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
      simpa [TypeDecl.fieldTypes] using hk'
    have hPk := hP.split hsplit k (by omega)
    have hctx := hsplit.ctx_eq k (by omega)
    have h₁ := ih k hk hk'' hPk (hctx.symm ▸ hrel) (hυ _ (List.getElem_mem hk))
    have h₂ := TypeDecl.fieldTypes_extSubtype_equiv (Α := Α) (n := n) (αs := αs') hD hd heq
      (by simpa using hlenτ') (fun v hv => hargs v (by simpa using hv))
      (ExtSubtypeMode.isShared_sharedExists ρ') k hk''
    rw [← hctx, ← hPk.eq_ext] at h₂
    exact .transRule (by rw [hPk.seal_eq]; exact h₁) (by rw [hPk.seal_eq]; exact h₂)
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

/-- **Mode change at equivalent lifetimes**: in `ext(Γ₀)`, a derivation in
    `shared-exists(ρ^?)` from a well-formed source is one in `shared-exists(ρ'^?)` when
    `Γ₀ ⊢ ρ^? ≡ ρ'^?`. -/
theorem ExtSubtype.sharedExists_equiv {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : LftCtx} {Α : LftSet} {ρ ρ' : Option Lifetime} {τ τ' : Value}
    (heq : LftEq Γ₀ ρ ρ') (h : ExtSubtype D Δ (.ext Γ₀) Α (.sharedExists ρ) τ τ')
    (hw : τ.WellFormed D Δ) :
    ExtSubtype D Δ (.ext Γ₀) Α (.sharedExists ρ') τ τ' :=
  h.relax_mode hD ⟨rfl, rfl⟩ (Or.inr (Or.inr ⟨ρ, ρ', rfl, rfl, heq⟩)) hw

/-! ### Context weakening in contexts binding no lifetime

The induction is here rather than with `ExtLftCtx.MonoLe` (`ExtSubtyping.lean`): its `-View`
cases at a relaxed mode re-anchor field types by `TypeDecl.fieldTypes_extSubtype_equiv`. -/

/-- **Context weakening for extended subtyping and forgettability in contexts binding no
    lifetime**, generalized for the induction: the enclosing shared-loan set may be retargeted
    (each member kept or dead in the weaker context, as the filters `filter_{Γ,α}(Α)` of the
    premises are), and the mode may be relaxed (`cross` in the weaker context relaxes `cross` in
    the original one), as long as the lifetime of a `shared-exists` mode is not forbidden. -/
theorem ExtSubtype.mono_all {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
      Γ.MonoLe Γ' → LftSet.Retarget Γ'.ctx Α Α' → ExtSubtypeMode.Relax Γ'.ctx m m' →
      ExtSubtypeMode.ModeOk Γ' m' → ExtSubtype D Δ Γ' Α' m' τ τ') ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ α Α inside τ), D.WellFormed → τ.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
      Γ.MonoLe Γ' → LftSet.Retarget Γ'.ctx Α Α' → ExtForgettable D Δ Γ' α Α' inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
        Γ.MonoLe Γ' → LftSet.Retarget Γ'.ctx Α Α' → ExtSubtypeMode.Relax Γ'.ctx m m' →
        ExtSubtypeMode.ModeOk Γ' m' → ExtSubtype D Δ Γ' Α' m' τ τ')
      (fun Γ m p τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (m' : ExtSubtypeMode),
        Γ.MonoLe Γ' → ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
        ExtSubtypeV D Δ Γ' m' p τ τ')
      (fun Γ α Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
        Γ.MonoLe Γ' → LftSet.Retarget Γ'.ctx Α Α' → ExtForgettable D Δ Γ' α Α' inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
        Γ.MonoLe Γ' → LftSet.Retarget Γ'.ctx Α Α' → ExtSubtypeMode.Relax Γ'.ctx m m' →
        ExtSubtypeMode.ModeOk Γ' m' → ExtSubtype D Δ Γ' Α' m' τ τ')
      (fun Γ m p τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (m' : ExtSubtypeMode),
        Γ.MonoLe Γ' → ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
        ExtSubtypeV D Δ Γ' m' p τ τ')
      (fun Γ α Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
        Γ.MonoLe Γ' → LftSet.Retarget Γ'.ctx Α Α' → ExtForgettable D Δ Γ' α Α' inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ _ Γ' Α' m' hle _ _ _
    exact .refl he₀ he₁ (hle.noForbidden hnf)
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ Γ' Α' m' _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hD hw hw' Γ' Α' m' hle hA hrel hok
    have hok' := hok.mono (ExtLftCtx.forbidden_seal Γ').le
    have hw₁ := h₀.wf_fwd hD hw
    exact .transRule (ih₀ hD hw hw₁ _ _ _ hle.sealed hA hrel hok')
      (ih₁ hD hw₁ hw' _ _ _ hle.sealed hA hrel hok')
  case mutBorrow =>
    intro _ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hD hw hw' Γ' Α' m' hle hA hrel _
    rw [he₀, Value.WellFormed.mutBorrow_iff] at hw
    rw [he₁, Value.WellFormed.mutBorrow_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihc
    exact .mutBorrow he₀ he₁ (hle.1.lftLe hge) ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ihp hD hw'.2.1 hw.2.1 _ _ _ hle.sealed .empty (.refl _) (.strict _ _))
      (ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle (hA.filterLe hle.1 α) (.refl _) (.strict _ _))
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf _ ih hD hw hw' Γ' Α' m' hle _ hrel _
    rw [he₀, Value.WellFormed.shrBorrow_iff] at hw
    rw [he₁, Value.WellFormed.shrBorrow_iff] at hw'
    have hnfβ := (hle.notForbidden hnf.2).mono (ExtLftCtx.forbidden_seal Γ').le
    refine .shrBorrow he₀ he₁ (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ ?_
    rw [hrel.share_eq β]
    exact ih hD hw.1 hw'.1 _ _ _ hle.sealed .empty (.refl _) (.share hnfβ _)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel _
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoan he₀ he₁ (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ih hD hw.1 hw'.1 _ _ _ hle.sealed hA (.refl _) (.strict _ _))
  case resBorrow =>
    intro _ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle' hge hnf _ _ ihp ihf hD hw hw' Γ' Α' m' hle hA
      hrel _
    rw [he₀, Value.WellFormed.resBorrow_iff] at hw
    rw [he₁, Value.WellFormed.resBorrow_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihf
    exact .resBorrow he₀ he₁ (hle.1.lftLe hle') (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩
      (ihp hD hw.2.1 hw'.2.1 _ _ _ hle.sealed (hA.filterLe hle.1 β) (.refl _) (.strict _ _))
      (ihf hD hw'.2.2.1 hw.2.2.1 _ _ _ hle.sealed .empty (.refl _) (.strict _ _))
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _ _ Γ' Α' m' hle _ hrel _
    exact .resBorrowActivate he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ _ Γ' Α' m' hle _ _ _
    exact .resBorrowRight he₀ he₁ ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
  case resLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle' hnf _ _ _ ihp ihc ihf hD hw hw' Γ' Α' m'
      hle hA hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihc ihf
    exact .resLoan he₀ he₁ (hle.1.lftLe hge) (hle.1.lftLe hle')
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩
      (ihp hD hw'.2.2.1 hw.2.2.1 _ _ _ hle.sealed .empty (.refl _) (.strict _ _))
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (hA.filterLe hle.1 α) (.refl _) (.strict _ _))
      (ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed hA (.refl _) (.strict _ _))
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hcf _ ihF hD hw _ Γ' Α' m' hle _ hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    exact .resLoanActivate he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) hcf
      (ihF hD (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩)
        _ _ hle .empty)
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ _ _ Γ' Α' m' hle _ hrel _
    exact .resLoanDeadRight he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) (hle.noForbidden hnfp) (hle.noForbidden hnfc) hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ α β _ _ he₀ he₁ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁, Value.WellFormed.shrLoan_iff] at hw'
    exact .shrLoan he₀ he₁ (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ih hD hw.1 hw'.1 _ _ _ (hle.restrict α) (hA.insert β) hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case shrLoanSubsumed =>
    intro _ _ _ _ _ α β _ _ he₀ he₁ hne hβ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁] at hw'
    have ih' := ih hD hw.1 hw' _ _ _ (hle.restrict α) hA hrel
      (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le)
    rcases hA β hβ with hβ' | hdead
    · exact .shrLoanSubsumed he₀ he₁ (hrel.ne_fnptr hne) hβ' (hle.1.lftLe hle')
        ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ ih'
    · exact .shrLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) (hdead.leDead (hle.1.lftLe hle')) ih'
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.box_iff] at hw
    rw [he₁, Value.WellFormed.box_iff] at hw'
    exact .box he₀ he₁ (ih hD hw hw' _ _ _ hle hA hrel hok)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc hfn ihF hD hw _ Γ' Α' m' hle hA hrel _
    rw [he₀] at hw
    exact .bot he₀ he₁ (ihF hD hw _ _ hle hA) hc (fun h => hfn (hrel.eq_fnptr h))
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hD hw hw' Γ' Α' m' hle hA hrel _
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (ih hD hw.1 hw' _ _ _ hle hA (.refl _) (.strict _ _))
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hdead _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁] at hw'
    exact .shrLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (ih hD hw.1 hw' _ _ _ (hle.restrict α) hA hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case mutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hnf _ _ ih ihF hD hw hw' Γ' Α' m' hle hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoanRight he₀ he₁ (hrel.ne_fnptr hne) (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ (hle.sealed.kill α) (hA.kill α) (.refl _) (.strict _ _))
      (ihF hD hw _ _ hle hA)
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoanSame he₀ he₁ (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ hle.sealed hA (.refl _) (.strict _ _))
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.shrLoan_iff] at hw'
    exact .shrLoanRight he₀ he₁ (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ (hle.restrict α) (hA.insert α) hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case tuple =>
    intro _ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.tuple_iff] at hw
    rw [he₁, Value.WellFormed.tuple_iff] at hw'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    exact .tuple he₀ he₁ hlen hsplit' (by simp only [List.length_replicate]; omega)
      (fun i hi => by
        rw [List.getElem_replicate]
        exact ih i hi hD (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem _)) _ _ _
          (hmono i (by omega)) hA hrel hok)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hD hw hw' Γ' Α' m'
      hle _ hrel _
    rw [he₀, Value.WellFormed.adt_iff] at hw
    rw [he₁, Value.WellFormed.adt_iff] at hw'
    refine .adt he₀ he₁ hd hlenα hlenτ (fun i hi => (hcomp i hi).mono hle.1)
      (fun i hi => ⟨hle.notForbidden (hnfα i hi).1, hle.notForbidden (hnfα i hi).2⟩)
      (fun j hj => ⟨hle.noForbidden (hnfτ j hj).1, hle.noForbidden (hnfτ j hj).2⟩)
      (fun j hj => ?_)
    rw [hrel.strict_eq]
    exact ih j hj hD (hw.2.1 _ (List.getElem_mem hj)) (hw'.2.1 _ (List.getElem_mem _)) _ _
      hle.sealed (.refl _) (.extAdtMode _ _ _ _)
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m'
      hle hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁, Value.WellFormed.cons_iff] at hw'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    exact .cons he₀ he₁ hlenτ hc hlenυ hsplit' (by simp only [List.length_replicate]; omega)
      (fun k hk => by
        rw [List.getElem_replicate]
        exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) (hw'.2.2 _ (List.getElem_mem _)) _ _ _
          (hmono k (by omega)) hA hrel hok)
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ τf γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw'
    obtain ⟨hsplit', hmono⟩ := (hle.withExists_diff γs.toFinset).split hsplit
    have hsub' : γs.toFinset ⊆ Γ'.exists := by
      rw [hle.2.2.1]
      rw [hle.2.1] at hsub
      exact hsub
    exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub' hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [List.length_replicate]; omega)
      (fun k hk hk' => by
        rw [List.getElem_replicate]
        exact ih k hk hk' hD (hw.2.2 _ (List.getElem_mem hk)) (hτf k hk') _ _ _
          (hmono k (by omega)) hA hrel
          (hok.mono (ExtLftCtx.forbidden_withExists_diff_subset Γ' _)))
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.cons_iff] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hmono⟩ := (hle.withExists_diff γs.toFinset).split hsplit
    have hsub' : γs.toFinset ⊆ Γ'.exists := by
      rw [hle.2.2.1]
      rw [hle.2.1] at hsub
      exact hsub
    exact .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub' hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [List.length_replicate]; omega)
      (fun k hk hk' => by
        rw [List.getElem_replicate]
        exact ih k hk hk' hD (hτf k hk') (hw'.2.2 _ (List.getElem_mem hk)) _ _ _
          (hmono k (by omega)) hA hrel
          (hok.mono (ExtLftCtx.forbidden_withExists_diff_subset Γ' _)))
  case fnPtr =>
    intros
    -- TODO(exadt-w3): ExtSubtype-FnPtr under context weakening. The fresh `γ` (and `δ`, `β⃗`)
    -- chosen for `Γ` need not be fresh for `Γ'`, and `replace_dead(Γ', γ, τ_fn)` replaces more
    -- dead lifetimes than `replace_dead(Γ, γ, τ_fn)`: port `LftMorph.fnPtr_inst_step`
    -- (`SubtypingCollapse.lean`) to the `fnptr`-mode premises at `Γ'''` (a collapse of extended
    -- subtyping along a lifetime morphism, which context weakening alone does not provide).
    exact sorry
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _ _ Γ' Α' m' _ _ hrel _
    exact .symbolicElim he₀ he₁ (hrel.ne_fnptr hne)
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih hD _ _ Γ' Α' m' hle hA hrel hok
    exact .symbolicSubtype he₀ he₁ (hrel.ne_fnptr hne)
      (ih hD (.lit rfl) (.lit rfl) _ _ _ hle hA hrel hok)
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.ifThenElse_iff] at hw
    rw [he₁, Value.WellFormed.ifThenElse_iff] at hw'
    exact .ifThenElse he₀ he₁ (ih₀ hD hw.2.1 hw'.2.1 _ _ _ hle hA hrel hok)
      (ih₁ hD hw.2.2 hw'.2.2 _ _ _ hle hA hrel hok)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁] at hw'
    exact .sharedShrLoanLeft he₀ he₁ (hrel.isShared hsh)
      (ih hD hw.1 hw' _ _ _ (hle.restrict α) hA hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc _ _ _ Γ' Α' m' _ _ hrel _
    exact .sharedBot he₀ he₁ (hrel.isShared hsh) hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    exact .sharedMutLoanRight he₀ he₁ (hrel.isShared hsh) (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ (hle.sealed.kill α) (hA.kill α) (.refl _) (.strict _ .sharedStrict))
  case sharedResLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle' hnf hp _ _ ihc ihf hD hw hw' Γ' Α'
      m' hle hA hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    exact .sharedResLoan he₀ he₁ (hrel.isShared hsh) (hle.1.lftLe hge) (hle.1.lftLe hle')
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩ hp
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (hA.filterLe hle.1 α) (.refl _)
        (.strict _ .sharedStrict))
      (ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed hA (.refl _)
        (.strict _ .sharedStrict))
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ _ _ Γ' Α' m' hle _ hrel _
    exact .sharedResLoanActivate he₀ he₁ (hrel.isShared hsh) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) hpc hcf
  case mutBorrowExists =>
    intro Γ _ _ _ _ _ α β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hD hw hw' Γ' Α' m' hle hA hrel
      hok
    rw [he₀, Value.WellFormed.mutBorrow_iff] at hw
    rw [he₁, Value.WellFormed.mutBorrow_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, -⟩ := hrel.of_sharedExists
    exact .mutBorrowExists he₀ he₁ rfl (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ hcp
      (ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle (hA.filterLe hle.1 α) (hrel.cross_mono hle.1 β)
        (hok.cross (hle.notForbidden hnf.2) _))
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedMutLoanExists he₀ he₁ rfl (.trans heq.2 (hle.1.lftLe hle'))
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hle.notForbidden hnf.2.2⟩
      (ih hD hw.1 hw'.1 _ _ _ hle.sealed hA (.refl _) (.strict _ .sharedStrict))
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ α α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle' hnf hcp _ _ ihc ihf hD hw hw' Γ'
      Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedResLoanExists he₀ he₁ rfl (hle.1.lftLe hge) (.trans heq.2 (hle.1.lftLe hle'))
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hok ρ' rfl,
        hle.notForbidden hnf.2.2.2.1, hle.notForbidden hnf.2.2.2.2⟩ hcp
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (hA.filterLe hle.1 α) (hrel.cross_mono hle.1 α')
        (hok.cross (hle.notForbidden hnf.2.1) _))
      (ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed hA (.refl _)
        (.strict _ .sharedStrict))
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hge hnf hcp hcf _ _ _ Γ' Α' m' hle _ hrel
      hok
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedResBorrowExists he₀ he₁ rfl (.trans heq.2 (hle.1.lftLe hle')) (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2.1, hle.notForbidden hnf.2.2.2.2⟩ hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ ρ T T_d αs τs _ he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf hD hw _
      Γ' Α' m' hle _ hrel _
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    by_cases hρ : ρ' = ρ
    · subst hρ
      exact .sharedAdtStructView he₀ he₁ rfl hd hctor hlenα hlenτ
        (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj))
        (hle.notForbidden hnfρ) hf
    · -- the instantiation at `ρ'^?`, then field-wise to the one at `ρ^?` (in `ext(Γ'.ctx)`)
      have hP : Γ'.Plain := ⟨hle.2.2.1, hle.consumed_right⟩
      subst he₀ he₁ hf
      have hargs := (Value.WellFormed.adt_iff.mp hw).2.1
      have hstep₁ : ExtSubtype D Δ Γ'.seal Α' (.sharedExists ρ')
          (.adt T (αs.map LftVar.ofOpt) τs)
          (.cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ'))) :=
        .sharedAdtStructView rfl rfl rfl hd hctor hlenα hlenτ
          (fun i _ => hP.sealed.notForbidden _) (fun j _ => by
            simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, hP.sealed.2])
          (hP.sealed.notForbidden _) rfl
      have hlenf : (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')).length =
          (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).length := by
        simp [TypeDecl.fieldTypes]
      have hstep₂ : ExtSubtype D Δ Γ'.seal Α' (.sharedExists ρ')
          (.cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')))
          (.cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ))) := by
        refine .cons rfl rfl rfl (fun j _ => .refl rfl) hlenf
          (ExtLftCtx.split_replicate hP.sealed.1
            (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')).length) (by simp) (fun k hk => ?_)
        simp only [List.getElem_replicate]
        rw [hP.sealed.eq_ext]
        exact TypeDecl.fieldTypes_extSubtype_equiv hD hd ⟨heq.2, heq.1⟩ hlenτ.symm hargs
          (ExtSubtypeMode.isShared_sharedExists ρ') k hk
      exact .transRule hstep₁ hstep₂
  case sharedConsAdtView =>
    intro _ _ _ _ _ ρ _ T_d n αs' _ τs' _ τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    by_cases hρ : ρ' = ρ
    · subst hρ
      exact .sharedConsAdtView he₀ he₁ rfl hd hn hlenα hlenτ hc
        (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj))
        (hle.notForbidden hnfρ) hf hlenυ hsplit' (by simp only [List.length_replicate]; omega)
        (fun k hk hk' => by
          rw [List.getElem_replicate]
          exact ih k hk hk' hD (hw.2.2 _ (List.getElem_mem hk)) (hτf k hk') _ _ _
            (hmono k (by omega)) hA (.refl _) hok)
    · -- each field via the instantiation at `ρ^?`, then to the one at `ρ'^?` (in `ext(Γ'.ctx)`)
      have hP : Γ'.Plain := ⟨hle.2.2.1, hle.consumed_right⟩
      obtain ⟨⟨T_d', hd', -, hlenτ'⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw'
      obtain rfl := hd.unique hd'
      subst hf
      refine .sharedConsAdtView he₀ he₁ rfl hd hn hlenα hlenτ hc
        (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj))
        (hP.notForbidden _) rfl hlenυ hsplit' (by simp only [List.length_replicate]; omega)
        (fun k hk hk' => ?_)
      rw [List.getElem_replicate]
      have hk'' : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
        simpa [TypeDecl.fieldTypes] using hk'
      have h₁ := ih k hk hk'' hD (hw.2.2 _ (List.getElem_mem hk)) (hτf k hk'') _ _ _
        (hmono k (by omega)) hA (Or.inr (Or.inr ⟨ρ, ρ', rfl, rfl, heq⟩)) hok
      have h₂ := TypeDecl.fieldTypes_extSubtype_equiv (Α := Α') (n := n) (αs := αs') hD hd heq
        (by simpa using hlenτ') (fun v hv => hargs v (by simpa using hv))
        (ExtSubtypeMode.isShared_sharedExists ρ') k hk''
      rw [← hP.eq_ext] at h₂
      exact .transRule (by rw [hP.seal_eq]; exact h₁) (by rw [hP.seal_eq]; exact h₂)
  case covariant =>
    intro _ _ _ _ _ ih hD hw hw' Γ' m' hle hrel hok
    exact .covariant (ih hD hw hw' _ _ _ hle .empty hrel hok)
  case contravariant =>
    intro _ _ _ _ _ ih hD hw hw' Γ' m' hle hrel hok
    exact .contravariant (ih hD hw' hw _ _ _ hle .empty hrel hok)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hD hw hw' Γ' m' hle hrel hok
    exact .invariant (ih₁ hD hw hw' _ _ _ hle .empty hrel hok)
      (ih₂ hD hw' hw _ _ _ hle .empty hrel hok)
  case fVar =>
    intro _ _ _ _ _ _ hv htv _ _ Γ' Α' _ _
    exact .var hv htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.box_iff] at hw
    exact .box hv (ih hD hw _ _ hle hA)
  case fLit =>
    intro _ _ _ _ _ _ hv _ _ Γ' Α' _ _
    exact .lit hv
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _ Γ' Α' hle _
    exact .shrBorrow hv (hle.noForbidden hnf)
  case fBot =>
    intro _ _ _ _ _ _ hv _ _ Γ' Α' _ _
    exact .bot hv
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _ Γ' Α' hle _
    exact .fnPtr hv (hle.noForbidden hnf)
  case fTuple =>
    intro _ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.tuple_iff] at hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    exact .tuple hv hsplit' (by simp only [List.length_replicate]; omega)
      (fun i hi => by
        rw [List.getElem_replicate]
        exact ih i hi hD (hw _ (List.getElem_mem hi)) _ _ (hmono i (by omega)) hA)
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.mutLoan_iff] at hw
    exact .mutLoan hv (hle.notForbidden hnf) (ih hD hw.1 _ _ hle.sealed hA)
      (hor.imp_right (fun hd => hle.1.lftDead hd))
  case fShrLoan =>
    intro _ _ _ _ _ β _ hv hnf _ hor ih hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.shrLoan_iff] at hw
    refine .shrLoan hv (hle.notForbidden hnf) (ih hD hw.1 _ _ (hle.restrict β) (hA.insert β)) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hle.1.lftDead h))
    · rcases hA γ hγ with hγ' | hdead
      · exact Or.inr (Or.inr ⟨γ, hγ', hle.notForbidden hnfγ, hle.1.lftLe hβγ⟩)
      · exact Or.inr (Or.inl (hdead.leDead (hle.1.lftLe hβγ)))
  case fMutBorrow =>
    intro _ _ _ _ _ β _ _ hv hnf _ _ ihs ihf hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.mutBorrow_iff] at hw
    exact .mutBorrow hv (hle.notForbidden hnf)
      (ihs hD hw.2.2.1 hw.2.1 _ _ _ (hle.kill β) .empty (.refl _) (.regular _))
      (ihf hD hw.2.2.1 _ _ hle (hA.filterLe hle.1 β))
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.resBorrow_iff] at hw
    exact .resBorrow hv (ih hD (Value.WellFormed.mutBorrow_iff.mpr
      ⟨Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) _ _ hle hA)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.resLoan_iff] at hw
    exact .resLoan hv
      (ih₁ hD (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩)
        _ _ hle hA)
      (ih₂ hD (Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) _ _ hle hA)
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hD hw Γ' Α' hle _
    rw [hv, Value.WellFormed.adt_iff] at hw
    obtain ⟨T_d', hd', αs'', hlen, hcomp, hnf', hcons⟩ := hlft
    exact .adt hv hd hlenα hlenτ (fun i hi => hle.notForbidden (hnfα i hi))
      (fun j hj => hle.noForbidden (hnfτ j hj))
      ⟨T_d', hd', αs'', hlen, fun i hi => (hcomp i hi).mono hle.1,
        fun i hi => hle.notForbidden (hnf' i hi), fun c hc => hle.1.lftLe (hcons c hc)⟩
      (fun j hj hf => ih j hj hf hD (hw.2.1 _ (List.getElem_mem hj)) _ _ hle.sealed .empty)
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.cons_iff] at hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    exact .cons hv hd hlenτ hn hlenυ hsplit' (by simp only [List.length_replicate]; omega)
      (fun k hk => by
        rw [List.getElem_replicate]
        exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ (hmono k (by omega)) hA)
  case fConsExists =>
    intro _ _ α _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.cons_iff] at hw
    subst hΓ
    obtain ⟨hsplit', hmono⟩ :=
      (hle.extendC_diff γs.toFinset (LftOptConstraint.leEach α γs)).split hsplit
    have hsub' : γs.toFinset ⊆ Γ'.exists := by
      rw [hle.2.2.1]
      rw [hle.2.1] at hsub
      exact hsub
    exact .consExists hv hd hlenτ hn hlenυ hlenγ hsub' hnodup rfl hsplit'
      (by simp only [List.length_replicate]; omega)
      (fun k hk => by
        rw [List.getElem_replicate]
        exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ (hmono k (by omega))
          (fun β hβ => (hA β hβ).imp_right (fun hd => (Ctx.Le.self_extend_nil _ _).lftDead hd)))
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hD hw
      Γ' Α' hle hA
    rw [hv] at hw
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    exact .struct hv hd hlenα hlenτ hone hnoex (fun i hi => hle.notForbidden (hnfα i hi))
      (fun j hj => hle.noForbidden (hnfτ j hj)) hf hsplit'
      (by simp only [List.length_replicate]; omega)
      (fun k hk hk' => by
        have hk₀ : k < Γs.length := by simpa using hk
        rw [List.getElem_replicate]
        exact ih k hk₀ hk' hD (hτf k hk') _ _ (hmono k hk₀) hA)
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ _ Γ' Α' _ _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hD hw Γ' Α' hle hA
    rw [hv, Value.WellFormed.ifThenElse_iff] at hw
    exact .ifThenElse hv (ih₀ hD hw.2.1 _ _ hle hA) (ih₁ hD hw.2.2 _ _ hle hA)

/-- **Context weakening for extended subtyping**, in contexts which neither bind nor consume
    a lifetime, for a well-formed source: the counterpart of `Subtype.mono`. -/
theorem ExtSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (hD : D.WellFormed)
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hP : Γ.Plain) (hP' : Γ'.Plain) (hw : τ.WellFormed D Δ)
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ' Α m τ τ' :=
  ExtSubtype.mono_all.1 h hD hw (h.wf_fwd hD hw) Γ' Α m
    ⟨hle, hP.1, hP'.1, hP'.2.trans hP.2.symm, hP.2⟩ (fun _ hβ => Or.inl hβ) (.refl m)
    (fun _ _ => hP'.notForbidden _)

/-- Context weakening for extended subtyping in `ext(Γ₀)`, for a well-formed source. -/
theorem ExtSubtype.mono_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₀' : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (hD : D.WellFormed) (hle : Ctx.Le Γ₀ Γ₀')
    (hw : τ.WellFormed D Δ) (h : ExtSubtype D Δ (.ext Γ₀) Α m τ τ') :
    ExtSubtype D Δ (.ext Γ₀') Α m τ τ' :=
  ExtSubtype.mono (Γ := .ext Γ₀) (Γ' := .ext Γ₀') hD hle ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hw h

/-- **Context weakening for extended forgettability**, in contexts which neither bind nor
    consume a lifetime, for a well-formed value: the counterpart of `Forgettable.mono`. -/
theorem ExtForgettable.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value} (hD : D.WellFormed)
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hP : Γ.Plain) (hP' : Γ'.Plain) (hw : τ.WellFormed D Δ)
    (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ' μ Α inside τ :=
  ExtSubtype.mono_all.2 h hD hw Γ' Α ⟨hle, hP.1, hP'.1, hP'.2.trans hP.2.symm, hP.2⟩
    (fun _ hβ => Or.inl hβ)

end BorrowCheck.BC
