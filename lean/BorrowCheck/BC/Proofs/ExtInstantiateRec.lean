/-
  BorrowCheck.BC.Proofs.ExtInstantiateRec — extended subtyping and extended forgettability along
  an instantiation of the lifetimes (`ExtLftCtx.InstOk`, `ExtInstantiate.lean`).

  `ExtSubtype.inst_all`: a derivation at `Γ` maps along `f` to a derivation at `Γ'` of the
  renamed endpoints, at the renamed mode, for any enclosing shared-loan set retargeting the image
  of the source one. Since `f` may identify lifetimes, the target may order two lifetimes the
  source does not: the mode `cross(Γ', ·, ·)` reached in the target then only relaxes the image of
  the source one, and ExtSubtype-MutableBorrow-Exists and ExtSubtype-Shared-ReservedLoan-Exists
  re-anchor their premise by the one-way weakening `ExtSubtype.mono_gen` (at `Γ'` itself), which
  needs well-formed endpoints; those are threaded through the induction outside the `fnptr` mode.
  The function-pointer rule re-chooses its fresh lifetimes (`LftMorph.fnPtr_inst_step`) outside
  the forbidden lifetimes of both contexts. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtInstantiate

@[expose] public section

namespace BorrowCheck.BC

namespace ExtSubtypeMode

theorem ne_fnptr_of_strict {m : ExtSubtypeMode} (h : m.strict ≠ .fnptr) : m ≠ .fnptr := by
  intro hm
  subst hm
  exact h rfl

theorem ne_fnptr_of_share {m : ExtSubtypeMode} {β : Option Lifetime} (h : m.share β ≠ .fnptr) :
    m ≠ .fnptr := by
  intro hm
  subst hm
  exact h (by simp [ExtSubtypeMode.share])

theorem ne_fnptr_of_extAdtMode {m : ExtSubtypeMode} {T_d : TypeDecl} {j : Nat}
    (h : T_d.extAdtMode j m.strict ≠ .fnptr) : m ≠ .fnptr := by
  intro hm
  subst hm
  exact h (ExtSubtypeMode.extAdtMode_fnptr T_d j)

end ExtSubtypeMode

theorem TypeDecl.existsArgs_map (T_d : TypeDecl) (n : Nat) (f : Lifetime → Lifetime)
    (r : Option Lifetime) :
    (T_d.existsArgs n r).map (Option.map f) = T_d.existsArgs n (r.map f) := by
  simp only [TypeDecl.existsArgs, List.map_replicate]

private theorem ExtLftCtx.lifetimes_of_live {Γ : ExtLftCtx} {x : Lifetime} (hx : x ∈ Γ.ctx.live) :
    x ∈ Γ.ctx.lifetimes := by
  simp only [LftCtx.lifetimes, Finset.mem_union]
  exact Or.inl (Or.inl hx)

/-- **Extended subtyping and extended forgettability along an instantiation.** -/
theorem ExtSubtype.inst_all {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'),
      (m ≠ .fnptr → τ.WellFormed D Δ ∧ τ'.WellFormed D Δ) → ExtSubtypeMode.ModeOk Γ m →
      ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx) (Α' : LftSet), ExtLftCtx.InstOk f Γ Γ' →
      LftSet.Retarget Γ'.ctx (Α.image (Option.map f)) Α' →
      ExtSubtype D Δ Γ' Α' (m.substLifetimes f) (τ.substLifetimes f) (τ'.substLifetimes f)) ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ α Α inside τ), τ.WellFormed D Δ → Γ.NotForbidden α →
      ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx) (Α' : LftSet), ExtLftCtx.InstOk f Γ Γ' →
      LftSet.Retarget Γ'.ctx (Α.image (Option.map f)) Α' →
      ExtForgettable D Δ Γ' (α.map f) Α' inside (τ.substLifetimes f)) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ =>
        (m ≠ .fnptr → τ.WellFormed D Δ ∧ τ'.WellFormed D Δ) → ExtSubtypeMode.ModeOk Γ m →
        ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx) (Α' : LftSet), ExtLftCtx.InstOk f Γ Γ' →
        LftSet.Retarget Γ'.ctx (Α.image (Option.map f)) Α' →
        ExtSubtype D Δ Γ' Α' (m.substLifetimes f) (τ.substLifetimes f) (τ'.substLifetimes f))
      (fun Γ m p τ τ' _ =>
        (m ≠ .fnptr → τ.WellFormed D Δ ∧ τ'.WellFormed D Δ) → ExtSubtypeMode.ModeOk Γ m →
        ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx), ExtLftCtx.InstOk f Γ Γ' →
        ExtSubtypeV D Δ Γ' (m.substLifetimes f) p (τ.substLifetimes f) (τ'.substLifetimes f))
      (fun Γ α Α inside τ _ => τ.WellFormed D Δ → Γ.NotForbidden α →
        ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx) (Α' : LftSet), ExtLftCtx.InstOk f Γ Γ' →
        LftSet.Retarget Γ'.ctx (Α.image (Option.map f)) Α' →
        ExtForgettable D Δ Γ' (α.map f) Α' inside (τ.substLifetimes f))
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
      (fun Γ Α m τ τ' _ =>
        (m ≠ .fnptr → τ.WellFormed D Δ ∧ τ'.WellFormed D Δ) → ExtSubtypeMode.ModeOk Γ m →
        ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx) (Α' : LftSet), ExtLftCtx.InstOk f Γ Γ' →
        LftSet.Retarget Γ'.ctx (Α.image (Option.map f)) Α' →
        ExtSubtype D Δ Γ' Α' (m.substLifetimes f) (τ.substLifetimes f) (τ'.substLifetimes f))
      (fun Γ m p τ τ' _ =>
        (m ≠ .fnptr → τ.WellFormed D Δ ∧ τ'.WellFormed D Δ) → ExtSubtypeMode.ModeOk Γ m →
        ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx), ExtLftCtx.InstOk f Γ Γ' →
        ExtSubtypeV D Δ Γ' (m.substLifetimes f) p (τ.substLifetimes f) (τ'.substLifetimes f))
      (fun Γ α Α inside τ _ => τ.WellFormed D Δ → Γ.NotForbidden α →
        ∀ (f : Lifetime → Lifetime) (Γ' : ExtLftCtx) (Α' : LftSet), ExtLftCtx.InstOk f Γ Γ' →
        LftSet.Retarget Γ'.ctx (Α.image (Option.map f)) Α' →
        ExtForgettable D Δ Γ' (α.map f) Α' inside (τ.substLifetimes f))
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
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ f Γ' Α' hI _
    subst he₀ he₁
    exact .refl rfl rfl (hI.noForbidden hnf)
  case literalValue =>
    intro _ _ _ _ _ lit he₀ he₁ _ _ f Γ' Α' _ _
    subst he₀ he₁
    simpa [Value.substLifetimes, Literal.Val.toType] using
      (ExtSubtype.literalValue (D := D) (Δ := Δ) (Γ := Γ') (Α := Α') (lit := lit)
        (m := _) rfl rfl)
  case transRule =>
    intro Γ _ m _ _ _ h₀ _ ih₀ ih₁ hW hok f Γ' Α' hI hA
    have hok' := hok.mono (ExtLftCtx.forbidden_seal Γ).le
    have hW₀ : m ≠ .fnptr → _ ∧ _ := fun hm => ⟨(hW hm).1, h₀.wf_fwd hD (hW hm).1⟩
    have hW₁ : m ≠ .fnptr → _ ∧ _ := fun hm => ⟨h₀.wf_fwd hD (hW hm).1, (hW hm).2⟩
    exact .transRule (ih₀ hW₀ hok' f _ _ hI.sealed hA) (ih₁ hW₁ hok' f _ _ hI.sealed hA)
  case mutBorrow =>
    intro Γ _ m _ _ α _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hWp : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_strict hm))
      rw [Value.WellFormed.mutBorrow_iff, Value.WellFormed.mutBorrow_iff] at hw
      exact ⟨hw.2.2.1, hw.1.2.1⟩
    have hWc : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_strict hm))
      rw [Value.WellFormed.mutBorrow_iff, Value.WellFormed.mutBorrow_iff] at hw
      exact ⟨hw.1.2.2.1, hw.2.2.2.1⟩
    have hp := ihp hWp (.strict _ _) f _ ∅ hI.sealed (.empty_image _ _)
    have hc := ihc hWc (.strict _ _) f _ _ hI (hA.filterLe_image hI.morph α)
    rw [ExtSubtypeMode.substLifetimes_strict'] at hp hc
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hI.morph.lftLe hge) ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩
      hp hc
  case shrBorrow =>
    intro Γ _ m _ _ _ β _ _ he₀ he₁ hge hnf _ ih hW _ f Γ' Α' hI _
    subst he₀ he₁
    have hW' : m.share β ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_share hm))
      rw [Value.WellFormed.shrBorrow_iff, Value.WellFormed.shrBorrow_iff] at hw
      exact ⟨hw.1.1, hw.2.1⟩
    have h := ih hW' (.share (ExtLftCtx.NotForbidden.mono (ExtLftCtx.forbidden_seal Γ).le hnf.2) _)
      f _ ∅ hI.sealed (.empty_image _ _)
    rw [ExtSubtypeMode.substLifetimes_share'] at h
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hI.morph.lftLe hge) ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩ h
  case mutLoan =>
    intro Γ _ m _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_strict hm))
      rw [Value.WellFormed.mutLoan_iff, Value.WellFormed.mutLoan_iff] at hw
      exact ⟨hw.1.1, hw.2.1⟩
    have h := ih hW' (.strict _ _) f _ _ hI.sealed hA
    rw [ExtSubtypeMode.substLifetimes_strict'] at h
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hI.morph.lftLe hle) ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩ h
  case resBorrow =>
    intro Γ _ m _ _ _ _ β _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hWp : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_strict hm))
      rw [Value.WellFormed.resBorrow_iff, Value.WellFormed.resBorrow_iff] at hw
      exact ⟨hw.1.2.1, hw.2.2.1⟩
    have hWf : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_strict hm))
      rw [Value.WellFormed.resBorrow_iff, Value.WellFormed.resBorrow_iff] at hw
      exact ⟨hw.2.2.2.1, hw.1.2.2.1⟩
    have hp := ihp hWp (.strict _ _) f _ _ hI.sealed (hA.filterLe_image hI.morph β)
    have hf := ihf hWf (.strict _ _) f _ ∅ hI.sealed (.empty_image _ _)
    rw [ExtSubtypeMode.substLifetimes_strict'] at hp hf
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hI.morph.lftLe hle) (hI.morph.lftLe hge)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2.1, hI.notForbidden hnf.2.2.1,
        hI.notForbidden hnf.2.2.2⟩ hp hf
  case resBorrowActivate =>
    intro _ _ m _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _ f Γ' Α' hI _
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
      (hI.morph.lftDead hdead) (hI.notForbidden hnf)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ f Γ' Α' hI _
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩
  case resLoan =>
    intro Γ _ m _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hw₀ : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := (hW (ExtSubtypeMode.ne_fnptr_of_strict hm))
      rw [Value.WellFormed.resLoan_iff, Value.WellFormed.resLoan_iff] at hw
      exact hw
    have hp := ihp (fun hm => ⟨(hw₀ hm).2.2.2.1, (hw₀ hm).1.2.2.1⟩) (.strict _ _) f _ ∅ hI.sealed
      (.empty_image _ _)
    have hc := ihc (fun hm => ⟨(hw₀ hm).1.2.2.2.1, (hw₀ hm).2.2.2.2.1⟩) (.strict _ _) f _ _ hI
      (hA.filterLe_image hI.morph α)
    have hf := ihf (fun hm => ⟨(hw₀ hm).1.2.2.2.2.1, (hw₀ hm).2.2.2.2.2.1⟩) (.strict _ _) f _ _
      hI.sealed hA
    rw [ExtSubtypeMode.substLifetimes_strict'] at hp hc hf
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hI.morph.lftLe hge) (hI.morph.lftLe hle)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2.1, hI.notForbidden hnf.2.2.1,
        hI.notForbidden hnf.2.2.2⟩ hp hc hf
  case resLoanActivate =>
    intro Γ _ m _ _ α β _ _ _ _ _ he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hw := hW hne
    rw [Value.WellFormed.resLoan_iff, Value.WellFormed.mutLoan_iff] at hw
    have hF := ihF (Value.WellFormed.mutBorrow_iff.mpr
      ⟨hw.1.1, hw.1.2.2.1, hw.1.2.2.2.1, hw.1.2.2.2.2.2.1⟩) (fun _ h => by cases h) f _ ∅ hI
      (.empty_image _ _)
    have hf := ihf (fun _ => ⟨hw.1.2.2.2.2.1, hw.2.1⟩) (.strict _ _) f _ _ hI.sealed hA
    rw [ExtSubtypeMode.substLifetimes_strict'] at hf
    simp only [Value.substLifetimes, LftVar.map_rename_bind, Option.map_none] at hF ⊢
    have hcf' := Compat.substLifetimes f hcf
    exact .resLoanActivate rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
      (hI.morph.lftDead hdead) (hI.morph.lftLe hle) ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩
      hcf' hF hf
  case resLoanDeadRight =>
    intro _ _ m _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ _ f Γ' Α' hI _
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
      (hI.morph.lftDead hdead) (hI.notForbidden hnf) (hI.noForbidden hnfp) (hI.noForbidden hnfc)
      (Compat.substLifetimes f hpc) (Compat.substLifetimes f hcf)
  case shrLoan =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hle hnf _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.shrLoan_iff, Value.WellFormed.shrLoan_iff] at hw
      exact ⟨hw.1.1, hw.2.1⟩
    have h := ih hW' (hok.mono (ExtLftCtx.forbidden_restrict Γ α).le) f _ _ (hI.restrict α)
      (hA.insert_image β)
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (hI.morph.lftLe hle) ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩ h
  case shrLoanSubsumed =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hne hβ hle hnf _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.shrLoan_iff] at hw
      exact ⟨hw.1.1, hw.2⟩
    have h := ih hW' (hok.mono (ExtLftCtx.forbidden_restrict Γ α).le) f _ _ (hI.restrict α) hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    rcases hA.mem hβ with hβ' | hdead
    · exact .shrLoanSubsumed rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne) hβ'
        (hI.morph.lftLe hle) ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩ h
    · exact .shrLoanDeadLeft rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
        (hdead.leDead (hI.morph.lftLe hle)) h
  case box =>
    intro _ _ m _ _ _ _ he₀ he₁ _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.box_iff, Value.WellFormed.box_iff] at hw
      exact hw
    simp only [Value.substLifetimes]
    exact .box rfl rfl (ih hW' hok f _ _ hI hA)
  case bot =>
    intro _ _ m _ _ τ _ he₀ he₁ _ hcp hfn ihF hW _ f Γ' Α' hI hA
    subst he₀ he₁
    simp only [Value.substLifetimes]
    have hcp' := Compat.substLifetimes f hcp
    by_cases hm : m = .fnptr
    · obtain ⟨τ'', rfl⟩ := hfn hm
      subst hm
      have hb : (Value.bot τ'').substLifetimes f = .bot (τ''.substLifetimes f) := by
        simp [Value.substLifetimes]
      exact .bot rfl rfl (.bot hb) hcp' (fun _ => ⟨τ''.substLifetimes f, hb⟩)
    · have hF := ihF (hW hm).1 (fun _ h => by cases h) f _ _ hI hA
      simp only [Option.map_none] at hF
      exact .bot rfl rfl hF hcp'
        (fun h => absurd ((ExtSubtypeMode.substLifetimes_eq_fnptr' f).mp h) hm)
  case mutLoanDeadLeft =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hdead _ ih hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW (ExtSubtypeMode.ne_fnptr_of_strict hm)
      rw [Value.WellFormed.mutLoan_iff] at hw
      exact ⟨hw.1.1, hw.2⟩
    have h := ih hW' (.strict _ _) f _ _ hI hA
    rw [ExtSubtypeMode.substLifetimes_strict'] at h
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
      (hI.morph.lftDead hdead) h
  case shrLoanDeadLeft =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hne hdead _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.shrLoan_iff] at hw
      exact ⟨hw.1.1, hw.2⟩
    have h := ih hW' (hok.mono (ExtLftCtx.forbidden_restrict Γ α).le) f _ _ (hI.restrict α) hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
      (hI.morph.lftDead hdead) h
  case mutLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hne hnf _ _ ih ihF hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hw := hW hne
    rw [Value.WellFormed.mutLoan_iff] at hw
    have h := ih (fun _ => ⟨hw.1, hw.2.1⟩) (.strict _ _) f _ _ (hI.sealed.kill α)
      (hA.ctxLe (Ctx.Le.kill_self _ _))
    rw [ExtSubtypeMode.substLifetimes_strict'] at h
    have hF := ihF hw.1 (fun _ h => by cases h) f _ _ hI hA
    simp only [Option.map_none] at hF
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanRight rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
      (hI.notForbidden hnf) h hF
  case mutLoanSame =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hnf _ ih hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m.strict ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW (ExtSubtypeMode.ne_fnptr_of_strict hm)
      rw [Value.WellFormed.mutLoan_iff] at hw
      exact ⟨hw.1, hw.2.1⟩
    have h := ih hW' (.strict _ _) f _ _ hI.sealed hA
    rw [ExtSubtypeMode.substLifetimes_strict'] at h
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (hI.notForbidden hnf) h
  case shrLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hnf _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.shrLoan_iff] at hw
      exact ⟨hw.1, hw.2.1⟩
    have h := ih hW' (hok.mono (ExtLftCtx.forbidden_restrict Γ α).le) f _ _ (hI.restrict α)
      (hA.insert_image α)
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (hI.notForbidden hnf) h
  case tuple =>
    intro Γ _ m _ _ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    obtain ⟨hsplit', hI'⟩ := hI.split hsplit
    simp only [Value.substLifetimes]
    refine .tuple rfl rfl (by simpa using hlen) hsplit' (by simp [hlenΓ]) (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    have hW' : m ≠ .fnptr → τs[i].WellFormed D Δ ∧ (τs'[i]'(by omega)).WellFormed D Δ :=
      fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.tuple_iff, Value.WellFormed.tuple_iff] at hw
      exact ⟨hw.1 _ (List.getElem_mem hi₀), hw.2 _ (List.getElem_mem _)⟩
    have h := ih i hi₀ hW' (hok.mono (hsplit.forbidden_subset i (by omega))) f _ _
      (hI' i (by omega)) hA
    simpa only [List.getElem_map] using h
  case adt =>
    intro Γ _ m _ _ _ T_d αs _ τs τs' he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hW _ f Γ' Α' hI _
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun i hi => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map] using hI.morph.lftComp (hcomp i hi₀)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map] using
        (⟨hI.notForbidden (hnfα i hi₀).1, hI.notForbidden (hnfα i hi₀).2⟩ :
          Γ'.NotForbidden _ ∧ Γ'.NotForbidden _)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using
        (⟨hI.noForbidden (hnfτ j hj₀).1, hI.noForbidden (hnfτ j hj₀).2⟩ :
          Γ'.NoForbidden _ ∧ Γ'.NoForbidden _)
    · have hj₀ : j < τs.length := by simpa using hj
      have hW' : T_d.extAdtMode j m.strict ≠ .fnptr →
          τs[j].WellFormed D Δ ∧ (τs'[j]'(by omega)).WellFormed D Δ := fun hm => by
        have hw := hW (ExtSubtypeMode.ne_fnptr_of_extAdtMode hm)
        rw [Value.WellFormed.adt_iff, Value.WellFormed.adt_iff] at hw
        exact ⟨hw.1.2.1 _ (List.getElem_mem hj₀), hw.2.2.1 _ (List.getElem_mem _)⟩
      have h := ih j hj₀ hW' (.extAdtMode _ _ _ _) f _ hI.sealed
      rw [ExtSubtypeMode.extAdtMode_substLifetimes', ExtSubtypeMode.substLifetimes_strict'] at h
      simpa only [List.getElem_map] using h
  case cons =>
    intro Γ _ m _ _ _ _ τs τs' υs υs' Γs he₀ he₁ hlenτ hcp hlenυ hsplit hlenΓ _ ih hW hok f Γ' Α'
      hI hA
    subst he₀ he₁
    obtain ⟨hsplit', hI'⟩ := hI.split hsplit
    simp only [Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ) hsplit'
      (by simp [hlenΓ]) (fun k hk => ?_)
    · simpa only [List.getElem_map] using Compat.substLifetimes f (hcp j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hW' : m ≠ .fnptr → υs[k].WellFormed D Δ ∧ (υs'[k]'(by omega)).WellFormed D Δ :=
        fun hm => by
        have hw := hW hm
        rw [Value.WellFormed.cons_iff, Value.WellFormed.cons_iff] at hw
        exact ⟨hw.1.2.2 _ (List.getElem_mem hk₀), hw.2.2.2 _ (List.getElem_mem _)⟩
      have h := ih k hk₀ hW' (hok.mono (hsplit.forbidden_subset k (by omega))) f _ _
        (hI' k (by omega)) hA
      simpa only [List.getElem_map] using h
  case consAdt =>
    intro Γ _ m _ _ _ T_d n _ τs _ υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcp hn hlenγ hsub hnodup
      hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hmap : (γs.map f).toFinset = γs.toFinset.image f := by ext y; simp
    have hIW := hI.withExists_diff hsub
    rw [← hmap] at hIW
    obtain ⟨hsplit', hI'⟩ := hIW.split hsplit
    have hsub' : (γs.map f).toFinset ⊆ Γ'.exists := by
      rw [hmap]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hI.exists_map x (hsub hx)
    have hnodup' : (γs.map f).Nodup := hnodup.map_on fun x hx y hy he =>
      hI.inj x (hsub (List.mem_toFinset.mpr hx)) y
        (Finset.mem_union_left _ (hsub (List.mem_toFinset.mpr hy))) he
    have hf' := TypeDecl.fieldTypes_substLifetimes (σ := f) hf
    simp only [List.map_map, Function.comp_def, Option.map_some] at hf'
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) hn
      (γs := γs.map f) (by simpa using hlenγ) hsub' hnodup' (fun i hi => ?_) (fun j hj => ?_)
      (by simpa [List.map_map, Function.comp_def] using hf') (by simpa using hlenυ) hsplit'
      (by simp [hlenΓ]) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using Compat.substLifetimes f (hcp j (by simpa using hj))
    · simpa only [List.getElem_map] using hI.notForbidden (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hI.noForbidden (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have hW' : m ≠ .fnptr → υs[k].WellFormed D Δ ∧ τf[k].WellFormed D Δ := fun hm => by
        have hw := hW hm
        rw [Value.WellFormed.cons_iff] at hw
        refine ⟨hw.1.2.2 _ (List.getElem_mem hk₀), ?_⟩
        subst hf
        exact TypeDecl.fieldTypes_wellFormed hD hd hw.2 k hk₁
      have hF : (Γs[k]'(by omega)).forbidden ⊆ Γ.forbidden :=
        (hsplit.forbidden_subset k (by omega)).trans
          (ExtLftCtx.forbidden_withExists_diff_subset Γ _)
      have h := ih k hk₀ hk₁ hW' (hok.mono hF) f _ _ (hI' k (by omega)) hA
      simpa only [List.getElem_map] using h
  case adtStruct =>
    intro Γ _ m _ _ _ T_d _ τs _ υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hcp hlenγ hsub hnodup
      hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hmap : (γs.map f).toFinset = γs.toFinset.image f := by ext y; simp
    have hIW := hI.withExists_diff hsub
    rw [← hmap] at hIW
    obtain ⟨hsplit', hI'⟩ := hIW.split hsplit
    have hsub' : (γs.map f).toFinset ⊆ Γ'.exists := by
      rw [hmap]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hI.exists_map x (hsub hx)
    have hnodup' : (γs.map f).Nodup := hnodup.map_on fun x hx y hy he =>
      hI.inj x (hsub (List.mem_toFinset.mpr hx)) y
        (Finset.mem_union_left _ (hsub (List.mem_toFinset.mpr hy))) he
    have hf' := TypeDecl.fieldTypes_substLifetimes (σ := f) hf
    simp only [List.map_map, Function.comp_def, Option.map_some] at hf'
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hlenα) hctor (by simpa using hlenτ)
      (fun j hj => ?_) (γs := γs.map f) (by simpa using hlenγ) hsub' hnodup' (fun i hi => ?_)
      (fun j hj => ?_) (by simpa [List.map_map, Function.comp_def] using hf')
      (by simpa using hlenυ) hsplit' (by simp [hlenΓ]) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using Compat.substLifetimes f (hcp j (by simpa using hj))
    · simpa only [List.getElem_map] using hI.notForbidden (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hI.noForbidden (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have hW' : m ≠ .fnptr → τf[k].WellFormed D Δ ∧ υs[k].WellFormed D Δ := fun hm => by
        have hw := hW hm
        rw [Value.WellFormed.cons_iff] at hw
        refine ⟨?_, hw.2.2.2 _ (List.getElem_mem hk₀)⟩
        subst hf
        exact TypeDecl.fieldTypes_wellFormed hD hd hw.1 k hk₁
      have hF : (Γs[k]'(by omega)).forbidden ⊆ Γ.forbidden :=
        (hsplit.forbidden_subset k (by omega)).trans
          (ExtLftCtx.forbidden_withExists_diff_subset Γ _)
      have h := ih k hk₀ hk₁ hW' (hok.mono hF) f _ _ (hI' k (by omega)) hA
      simpa only [List.getElem_map] using h
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ n n' _ C' τs τs' _ _ βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret _ _ f Γ' Α' hI _
    subst hΓ₁ hΓ₂ hΓ₃
    unfold Value.replaceDead at hv₀ hv₁
    have hsub₃ : ∀ {A A' : Finset Lifetime} (B C : Finset Lifetime), A ⊆ A' →
        A ∪ B ∪ C ⊆ A' ∪ B ∪ C := fun B C hA =>
      Finset.union_subset_union (Finset.union_subset_union hA subset_rfl) subset_rfl
    have hγ₀ : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun h =>
      hγ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.consumed)) h)
    have hγZ : γ ∉ Γ.forbidden := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hγ₀ (Finset.mem_union_left _ (Finset.mem_union_left _
          (ExtLftCtx.lifetimes_of_live (hI.src_live h))))
      · exact hγ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right Γ.ctx.lifetimes h)))
    have hfr₀ : Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes) := Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hmem =>
      hfr.not_mem hβ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hβZ : ∀ β ∈ βs, β ∉ Γ.forbidden := fun β hβ hmem => hfr.not_mem hβ
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right ((Γ.ctx.freshBelow γ).lifetimes) hmem)))
    have hδ₀ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes := fun hmem =>
      hδ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hδZ : δ ∉ Γ.forbidden := fun hmem => hδ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right (((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes) hmem)))
    obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm₂,
      hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'Z₀, hδ'Z₀, hβ'Z₀, hσ₂Z⟩ :=
      hI.morph.fnPtr_inst_step hγ₀ hv₀ hv₁ hfr₀ hC' hδ₀ hιlive hsat hγZ hβZ hδZ Γ'.forbidden
    have hsplit₃ : ∀ {x : Lifetime} {A Y B C : Finset Lifetime}, x ∈ A ∪ Y ∪ B ∪ C →
        x ∈ A ∪ B ∪ C ∨ x ∈ Y := fun hmem => by
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Or.inr h
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Or.inl (Finset.mem_union_right _ h)
    have hY' : Γ'.consumed ⊆ Γ'.forbidden := Finset.subset_union_right
    have hγ'' : γ' ∉ Γ'.lifetimes ∪ (τ_fn.substLifetimes f).allLifetimes ∪
        (τ'_fn.substLifetimes f).allLifetimes := fun hmem => by
      rcases hsplit₃ (A := Γ'.ctx.lifetimes) (Y := Γ'.consumed) hmem with h | h
      · exact hγ' h
      · exact hγ'Z₀ (Finset.mem_union_right _ (hY' h))
    have hfr'' : Fresh n' βs' ((Γ'.seal.freshBelow γ').lifetimes ∪
        (τ_fn.substLifetimes f).allLifetimes ∪ (τ'_fn.substLifetimes f).allLifetimes) :=
      Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
        rcases hsplit₃ (A := (Γ'.ctx.freshBelow γ').lifetimes) (Y := Γ'.forbidden) hmem with h | h
        · exact hfr'.not_mem hβ h
        · exact hβ'Z₀ β hβ (Finset.mem_union_right _ h)
    have hδ'' : δ' ∉ ((Γ'.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
        (τ_fn.substLifetimes f).allLifetimes ∪ (τ'_fn.substLifetimes f).allLifetimes :=
      fun hmem => by
        rcases hsplit₃ (A := ((Γ'.ctx.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γ'.forbidden) hmem
          with h | h
        · exact hδ' h
        · exact hδ'Z₀ (Finset.mem_union_right _ h)
    have hI₃ : ExtLftCtx.InstOk σ₂ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Γ'.seal.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
      refine ExtLftCtx.InstOk.of_sealed hm₂
        (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
        (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]) ?_
      simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      intro x hx
      by_contra hxZ
      rcases hσ₂Z x hxZ with h | ⟨y, hy, h⟩
      · rw [h] at hx
        exact hγ'Z₀ (Finset.mem_union_right _ hx)
      · rw [h] at hx
        exact hy (hI.forbidden_refl hx)
    have hWfn : ExtSubtypeMode.fnptr ≠ .fnptr → ∀ {a b : Value},
        a.WellFormed D Δ ∧ b.WellFormed D Δ := fun h => absurd rfl h
    refine .fnPtr (ιs := ιs.map σ₂) (hI.noForbidden hnf₀) (hI.noForbidden hnf₁) hγ''
      rfl hw₀ hw₁ (by omega) hfr'' hcl' rfl hδ'' rfl (by simp only [List.length_map, hιlen])
      hlive' (hclι hC) hsat' ?_ ?_
    · intro k hk
      have hk₀ : k < τs.length := by omega
      have hk₁ : k < τs'.length := by omega
      have ih := ihargs k hk₀ (fun h => absurd rfl h) (fun _ h => by cases h) σ₂ _ ∅ hI₃
        (.empty_image _ _)
      rw [hτs' k hk₁ (by omega), hτs k hk₀ hk] at ih
      exact ih
    · have ih := ihret (fun h => absurd rfl h) (fun _ h => by cases h) σ₂ _ ∅ hI₃
        (.empty_image _ _)
      rw [hτ, hτ'] at ih
      exact ih
  case symbolicElim =>
    intro _ _ m _ _ _ _ he₀ he₁ hne _ _ f Γ' Α' _ _
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .symbolicElim rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne)
  case symbolicSubtype =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne _ ih _ hok f Γ' Α' hI hA
    subst he₀ he₁
    have h := ih (fun _ => ⟨.lit rfl, .lit rfl⟩) hok f _ _ hI hA
    simp only [Value.substLifetimes] at h ⊢
    exact .symbolicSubtype rfl rfl (ExtSubtypeMode.ne_fnptr_substLifetimes f hne) h
  case ifThenElse =>
    intro _ _ m _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW₀ : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.ifThenElse_iff, Value.WellFormed.ifThenElse_iff] at hw
      exact ⟨hw.1.2.1, hw.2.2.1⟩
    have hW₁ : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.ifThenElse_iff, Value.WellFormed.ifThenElse_iff] at hw
      exact ⟨hw.1.2.2, hw.2.2.2⟩
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ hW₀ hok f _ _ hI hA) (ih₁ hW₁ hok f _ _ hI hA)
  case sharedShrLoanLeft =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hsh _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁
    have hW' : m ≠ .fnptr → _ ∧ _ := fun hm => by
      have hw := hW hm
      rw [Value.WellFormed.shrLoan_iff] at hw
      exact ⟨hw.1.1, hw.2⟩
    have h := ih hW' (hok.mono (ExtLftCtx.forbidden_restrict Γ α).le) f _ _ (hI.restrict α) hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedShrLoanLeft rfl rfl (hsh.substLifetimes' f) h
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hcp _ _ f Γ' Α' _ _
    subst he₀ he₁
    have hcp' := Compat.substLifetimes f hcp
    simp only [Value.substLifetimes] at hcp' ⊢
    exact .sharedBot rfl rfl (hsh.substLifetimes' f) hcp'
  case sharedMutLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hsh hnf _ ih hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hw := hW hsh.ne_fnptr
    rw [Value.WellFormed.mutLoan_iff] at hw
    have h := ih (fun _ => ⟨hw.1, hw.2.1⟩) (.strict _ .sharedStrict) f _ _ (hI.sealed.kill α)
      (hA.ctxLe (Ctx.Le.kill_self _ _))
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedMutLoanRight rfl rfl (hsh.substLifetimes' f) (hI.notForbidden hnf) h
  case sharedResLoan =>
    intro Γ _ m _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf hW _ f Γ' Α' hI hA
    subst he₀ he₁
    have hw := hW hsh.ne_fnptr
    rw [Value.WellFormed.resLoan_iff, Value.WellFormed.resLoan_iff] at hw
    have hc := ihc (fun _ => ⟨hw.1.2.2.2.1, hw.2.2.2.2.1⟩) (.strict _ .sharedStrict) f _ _ hI
      (hA.filterLe_image hI.morph α)
    have hf := ihf (fun _ => ⟨hw.1.2.2.2.2.1, hw.2.2.2.2.2.1⟩) (.strict _ .sharedStrict) f _ _
      hI.sealed hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResLoan rfl rfl (hsh.substLifetimes' f) (hI.morph.lftLe hge) (hI.morph.lftLe hle)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2.1, hI.notForbidden hnf.2.2.1,
        hI.notForbidden hnf.2.2.2⟩ (Compat.substLifetimes f hp) hc hf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ _ f Γ' Α' hI _
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResLoanActivate rfl rfl (hsh.substLifetimes' f) (hI.morph.lftDead hdead)
      (hI.notForbidden hnf) (Compat.substLifetimes f hpc) (Compat.substLifetimes f hcf)
  case mutBorrowExists =>
    intro Γ _ m _ _ ρ α β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hW hok f Γ' Α' hI hA
    subst he₀ he₁ hmρ
    have hsh : (ExtSubtypeMode.sharedExists ρ).IsShared := ExtSubtypeMode.isShared_sharedExists ρ
    have hw := hW hsh.ne_fnptr
    rw [Value.WellFormed.mutBorrow_iff, Value.WellFormed.mutBorrow_iff] at hw
    have hc := ihc (fun _ => ⟨hw.1.2.2.1, hw.2.2.2.1⟩) (hok.cross hnf.2 _) f _ _ hI
      (hA.filterLe_image hI.morph α)
    have hc' := ExtSubtype.mono_gen.1 hc hD (hw.1.2.2.1.substLifetimes f)
      (hw.2.2.2.1.substLifetimes f) Γ' _ _ hI.monoLeX_self
      (Or.inl ((ExtSubtypeMode.isShared_sharedExists _).cross_isShared Γ'.ctx (β.map f)))
      (.self _ _) (ExtSubtypeMode.Relax.cross_substLifetimes f hI.morph _ β)
      ((hI.modeOk hok).cross (hI.notForbidden hnf.2) _)
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowExists rfl rfl rfl (hI.morph.lftLe hge)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2⟩ (Compat.substLifetimes f hcp) hc'
  case sharedMutLoanExists =>
    intro Γ _ m _ _ ρ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih hW _ f Γ' Α' hI hA
    subst he₀ he₁ hmρ
    have hw := hW (ExtSubtypeMode.isShared_sharedExists ρ).ne_fnptr
    rw [Value.WellFormed.mutLoan_iff, Value.WellFormed.mutLoan_iff] at hw
    have h := ih (fun _ => ⟨hw.1.1, hw.2.1⟩) (.strict _ .sharedStrict) f _ _ hI.sealed hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedMutLoanExists rfl rfl rfl (hI.morph.lftLe hle)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2.1, hI.notForbidden hnf.2.2⟩ h
  case sharedResLoanExists =>
    intro Γ _ m _ _ ρ α α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf hW hok f Γ' Α'
      hI hA
    subst he₀ he₁ hmρ
    have hsh : (ExtSubtypeMode.sharedExists ρ).IsShared := ExtSubtypeMode.isShared_sharedExists ρ
    have hw := hW hsh.ne_fnptr
    rw [Value.WellFormed.resLoan_iff, Value.WellFormed.resLoan_iff] at hw
    have hc := ihc (fun _ => ⟨hw.1.2.2.2.1, hw.2.2.2.2.1⟩) (hok.cross hnf.2.1 _) f _ _ hI
      (hA.filterLe_image hI.morph α)
    have hc' := ExtSubtype.mono_gen.1 hc hD (hw.1.2.2.2.1.substLifetimes f)
      (hw.2.2.2.2.1.substLifetimes f) Γ' _ _ hI.monoLeX_self
      (Or.inl ((ExtSubtypeMode.isShared_sharedExists _).cross_isShared Γ'.ctx (α'.map f)))
      (.self _ _) (ExtSubtypeMode.Relax.cross_substLifetimes f hI.morph _ α')
      ((hI.modeOk hok).cross (hI.notForbidden hnf.2.1) _)
    have hf := ihf (fun _ => ⟨hw.1.2.2.2.2.1, hw.2.2.2.2.2.1⟩) (.strict _ .sharedStrict) f _ _
      hI.sealed hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResLoanExists rfl rfl rfl (hI.morph.lftLe hge) (hI.morph.lftLe hle)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2.1, hI.notForbidden hnf.2.2.1,
        hI.notForbidden hnf.2.2.2.1, hI.notForbidden hnf.2.2.2.2⟩
      (Compat.substLifetimes f hcp) hc' hf
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf _ _ f Γ' Α' hI _
    subst he₀ he₁ hmρ
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResBorrowExists rfl rfl rfl (hI.morph.lftLe hle) (hI.morph.lftLe hge)
      ⟨hI.notForbidden hnf.1, hI.notForbidden hnf.2.1, hI.notForbidden hnf.2.2.1,
        hI.notForbidden hnf.2.2.2.1, hI.notForbidden hnf.2.2.2.2⟩
      (Compat.substLifetimes f hcp) (Compat.substLifetimes f hcf)
  case sharedAdtStructView =>
    intro _ _ _ _ _ ρ _ T_d αs τs τf he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf _ _ f Γ'
      Α' hI _
    subst he₀ he₁ hmρ hf
    have hf' := TypeDecl.fieldTypes_substLifetimes (σ := f) (rfl :
      T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ) = T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ))
    rw [TypeDecl.existsArgs_map] at hf'
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .sharedAdtStructView rfl ?_ rfl hd hctor hsv (by simpa using hlenα) (by simpa using hlenτ)
      (fun i hi => ?_) (fun j hj => ?_) (hI.notForbidden hnfρ) rfl
    · rw [hf']
    · simpa only [List.getElem_map] using hI.notForbidden (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hI.noForbidden (hnfτ j (by simpa using hj))
  case sharedConsAdtView =>
    intro Γ _ m _ _ ρ _ T_d n _ τs _ υs τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hcp hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih hW hok f Γ' Α' hI hA
    subst he₀ he₁ hmρ
    obtain ⟨hsplit', hI'⟩ := hI.split hsplit
    have hf' := TypeDecl.fieldTypes_substLifetimes (σ := f) hf
    rw [TypeDecl.existsArgs_map] at hf'
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .sharedConsAdtView rfl rfl rfl hd hn (by simpa using hlenα) (by simpa using hlenτ)
      (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (hI.notForbidden hnfρ) hf'
      (by simpa using hlenυ) hsplit' (by simp [hlenΓ]) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using Compat.substLifetimes f (hcp j (by simpa using hj))
    · simpa only [List.getElem_map] using hI.notForbidden (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hI.noForbidden (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have hW' : ExtSubtypeMode.sharedExists ρ ≠ .fnptr →
          υs[k].WellFormed D Δ ∧ τf[k].WellFormed D Δ := fun hm => by
        have hw := hW hm
        rw [Value.WellFormed.cons_iff] at hw
        refine ⟨hw.1.2.2 _ (List.getElem_mem hk₀), ?_⟩
        subst hf
        exact TypeDecl.fieldTypes_wellFormed hD hd hw.2 k hk₁
      have h := ih k hk₀ hk₁ hW' (hok.mono (hsplit.forbidden_subset k (by omega))) f _ _
        (hI' k (by omega)) hA
      simpa only [List.getElem_map] using h
  case covariant =>
    intro _ _ _ _ _ ih hW hok f Γ' hI
    exact .covariant (ih hW hok f _ ∅ hI (.empty_image _ _))
  case contravariant =>
    intro _ _ _ _ _ ih hW hok f Γ' hI
    exact .contravariant (ih (fun hm => (hW hm).symm) hok f _ ∅ hI (.empty_image _ _))
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hW hok f Γ' hI
    exact .invariant (ih₁ hW hok f _ ∅ hI (.empty_image _ _))
      (ih₂ (fun hm => (hW hm).symm) hok f _ ∅ hI (.empty_image _ _))
  case fVar =>
    intro _ _ _ _ _ _ hv htv _ _ f Γ' Α' _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.box_iff] at hw
    simp only [Value.substLifetimes]
    exact .box rfl (ih hw hα f _ _ hI hA)
  case fLit =>
    intro _ _ _ _ _ _ hv _ _ f Γ' Α' _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _ f Γ' Α' hI _
    subst hv
    have h := hI.noForbidden hnf
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at h ⊢
    exact .shrBorrow rfl h
  case fBot =>
    intro _ _ _ _ _ _ hv _ _ f Γ' Α' _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _ f Γ' Α' hI _
    subst hv
    have h := hI.noForbidden hnf
    simp only [Value.substLifetimes] at h ⊢
    exact .fnPtr rfl h
  case fTuple =>
    intro Γ _ _ _ _ τs Γs hv hsplit hlenΓ _ ih hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.tuple_iff] at hw
    obtain ⟨hsplit', hI'⟩ := hI.split hsplit
    simp only [Value.substLifetimes]
    refine .tuple rfl hsplit' (by simp [hlenΓ]) (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    have h := ih i hi₀ (hw _ (List.getElem_mem hi₀))
      (hα.mono (hsplit.forbidden_subset i (by omega))) f _ _ (hI' i (by omega)) hA
    simpa only [List.getElem_map] using h
  case fMutLoan =>
    intro Γ _ _ _ _ _ _ hv hnf _ hor ih hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.mutLoan_iff] at hw
    have h := ih hw.1 (hα.mono (ExtLftCtx.forbidden_seal Γ).le) f _ _ hI.sealed hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (hI.notForbidden hnf) h (hor.imp_right (fun hd => hI.morph.lftDead hd))
  case fShrLoan =>
    intro Γ _ _ _ _ β _ hv hnf _ hor ih hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.shrLoan_iff] at hw
    have h := ih hw.1 (hα.mono (ExtLftCtx.forbidden_restrict Γ β).le) f _ _ (hI.restrict β)
      (hA.insert_image β)
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    refine .shrLoan rfl (hI.notForbidden hnf) h ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hI.morph.lftDead h))
    · rcases hA.mem hγ with hγ' | hdead
      · exact Or.inr (Or.inr ⟨γ.map f, hγ', hI.notForbidden hnfγ, hI.morph.lftLe hβγ⟩)
      · exact Or.inr (Or.inl (hdead.leDead (hI.morph.lftLe hβγ)))
  case fMutBorrow =>
    intro Γ _ _ _ _ β _ _ hv hnf _ _ ihs ihf hw _ f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.mutBorrow_iff] at hw
    have hs := ihs (fun _ => ⟨hw.2.2.1, hw.2.1⟩) (.regular _) f _ ∅ (hI.kill β) (.empty_image _ _)
    have hf := ihf hw.2.2.1 hnf f _ _ hI (hA.filterLe_image hI.morph β)
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl (hI.notForbidden hnf) hs hf
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.resBorrow_iff] at hw
    have h := ih (Value.WellFormed.mutBorrow_iff.mpr
      ⟨Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) hα f _ _ hI hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at h ⊢
    exact .resBorrow rfl h
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.resLoan_iff] at hw
    have h₁ := ih₁ (Value.WellFormed.mutBorrow_iff.mpr
      ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩) hα f _ _ hI hA
    have h₂ := ih₂ (Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) hα f _ _ hI hA
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at h₁ h₂ ⊢
    exact .resLoan rfl h₁ h₂
  case fAdt =>
    intro Γ _ _ _ _ _ _ _ τs hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hw _ f Γ' Α' hI _
    subst hv
    rw [Value.WellFormed.adt_iff] at hw
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun j hj => ?_) (hI.extAdtLftForgettable hlft) (fun j hj hfj => ?_)
    · simpa only [List.getElem_map] using hI.notForbidden (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hI.noForbidden (hnfτ j (by simpa using hj))
    · have hj₀ : j < τs.length := by simpa using hj
      have h := ih j hj₀ hfj (hw.2.1 _ (List.getElem_mem hj₀)) (fun _ h => by cases h) f _ ∅
        hI.sealed (.empty_image _ _)
      simpa only [List.getElem_map, Option.map_none] using h
  case fCons =>
    intro Γ _ _ _ _ _ _ _ _ υs Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.cons_iff] at hw
    obtain ⟨hsplit', hI'⟩ := hI.split hsplit
    simp only [Value.substLifetimes]
    refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hsplit' (by simp [hlenΓ])
      (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    have h := ih k hk₀ (hw.2.2 _ (List.getElem_mem hk₀))
      (hα.mono (hsplit.forbidden_subset k (by omega))) f _ _ (hI' k (by omega)) hA
    simpa only [List.getElem_map] using h
  case fConsExists =>
    intro Γ _ α _ _ _ _ _ _ _ υs γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hw hα f Γ' Α' hI hA
    subst hv hΓ
    rw [Value.WellFormed.cons_iff] at hw
    have hIC := hI.consExists hα hsub
    obtain ⟨hsplit', hI'⟩ := hIC.split hsplit
    have hsub' : (γs.map f).toFinset ⊆ Γ'.exists := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact hI.exists_map x (hsub (List.mem_toFinset.mpr hx))
    have hnodup' : (γs.map f).Nodup := hnodup.map_on fun x hx y hy he =>
      hI.inj x (hsub (List.mem_toFinset.mpr hx)) y
        (Finset.mem_union_left _ (hsub (List.mem_toFinset.mpr hy))) he
    have hFC : ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC
        (LftOptConstraint.leEach α γs)).forbidden ⊆ Γ.forbidden :=
      (ExtLftCtx.forbidden_extendC_subset _ _).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ _)
    simp only [Value.substLifetimes]
    refine .consExists rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ)
      (by simpa using hlenγ) hsub' hnodup' rfl hsplit' (by simp [hlenΓ]) (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    have h := ih k hk₀ (hw.2.2 _ (List.getElem_mem hk₀))
      (hα.mono ((hsplit.forbidden_subset k (by omega)).trans hFC)) f _ _ (hI' k (by omega))
      (hA.ctxLe (Ctx.Le.self_extend_nil _ _))
    simpa only [List.getElem_map] using h
  case fStruct =>
    intro Γ _ _ _ _ _ T_d _ _ τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hw
      hα f Γ' Α' hI hA
    subst hv
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hI'⟩ := hI.split hsplit
    have hf' := TypeDecl.fieldTypes_substLifetimes (σ := f) hf
    simp only [List.map_nil] at hf'
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa using hlenα) (by simpa using hlenτ) hone hnoex
      (fun i hi => ?_) (fun j hj => ?_) hf' hsplit' (by simp [hlenΓ]) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using hI.notForbidden (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using hI.noForbidden (hnfτ j (by simpa using hj))
    · have hk₀ : k < Γs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have h := ih k hk₀ hk₁ (hτf k hk₁) (hα.mono (hsplit.forbidden_subset k hk₀)) f _ _
        (hI' k hk₀) hA
      simpa only [List.getElem_map] using h
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ _ f Γ' Α' _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hw hα f Γ' Α' hI hA
    subst hv
    rw [Value.WellFormed.ifThenElse_iff] at hw
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl (ih₀ hw.2.1 hα f _ _ hI hA) (ih₁ hw.2.2 hα f _ _ hI hA)

end BorrowCheck.BC

end
