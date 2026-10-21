/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedForget — the two genuinely new lemmas of the mixed
  forgettability (`doc/Proofs/llbca.typ`, *Mixed judgements*, proof obligations;
  `reports/ghost-f6-design.md` § 4.3):

  * `TypeDecl.fieldTypes_forgettableMixed`: the instantiated field types of an ADT whose
    `ForgettableMixed-Adt` premises hold are mixed-forgettable (the mixed
    `BC.TypeDecl.fieldTypes_forgettableV`);
  * `ForgettableMixed.of_subtype`: mixed forgettability is transported backwards along mixed
    subtyping at the same `G`, for a well-formed closed source (the mixed
    `BC.Forgettable.of_subtype`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedSubstTrans
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedSubstDecl

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixedV ForgettableMixed)

/-- The mixed header of a *lifetime-only* comparison (same type arguments on both sides):
    every type-argument transport is the identity. -/
theorem SubstHdrM.ofLft {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs : List Value}
    (hwf : SubstWfOk D T_d Δ.toBC τs τs)
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    SubstHdrM D Δ Γ G T_d αs αs' τs τs where
  wf := hwf
  lft := hlft
  sub := fun _ _ => SubtypeMixedV.refl_self
  shared := fun _ _ => SharedSubtypeMixedV.refl_self
  forget := by intro _ _ _ _ _ _ _ _ _ h; exact h
  forgetRev := by intro _ _ _ _ _ _ _ _ _ h; exact h

/-- **Every instantiated field type of a declared ADT is mixed-forgettable outside an
    indirection** as soon as the premises of `ForgettableMixed-Adt` hold (the mixed
    `TypeDecl.fieldTypes_forgettableLC`): the declaration's own BC forgettability is
    instantiated into the mixed judgement (`ForgettableMixed.substDecl_empty`) at the witness
    of `AdtLftForgettable`, then pulled back along the lifetime-only header. -/
theorem TypeDecl.fieldTypes_forgettableMixed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ.toBC)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ.toLftCtx T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → ForgettableMixed D Δ Γ G .circ ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    ForgettableMixed D Δ Γ G .circ ∅ false τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : Forgettable D T_d.tyVarCtx
      (T_d.lftCtx (hD.1 T T_d hd).1) ∅ false f :=
    (hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  refine (ForgettableMixed.substDeclTrans hD
    (SubstHdrM.ofLft (G := G) (τs := τs)
      ⟨hD, hlen.symm, hlen.symm, hargs, hargs, rfl,
        fun v hv => hτlc v hv, fun v hv => hτlc v hv⟩
      (TypeDecl.lftArg_bridge (hD.1 T T_d hd).1.2.2.2.1 hlenα hcompα))
    (Γ₀ := Γ) (G₀ := G) (Α₀ := ∅) (ins₀ := false)
    (g₀ := f.substDecl T_d (αs'.map LftVar.ofOpt) τs) ?_
    (Ctx.Le.refl _) (Ctx.Le.refl _)
    ⟨(hD.1 T T_d hd).2.2.1 _ hctor f hf,
      (by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        exact hD.wellFormedCtors hd _ hctor i hi),
      hD.ctor_noEmptyLifetime hd n hf,
      fun _ ha => ((hD.consistent hd).1 _ hctor f hf).1 ha⟩).1 Variance.le_refl rfl
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact Value.WellFormed.names_mono (Δ := T_d.boundTyVarCtx) (Δ' := T_d.tyVarCtx)
      (fun _ h => h) _ (hD.wellFormedCtors hd _ hctor i hi)
  refine ForgettableMixed.substDecl_empty (Δ := Δ) hD hdecl
    ⟨LftSubstOk.of_entailed hcons, ?_, le_of_eq hlen.symm,
      fun v hv => (hargs v hv).toWF (hτlc v hv)⟩ hfw
  intro a hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
  · exact absurd heq (by simp)
  · injection heq with hname hcap
    subst hname
    have hiρ : i < τs.length := by omega
    rw [TypeDecl.tyArg_getElem (hD.1 T T_d hd).1.2.2.2.2.1 hi,
      List.getElem?_eq_getElem hiρ, Option.getD_some]
    exact hvars i hiρ hvi

/-! ### Backward transport of the mixed forgettability -/

/-- The variance-indexed motive of `ForgettableMixed.of_subtype` (as `BC.SubtypeV.ForgetComp`):
    the two one-sided transports, each guarded by the polarity that makes it available. -/
def ForgetCompM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (G : Finset Lifetime)
    (q : Variance) (a b : Value) : Prop :=
  (Variance.covariant ≤ q →
      ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α : LftSet} {ins : Bool},
        Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        ForgettableMixed D Δ Γ' G' .circ Α ins b → ForgettableMixed D Δ Γ' G' .circ Α ins a) ∧
  (Variance.contravariant ≤ q →
      ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α : LftSet} {ins : Bool},
        Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        ForgettableMixed D Δ Γ' G' .circ Α ins a → ForgettableMixed D Δ Γ' G' .circ Α ins b)

private theorem ForgettableMixed.ifThenElse_inv {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {inside : Bool} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : ForgettableMixed D Δ Γ G .circ Α inside (.ifThenElse s τ₀ τ₁)) :
    ForgettableMixed D Δ Γ G .circ Α inside τ₀ ∧ ForgettableMixed D Δ Γ G .circ Α inside τ₁ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | _ => simp only [reduceCtorEq] at *

/-- The give-back composition of the borrow cases: the source's current type below the
    target's, the target's give-back, the target's promise below the source's. -/
private theorem giveBack {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ₀ Γ' : LLBCA.LftCtx}
    {G₀ G' : Finset Lifetime} {α β : Option Lifetime} {Α : LftSet}
    {τ_p τ'_p τ_c τ'_c : Value}
    (hΓ : Ctx.Le Γ₀.toLftCtx Γ'.toLftCtx)
    (hK : Ctx.Le (Γ₀.toLftCtx.killSet G₀) (Γ'.toLftCtx.killSet G'))
    (hle : LftLe Γ₀.toLftCtx β α)
    (hc : SubtypeMixed D Δ Γ₀ G₀ .circ (LftSet.filterLe Γ₀.toLftCtx α Α) τ_c τ'_c)
    (hpc : SubtypeMixed D Δ (Γ'.kill β) G' .circ ∅ τ'_c τ'_p)
    (hp : SubtypeMixed D Δ Γ₀ G₀ .circ ∅ τ'_p τ_p) :
    SubtypeMixed D Δ (Γ'.kill α) G' .circ ∅ τ_c τ_p := by
  have hkα : Ctx.Le Γ'.toLftCtx (Γ'.kill α).toLftCtx := Ctx.Le.kill_self _ α
  have hΓα := hΓ.trans hkα
  have hKα := hK.trans (hkα.killSet G')
  have hβα : Ctx.Le (Γ'.kill β).toLftCtx (Γ'.kill α).toLftCtx := Ctx.Le.kill_le (hΓ.lftLe hle)
  exact .transRule
    (.transRule ((hc.mono hΓα hKα).kill_filterLe fun h => hΓ.lftLe h)
      (hpc.mono hβα (hβα.killSet G')))
    (hp.mono hΓα hKα)

set_option maxHeartbeats 4000000 in
/-- The induction of `ForgettableMixed.of_subtype`, on mixed derivations between well-formed
    closed values (the mixed `forgettable_backward_closedRec`). -/
private theorem forgettableMixed_backward {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    (hD : D.WellFormed) :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {a b : Value},
      SubtypeMixed D Δ Γ G .circ Α a b →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α' : LftSet} {ins : Bool},
        Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ'.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ'.toLftCtx β γ) →
        ForgettableMixed D Δ Γ' G' .circ Α' ins b → ForgettableMixed D Δ Γ' G' .circ Α' ins a := by
  intro Γ G Α a b h
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α a b _ => ε = .circ →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      ∀ {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {Α' : LftSet} {ins : Bool},
        Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ'.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ'.toLftCtx β γ) →
        ForgettableMixed D Δ Γ' G' .circ Α' ins b → ForgettableMixed D Δ Γ' G' .circ Α' ins a)
    (motive_2 := fun Γ G ε q a b _ => ε = .circ →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      ForgetCompM D Δ Γ G q a b)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl
  case fVar => pn_circ_intros; trivial
  case fBox => pn_circ_intros; trivial
  case fLit => pn_circ_intros; trivial
  case fShrBorrow => pn_circ_intros; trivial
  case fBot => pn_circ_intros; trivial
  case fFnPtr => pn_circ_intros; trivial
  case fTuple => pn_circ_intros; trivial
  case fMutLoan => pn_circ_intros; trivial
  case fShrLoan => pn_circ_intros; trivial
  case fMutBorrow => pn_circ_intros; trivial
  case fResBorrow => pn_circ_intros; trivial
  case fResLoan => pn_circ_intros; trivial
  case fAdt => pn_circ_intros; trivial
  case fCons => pn_circ_intros; trivial
  case fStruct => pn_circ_intros; trivial
  case fSymbolic => pn_circ_intros; trivial
  case fIfThenElse => pn_circ_intros; trivial
  case refl =>
    pn_circ_intros; rename_i _ _ _ _ _ he₀ _ _ _ _ _ _ _ _ _ _ _ hb
    subst he₀
    exact hb
  case transRule =>
    pn_circ_intros; rename_i _ _ _ τ₀ τ₁ τ₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂ _ _ _ _ hΓ hK hΑ hb
    have hc₁ : τ₁.Closed := (h₀₁.closed_iff hD).mp hc₀
    have hw₁ := (h₀₁.wellFormedL_iff hD hc₀).mp hw₀
    exact ih₀ hw₀ hw₁ hc₀ hc₁ hΓ hK hΑ (ih₁ hw₁ hw₂ hc₁ hc₂ hΓ hK hΑ hb)
  case literalValue => pn_circ_intros; subst_vars; exact .lit rfl
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; subst_vars; exact .symbolic rfl
  case symbolicSubtype => pn_circ_intros; subst_vars; exact .symbolic rfl
  case fnPtr => pn_circ_intros; subst_vars; exact .fnPtr rfl
  case ifThenElse =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc' _ _ _ _ hΓ hK hΑ hb
    subst he₀ he₁
    rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
    simp only [Value.Closed, Value.ClosedIn] at hc hc'
    have hparts := ForgettableMixed.ifThenElse_inv hb
    exact .ifThenElse rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 hΓ hK hΑ hparts.1)
      (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 hΓ hK hΑ hparts.2)
  case resLoan =>
    pn_circ_intros; rename_i Γ₀ G₀ Α a b α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
      ha hb' hα hβ hp hc hf _ ihc ihf hwa hwb hca hcb Γ' G' Α' ins hΓ hK hΑ hb
    subst ha hb'
    have hw := Value.WellFormedL.resLoan_iff.mp hwa
    have hw' := Value.WellFormedL.resLoan_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | resLoan he hcurrent hfuture =>
        injection he
        subst_free
        refine .resLoan rfl ?current ?future
        case future =>
          cases hfuture with
          | mutLoan he hfg hallow =>
              injection he
              subst_free
              exact .mutLoan rfl
                (ihf hw.2.2.2.2 hw'.2.2.2.2 hca.2.2.2.2 hcb.2.2.2.2 hΓ hK hΑ hfg)
                (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hβ))
          | _ => simp only [reduceCtorEq] at *
        case current =>
          cases hcurrent with
          | mutBorrow he hpc hfg =>
              injection he
              subst_free
              exact .mutBorrow rfl (giveBack hΓ hK hα hc hpc hp)
                (ihc hw.2.2.2.1 hw'.2.2.2.1 hca.2.2.1 hcb.2.2.1 hΓ hK
                  (fun _ _ => Or.inl rfl) hfg)
          | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  case resBorrow =>
    pn_circ_intros; rename_i Γ₀ G₀ Α a b α α' β β' τ_p τ'_p τ_f τ'_f
      ha hb' hα hβ hp hf ihp _ hwa hwb hca hcb Γ' G' Α' ins hΓ hK hΑ hb
    subst ha hb'
    have hw := Value.WellFormedL.resBorrow_iff.mp hwa
    have hw' := Value.WellFormedL.resBorrow_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | resBorrow he hcurrent =>
        injection he
        subst_free
        apply ForgettableMixed.resBorrow rfl
        cases hcurrent with
        | mutBorrow he hpc hfg =>
            injection he
            subst_free
            exact .mutBorrow rfl (giveBack hΓ hK hβ hp hpc hf)
              (ihp hw.2.1 hw'.2.1 hca.2.1 hcb.2.1 hΓ hK (fun _ _ => Or.inl rfl) hfg)
        | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  case resLoanActivate =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ _ ha hb' _ _ hguard _ _ _ _ _ _ _ _ _ hΓ hK _ hb
    subst ha hb'
    exact .resLoan rfl (hguard.mono hΓ hK).change_indices.of_empty_alpha hb
  case resBorrowActivate =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    exact .resBorrow rfl hb
  case resLoanDeadRight =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    cases hb with
    | resLoan he _ hfuture =>
        injection he
        subst_free
        exact hfuture
    | _ => simp only [reduceCtorEq] at *
  case resBorrowRight =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    cases hb with
    | resBorrow he hcurrent =>
        injection he
        subst_free
        exact hcurrent
    | _ => simp only [reduceCtorEq] at *
  case mutBorrow =>
    pn_circ_intros; rename_i Γ₀ G₀ Α a b α β τ_p τ'_p τ_c τ'_c ha hb' hle hp hc _ ihc hwa hwb hca hcb
      Γ' G' Α' ins hΓ hK _ hb
    subst ha hb'
    obtain ⟨_, _, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hwa
    obtain ⟨_, _, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | mutBorrow hb' hpc hcurrent =>
        injection hb'
        subst_free
        exact .mutBorrow rfl (giveBack hΓ hK hle hc hpc hp)
          (ihc hwc hwc' hca.2.2 hcb.2.2 hΓ hK (fun _ _ => Or.inl rfl) hcurrent)
    | _ => simp only [reduceCtorEq] at *
  case shrBorrow =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    cases hb with
    | shrBorrow hb' =>
        injection hb'
        exact .shrBorrow rfl
    | _ => simp only [reduceCtorEq] at *
  case mutLoan =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
    have hwi' := Value.WellFormedL.mutLoan_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | mutLoan hb' hforget hallow =>
        injection hb'
        subst_free
        exact .mutLoan rfl (ih hwi hwi' hca.2 hcb.2 hΓ hK hΑ hforget)
          (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
    | _ => simp only [reduceCtorEq] at *
  case shrLoan =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
    have hwi' := Value.WellFormedL.shrLoan_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | shrLoan hb' hforget hallow =>
        injection hb'
        subst_free
        refine .shrLoan rfl (ih hwi hwi' hca.2 hcb.2 hΓ hK ?_ hforget) ?_
        · intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact hallow
          · exact hΑ γ hγ
        · exact hallow.imp_right fun hj =>
            hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
              (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩)
    | _ => simp only [reduceCtorEq] at *
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i _ _ _ _ _ _ β _ _ ha hb' hmem hle _ ih hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
    simp only [Value.Closed, Value.ClosedIn] at hca
    exact .shrLoan rfl (ih hwi hwb hca.2 hcb hΓ hK hΑ hb)
      ((hΑ β hmem).imp_right fun hj =>
        hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
          (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩))
  case box =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ _ hΓ hK _ hb
    subst ha hb'
    have hwi := Value.WellFormedL.box_iff.mp hwa
    have hwi' := Value.WellFormedL.box_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | box hb' hforget =>
        injection hb'
        subst_free
        exact .box rfl (ih hwi hwi' hca hcb hΓ hK (fun _ _ => Or.inl rfl) hforget)
    | _ => simp only [reduceCtorEq] at *
  case tuple =>
    pn_circ_intros; rename_i _ _ _ _ _ as bs ha hb' hlen _ ih hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.tuple_iff.mp hwa
    have hwi' := Value.WellFormedL.tuple_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    cases hb with
    | tuple hb' hforget =>
        injection hb' with hlist
        subst hlist
        exact .tuple rfl (fun i hi =>
          ih i hi (hwi as[i] (List.getElem_mem hi)) (hwi' _ (List.getElem_mem (by omega)))
            (hca _ (List.getElem_mem hi)) (hcb _ (List.getElem_mem (by omega)))
            hΓ hK hΑ (hforget i (by omega)))
    | _ => simp only [reduceCtorEq] at *
  case bot =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ ha _ hforget _ _ _ _ _ _ _ _ _ _ hΓ hK hΑ _
    subst ha
    exact ((hforget.mono hΓ hK).change_indices).change_alpha hΑ
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ ha hb' hdead _ ih hwa hwb hca hcb _ _ _ ins hΓ hK hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
    simp only [Value.Closed, Value.ClosedIn] at hca
    exact .mutLoan rfl (ih hwi hwb hca.2 hcb hΓ hK hΑ hb)
      (loanAllowed_of_dead ins (hΓ.lftDead hdead))
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ ha hb' hdead _ ih hwa hwb hca hcb _ _ _ ins hΓ hK hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
    simp only [Value.Closed, Value.ClosedIn] at hca
    exact .shrLoan rfl (ih hwi hwb hca.2 hcb hΓ hK hΑ hb)
      ((loanAllowed_of_dead ins (hΓ.lftDead hdead)).imp_right Or.inl)
  case mutLoanRight =>
    pn_circ_intros; rename_i Γ₀ G₀ _ _ _ _ _ _ ha hb' _ hsource ih _ hwa hwb hca hcb Γ' G' _ _ hΓ hK hΑ hb
    subst ha hb'
    cases hb with
    | mutLoan hb' hforget hallow =>
        injection hb'
        subst_free
        rcases hallow with rfl | hdead
        · exact (hsource.mono hΓ hK).change_alpha_inside
        · simp only [Value.Closed, Value.ClosedIn] at hcb
          have hdeadK := (Ctx.Le.flat Γ'.toLftCtx G').lftDead hdead
          exact ih hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2
            ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead))
            ((Ctx.Le.kill_killSet Γ₀.toLftCtx _ G₀).trans
              ((hK.kill _).trans (Ctx.Le.kill_dead hdeadK)))
            hΑ hforget
    | _ => simp only [reduceCtorEq] at *
  case mutLoanSame =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    cases hb with
    | mutLoan hb' hforget _ =>
        injection hb'
        subst_free
        simp only [Value.Closed, Value.ClosedIn] at hcb
        exact ih hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2 hΓ hK hΑ hforget
    | _ => simp only [reduceCtorEq] at *
  case shrLoanRight =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ ha hb' _ ih hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    cases hb with
    | shrLoan hb' hforget hallow =>
        injection hb'
        subst_free
        simp only [Value.Closed, Value.ClosedIn] at hcb
        refine ih hwa (Value.WellFormedL.shrLoan_iff.mp hwb) hca hcb.2 hΓ hK ?_ hforget
        intro γ hγ
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact hallow
        · exact hΑ γ hγ
    | _ => simp only [reduceCtorEq] at *
  case adt =>
    pn_circ_intros; rename_i Γ₀ G₀ _ _ _ T T_d αs αs' τs τs' ha hb' hd hlenα hlenτ hα hτ _ ihτ hwa hwb hca hcb
      Γ' G' _ ins hΓ hK _ hb
    subst ha hb'
    obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
    obtain ⟨⟨T_dw, hdw, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormedL.adt_iff.mp hwa
    rw [hdw.unique hd] at hlenαd hlenτd
    obtain ⟨⟨T_dw', hdw', _, hlenτd'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
    rw [hdw'.unique hd] at hlenτd'
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    have hIH : ∀ j (hj : j < τs.length), ForgetCompM D Δ Γ₀ G₀ (T_d.tyVarVariance j)
        τs[j] (τs'[j]'(by omega)) := fun j hj =>
      ihτ j hj (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega)))
    cases hb with
    | adt hb2 hdb _ _ hent hfg =>
        injection hb2 with hT hα2 hτ2
        rw [LftVar.map_ofOpt_inj] at hα2
        subst hT; subst hα2; subst hτ2
        rw [hdb.unique hd] at hfg
        refine .adt rfl hd (by simpa using hlenαd) hlenτd
          (AdtLftForgettable.ofComp hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi)) hent) ?_
          (fun _ _ h => absurd rfl h)
        intro j hj hvj
        have hcov : Variance.covariant ≤ T_d.tyVarVariance j := by
          have hne := hD.forget_var_ne_contravariant hd (by omega) hvj
          cases hv : T_d.tyVarVariance j with
          | covariant => exact Variance.le_refl
          | contravariant => exact absurd hv hne
          | invariant => exact Variance.le_invariant
        exact (hIH j hj).1 hcov hΓ hK (hfg j (by omega) hvj)
    | struct hb2 hdb _ _ hone hτf2 hfg =>
        injection hb2 with hT hα2 hτ2
        rw [LftVar.map_ofOpt_inj] at hα2
        subst hT; subst hα2; subst hτ2
        rw [hdb.unique hd] at hone hτf2
        subst hτf2
        have hsubwf : SubstWfOk D T_d Δ.toBC τs τs' :=
          ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
            List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
              simp only [List.length_map] at h₀ h₁
              simp only [List.getElem_map]
              exact (hτ i h₀).toKill.toShape), hca.2, hcb.2⟩
        have hdr : SubstHdrM D Δ Γ₀ G₀ T_d αs αs' τs τs' :=
          SubstHdrM.ofPositional hD hndl hndt hsubwf hlenα hα hlenτ hτ
            (fun j hj hp _ _ _ _ hΓ' hK' hf => (hIH j hj).1 hp hΓ' hK' hf)
            (fun j hj hp _ _ _ _ hΓ' hK' hf => (hIH j hj).2 hp hΓ' hK' hf)
        refine .struct rfl hd (by simpa using hlenαd) hlenτd hone rfl ?_
        intro k hk
        have hk' : k < (T_d.ctor 0).fields.length := by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk
        have hf : WfDeclTy D false .covariant T_d (T_d.ctor 0).fields[k] :=
          ⟨hD.ctor_wfVariance hd 0 (List.getElem_mem hk'),
            hD.ctor_wellFormed hd 0 (List.getElem_mem hk'),
            hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk'),
            hD.ctor_lftScoped hd 0 (List.getElem_mem hk')⟩
        have hdk := hfg k (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
        simp only [TypeDecl.fieldTypes, List.getElem_map]
        refine (ForgettableMixed.substDeclTrans hD hdr hdk hΓ hK hf).1 Variance.le_refl ?_
        simp only [TypeDecl.fieldTypes, List.getElem_map]
    | _ => simp only [reduceCtorEq] at *
  case cons =>
    pn_circ_intros; rename_i _ _ _ _ _ _ _ _ _ _ _ ha hb' _ _ _ _ ihfields hwa hwb hca hcb _ _ _ _ hΓ hK hΑ hb
    subst ha hb'
    obtain ⟨_, ⟨T_d, hd, hlenτ, -⟩, hwυ⟩ := Value.WellFormedL.cons_iff.mp hwa
    obtain ⟨_, _, hwυ'⟩ := Value.WellFormedL.cons_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    cases hb with
    | cons hb2 hdb _ hn hlenυ' hfg =>
        injection hb2 with hT hn2 _ hυ
        subst hT; subst hn2; subst hυ
        rw [hdb.unique hd] at hn hlenυ'
        exact .cons rfl hd hlenτ hn (by omega) (fun k hk =>
          ihfields k hk (hwυ _ (List.getElem_mem hk)) (hwυ' _ (List.getElem_mem (by omega)))
            (hca.2 _ (List.getElem_mem hk)) (hcb.2 _ (List.getElem_mem (by omega)))
            hΓ hK hΑ (hfg k (by omega)))
    | _ => simp only [reduceCtorEq] at *
  case consAdt =>
    pn_circ_intros; rename_i _ _ _ _ _ T T_d n αs' τs τs' υs _ ha hb' hd _ _ _ hn hτf _ _ ihfields hwa hwb hca hcb
      Γ' G' Α' ins hΓ hK hΑ hb
    subst ha hb' hτf
    obtain ⟨_, ⟨T_dc, hdc, hlenτ, _, hlenf, _⟩, hwυ⟩ := Value.WellFormedL.cons_iff.mp hwa
    rw [hdc.unique hd] at hlenf hlenτ
    obtain ⟨⟨T_dw', hdw', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
    rw [hdw'.unique hd] at hlenτ'
    have hcb₀ := hcb
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    have hff : ∀ τ ∈ T_d.fieldTypes n αs' τs', ForgettableMixed D Δ Γ' G' .circ Α' ins τ := by
      cases hb with
      | adt hb2 hdb _ _ hent hfg =>
          injection hb2 with hT hα hτ
          rw [LftVar.map_ofOpt_inj] at hα
          subst hT; subst hα; subst hτ
          rw [hdb.unique hd] at hfg
          intro τ hτmem
          exact (TypeDecl.fieldTypes_forgettableMixed hD hd hlenτ'.symm hwτs' hcb.2 hent hfg
            n hτmem).change_indices.of_empty_alpha
      | struct hb2 hdb _ _ hone hτf2 hfg =>
          injection hb2 with hT hα hτ
          rw [LftVar.map_ofOpt_inj] at hα
          subst hT; subst hα; subst hτ
          rw [hdb.unique hd] at hone hτf2
          subst hτf2
          have hn0 : n = 0 := by omega
          subst hn0
          intro τ hτmem
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτmem
          exact hfg k hk
      | _ => simp only [reduceCtorEq] at *
    refine .cons rfl hd hlenτ hn
      (by simp only [TypeDecl.fieldTypes, List.length_map] at hlenf; omega) ?_
    intro k hk
    have hk' : k < (T_d.fieldTypes n αs' τs').length := by
      simp only [TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
      omega
    have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hwb.toWF hcb₀) k hk'
    exact ihfields k hk (hwυ _ (List.getElem_mem hk)) hfield.toL
      (hca.2 _ (List.getElem_mem hk)) hfield.closed hΓ hK hΑ
      (hff _ (List.getElem_mem (by omega)))
  case adtStruct =>
    pn_circ_intros; rename_i _ _ _ _ _ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf _ _ ihfields hwa hwb hca hcb
      Γ' G' _ ins hΓ hK hΑ hb
    subst he₀ he₁ hτf
    obtain ⟨T_dw, hdw, hlenα, hlenτ⟩ := (Value.WellFormedL.adt_iff.mp hwa).1
    rw [hdw.unique hd] at hlenα hlenτ
    obtain ⟨_, _, hwυ'⟩ := Value.WellFormedL.cons_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcb
    cases hb with
    | cons hb2 _ _ _ _ hfg =>
        injection hb2 with hT hn2 _ hυ
        subst hT; subst hn2; subst hυ
        refine .struct rfl hd (by simpa using hlenα) hlenτ hone rfl ?_
        intro k hk
        have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hwa.toWF hca) k hk
        exact ihfields k hk hfield.toL (hwυ' _ (List.getElem_mem (by omega)))
          hfield.closed (hcb.2 _ (List.getElem_mem (by omega))) hΓ hK hΑ (hfg k (by omega))
    | _ => simp only [reduceCtorEq] at *
  case covariant =>
    pn_circ_intros; rename_i _ _ _ _ _ ih hw hw' hc hc'
    exact ⟨fun _ _ _ _ _ hΓ hK hf => ih hw hw' hc hc' hΓ hK (by simp) hf,
      fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
  case contravariant =>
    pn_circ_intros; rename_i _ _ _ _ _ ih hw hw' hc hc'
    exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
      fun _ _ _ _ _ hΓ hK hf => ih hw' hw hc' hc hΓ hK (by simp) hf⟩
  case invariant =>
    pn_circ_intros; rename_i _ _ _ _ _ _ ih ih' hw hw' hc hc'
    exact ⟨fun _ _ _ _ _ hΓ hK hf => ih hw hw' hc hc' hΓ hK (by simp) hf,
      fun _ _ _ _ _ hΓ hK hf => ih' hw' hw hc' hc hΓ hK (by simp) hf⟩

/-- **Mixed forgettability is transported backwards along mixed subtyping** at the same `G`,
    for a well-formed closed source (`doc/Proofs/llbca.typ`, *Mixed judgements*; the mixed
    `BC.Forgettable.of_subtypeRecLC`). -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.of_subtype {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hwa : a.WellFormedL D Δ.toBC) (hca : a.Closed)
    (h : SubtypeMixed D Δ Γ G .circ Α a b) (hb : ForgettableMixed D Δ Γ G .circ Α inside b) :
    ForgettableMixed D Δ Γ G .circ Α inside a :=
  forgettableMixed_backward hD h hwa ((h.wellFormedL_iff hD hca).mp hwa) hca
    ((h.closed_iff hD).mp hca) (Ctx.Le.refl _) (Ctx.Le.refl _)
    (fun β hβ => Or.inr (Or.inr ⟨β, hβ, LftLe.refl rfl⟩)) hb

/-- `ForgettableMixed.of_subtype` for a well-formed source. -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.of_subtypeWF {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {Α : LftSet} {inside : Bool} {a b : Value} (hwa : a.WellFormed D Δ.toBC)
    (h : SubtypeMixed D Δ Γ G .circ Α a b) (hb : ForgettableMixed D Δ Γ G .circ Α inside b) :
    ForgettableMixed D Δ Γ G .circ Α inside a :=
  ForgettableMixed.of_subtype hD hwa.toL hwa.closed h hb


/-- **Mixed forgettability is preserved backwards along mixed subtyping** (directional alias
    of `ForgettableMixed.of_subtype`, as `BC.Subtype.forgettable_leftRec`). -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.forgettable_leftRec {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormedL D Δ.toBC) (hlc : a.Closed)
    (h : SubtypeMixed D Δ Γ G .circ Α a b) (hb : ForgettableMixed D Δ Γ G .circ Α inside b) :
    ForgettableMixed D Δ Γ G .circ Α inside a :=
  ForgettableMixed.of_subtype hD hwa hlc h hb

end BorrowCheck.BC

end
