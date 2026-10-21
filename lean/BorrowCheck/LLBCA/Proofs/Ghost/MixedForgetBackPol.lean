/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetBackPol — the backward transport of the mixed
  forgettability along the mixed subtyping at every polarity `ε ∉ {∘, +}` (the ε-port of
  `Ghost/MixedForget.lean`, `ForgettableMixed.of_subtype`):

  * `ForgettableMixed.substDeclTransPol`: moving the forgettability of an instance of a declared
    type across an ADT header at `ε` (the covariant half of `ForgettableMixed.substDeclTrans`);
    the give-backs are composed with the header's variance transport at `ε` (A's
    `WfVariance.substDeclPol_nodes`, under `GuardCtx`); a guarded nested argument
    (RC-15, RC-16b, RC-17) moves by BC's own backward transport along BC's variance soundness.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedSnapErasePol

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixed SharedSubtypeMixedV
  ForgettableMixed GuardedTyVar Guarded VarGuardHyp)

variable {D : DeclCtx}

/-- The mixed header of two instantiations of a declaration at the polarity `ε` (the ε form of
    `SubstHdrM`, covariant forgettability transport only, contexts weakened at the same `G`). -/
structure SubstHdrMPol (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  wf : SubstWfOk D T_d Δ.toBC τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  sub : VarSubHypMixedPol D Δ Γ G ε T_d τs τs'
  shared : VarSharedHypMixedPol D Δ Γ G ε T_d τs τs'
  guard : VarGuardHyp D Δ.toBC Γ.toLftCtx T_d τs τs'
  forget : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {ins : Bool}, MLe G Γ Γ' →
      ForgettableMixed D Δ Γ' G ε Α ins (tyDT T_d τs' j hj) →
      ForgettableMixed D Δ Γ' G ε Α ins (tyDT T_d τs j hj)

private theorem SubtypeMixedV.monoMB {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {ε : LLBCA.Polarity} {Γ Γ' : LLBCA.LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeMixedV D Δ Γ G ε p τ τ') (hΓ : MLe G Γ Γ') : SubtypeMixedV D Δ Γ' G ε p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.monoM hΓ)
  | contravariant h => exact .contravariant (h.monoM hΓ)
  | invariant h h' => exact .invariant (h.monoM hΓ) (h'.monoM hΓ)

/-- The header's variance transport at `ε`, in any weakening, for a declared type whose guarded
    variables are guarded parameters. -/
theorem SubstHdrMPol.transport {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMPol D Δ Γ G ε T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D false p T_d f) (hg : GuardCtx D T_d f) :
    SubtypeMixedV D Δ Γ' G ε p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  SubtypeMixedV.monoMB (WfVariance.substDeclPol_nodes hεpos hnd _ _ (Nat.lt_succ_self _)
    hf.variance rfl hg hdr.wf.shape hdr.lft ⟨hdr.sub, hdr.guard⟩ ⟨hdr.shared, hdr.guard⟩ hdr.wf
    hf.wf hf.arity hf.noEmpty) hΓ

/-- The header comparison for a lifetime binder, at the polarity the position demands. -/
theorem SubstHdrMPol.lftAt {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMPol D Δ Γ G ε T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ'.toLftCtx q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ.1)

/-- The `f = .var a` case, covariant half. -/
theorem SubstHdrMPol.varForget {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMPol D Δ Γ G ε T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {p : Variance} {a : String} (hp : Variance.covariant ≤ p)
    (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {ins : Bool} {g : Value} (h : ForgettableMixed D Δ Γ' G ε Α ins g)
    (he : g = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') :
    ForgettableMixed D Δ Γ' G ε Α ins ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      rw [hsub] at he ⊢
      exact hdr.forget i hi (Variance.le_trans hp hle) hΓ (he ▸ h)
  | _ => simp only [reduceCtorEq] at *

private theorem WfDeclTy.resBorrow_componentPol {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTy D false p T_d (.resBorrow α gp β gf)) :
    WfDeclTy D false p T_d (.mutBorrow β gf gp) := by
  obtain ⟨hv, hw, hne, hsc⟩ := h
  rw [Value.WellFormed.resBorrow_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resBorrow he hα hβ hp hf =>
      injection he with ha hp' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hf'
      exact ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hβ hf hp,
        Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩,
        by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩,
        fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩
  | _ => simp only [reduceCtorEq] at *

/-- BC's subtyping at a variance not below `covariant`, read covariantly. -/
private theorem SubtypeV.toCov {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance} {a b : Value}
    (hq : Variance.covariant ≤ q) (h : SubtypeV D Δ Γ q a b) : Subtype D Δ Γ ∅ a b := by
  cases h with
  | covariant h => exact h
  | contravariant _ => exact absurd hq (by simp [LE.le, Variance.Le])
  | invariant h _ => exact h

private theorem le_compose_of_ne_contraB {p q r : Variance}
    (hq : q ≠ .contravariant) (h : r ≤ p) : r ≤ p.compose q := by
  cases q with
  | covariant => rwa [Variance.compose_covariant]
  | contravariant => exact absurd rfl hq
  | invariant =>
      have hpi : p.compose Variance.invariant = Variance.invariant := by
        cases p with
        | covariant => rfl
        | contravariant => rfl
        | invariant => rfl
      rw [hpi]
      exact Variance.le_invariant

private theorem WfDeclTy.not_ifThenElsePolB {p : Variance} {T_d : TypeDecl}
    {s : SymbolId} {a b : Value} (h : WfDeclTy D false p T_d (.ifThenElse s a b)) : False := by
  cases h.variance with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoanRegular heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

set_option maxHeartbeats 4000000 in
/-- **Moving a mixed forgettability derivation across an ADT header at `ε`** (the covariant half
    of `ForgettableMixed.substDeclTrans`, at `ε ∉ {∘, +}` and the same `G`). -/
theorem ForgettableMixed.substDeclTransPol (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} (hε : PullPol ε)
    {T_d : TypeDecl} (hcons : T_d.Consistent)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMPol D Δ Γ G ε T_d αs αs' τs τs')
    {Γ₀ : LLBCA.LftCtx} {Α₀ : LftSet} {ins₀ : Bool} {g₀ : Value}
    (d : ForgettableMixed D Δ Γ₀ G ε Α₀ ins₀ g₀) :
    MLe G Γ Γ₀ → ∀ {p : Variance} {f : Value}, Variance.covariant ≤ p →
      WfDeclTy D false p T_d f → GuardCtx D T_d f →
      g₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
      ForgettableMixed D Δ Γ₀ G ε Α₀ ins₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  have hnd := hcons.2.2.2.2.1
  have hτw : ∀ v ∈ τs, v.WellFormed D Δ.toBC := fun v hv =>
    (hdr.wf.args v hv).toWF (hdr.wf.closed v hv)
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ' G' ε' Α ins g _ => G' = G → ε' = ε → MLe G Γ Γ' →
      ∀ {p : Variance} {f : Value}, Variance.covariant ≤ p →
        WfDeclTy D false p T_d f → GuardCtx D T_d f →
        g = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
        ForgettableMixed D Δ Γ' G ε Α ins (f.substDecl T_d (αs.map LftVar.ofOpt) τs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ d rfl rfl
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case fnPtr => intros; trivial
  case fnPtrPos => intros; trivial
  case fnPtrLink => intros; trivial
  case fnPtrNegKill => intros; trivial
  case fnPtrNegLocal => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar =>
      intros; rename_i hv htv hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | var a => exact hdr.varForget hΓ hp hf (.var hv htv) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fLit =>
      intros; rename_i hv hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | lit l => simp only [Value.substDecl]; exact .lit rfl
      | var a => exact hdr.varForget hΓ hp hf (.lit hv) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fShrBorrow =>
      intros; rename_i hv hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | shrBorrow γ g =>
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.shrBorrow_iff.mp hf.wf).2
          simp only [Value.substDecl, TypeDecl.substLftVar_bind]; exact .shrBorrow rfl
      | var a => exact hdr.varForget hΓ hp hf (.shrBorrow hv) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fBot =>
      intros; rename_i hv hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | bot g => simp only [Value.substDecl]; exact .bot rfl
      | var a => exact hdr.varForget hΓ hp hf (.bot hv) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fFnPtr =>
      intros; rename_i hv hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | fnPtr m fC fs f₀ => simp only [Value.substDecl]; exact .fnPtr rfl
      | var a => exact hdr.varForget hΓ hp hf (.fnPtr hv) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fSymbolic =>
      intros; rename_i hv hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | symbolic s' l' => simp only [Value.substDecl]; exact .symbolic rfl
      | var a => exact hdr.varForget hΓ hp hf (.symbolic hv) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ _ _ hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | ifThenElse s' f₀ f₁ => exact (WfDeclTy.not_ifThenElsePolB hf).elim
      | var a => exact hdr.varForget hΓ hp hf (.ifThenElse hv h₀ h₁) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fBox =>
      intros; rename_i hv hfg ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | box g =>
          subst hv
          simp only [Value.substDecl] at he ⊢
          injection he with heg
          exact .box rfl (ih rfl rfl hΓ hp hf.box_inv (fun a h => hg a (.box rfl h)) heg)
      | var a => exact hdr.varForget hΓ hp hf (.box hv hfg) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fTuple =>
      intros; rename_i hv hfg ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | tuple gs =>
          subst hv
          have hgi := hf.tuple_inv
          simp only [Value.substDecl] at he ⊢
          injection he with hts
          subst hts
          refine .tuple rfl ?_
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i (by simp only [List.length_map]; omega) rfl rfl hΓ hp (hgi i hi)
            (fun a h => hg a (.tuple rfl hi h)) (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hp hf (.tuple hv hfg) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fMutLoan =>
      intros; rename_i hv hfg hcond ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | mutLoan γ g =>
          subst hv
          obtain ⟨i, hi, rfl, hq, hgi⟩ := hf.mutLoan_inv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hτ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          refine .mutLoan rfl (ih rfl rfl hΓ hp hgi (fun a h => hg a (.mutLoan rfl h)) hτ) ?_
          rcases hcond with h | h
          · exact Or.inl h
          · exact Or.inr (LftDead.leDead h
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
      | var a => exact hdr.varForget hΓ hp hf (.mutLoan hv hfg hcond) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fShrLoan =>
      intros; rename_i hv hfg hcond ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | shrLoan γ g =>
          subst hv
          obtain ⟨i, hi, rfl, hq, hgi⟩ := hf.shrLoanRegular_inv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hτ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          refine .shrLoan rfl (ih rfl rfl hΓ hp hgi (fun a h => hg a (.shrLoan rfl h)) hτ) ?_
          rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (LftDead.leDead h
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
          · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
      | var a => exact hdr.varForget hΓ hp hf (.shrLoan hv hfg hcond) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fMutBorrow =>
      intros; rename_i Γ' Gc _ _ _ _ β τp τc hv hsub hfc _ ihfc hG hε' hΓ p f hp hf hg he
      subst hG hε'
      have hkill := hΓ.trans (MLe.kill_self Γ' β)
      cases f with
      | mutBorrow γ gp gc =>
          subst hv
          obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have tc := hdr.transport hε.2 hnd hkill hgc
            (fun a h => hg a (.mutBorrowCurrent rfl h.flag_true))
          have tp := hdr.transport hε.2 hnd hkill hgp
            (fun a h => hg a (.mutBorrowPromise rfl h.flag_true))
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hep hec
          rw [LftVar.monadLift_inj] at hβ
          subst hβ hep hec
          have hle : MLe Gc (Γ'.kill _) (Γ'.kill _) :=
            MLe.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))
          exact .mutBorrow rfl
            ((SubtypeMixed.transRule (tc.of_le hp).out_cov
              (SubtypeMixed.transRule hsub
                (tp.of_le (Variance.reverse_le_reverse hp)).out_contra)).monoM hle)
            (ihfc rfl rfl hΓ hp hgc (fun a h => hg a (.mutBorrowCurrent rfl h.flag_true)) rfl)
      | var a => exact hdr.varForget hΓ hp hf (.mutBorrow hv hsub hfc) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fResBorrow =>
      intros; rename_i hv hcurrent ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | resBorrow γ gp δ gf =>
          subst hv
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.1
          obtain ⟨d', rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.2
          have hmb := WfDeclTy.resBorrow_componentPol hf
          simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
          injection he with hα₁ _ hβ₁ _
          rw [LftVar.monadLift_inj] at hα₁ hβ₁
          subst_vars
          apply ForgettableMixed.resBorrow rfl
          simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
            ih rfl rfl hΓ hp hmb (fun a h => hg a (h.mutBorrow_inv.elim
              (fun h => .resBorrowFuture rfl h) (fun h => .resBorrowPromise rfl h)))
              (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
      | var a => exact hdr.varForget hΓ hp hf (.resBorrow hv hcurrent) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fResLoan =>
      intros; rename_i hv hcurrent hfuture ihc ihf hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | resLoan γ gp gc δ gf =>
          subst hv
          obtain ⟨hmb, hml⟩ := WfDeclTy.resLoan_parts hf
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resLoan_iff.mp hf.wf).2.2.2.2.2.1
          obtain ⟨d', rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resLoan_iff.mp hf.wf).2.2.2.2.2.2
          simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
          injection he with hα₁ _ _ hβ₁ _
          rw [LftVar.monadLift_inj] at hα₁ hβ₁
          subst_vars
          refine .resLoan rfl ?_ ?_
          · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              ihc rfl rfl hΓ hp hmb (fun a h => hg a (h.mutBorrow_inv.elim
                (fun h => .resLoanPromise rfl h) (fun h => .resLoanCurrent rfl h)))
                (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
          · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              ihf rfl rfl hΓ hp hml (fun a h => hg a (.resLoanFuture rfl h.mutLoan_inv))
                (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
      | var a => exact hdr.varForget hΓ hp hf (.resLoan hv hcurrent hfuture) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fCons =>
      intros; rename_i hv hdU hlenτ hn hlenυ hfg ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | cons U' m' gs ws =>
          subst hv
          obtain ⟨_, hfw⟩ := hf.cons_inv
          simp only [Value.substDecl] at he ⊢
          injection he with hU hm hgs hws
          subst hU hm hgs hws
          refine .cons rfl hdU (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) ?_
          intro k hk
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k (by simp only [List.length_map]; omega) rfl rfl hΓ hp (hfw k hk)
            (fun a h => hg a (.cons rfl hk h)) (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hp hf (.cons hv hdU hlenτ hn hlenυ hfg) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fStruct =>
      intros; rename_i hv hdU hlenα hlenτ hone htf hfg ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | adt U' cs gs =>
          subst hv
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
          injection he with hU hb hgs
          rw [LftVar.map_ofOpt_inj] at hb
          subst hU hb hgs
          have hgl := Nat.le_of_eq (hf.adt_inv hdU).2.2.1.symm
          rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hdU hgl).symm] at htf
          have htfl := congrArg List.length htf
          simp only [List.length_map] at htfl
          refine .struct rfl hdU (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone
            (TypeDecl.fieldTypes_substDecl hD (n := 0) hdU hgl).symm ?_
          intro k hk
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k (by omega) rfl rfl hΓ hp (WfDeclTy.fieldType_false hD hdU hf hk)
            (fun a h => hg a (LLBCA.GuardedTyVar.of_fieldTypes hD hdU hgl hk h))
            (by simp only [← htf, List.getElem_map])
      | var a => exact hdr.varForget hΓ hp hf (.struct hv hdU hlenα hlenτ hone htf hfg) he
      | _ => subst hv; simp [Value.substDecl] at he
  case fAdt =>
      intros; rename_i hv hdU hlenα hlenτ hent hfg hbc ih hG hε' hΓ p f hp hf hg he
      subst hG hε'
      cases f with
      | adt U' cs gs =>
          subst hv
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
          injection he with hU hb hgs
          rw [LftVar.map_ofOpt_inj] at hb
          subst hU hb hgs
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU
          refine .adt rfl hdU (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) ?_ ?_ ?_
          · refine AdtLftForgettable.ofComp hdU (by simp only [List.length_map]) ?_ hent
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
            have hcli' : cs[i] = some (T_d.lifetimes[l]).name :=
              LftVar.ofOpt_inj.mp (by
                simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli)
            rw [hcli', Option.bind_some, Option.bind_some]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          · intro j hj hvj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j (by simp only [List.length_map]; omega) hvj rfl rfl hΓ
              (le_compose_of_ne_contraB (hD.forget_var_ne_contravariant hdU (by omega) hvj) hp)
              (hgl j hj) (fun a h => hg a (.adtArg rfl hj h)) (by simp only [List.getElem_map])
          · intro j hj hne hvj hgU
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            have hjb : j < (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')).length := by
              simpa using hj
            have hb := hbc j hjb hne hvj hgU
            simp only [List.getElem_map] at hb
            obtain ⟨C, hC, φ, hφ, hjU, hgφ⟩ := hgU
            have hq := le_compose_of_ne_contraB
              (hD.forget_var_ne_contravariant hdU (by omega) hvj) hp
            have hcmp := LLBCA.WfVariance.substDecl_guarded (Δ := Δ.toBC) (Γ := Γ.toLftCtx) hnd
              (hgl j hj).variance rfl
              (fun a h j' hj' hname => hg a (.adtGuarded rfl hj hdU hC hφ hjU hgφ h) j' hj' hname)
              hdr.lft hdr.guard hdr.wf (hgl j hj).wf (hgl j hj).arity (hgl j hj).noEmpty
            have hwsrc := Value.WellFormed.substDecl hD (αs := αs.map LftVar.ofOpt)
              (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hdr.wf.len hτw (hgl j hj).wf
            exact Forgettable.of_subtypeRecLC hD hwsrc.toL hwsrc.closed
              (SubtypeV.toCov hq (hcmp.mono hΓ.1)) hb
      | var a => exact hdr.varForget hΓ hp hf (.adt hv hdU hlenα hlenτ hent hfg hbc) he
      | _ => subst hv; simp [Value.substDecl] at he


/-- **Assembling the header at `ε` from `SubtypeMixed-Adt`'s premises** (the forgettability
    transport from the induction hypotheses at its type-argument premises). -/
theorem SubstHdrMPol.ofPositional (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ.toLftCtx (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedV D Δ Γ G ε (T_d.tyVarVariance j) τs[j] τs'[j])
    (hbc : ∀ j (hj : j < τs.length), Guarded D T_d j →
      SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j])
    (hforget : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {ins : Bool}, MLe G Γ Γ' →
        ForgettableMixed D Δ Γ' G ε Α ins (τs'[j]'(by omega)) →
        ForgettableMixed D Δ Γ' G ε Α ins τs[j]) :
    SubstHdrMPol D Δ Γ G ε T_d αs αs' τs τs' := by
  refine ⟨hwf, TypeDecl.lftArg_bridge hndl hlenα hα,
    TypeDecl.tyArg_bridgeRel hndt hlenτ (fun _ v x y => SubtypeMixedV D Δ Γ G ε v x y)
      (fun _ _ _ => SubtypeMixedV.refl_self) hτ,
    TypeDecl.tyArg_bridgeRel hndt hlenτ (fun _ v x y => SharedSubtypeMixedV D Δ Γ G ε v x y)
      (fun _ _ _ => SharedSubtypeMixedV.refl_self) (fun j hj =>
        (hτ j hj).toSharedVPol hD (hwf.args _ (List.getElem_mem hj))
          (hwf.args' _ (List.getElem_mem (by omega))) (hwf.closed _ (List.getElem_mem hj))
          (hwf.closed' _ (List.getElem_mem (by omega)))),
    fun j hj hg => TypeDecl.tyArg_bridgeRel hndt hlenτ
      (fun j v x y => Guarded D T_d j → SubtypeV D Δ.toBC Γ.toLftCtx v x y)
      (fun _ _ _ _ => SubtypeV.of_both (.refl rfl) (.refl rfl))
      (fun j hj hg => hbc j hj hg) j hj hg, ?_⟩
  intro j hj hp Γ' Α ins hΓ h
  by_cases hlt : j < τs.length
  · have e₁ : tyDT T_d τs j hj = τs[j] := by
      simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    have e₂ : tyDT T_d τs' j hj = τs'[j]'(by omega) := by
      simp only [tyDT, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
    rw [e₁]
    rw [e₂] at h
    exact hforget j hlt ((TypeDecl.tyVarVariance_getElem hj).symm ▸ hp) hΓ h
  · have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    have heq : tyDT T_d τs j hj = tyDT T_d τs' j hj := by
      simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
    rw [heq]; exact h

/-! ### Backward transport of the mixed forgettability at `ε` -/

/-- The variance-indexed motive of `ForgettableMixed.of_subtypePol`. -/
def ForgetCompMPol (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) (q : Variance) (a b : Value) : Prop :=
  (Variance.covariant ≤ q →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {ins : Bool}, MLe G Γ Γ' →
        ForgettableMixed D Δ Γ' G ε Α ins b → ForgettableMixed D Δ Γ' G ε Α ins a) ∧
  (Variance.contravariant ≤ q →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {ins : Bool}, MLe G Γ Γ' →
        ForgettableMixed D Δ Γ' G ε Α ins a → ForgettableMixed D Δ Γ' G ε Α ins b)

private theorem ForgettableMixed.ifThenElse_invPol {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool}
    {s : SymbolId} {τ₀ τ₁ : Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.ifThenElse s τ₀ τ₁)) :
    ForgettableMixed D Δ Γ G ε Α inside τ₀ ∧ ForgettableMixed D Δ Γ G ε Α inside τ₁ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | _ => simp only [reduceCtorEq] at *

private theorem SubtypeMixed.kill_filterLePol {Δ : LLBCA.TyVarCtx} {Γ₀ : LftCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {α : Option Lifetime}
    {Α : LftSet} {τ τ' : Value} (hle : ∀ {β}, LftLe Γ₀ β α → LftLe Γ.toLftCtx β α)
    (h : SubtypeMixed D Δ (Γ.kill α) G ε (LftSet.filterLe Γ₀ α Α) τ τ') :
    SubtypeMixed D Δ (Γ.kill α) G ε ∅ τ τ' :=
  h.change_alpha_pol fun _ hβ => Or.inr (LftDead.of_le_kill
    ((hle (LftSet.le_of_mem_filterLe hβ)).kill_mono α))

/-- The give-back composition of the borrow cases at `ε`. -/
private theorem giveBackPol {Δ : LLBCA.TyVarCtx} {Γ₀ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {α β : Option Lifetime} {Α : LftSet}
    {τ_p τ'_p τ_c τ'_c : Value}
    (hΓ : MLe G Γ₀ Γ') (hle : LftLe Γ₀.toLftCtx β α)
    (hc : SubtypeMixed D Δ Γ₀ G ε (LftSet.filterLe Γ₀.toLftCtx α Α) τ_c τ'_c)
    (hpc : SubtypeMixed D Δ (Γ'.kill β) G ε ∅ τ'_c τ'_p)
    (hp : SubtypeMixed D Δ Γ₀ G ε ∅ τ'_p τ_p) :
    SubtypeMixed D Δ (Γ'.kill α) G ε ∅ τ_c τ_p := by
  have hΓα := hΓ.trans (MLe.kill_self Γ' α)
  have hβα : MLe G (Γ'.kill β) (Γ'.kill α) := MLe.kill_le (hΓ.lftLe hle)
  exact .transRule
    (.transRule (SubtypeMixed.kill_filterLePol (fun h => hΓ.lftLe h) (hc.monoM hΓα))
      (hpc.monoM hβα))
    (hp.monoM hΓα)

set_option maxHeartbeats 4000000 in
/-- The induction of `ForgettableMixed.of_subtypePol`. -/
private theorem forgettableMixed_backwardPol {Δ : LLBCA.TyVarCtx} (hD : D.WellFormed) :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {a b : Value},
      SubtypeMixed D Δ Γ G ε Α a b → PullPol ε →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      ∀ {Γ' : LLBCA.LftCtx} {Α' : LftSet} {ins : Bool}, MLe G Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ'.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ'.toLftCtx β γ) →
        ForgettableMixed D Δ Γ' G ε Α' ins b → ForgettableMixed D Δ Γ' G ε Α' ins a := by
  intro Γ G ε Α a b h
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α a b _ => PullPol ε →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      ∀ {Γ' : LLBCA.LftCtx} {Α' : LftSet} {ins : Bool}, MLe G Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ'.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ'.toLftCtx β γ) →
        ForgettableMixed D Δ Γ' G ε Α' ins b → ForgettableMixed D Δ Γ' G ε Α' ins a)
    (motive_2 := fun Γ G ε q a b _ => PullPol ε →
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      ForgetCompMPol D Δ Γ G ε q a b)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
    intros; rename_i he₀ _ _ _ _ _ _ _ _ _ _ hb
    subst he₀
    exact hb
  case transRule =>
    intros; rename_i τ₀ τ₁ τ₂ h₀₁ _ ih₀ ih₁ hε hw₀ hw₂ hc₀ hc₂ _ _ _ hΓ hΑ hb
    have hc₁ : τ₁.Closed := (h₀₁.pkill.closed_iff hD).mp hc₀
    have hw₁ := (h₀₁.pkill.wellFormedL_iff hD hc₀).mp hw₀
    exact ih₀ hε hw₀ hw₁ hc₀ hc₁ hΓ hΑ (ih₁ hε hw₁ hw₂ hc₁ hc₂ hΓ hΑ hb)
  case literalValue => intros; subst_vars; exact .lit rfl
  case fnPtr => intros; subst_vars; exact .fnPtr rfl
  case fnPtrPos => intros; subst_vars; exact .fnPtr rfl
  case fnPtrLink => intros; subst_vars; exact .fnPtr rfl
  case fnPtrNegKill => intros; subst_vars; exact .fnPtr rfl
  case fnPtrNegLocal => intros; subst_vars; exact .fnPtr rfl
  case symbolicElim => intros; subst_vars; exact .symbolic rfl
  case symbolicSubtype => intros; subst_vars; exact .symbolic rfl
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hε hw hw' hc hc' _ _ _ hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
    simp only [Value.Closed, Value.ClosedIn] at hc hc'
    have hparts := ForgettableMixed.ifThenElse_invPol hb
    exact .ifThenElse rfl (ih₀ hε hw.2.1 hw'.2.1 hc.1 hc'.1 hΓ hΑ hparts.1)
      (ih₁ hε hw.2.2 hw'.2.2 hc.2 hc'.2 hΓ hΑ hparts.2)
  case resLoan =>
    intros; rename_i ha hb' hα hβ hp hc hf _ ihc ihf hε hwa hwb hca hcb Γ' Α' ins hΓ hΑ hb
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
                (ihf hε hw.2.2.2.2 hw'.2.2.2.2 hca.2.2.2.2 hcb.2.2.2.2 hΓ hΑ hfg)
                (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hβ))
          | _ => simp only [reduceCtorEq] at *
        case current =>
          cases hcurrent with
          | mutBorrow he hpc hfg =>
              injection he
              subst_free
              exact .mutBorrow rfl (giveBackPol hΓ hα hc hpc hp)
                (ihc hε hw.2.2.2.1 hw'.2.2.2.1 hca.2.2.1 hcb.2.2.1 hΓ
                  (fun _ _ => Or.inl rfl) hfg)
          | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  case resBorrow =>
    intros; rename_i ha hb' hα hβ hp hf ihp _ hε hwa hwb hca hcb Γ' Α' ins hΓ hΑ hb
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
            exact .mutBorrow rfl (giveBackPol hΓ hβ hp hpc hf)
              (ihp hε hw.2.1 hw'.2.1 hca.2.1 hcb.2.1 hΓ (fun _ _ => Or.inl rfl) hfg)
        | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  case resLoanActivate =>
    intros; rename_i ha hb' _ _ hguard _ _ _ _ _ _ _ _ _ hΓ _ hb
    subst ha hb'
    exact .resLoan rfl (hguard.monoM hΓ).change_indices_pol.of_empty_alpha hb
  case resBorrowActivate =>
    intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    exact .resBorrow rfl hb
  case resLoanDeadRight =>
    intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    cases hb with
    | resLoan he _ hfuture =>
        injection he
        subst_free
        exact hfuture
    | _ => simp only [reduceCtorEq] at *
  case resBorrowRight =>
    intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    cases hb with
    | resBorrow he hcurrent =>
        injection he
        subst_free
        exact hcurrent
    | _ => simp only [reduceCtorEq] at *
  case mutBorrow =>
    intros; rename_i ha hb' hle hp hc _ ihc hε hwa hwb hca hcb Γ' Α' ins hΓ _ hb
    subst ha hb'
    obtain ⟨_, _, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hwa
    obtain ⟨_, _, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | mutBorrow hb' hpc hcurrent =>
        injection hb'
        subst_free
        exact .mutBorrow rfl (giveBackPol hΓ hle hc hpc hp)
          (ihc hε hwc hwc' hca.2.2 hcb.2.2 hΓ (fun _ _ => Or.inl rfl) hcurrent)
    | _ => simp only [reduceCtorEq] at *
  case shrBorrow =>
    intros; rename_i ha hb' _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst ha hb'
    cases hb with
    | shrBorrow hb' =>
        injection hb'
        exact .shrBorrow rfl
    | _ => simp only [reduceCtorEq] at *
  case mutLoan =>
    intros; rename_i ha hb' hle _ ih hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
    have hwi' := Value.WellFormedL.mutLoan_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | mutLoan hb' hforget hallow =>
        injection hb'
        subst_free
        exact .mutLoan rfl (ih hε hwi hwi' hca.2 hcb.2 hΓ hΑ hforget)
          (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
    | _ => simp only [reduceCtorEq] at *
  case shrLoan =>
    intros; rename_i ha hb' hle _ ih hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
    have hwi' := Value.WellFormedL.shrLoan_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | shrLoan hb' hforget hallow =>
        injection hb'
        subst_free
        refine .shrLoan rfl (ih hε hwi hwi' hca.2 hcb.2 hΓ ?_ hforget) ?_
        · intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact hallow
          · exact hΑ γ hγ
        · exact hallow.imp_right fun hj =>
            hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
              (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩)
    | _ => simp only [reduceCtorEq] at *
  case shrLoanSubsumed =>
    intros; rename_i β _ _ ha hb' hmem hle _ ih hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
    simp only [Value.Closed, Value.ClosedIn] at hca
    exact .shrLoan rfl (ih hε hwi hwb hca.2 hcb hΓ hΑ hb)
      ((hΑ β hmem).imp_right fun hj =>
        hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
          (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩))
  case box =>
    intros; rename_i ha hb' _ ih hε hwa hwb hca hcb _ _ _ hΓ _ hb
    subst ha hb'
    have hwi := Value.WellFormedL.box_iff.mp hwa
    have hwi' := Value.WellFormedL.box_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn] at hca hcb
    cases hb with
    | box hb' hforget =>
        injection hb'
        subst_free
        exact .box rfl (ih hε hwi hwi' hca hcb hΓ (fun _ _ => Or.inl rfl) hforget)
    | _ => simp only [reduceCtorEq] at *
  case tuple =>
    intros; rename_i as bs ha hb' hlen _ ih hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.tuple_iff.mp hwa
    have hwi' := Value.WellFormedL.tuple_iff.mp hwb
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    cases hb with
    | tuple hb' hforget =>
        injection hb' with hlist
        subst hlist
        exact .tuple rfl (fun i hi =>
          ih i hi hε (hwi as[i] (List.getElem_mem hi)) (hwi' _ (List.getElem_mem (by omega)))
            (hca _ (List.getElem_mem hi)) (hcb _ (List.getElem_mem (by omega)))
            hΓ hΑ (hforget i (by omega)))
    | _ => simp only [reduceCtorEq] at *
  case bot =>
    intros; rename_i ha _ hforget _ _ _ _ _ _ _ _ _ _ hΓ hΑ _
    subst ha
    exact ((hforget.monoM hΓ).change_indices_pol).change_alpha hΑ
  case mutLoanDeadLeft =>
    intros; rename_i ha hb' hdead _ ih hε hwa hwb hca hcb _ _ ins hΓ hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.mutLoan_iff.mp hwa
    simp only [Value.Closed, Value.ClosedIn] at hca
    exact .mutLoan rfl (ih hε hwi hwb hca.2 hcb hΓ hΑ hb)
      (loanAllowed_of_dead ins (hΓ.lftDead hdead))
  case shrLoanDeadLeft =>
    intros; rename_i ha hb' hdead _ ih hε hwa hwb hca hcb _ _ ins hΓ hΑ hb
    subst ha hb'
    have hwi := Value.WellFormedL.shrLoan_iff.mp hwa
    simp only [Value.Closed, Value.ClosedIn] at hca
    exact .shrLoan rfl (ih hε hwi hwb hca.2 hcb hΓ hΑ hb)
      ((loanAllowed_of_dead ins (hΓ.lftDead hdead)).imp_right Or.inl)
  case mutLoanRight =>
    intros; rename_i Γ₀ G₀ _ _ _ _ _ _ _ ha hb' _ hsource ih _ hε hwa hwb hca hcb Γ' _ _ hΓ hΑ hb
    subst ha hb'
    cases hb with
    | mutLoan hb' hforget hallow =>
        injection hb'
        subst_free
        rcases hallow with rfl | hdead
        · exact (hsource.monoM hΓ).change_alpha_inside
        · simp only [Value.Closed, Value.ClosedIn] at hcb
          exact ih hε hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2
            ((hΓ.kill _).trans (MLe.kill_dead hdead)) hΑ hforget
    | _ => simp only [reduceCtorEq] at *
  case mutLoanSame =>
    intros; rename_i ha hb' _ ih hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
    subst ha hb'
    cases hb with
    | mutLoan hb' hforget _ =>
        injection hb'
        subst_free
        simp only [Value.Closed, Value.ClosedIn] at hcb
        exact ih hε hwa (Value.WellFormedL.mutLoan_iff.mp hwb) hca hcb.2 hΓ hΑ hforget
    | _ => simp only [reduceCtorEq] at *
  case shrLoanRight =>
    intros; rename_i ha hb' _ ih hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
    subst ha hb'
    cases hb with
    | shrLoan hb' hforget hallow =>
        injection hb'
        subst_free
        simp only [Value.Closed, Value.ClosedIn] at hcb
        refine ih hε hwa (Value.WellFormedL.shrLoan_iff.mp hwb) hca hcb.2 hΓ ?_ hforget
        intro γ hγ
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact hallow
        · exact hΑ γ hγ
    | _ => simp only [reduceCtorEq] at *
  case cons =>
    intros; rename_i ha hb' _ _ _ _ ihfields hε hwa hwb hca hcb _ _ _ hΓ hΑ hb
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
          ihfields k hk hε (hwυ _ (List.getElem_mem hk)) (hwυ' _ (List.getElem_mem (by omega)))
            (hca.2 _ (List.getElem_mem hk)) (hcb.2 _ (List.getElem_mem (by omega)))
            hΓ hΑ (hfg k (by omega)))
    | _ => simp only [reduceCtorEq] at *
  case adtStruct =>
    intros; rename_i T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf _ _ ihfields hε hwa hwb hca hcb
      Γ' _ ins hΓ hΑ hb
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
        exact ihfields k hk hε hfield.toL (hwυ' _ (List.getElem_mem (by omega)))
          hfield.closed (hcb.2 _ (List.getElem_mem (by omega))) hΓ hΑ (hfg k (by omega))
    | _ => simp only [reduceCtorEq] at *
  case covariant =>
    intros; rename_i ih hε hw hw' hc hc'
    exact ⟨fun _ _ _ _ hΓ hf => ih hε hw hw' hc hc' hΓ (by simp) hf,
      fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
  case contravariant =>
    intros; rename_i ih hε hw hw' hc hc'
    exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
      fun _ _ _ _ hΓ hf => ih hε hw' hw hc' hc hΓ (by simp) hf⟩
  case invariant =>
    intros; rename_i _ ih ih' hε hw hw' hc hc'
    exact ⟨fun _ _ _ _ hΓ hf => ih hε hw hw' hc hc' hΓ (by simp) hf,
      fun _ _ _ _ hΓ hf => ih' hε hw' hw hc' hc hΓ (by simp) hf⟩
  case consAdt =>
    intros; rename_i Gc εc _ _ _ T T_d n αs' τs τs' υs _ ha hb' hd _ _ _ hn hτf _ _ ihfields hε hwa
      hwb hca hcb Γ' Α' ins hΓ hΑ hb
    subst ha hb' hτf
    obtain ⟨_, ⟨T_dc, hdc, hlenτ, _, hlenf, _⟩, hwυ⟩ := Value.WellFormedL.cons_iff.mp hwa
    rw [hdc.unique hd] at hlenf hlenτ
    obtain ⟨⟨T_dw', hdw', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
    rw [hdw'.unique hd] at hlenτ'
    have hcb₀ := hcb
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    have hff : ∀ τ ∈ T_d.fieldTypes n αs' τs', ForgettableMixed D Δ Γ' Gc εc Α' ins τ := by
      cases hb with
      | adt hb2 hdb _ _ hent hfg hbcb =>
          injection hb2 with hT hα hτ
          rw [LftVar.map_ofOpt_inj] at hα
          subst hT; subst hα; subst hτ
          rw [hdb.unique hd] at hfg hbcb
          intro τ hτmem
          exact (TypeDecl.fieldTypes_forgettableMixedPol hD hd hlenτ'.symm hwτs' hcb.2 hent hfg
            (fun j hj hf hg => hbcb j hj hε.1 hf hg) n hτmem).change_indices_pol.of_empty_alpha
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
    exact ihfields k hk hε (hwυ _ (List.getElem_mem hk)) hfield.toL
      (hca.2 _ (List.getElem_mem hk)) hfield.closed hΓ hΑ
      (hff _ (List.getElem_mem (by omega)))
  case adt =>
    intros; rename_i Γ₀ G₀ εc _ _ _ T T_d αs αs' τs τs' ha hb' hd hlenα hlenτ hα hτ hbcα ihτ hε
      hwa hwb hca hcb Γ' _ ins hΓ _ hb
    subst ha hb'
    obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
    obtain ⟨⟨T_dw, hdw, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormedL.adt_iff.mp hwa
    rw [hdw.unique hd] at hlenαd hlenτd
    obtain ⟨⟨T_dw', hdw', _, hlenτd'⟩, hwτs'⟩ := Value.WellFormedL.adt_iff.mp hwb
    rw [hdw'.unique hd] at hlenτd'
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
    have hIH : ∀ j (hj : j < τs.length), ForgetCompMPol D Δ Γ₀ G₀ εc (T_d.tyVarVariance j)
        τs[j] (τs'[j]'(by omega)) := fun j hj =>
      ihτ j hj hε (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega)))
    have hcovOf : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true →
        Variance.covariant ≤ T_d.tyVarVariance j := by
      intro j hj hvj
      have hne := hD.forget_var_ne_contravariant hd (by omega) hvj
      cases hv : T_d.tyVarVariance j with
      | covariant => exact Variance.le_refl
      | contravariant => exact absurd hv hne
      | invariant => exact Variance.le_invariant
    cases hb with
    | adt hb2 hdb _ _ hent hfg hbcb =>
        injection hb2 with hT hα2 hτ2
        rw [LftVar.map_ofOpt_inj] at hα2
        subst hT; subst hα2; subst hτ2
        rw [hdb.unique hd] at hfg hbcb
        refine .adt rfl hd (by simpa using hlenαd) hlenτd
          (AdtLftForgettable.ofComp hd hlenα (fun i hi => LftComp.mono hΓ.1 (hα i hi)) hent) ?_ ?_
        · intro j hj hvj
          exact (hIH j hj).1 (hcovOf j hj hvj) hΓ (hfg j (by omega) hvj)
        · intro j hj hne hvj hg
          have hbj := hbcb j (by omega) hne hvj hg
          exact Forgettable.of_subtypeRecLC hD (hwτs _ (List.getElem_mem hj))
            (hca.2 _ (List.getElem_mem hj))
            (SubtypeV.toCov (hcovOf j hj hvj) ((hbcα j hj hne hg).mono hΓ.1)) hbj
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
              exact (hτ i h₀).toShape), hca.2, hcb.2⟩
        have hdr : SubstHdrMPol D Δ Γ₀ G₀ εc T_d αs αs' τs τs' :=
          SubstHdrMPol.ofPositional hD hndl hndt hsubwf hlenα hα hlenτ hτ
            (fun j hj hg => hbcα j hj hε.1 hg)
            (fun j hj hp _ _ _ hΓ' hf => (hIH j hj).1 hp hΓ' hf)
        refine .struct rfl hd (by simpa using hlenαd) hlenτd hone rfl ?_
        intro k hk
        have hk' : k < (T_d.ctor 0).fields.length := by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk
        have hn : 0 < T_d.constructors.length := by omega
        have hf : WfDeclTy D false .covariant T_d (T_d.ctor 0).fields[k] :=
          ⟨hD.ctor_wfVariance hd 0 (List.getElem_mem hk'),
            hD.ctor_wellFormed hd 0 (List.getElem_mem hk'),
            hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk'),
            hD.ctor_lftScoped hd 0 (List.getElem_mem hk')⟩
        have hdk := hfg k (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
        simp only [TypeDecl.fieldTypes, List.getElem_map]
        exact ForgettableMixed.substDeclTransPol hD hε (hD.1 T T_d hd).1 hdr hdk hΓ
          Variance.le_refl hf
          (fun a h j hj hname => ⟨T_d.ctor 0, TypeDecl.ctor_mem hn, _, List.getElem_mem hk', hj,
            hname ▸ h⟩)
          (by simp only [TypeDecl.fieldTypes, List.getElem_map])
    | _ => simp only [reduceCtorEq] at *

/-- **Mixed forgettability is transported backwards along mixed subtyping at `ε ∉ {∘, +}`**,
    at the same `G`, for a well-formed closed source (the ε form of
    `ForgettableMixed.of_subtype`). -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.of_subtypePol {D : DeclCtx}
    (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {ε : LLBCA.Polarity} (hε : PullPol ε) {Α : LftSet} {inside : Bool} {a b : Value}
    (hwa : a.WellFormedL D Δ.toBC) (hca : a.Closed)
    (h : SubtypeMixed D Δ Γ G ε Α a b) (hb : ForgettableMixed D Δ Γ G ε Α inside b) :
    ForgettableMixed D Δ Γ G ε Α inside a :=
  forgettableMixed_backwardPol hD h hε hwa ((h.pkill.wellFormedL_iff hD hca).mp hwa) hca
    ((h.pkill.closed_iff hD).mp hca) (MLe.refl _)
    (fun β hβ => Or.inr (Or.inr ⟨β, hβ, LftLe.refl rfl⟩)) hb

end BorrowCheck.BC

end
