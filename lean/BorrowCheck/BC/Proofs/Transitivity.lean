/-
  BorrowCheck.BC.Proofs.Transitivity — transitivity of subtyping, and
  backward preservation of forgettability.

  `Subtype-Trans` is a rule of the judgement, so `Subtype.trans` is that rule.
  What still needs proving is the *backward* direction of forgettability:
  `Forgettable.of_subtype`.

  These live in their own module because their ADT cases need
  `SharedSubtype.substDeclTrans` from `BC.Proofs.VarianceTransport`, which in
  turn needs `WfVariance.substDeclShared` from `BC.Proofs.Variance` — and
  `Variance.lean` imports `BC.Proofs.Subtyping`, where the rest of the subtyping
  theory lives. Splitting them out is what breaks that cycle.

  Transitivity of *shared* subtyping is proved upstream, in
  `BC.Proofs.SharedTransitivity`.

  `Forgettable.of_subtype` recurses structurally on the subtyping derivation,
  through `Subtype.rec` — plain structural recursion, with no measure on the
  compared values. That matters because `Subtype-Adt-Struct` unfolds a
  structure into `𝒟`'s declared field types,
  which a declaration such as `struct T⟨X⟩ { (X, X, X) }` makes strictly larger
  than the ADT value they came from; recursing on the derivation instead
  sidesteps that entirely. Notably `Subtype-Adt-Struct` costs nothing here:
  it unfolds the source at the source's *own* arguments `ᾱ`/`τ̄`, and the
  `Forgettable-Struct` rule we conclude with unfolds the value at its own
  arguments too, so both sit at the same instantiation and no
  substitution-transport across the ADT header (no `Forgettable.substDeclTrans`)
  is needed — unlike the `Subtype-Adt`/`Subtype-Cons-Adt` cases, where the two
  unfoldings live at different instantiations. Two things make the structural
  recursion go through:

  * the motive is generalized over a weakening `Ctx.Le Γ Γ'`, which is what lets
    `Subtype-MutableLoan-Right` — whose premise lives at `Γ.kill α` — re-enter at
    the ambient context without an unusable `Forgettable.mono` step; and
  * the variance-indexed premises of `Subtype-Adt` carry `SubtypeV.ForgetComp`,
    the two one-sided transports guarded by their polarity, which is the shape
    `SubstHdrT.ofPositional` consumes.
-/
module

public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-- **Subtyping is transitive.**

`Subtype-Trans` is a rule of the judgement, so there is nothing to prove. -/
theorem Subtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value}
    (h₀ : Subtype D Δ Γ Α v₀ v₁) (h₁ : Subtype D Δ Γ Α v₁ v₂) : Subtype D Δ Γ Α v₀ v₂ :=
  .transRule h₀ h₁

/-- The backward-forgettability package carried at a *variance-indexed* premise
by the second motive of `Forgettable.of_subtype`.

Unlike a plain `SubtypeV`, it records the two one-sided transports separately,
each guarded by the polarity that makes it available. That is exactly the shape
of `SubstHdrT`, which is what lets the `Subtype-Adt` case feed
`Forgettable.substDeclTrans` from the induction hypotheses at the rule's own
type-argument premises. -/
def SubtypeV.ForgetComp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → a.WellFormed D Δ →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        Forgettable D Δ Γ' Α ins b → Forgettable D Δ Γ' Α ins a) ∧
  (Variance.contravariant ≤ q → b.WellFormed D Δ →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        Forgettable D Δ Γ' Α ins a → Forgettable D Δ Γ' Α ins b)

private theorem Forgettable.ifThenElse_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : Forgettable D Δ Γ Α inside (.ifThenElse s τ₀ τ₁)) :
    Forgettable D Δ Γ Α inside τ₀ ∧ Forgettable D Δ Γ Α inside τ₁ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | var he => cases he
  | box he => cases he
  | tuple he => cases he
  | lit he => cases he
  | mutBorrow he => cases he
  | shrBorrow he => cases he
  | mutLoan he => cases he
  | shrLoan he => cases he
  | resBorrow he => cases he
  | resLoan he => cases he
  | adt he => cases he
  | cons he => cases he
  | struct he => cases he
  | bot he => cases he
  | symbolic he => cases he

set_option maxHeartbeats 2000000 in
/-- **Forgettability is preserved backwards along subtyping.**

`Subtype-Bot`, `Subtype-MutableBorrow-Dead-Right`,
`Subtype-SharedBorrow-Dead-Right` and `Subtype-MutableLoan-Right` each carry a
`Forgettable` premise on their *source*, and `Forgettable-MutableBorrow` and
`-MutableBorrow-Endable` carry a subtyping premise between the borrow's current
and promise types. `Subtype-Trans` discharges the latter directly, so this
statement is not mutually recursive with transitivity.

The statement is `Α`-general: the subtyping index and the forgettability index
are the *same* `Α`, which is exactly what the second increment made possible.
`Subtype-SharedLoan-Subsumed` drops a live source shared loan whose lifetime is
below one of `Α`'s, and `Forgettable-SharedLoan`'s third disjunct —
`∃ γ ∈ Α, Γ ⊢ β ≤ γ` — is the justification that puts it back.

The internal motive is more general still: it lets the forgettability index
`Α'` differ from the subtyping index `Α`, under the side condition
`∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ`, which is exactly
`Forgettable.change_alpha`'s. It is vacuous at `Α = ∅`, so a `Subtype`
derivation at `∅` — as the `SubtypeV` premises of `Subtype-Adt` always are —
transports forgettability at an *arbitrary* index, which is what `SubstHdrT`'s
`forget` field demands. And it is what the target's own
`Forgettable-SharedLoan` premise supplies when `Subtype-SharedLoan` and
`Subtype-SharedLoan-Right` push a new lifetime into the subtyping index. -/
theorem Forgettable.of_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a b)
    (hb : Forgettable D Δ Γ Α inside b) :
    Forgettable D Δ Γ Α inside a := by
  have hempty : ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool} (β : Option Lifetime),
      β ∈ (∅ : LftSet) →
        ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ := by simp
  have hself : ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool} (β : Option Lifetime),
      β ∈ Α' → ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ :=
    fun β hβ => Or.inr (Or.inr ⟨β, hβ, LftLe.refl rfl⟩)
  refine Subtype.rec
    (motive_1 := fun Γ Α a b _ => a.WellFormed D Δ →
      ∀ {Γ' : LftCtx} {Α' : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        (∀ β ∈ Α, ins = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ) →
        Forgettable D Δ Γ' Α' ins b → Forgettable D Δ Γ' Α' ins a)
    (motive_2 := fun Γ q a b _ => SubtypeV.ForgetComp D Δ Γ q a b)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
    ?fSymbolic ?fIfThenElse h hwa (Ctx.Le.refl Γ) hself hb
  case literalValue => intros; exact .lit (by assumption)
  case symbolicElim => intros; exact .symbolic (by assumption)
  case symbolicSubtype => intros; exact .symbolic (by assumption)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw Γ' Α' ins hΓ hΑ hb
      subst he₀; subst he₁
      rw [Value.WellFormed.ifThenElse_iff] at hw
      have hparts := hb.ifThenElse_inv
      exact .ifThenElse rfl (ih₀ hw.2.1 hΓ hΑ hparts.1) (ih₁ hw.2.2 hΓ hΑ hparts.2)
  case ifThenElseElim =>
      intros; rename_i he₀ hs₀ hs₁ ih₀ ih₁ hw Γ' Α' ins hΓ hΑ hb
      subst he₀
      rw [Value.WellFormed.ifThenElse_iff] at hw
      exact .ifThenElse rfl (ih₀ hw.2.1 hΓ hΑ hb) (ih₁ hw.2.2 hΓ hΑ hb)
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intro Γ₀ Α a b α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
        ha hb' hα hβ hp hc hf ihp ihc ihf hwa Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      have hw := Value.WellFormed.resLoan_iff.mp hwa
      cases hb with
      | resLoan he hcurrent hfuture =>
          injection he
          subst_vars
          refine .resLoan rfl ?current ?future
          case future =>
            cases hfuture with
            | mutLoan he hfg hallow =>
                injection he
                subst_vars
                exact .mutLoan rfl (ihf hw.2.2.2.2 hΓ hΑ hfg)
                  (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hβ))
            | _ => simp only [reduceCtorEq] at *
          case current =>
            cases hcurrent with
            | mutBorrow he hpc hfg =>
                injection he
                subst_vars
                exact .mutBorrow rfl
                  (.transRule
                    (.transRule ((hc.mono hΓ).mono (Ctx.Le.kill_self Γ' α))
                      (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hα))))
                    ((hp.mono hΓ).mono (Ctx.Le.kill_self Γ' α)))
                  (ihc hw.2.2.2.1 hΓ hempty hfg)
            | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case resBorrow =>
      intro Γ₀ Α a b α α' β β' τ_p τ'_p τ_f τ'_f
        ha hb' hα hβ hp hf ihp ihf hwa Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      have hw := Value.WellFormed.resBorrow_iff.mp hwa
      cases hb with
      | resBorrow he hcurrent =>
          injection he
          subst_vars
          apply Forgettable.resBorrow rfl
          cases hcurrent with
          | mutBorrow he hpc hfg =>
              injection he
              subst_vars
              exact .mutBorrow rfl
                (.transRule
                  (.transRule ((hp.mono hΓ).mono (Ctx.Le.kill_self Γ' β))
                    (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hβ))))
                  ((hf.mono hΓ).mono (Ctx.Le.kill_self Γ' β)))
                (ihp hw.2.1 hΓ hempty hfg)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case resLoanActivate =>
      intros; rename_i ha hb' _ _ hguard _ _ Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'
      exact .resLoan rfl (hguard.mono hΓ).change_indices.of_empty_alpha hb
  case resBorrowActivate =>
      intros; rename_i ha hb' _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      exact .resBorrow rfl hb
  case resLoanDeadRight =>
      intros; rename_i ha hb' hd _ _ _ _ _ _ hΓ _ hb
      subst ha; subst hb'
      cases hb with
      | resLoan he _ hfuture =>
          injection he
          subst_vars
          exact hfuture
      | _ => simp only [reduceCtorEq] at *
  case resBorrowDeadRight =>
      intros; rename_i ha hb' _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      cases hb with
      | resBorrow he hcurrent =>
          injection he
          subst_vars
          exact hcurrent
      | _ => simp only [reduceCtorEq] at *
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl =>
      intro _ _ _ _ he₀ _ _ _ _ _ _ hb
      subst he₀
      exact hb
  case transRule =>
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ hwa _ _ _ hΓ hΑ hc
      exact ih₀ hwa hΓ hΑ (ih₁ ((hs₀.wellFormed_iff hD).mp hwa) hΓ hΑ hc)
  case mutBorrow =>
      intro Γ₀ _ _ _ α _ τ_p _ τ_c _ ha hb' hle hp hc _ ihc hwa Γ' _ _ hΓ _ hb
      subst ha; subst hb'
      obtain ⟨_, _, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp hwa
      cases hb with
      | mutBorrow hb' hpc hcurrent =>
          injection hb'
          subst_vars
          exact .mutBorrow rfl
            (.transRule
              (.transRule ((hc.mono hΓ).mono (Ctx.Le.kill_self Γ' α))
                (hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hle))))
              ((hp.mono hΓ).mono (Ctx.Le.kill_self Γ' α)))
            (ihc hwc hΓ hempty hcurrent)
      | _ => simp only [reduceCtorEq] at *
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ ha hb' _ _ _ _ _ _ _ _ hb
      subst ha; subst hb'
      cases hb with
      | shrBorrow hb' =>
          injection hb'
          exact .shrBorrow rfl
      | _ => simp only [reduceCtorEq] at *
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.mutLoan_iff.mp hwa
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          exact .mutLoan rfl (ih hwi hΓ hΑ hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
      | _ => simp only [reduceCtorEq] at *
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ ha hb' hle _ ih hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          refine .shrLoan rfl (ih hwi hΓ ?_ hforget) ?_
          · /- The target's own `Forgettable-SharedLoan` premise is exactly the
               justification the index needs for the lifetime
               `Subtype-SharedLoan` pushes into it. -/
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hallow
            · exact hΑ γ hγ
          · /- The source loan is shorter than the target's, so the target's
               justification carries over to it. -/
            exact hallow.imp_right fun hj =>
              hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
                (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩)
      | _ => simp only [reduceCtorEq] at *
  case shrLoanSubsumed =>
      intro _ _ _ _ _ β _ _ ha hb' hmem hle _ ih hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      /- The subsuming loan of `Α` justifies the source loan: it is at least as
         long, so whichever justification the index carries for it — deadness or
         a further subsuming loan of `Α'` — carries over to the source. -/
      exact .shrLoan rfl (ih hwi hΓ hΑ hb)
        ((hΑ β hmem).imp_right fun hj =>
          hj.imp (fun hdead => LftDead.leDead hdead (hΓ.lftLe hle))
            (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, LftLe.trans (hΓ.lftLe hle) hγle⟩))
  case box =>
      intro _ _ _ _ _ _ ha hb' _ ih hwa _ _ _ hΓ _ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.box_iff.mp hwa
      cases hb with
      | box hb' hforget =>
          injection hb'
          subst_vars
          exact .box rfl (ih hwi hΓ (fun _ _ => Or.inl rfl) hforget)
      | _ => simp only [reduceCtorEq] at *
  case tuple =>
      intro _ _ _ _ as _ ha hb' _ _ ih hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.tuple_iff.mp hwa
      cases hb with
      | tuple hb' hforget =>
          injection hb' with hlist
          subst hlist
          exact .tuple rfl (fun i hi =>
            ih i hi (hwi as[i] (List.getElem_mem hi)) hΓ hΑ (hforget i (by grind)))
      | _ => simp only [reduceCtorEq] at *
  case bot =>
      intro _ _ _ _ _ _ ha _ hforget _ _ _ _ _ _ hΓ hΑ _
      subst ha
      exact ((hforget.mono hΓ).change_indices).change_alpha hΑ
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ hsource _ _ _ _ _ _ _ hΓ hΑ _
      exact ((hsource.mono hΓ).change_indices).change_alpha hΑ
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ hsource _ _ _ _ _ _ hΓ hΑ _
      exact ((hsource.mono hΓ).change_indices).change_alpha hΑ
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ ha hb' hdead _ ih hwa _ _ ins hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.mutLoan_iff.mp hwa
      exact .mutLoan rfl (ih hwi hΓ hΑ hb)
        (loanAllowed_of_dead ins (hΓ.lftDead hdead))
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ ha hb' hdead _ ih hwa _ _ ins hΓ hΑ hb
      subst ha; subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      exact .shrLoan rfl (ih hwi hΓ hΑ hb)
        ((loanAllowed_of_dead ins (hΓ.lftDead hdead)).imp_right Or.inl)
  case mutLoanRight =>
      intro Γ₀ _ _ _ α _ _ ha hb' _ hsource ih _ hwa Γ' _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          rcases hallow with rfl | hdead
          · /- Inside a mutable borrow the forgettability index is inert. -/
            exact (hsource.mono hΓ).change_alpha_inside
          · /- `α` is dead in `Γ'`, so the premise's context `Γ₀.kill α` is
               itself a weakening of `Γ'`. -/
            exact ih hwa ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead)) hΑ hforget
      | _ => simp only [reduceCtorEq] at *
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ ha hb' _ ih hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | mutLoan hb' hforget _ =>
          injection hb'
          subst_vars
          exact ih hwa hΓ hΑ hforget
      | _ => simp only [reduceCtorEq] at *
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ ha hb' _ ih hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          refine ih hwa hΓ ?_ hforget
          /- As in `Subtype-SharedLoan`: the target loan the rule introduces is
             the one whose `Forgettable-SharedLoan` premise justifies the new
             index element. -/
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact hallow
          · exact hΑ γ hγ
      | _ => simp only [reduceCtorEq] at *
  case adt =>
      intro Γ₀ _ _ _ T T_d αs αs' τs τs' ha hb' hd hlenα hα hlenτ hτ ihτ hwa
        Γ' _ ins hΓ _ hb
      subst ha; subst hb'
      have hwb :=
        ((Subtype.adt (D := D) (Δ := Δ) (Α := ∅) rfl rfl hd hlenα hα hlenτ
            hτ).wellFormed_iff hD).mp hwa
      obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
      obtain ⟨⟨T_dw, hdw, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormed.adt_iff.mp hwa
      rw [hdw.unique hd] at hlenαd hlenτd
      obtain ⟨⟨T_dw', hdw', _, hlenτd'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwb
      rw [hdw'.unique hd] at hlenτd'
      cases hb with
      | adt hb2 hdb _ _ hent hfg =>
          injection hb2 with hT hα2 hτ2
          subst hT; subst hα2; subst hτ2
          rw [hdb.unique hd] at hfg
          refine .adt rfl hd hlenαd hlenτd
            (AdtLftForgettable.ofComp hd hlenα
              (fun i hi => LftComp.mono hΓ (hα i hi)) hent) ?_
          intro j hj hvj
          /- `TypeDecl.WfForgettable` forbids contravariant forget-selected
             parameters, so the header premise at `j` can be read covariantly. -/
          have hcov : Variance.covariant ≤ T_d.tyVarVariance j := by
            have hne := hD.forget_var_ne_contravariant hd (by omega) hvj
            cases hv : T_d.tyVarVariance j with
            | covariant => exact Variance.le_refl
            | contravariant => exact absurd hv hne
            | invariant => exact Variance.le_invariant
          exact (ihτ j hj).1 hcov (hwτs _ (List.getElem_mem hj)) hΓ
            (hfg j (by omega) hvj)
      | struct hb2 hdb _ _ hone hτf2 hfg =>
          injection hb2 with hT hα2 hτ2
          subst hT; subst hα2; subst hτ2
          rw [hdb.unique hd] at hone hτf2
          subst hτf2
          /- The target is forgettable through its *unfolded* fields, so the
             source's own unfolding has to be compared against it. Both come
             from the same declared field types, at the two instantiations the
             `Subtype-Adt` header relates: `Forgettable.substDeclTrans` moves
             forgettability across that header. -/
          have hsubwf : SubstWfOk D T_d Δ τs τs' :=
            ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
              List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                simp only [List.length_map] at h₀ h₁
                simp only [List.getElem_map]
                exact (hτ i h₀).toShape)⟩
          have hdr : SubstHdrT D Δ Γ₀ T_d αs αs' τs τs' :=
            SubstHdrT.ofPositional hD hndl hndt hsubwf hlenα hα hlenτ hτ
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule hs (((hτ j hj).of_le hp).out_cov.mono hΓ').of_empty_alpha)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule hs (((hτ j hj).of_le hp).out_contra.mono hΓ').of_empty_alpha)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule (((hτ j hj).of_le hp).out_cov.mono hΓ').of_empty_alpha hs)
              (fun j hj hp _ _ _ hΓ' hs =>
                .transRule (((hτ j hj).of_le hp).out_contra.mono hΓ').of_empty_alpha hs)
              (fun j hj hp _ _ _ hΓ' hf =>
                (ihτ j hj).1 hp (hwτs _ (List.getElem_mem hj)) hΓ' hf)
              (fun j hj hp _ _ _ hΓ' hf =>
                (ihτ j hj).2 hp (hwτs' _ (List.getElem_mem (by omega))) hΓ' hf)
          refine .struct rfl hd hlenαd hlenτd hone rfl ?_
          intro k hk
          have hk' : k < (T_d.ctor 0).fields.length := by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk
          have hf : WfDeclTy D false .covariant T_d (T_d.ctor 0).fields[k] :=
            ⟨hD.ctor_wfVariance hd 0 (List.getElem_mem hk'),
              hD.ctor_wellFormed hd 0 (List.getElem_mem hk')⟩
          have hd := hfg k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
          simp only [TypeDecl.fieldTypes, List.getElem_map]
          refine (Forgettable.substDeclTrans hD hdr hd hΓ hf).1
            Variance.le_refl ?_
          simp only [TypeDecl.fieldTypes, List.getElem_map]
      | _ => simp only [reduceCtorEq] at *
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ ha hb' hlenArgs hcompat hlenυ _ ihfields hwa _ _ _ hΓ hΑ hb
      subst ha; subst hb'
      obtain ⟨_, ⟨T_d, hd, hlenτ, -⟩, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
      cases hb with
      | cons hb2 hdb _ hn hlenυ' hfg =>
          injection hb2 with hT hn2 _ hυ
          subst hT; subst hn2; subst hυ
          rw [hdb.unique hd] at hn hlenυ'
          exact .cons rfl hd hlenτ hn (by omega) (fun k hk =>
            ihfields k hk (hwυ _ (List.getElem_mem hk)) hΓ hΑ (hfg k (by omega)))
      | _ => simp only [reduceCtorEq] at *
  case consAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs _ ha hb' hd hlenα hlenArgs hcompat hn hτf hlenυ hfields
        ihfields hwa Γ' Α' ins hΓ hΑ hb
      subst ha; subst hb'; subst hτf
      obtain ⟨_, ⟨T_dc, hdc, hlenτ, _, hlenf, _⟩, hwυ⟩ :=
        Value.WellFormed.cons_iff.mp hwa
      rw [hdc.unique hd] at hlenf hlenτ
      have hwb := ((Subtype.consAdt rfl rfl hd hlenα hlenArgs hcompat hn rfl
        hlenυ hfields).wellFormed_iff hD).mp hwa
      obtain ⟨⟨T_dw', hdw', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwb
      rw [hdw'.unique hd] at hlenτ'
      /- The target's forgettability hands down to the *declared* field types
         instantiated at the target's arguments; the source's fields are below
         those by `Subtype-Cons-Adt`'s premise. -/
      have hff : ∀ τ ∈ T_d.fieldTypes n αs' τs',
          Forgettable D Δ Γ' Α' ins τ := by
        cases hb with
        | adt hb2 hdb _ _ hent hfg =>
            injection hb2 with hT hα hτ
            subst hT; subst hα; subst hτ
            rw [hdb.unique hd] at hfg
            intro τ hτmem
            exact (TypeDecl.fieldTypes_forgettable hD hd hlenτ'.symm
              hwτs' hent hfg n hτmem).change_indices.of_empty_alpha
        | struct hb2 hdb _ _ hone hτf2 hfg =>
            injection hb2 with hT hα hτ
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
      exact ihfields k hk (hwυ _ (List.getElem_mem hk)) hΓ hΑ
        (hff _ (List.getElem_mem (by omega)))
  case adtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf he₀ he₁ hd hlenSource hone hlenArgs hcompat hτf hlenυ _
        ihfields hwa Γ' _ ins hΓ hΑ hb
      subst he₀; subst he₁; subst hτf
      obtain ⟨T_dw, hdw, hlenα, hlenτ⟩ := (Value.WellFormed.adt_iff.mp hwa).1
      rw [hdw.unique hd] at hlenα hlenτ
      /- The target `Cons(T, 0, τ̄', ῡ)` can only be forgettable through
         `Forgettable-Cons`, giving forgettability of every field slot `ῡ_k`.
         `Subtype-Adt-Struct` unfolds the source at its *own* arguments, so the
         `hfields` induction hypothesis transports that backwards onto
         `(𝒟[T].fieldTypes 0 ᾱ τ̄)[k]`, and `Forgettable-Struct` reassembles
         `T⟨ᾱ⟩⟨τ̄⟩` from those same field types — no header transport needed. -/
      cases hb with
      | cons hb2 _ _ _ _ hfg =>
          injection hb2 with hT hn2 _ hυ
          subst hT; subst hn2; subst hυ
          refine .struct rfl hd hlenα hlenτ hone rfl ?_
          intro k hk
          exact ihfields k hk (TypeDecl.fieldTypes_wellFormed hD hd hwa k hk) hΓ hΑ
            (hfg k (by omega))
      | _ => simp only [reduceCtorEq] at *
  case covariant =>
      intro _ _ _ _ ih
      exact ⟨fun _ hwa _ _ _ hΓ hf => ih hwa hΓ hempty hf,
        fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
  case contravariant =>
      intro _ _ _ _ ih
      exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
        fun _ hwb _ _ _ hΓ hf => ih hwb hΓ hempty hf⟩
  case invariant =>
      intro _ _ _ _ _ ih ih'
      exact ⟨fun _ hwa _ _ _ hΓ hf => ih hwa hΓ hempty hf,
        fun _ hwb _ _ _ hΓ hf => ih' hwb hΓ hempty hf⟩
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; trivial

/-- Retarget the inner (ghost) type of a bottom on the right of a subtyping. The
bottom's inner type only appears in the compatibility premise of the bot rules,
so it can be swapped for any compatible type: the source is forgettable by
`Forgettable.of_subtype`, which is all `Subtype-Bot` needs. -/
private theorem Subtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a (.bot b)) (hcompat : Compat D a c) :
    Subtype D Δ Γ Α a (.bot c) :=
  .bot rfl rfl (Forgettable.of_subtype hD hwa h (.bot rfl)) (Compat.symm hcompat)

/-- A value below its own bottom is forgettable. -/
private theorem Subtype.canonicalBot_forgettable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a (.bot a)) :
    Forgettable D Δ Γ Α false a :=
  Forgettable.of_subtype hD hwa h (.bot rfl)
/-- **Forgettability is preserved backwards along subtyping.**

Directional alias of `Forgettable.of_subtype`. -/
theorem Subtype.forgettable_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ Α a b)
    (hb : Forgettable D Δ Γ Α inside b) :
    Forgettable D Δ Γ Α inside a :=
  Forgettable.of_subtype hD hwa h hb

/-
  suffices key : ∀ m : Nat,
      (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf b < m → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
        sizeOf b < m → Subtype D Δ Γ a (.bot a)) by
    exact (key (sizeOf v₁ + 1)).1 h₀ h₁ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
             fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ihm =>
    suffices key2 : ∀ k : Nat,
        (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
          sizeOf b < m + 1 → sizeOf a + sizeOf c < k → Subtype D Δ Γ a c) ∧
        (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
          sizeOf b < m + 1 → sizeOf a + sizeOf (Value.bot b) < k → Subtype D Δ Γ a (.bot a)) by
      exact ⟨fun {Γ a b c} h0 h1 hb => (key2 (sizeOf a + sizeOf c + 1)).1 h0 h1 hb (Nat.lt_succ_self _),
             fun {Γ a b} h0 h1 hb => (key2 (sizeOf a + sizeOf (Value.bot b) + 1)).2 h0 h1 hb (Nat.lt_succ_self _)⟩
    intro k
    induction k with
    | zero =>
        exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
               fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      have iht : ∀ {Γ' : LftCtx} {a b c : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b c →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf c < k)) → Subtype D Δ Γ' a c := by
        intro Γ' a b c h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.1 h0 h1 h
        · exact ihk.1 h0 h1 hb hs
      have ihf : ∀ {Γ' : LftCtx} {a b : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b (.bot b) →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf (Value.bot b) < k)) →
          Subtype D Δ Γ' a (.bot a) := by
        intro Γ' a b h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.2 h0 h1 h
        · exact ihk.2 h0 h1 hb hs
      refine ⟨?_, ?_⟩
      · -- transitivity
        intro Γ a b c h₀ h₁ hbm hsz
        cases h₀ with
        | refl heq => subst heq; exact h₁
        | botBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.botBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.botBot rfl rfl hcompat) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.botBot rfl rfl (Compat.trans hcompat hc1)
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | mutLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.mutLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | shrLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.shrLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrow rfl rfl hle hp hc
            | mutBorrow he0' he1' hle1 hp1 hc1 =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                  (iht hp1 hp (by simp at *; omega)) (iht hc hc1 (by simp at *; omega))
            | mutBorrowBot he0' he1' hcompat1 hpc1 hbot1 =>
                injection he0' with eβ ep ec; subst_vars
                refine Subtype.mutBorrowBot rfl rfl
                  (Compat.trans (Subtype.mutBorrow rfl rfl hle hp hc).toCompat hcompat1)
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpc1.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbot1.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrow rfl rfl hle hp hc).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at *; omega))
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrBorrow _ _ _ a b _ _ he0 he1 hle hss =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrow rfl rfl hle hss
            | shrBorrow he0' he1' hle1 hss1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrow rfl rfl (LftLe.trans hle1 hle) (SharedSubtype.trans hss hss1)
            | shrBorrowBot he0' he1' hcompat1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrowBot rfl rfl
                  (Compat.trans (Subtype.shrBorrow rfl rfl hle hss).toCompat hcompat1)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrow rfl rfl hle hss).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrow rfl rfl hle hss) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoan rfl rfl hle hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoan rfl rfl hle hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoan rfl rfl (LftLe.trans hle hle1)
                  (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @box _ _ _ a b he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.box rfl rfl hs
            | box he0' he1' hs1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.box rfl rfl (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.box rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' he1' hcompat1 hdrop1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl
                  (Compat.trans (Subtype.box rfl rfl hs).toCompat hcompat1)
                  (ihf hs hdrop1 (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
            | pair he0' he1' k1 k2 =>
                injection he0' with ea eb; subst_vars
                exact Subtype.pair rfl rfl (iht hs1 k1 (by simp at *; omega))
                  (iht hs2 k2 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pair rfl rfl hs1 hs2) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl
                  (Compat.trans (Subtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | boxBot he0 he1 hcompat hdrop =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.boxBot rfl rfl hcompat hdrop
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.boxBot rfl rfl hcompat hdrop).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.boxBot rfl rfl hcompat hdrop) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | litBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.litBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.litBot rfl rfl (Compat.trans hcompat hc1)
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hpc hbot
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrowBot rfl rfl hcompat hpc hbot).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrowBot rfl rfl hcompat hpc hbot) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1) hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrowBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
        | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoanRight rfl rfl hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanRight rfl rfl
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoanRight rfl rfl hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanRight rfl rfl (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht hs hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
      · -- forgettability monotonicity
        intro Γ a b hab hb hbm hsz
        cases hab with
        | refl heq => subst heq; exact hb
        | botBot he0 he1 hcompat =>
            subst he0
            exact Subtype.botBot rfl rfl (Compat_iff_shape.mpr (by simp [Value.shape]))
        | @mutLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.mutLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
        | @shrLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.shrLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
        | @mutBorrow _ _ _ α β _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow _ he1' _ _ _ => exact absurd he1' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' he1' hcompatB hpcB hbotB =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrowBot rfl rfl Compat.refl
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpcB.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbotB.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrBorrow _ _ _ α β _ _ he0 he1 hle hss =>
            subst he0; subst he1
            exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | @mutLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                have h2 := ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                have h2 := ihf hs h1 (by simp at *; omega)
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | litBot he0 he1 hcompat =>
            subst he0; exact Subtype.litBot rfl rfl Compat.refl
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; exact Subtype.mutBorrowBot rfl rfl Compat.refl hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | boxBot he0 he1 _ hdrop =>
            subst he0; subst he1
            exact Subtype.boxBot rfl rfl Compat.refl hdrop
        | pairBot he0 he1 _ hdrop1 hdrop2 =>
            subst he0; subst he1
            exact Subtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
        | @box _ _ _ σ σ' he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box _ he1' _ => exact absurd he1' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' he1' _ hdrop =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl Compat.refl
                  (ihf hs hdrop (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @pair _ _ _ σ₁ σ₂ σ₁' σ₂' he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair _ he1' _ _ => exact absurd he1' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' _ hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl Compat.refl
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @mutLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                exact ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                exact ihf hs h1 (by simp at *; omega)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)

-/

end BorrowCheck.BC

end
