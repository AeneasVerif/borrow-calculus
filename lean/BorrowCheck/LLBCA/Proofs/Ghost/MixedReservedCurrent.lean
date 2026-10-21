/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedReservedCurrent — the reserved root observed through a
  live reserved loan, along the mixed shared subtyping (the `SharedSubtype` lemmas of
  `Typing/ReservedCurrent.lean` and `Typing/InitialLoanPath.lean`, over `SharedSubtypeMixed`).

  The proofs are those of BC: the observations are read backwards along `⊢_G ≤&`. Their
  lifetime facts are read in `Γ` (as the lifetime premises of `⊢_G`); `MutableLoan-Right`
  recurses at the lifted `kill(Γ, α^?)`, which the observation makes dead
  (`LLBCA.LftCtx.kill_eq_of_dead`); function pointers are never a reserved root.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedBorrowCurrent
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed)

/-- An initial loan path is a mixed shared subtyping. -/
theorem InitialLoanPath.toSharedMixedRec {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {v w : Value}
    (h : InitialLoanPath Γ.toLftCtx v w) (hw : v.WellFormedL D Δ.toBC) :
    SharedSubtypeMixed D Δ Γ G .circ v w :=
  SharedSubtypeMixed.of_bc (h.toSharedRec hw)

/-! ### The current reserved root -/

private def CurrentReservedRootM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (observer : Lifetime) (promise current : Value)
    (futureLifetime : Option Lifetime) (future : Value) : Value → Prop
  | .resLoan α p c β f =>
      ∃ a b, α = LftVar.ofOpt a ∧ β = LftVar.ofOpt b ∧
        ((¬ LftDead Γ.toLftCtx a ∧ LftGe Γ.toLftCtx a (some observer) ∧
            LftLe Γ.toLftCtx b futureLifetime ∧ Compat D p promise ∧
            SharedSubtypeMixed D Δ Γ G ε c current ∧ SharedSubtypeMixed D Δ Γ G ε f future) ∨
          (LftDead Γ.toLftCtx b ∧
            CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future f))
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ.toLftCtx a) ∧
        CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future c
  | .shrLoan α c =>
      LftVar.Closed α ∧
        CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future c
  | _ => False

private theorem CurrentReservedRootM.backward
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {observer : Lifetime} {promise current future source target : Value}
    {futureLifetime : Option Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (ho : CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future target) :
    CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future source := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε source target _ =>
      CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future target →
        CurrentReservedRootM D Δ Γ G ε observer promise current futureLifetime future source)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h ho
  case refl =>
    intros; rename_i he ho
    subst he; exact ho
  case transRule =>
    intros; rename_i ih₀ ih₁ ho
    exact ih₀ (ih₁ ho)
  case literalValue =>
    intros; rename_i hs ht ho
    subst ht
    simp only [Literal.Val.toType, CurrentReservedRootM] at ho
  case resLoan =>
    intros; rename_i hs ht hα hβ hp hc hf _ ihf ho
    subst hs; subst ht
    obtain ⟨a, b, ha, hb, ho⟩ := ho
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
    refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
    rcases ho with ho | ⟨hd, ho⟩
    · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
        .trans hβ ho.2.2.1, hp.trans ho.2.2.2.1,
        .transRule hc ho.2.2.2.2.1, .transRule hf ho.2.2.2.2.2⟩
    · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  case resLoanActivate =>
    intros; rename_i hs ht _ _ _ ho
    subst hs; subst ht
    exact ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
      .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  case resLoanDeadRight =>
    intros; rename_i hs ht hd _ _ ho
    subst hs; subst ht
    obtain ⟨a, b, ha, hb, ho⟩ := ho
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
    rcases ho with ho | ho
    · exact (ho.1 hd).elim
    · exact ⟨LftVar.exists_monadLift_iff.mpr ho.1, ho.2⟩
  case mutLoan =>
    intros; rename_i hs ht hl _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.exists_monadLift_iff.mpr
      ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl), ih ho.2⟩
  case shrLoan =>
    intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.closed_monadLift _, ih ho.2⟩
  case mutLoanDeadLeft =>
    intros; rename_i hs ht hd _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  case shrLoanLeft =>
    intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.closed_monadLift _, ih ho⟩
  case mutLoanRight =>
    intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    rw [LLBCA.LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
    exact ih ho.2
  case shrLoanRight =>
    intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    exact ih ho.2
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple
    | adt | cons | consAdt | adtStruct | bot | fnPtr | ifThenElse | symbolicElim
    | symbolicSubtype =>
    intros; rename_i ho
    subst_vars
    simp only [CurrentReservedRootM] at ho
  case fnPtrPos => intros; subst_vars; simp only [CurrentReservedRootM] at *
  case fnPtrLink => intros; subst_vars; simp only [CurrentReservedRootM] at *
  case fnPtrNegKill => intros; subst_vars; simp only [CurrentReservedRootM] at *
  case fnPtrNegLocal => intros; subst_vars; simp only [CurrentReservedRootM] at *
  case covariant | contravariant | invariant => intros; trivial

private theorem CurrentReservedRootM.of_target
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α : Lifetime} {β : Option Lifetime} {p c f : Value}
    (hα : LftLive Γ.toLftCtx α) :
    CurrentReservedRootM D Δ Γ G ε α p c β f (.resLoan (some α) p c β f) :=
  ⟨some α, β, rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩⟩

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.live_reserved_current
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α β β' : Option Lifetime} {α' : Lifetime} {p c f p' c' f' : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan α p c β f) (.resLoan (some α') p' c' β' f'))
    (hα : LftLive Γ.toLftCtx α') (hβ : ¬ LftDead Γ.toLftCtx β) :
    LftGe Γ.toLftCtx α (some α') ∧ LftLe Γ.toLftCtx β β' ∧ Compat D p p' ∧
      SharedSubtypeMixed D Δ Γ G ε c c' ∧ SharedSubtypeMixed D Δ Γ G ε f f' := by
  have ho := CurrentReservedRootM.backward h (CurrentReservedRootM.of_target hα)
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
  rcases ho with ho | ⟨hd, -⟩
  · exact ho.2
  · exact (hβ hd).elim

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_not_live_resLoan
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {a' β' : Option LftVar} {τ τ' : Value} {a : Lifetime} {b : Option Lifetime}
    {p c f : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.resBorrow a' τ β' τ') (.resLoan (some a) p c b f))
    (ha : LftLive Γ.toLftCtx a) : False :=
  CurrentReservedRootM.backward h (CurrentReservedRootM.of_target ha)

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.live_reserved_mutLoan_dead
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {a : Lifetime} {β b : Option Lifetime} {child p c f : Value}
    (ha : LftLive Γ.toLftCtx a)
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan β child) (.resLoan (some a) p c b f)) :
    LftDead Γ.toLftCtx β :=
  LftVar.exists_monadLift_iff.mp
    (CurrentReservedRootM.backward h (CurrentReservedRootM.of_target ha)).1

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.live_reserved_source
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {source p c f : Value} {α : Lifetime} {β : Option Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G ε source (.resLoan (some α) p c β f))
    (hα : LftLive Γ.toLftCtx α) :
    (∃ (a : Option Lifetime) (p c : Value) (b : Option Lifetime) (f : Value),
        source = .resLoan a p c b f) ∨
      (∃ (a : Option Lifetime) (c : Value), source = .mutLoan a c) ∨
      (∃ (a : Option Lifetime) (c : Value), source = .shrLoan a c) := by
  have ho := CurrentReservedRootM.backward h (CurrentReservedRootM.of_target hα)
  cases source with
  | symbolic => exact ho.elim
  | ifThenElse s a b => exact ho.elim
  | resLoan a p c b f =>
      obtain ⟨a', b', rfl, rfl, -⟩ := ho
      exact .inl ⟨a', p, c, b', f, by simp only [LftVar.monadLift_eq_ofOpt]⟩
  | mutLoan a c =>
      obtain ⟨a', rfl, -⟩ := ho.1
      exact .inr (.inl ⟨a', c, by simp only [LftVar.monadLift_eq_ofOpt]⟩)
  | shrLoan a c =>
      obtain ⟨a', rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp ho.1
      exact .inr (.inr ⟨a', c, by simp only [LftVar.monadLift_eq_ofOpt]⟩)
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      exact ho.elim

/-- A reserved loan with a bound loan lifetime and the empty observer is only below a
    reserved loan observed by a live lifetime through its future. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.live_reserved_bound_future
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {a : Lifetime} {b : BoundLft} {β : Option Lifetime} {p₀ c₀ f₀ p c f : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan (some (.bound b)) p₀ c₀ none f₀)
      (.resLoan (some a) p c β f))
    (ha : LftLive Γ.toLftCtx a) :
    SharedSubtypeMixed D Δ Γ G ε f₀ (.resLoan (some a) p c β f) := by
  obtain ⟨a', -, ha', -⟩ := CurrentReservedRootM.backward h (CurrentReservedRootM.of_target ha)
  exact absurd ha'.symm LftVar.ofOpt_ne_some_bound

/-! ### The live initial loan -/

private def LiveInitialLoanM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (observer : Lifetime) (promise current future : Value) :
    Value → Prop
  | .resLoan α p c β f =>
      ∃ a b, α = LftVar.ofOpt a ∧ β = LftVar.ofOpt b ∧
        ((¬ LftDead Γ.toLftCtx a ∧ LftGe Γ.toLftCtx a (some observer) ∧ LftDead Γ.toLftCtx b ∧
            Compat D p promise ∧ SharedSubtypeMixed D Δ Γ G .circ c current ∧
            SharedSubtypeMixed D Δ Γ G .circ f future) ∨
          (LftDead Γ.toLftCtx b ∧ LiveInitialLoanM D Δ Γ G observer promise current future f))
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ.toLftCtx a) ∧
        LiveInitialLoanM D Δ Γ G observer promise current future c
  | .shrLoan α c => LftVar.Closed α ∧ LiveInitialLoanM D Δ Γ G observer promise current future c
  | _ => False

private theorem LiveInitialLoanM.backward
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current future source target : Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ source target)
    (ho : LiveInitialLoanM D Δ Γ G observer promise current future target) :
    LiveInitialLoanM D Δ Γ G observer promise current future source := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε source target _ => ε = .circ →
      LiveInitialLoanM D Δ Γ G observer promise current future target →
        LiveInitialLoanM D Δ Γ G observer promise current future source)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl ho
  case refl =>
    pn_circ_intros; rename_i he ho
    subst he; exact ho
  case transRule =>
    pn_circ_intros; rename_i ih₀ ih₁ ho
    exact ih₀ (ih₁ ho)
  case literalValue =>
    pn_circ_intros; rename_i hs ht ho
    subst ht
    simp only [Literal.Val.toType, LiveInitialLoanM] at ho
  case resLoan =>
    pn_circ_intros; rename_i hs ht hα hβ hp hc hf _ ihf ho
    subst hs; subst ht
    obtain ⟨a, b, ha, hb, ho⟩ := ho
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
    refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
    rcases ho with ho | ⟨hd, ho⟩
    · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
        ho.2.2.1.leDead hβ, hp.trans ho.2.2.2.1,
        .transRule hc ho.2.2.2.2.1, .transRule hf ho.2.2.2.2.2⟩
    · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  case resLoanActivate =>
    pn_circ_intros; rename_i hs ht _ _ _ ho
    subst hs; subst ht
    exact ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
      .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  case resLoanDeadRight =>
    pn_circ_intros; rename_i hs ht hd _ _ ho
    subst hs; subst ht
    obtain ⟨a, b, ha, hb, ho⟩ := ho
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
    obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
    rcases ho with ho | ho
    · exact (ho.1 hd).elim
    · exact ⟨LftVar.exists_monadLift_iff.mpr ho.1, ho.2⟩
  case mutLoan =>
    pn_circ_intros; rename_i hs ht hl _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.exists_monadLift_iff.mpr
      ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl), ih ho.2⟩
  case shrLoan =>
    pn_circ_intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.closed_monadLift _, ih ho.2⟩
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i hs ht hd _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  case shrLoanLeft =>
    pn_circ_intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    exact ⟨LftVar.closed_monadLift _, ih ho⟩
  case mutLoanRight =>
    pn_circ_intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    rw [LLBCA.LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
    exact ih ho.2
  case shrLoanRight =>
    pn_circ_intros; rename_i hs ht _ ih ho
    subst hs; subst ht
    exact ih ho.2
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple
    | adt | cons | consAdt | adtStruct | bot | fnPtr | ifThenElse | symbolicElim
    | symbolicSubtype =>
    intros; rename_i ho
    subst_vars
    simp only [LiveInitialLoanM] at ho
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case covariant | contravariant | invariant => intros; trivial

private theorem LiveInitialLoanM.extract
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current future source : Value}
    (h : LiveInitialLoanM D Δ Γ G observer promise current future source) :
    ∃ (α : Option Lifetime) (p c : Value) (β : Option Lifetime) (f : Value),
      InitialLoanPath Γ.toLftCtx source (.resLoan α p c β f) ∧
      LftGe Γ.toLftCtx α (some observer) ∧ LftDead Γ.toLftCtx β ∧ Compat D p promise ∧
      SharedSubtypeMixed D Δ Γ G .circ c current ∧ SharedSubtypeMixed D Δ Γ G .circ f future := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | resLoan α p c β f =>
      obtain ⟨a, b, rfl, rfl, h⟩ := h
      rcases h with h | ⟨hd, h⟩
      · exact ⟨a, p, c, b, f, .refl (by simp only [LftVar.monadLift_eq_ofOpt]), h.2⟩
      · obtain ⟨a', p', c', b', f', hp, hrest⟩ := LiveInitialLoanM.extract h
        exact ⟨a', p', c', b', f',
          .resLoan (α := a) (β := b) (p := p) (current := c)
            (by simp only [LftVar.monadLift_eq_ofOpt]) hd hp, hrest⟩
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      obtain ⟨a', p, c', b, f, hp, hrest⟩ := LiveInitialLoanM.extract h.2
      exact ⟨a', p, c', b, f,
        .mutLoan (α := a) (by simp only [LftVar.monadLift_eq_ofOpt]) hd hp, hrest⟩
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      obtain ⟨a', p, c', b, f, hp, hrest⟩ := LiveInitialLoanM.extract (source := c) h.2
      exact ⟨a', p, c', b, f,
        .shrLoan (α := a) (by simp only [LftVar.monadLift_eq_ofOpt]) hp, hrest⟩
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      exact h.elim
termination_by sizeOf source

private theorem LiveInitialLoanM.toSharedRec
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current future source : Value}
    (h : LiveInitialLoanM D Δ Γ G observer promise current future source)
    (hw : source.WellFormedL D Δ.toBC) :
    SharedSubtypeMixed D Δ Γ G .circ source
      (.resLoan (some observer) promise current none future) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | resLoan α p c β f =>
      obtain ⟨a, b, rfl, rfl, h⟩ := h
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hw ⊢
      rcases h with h | ⟨hd, h⟩
      · exact .resLoan (α' := some observer) (β' := none) rfl rfl h.2.1 (.deadLe h.2.2.1)
          h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      · exact .transRule ((InitialLoanPath.resLoan rfl hd (.refl rfl)).toSharedMixedRec hw)
          (LiveInitialLoanM.toSharedRec h (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2)
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      rw [← LftVar.monadLift_eq_ofOpt a] at hw ⊢
      exact .mutLoanDeadLeft rfl rfl hd
        (LiveInitialLoanM.toSharedRec h.2 (Value.WellFormedL.mutLoan_iff.mp hw))
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      rw [← LftVar.monadLift_eq_ofOpt a] at hw ⊢
      exact .shrLoanLeft rfl rfl
        (LiveInitialLoanM.toSharedRec (source := c) h.2 (Value.WellFormedL.shrLoan_iff.mp hw))
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      exact h.elim
termination_by sizeOf source

private theorem LiveInitialLoanM.of_target
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current future : Value}
    (hl : LftLive Γ.toLftCtx observer) :
    LiveInitialLoanM D Δ Γ G observer promise current future
      (.resLoan (some observer) promise current none future) :=
  ⟨some observer, none, rfl, rfl,
    .inl ⟨fun hd => hd.not_live hl, .refl rfl, .empty, .refl rfl, .refl rfl, .refl rfl⟩⟩

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_initial_projection
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current future source : Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ source
      (.resLoan (some observer) promise current none future))
    (hl : LftLive Γ.toLftCtx observer) :
    ∃ (α : Option Lifetime) (p c : Value) (β : Option Lifetime) (f : Value),
      InitialLoanPath Γ.toLftCtx source (.resLoan α p c β f) ∧
      LftGe Γ.toLftCtx α (some observer) ∧ LftDead Γ.toLftCtx β ∧ Compat D p promise ∧
      SharedSubtypeMixed D Δ Γ G .circ c current ∧ SharedSubtypeMixed D Δ Γ G .circ f future :=
  LiveInitialLoanM.extract (LiveInitialLoanM.backward h (LiveInitialLoanM.of_target hl))

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_initial_lensRec
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current future source : Value}
    (hw : source.WellFormedL D Δ.toBC) (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G .circ source
      (.resLoan (some observer) promise current none future)) :
    ∃ f, InitialLoanPath Γ.toLftCtx source f ∧ SharedSubtypeMixed D Δ Γ G .circ f future ∧
      ∀ f', SharedSubtypeMixed D Δ Γ G .circ f f' →
        SharedSubtypeMixed D Δ Γ G .circ source
          (.resLoan (some observer) promise current none f') := by
  obtain ⟨α, p, c, β, f, hp, hα, hβ, hpromise, hcurrent, hfuture⟩ :=
    h.resLoan_initial_projection hl
  exact ⟨f, hp.trans (.resLoan rfl hβ (.refl rfl)), hfuture,
    fun f' hf => .transRule (hp.toSharedMixedRec hw)
      (.resLoan (α' := some observer) (β' := none) rfl rfl hα (.deadLe hβ) hpromise
        hcurrent hf)⟩

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_initial_casesRec
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {α β : Option Lifetime} {p c f promise current future : Value}
    (hw : (Value.resLoan α p c β f).WellFormedL D Δ.toBC) (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G .circ (.resLoan α p c β f)
      (.resLoan (some observer) promise current none future)) :
    (LftDead Γ.toLftCtx β ∧ LftGe Γ.toLftCtx α (some observer) ∧ Compat D p promise ∧
      SharedSubtypeMixed D Δ Γ G .circ c current ∧ SharedSubtypeMixed D Δ Γ G .circ f future) ∨
    (LftDead Γ.toLftCtx β ∧
      SharedSubtypeMixed D Δ Γ G .circ f (.resLoan (some observer) promise current none future)) := by
  have ho := LiveInitialLoanM.backward h (LiveInitialLoanM.of_target hl)
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
  rcases ho with ho | ⟨hd, ho⟩
  · exact .inl ⟨ho.2.2.1, ho.2.1, ho.2.2.2⟩
  · exact .inr ⟨hd, ho.toSharedRec (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2⟩

end BorrowCheck.BC

end
