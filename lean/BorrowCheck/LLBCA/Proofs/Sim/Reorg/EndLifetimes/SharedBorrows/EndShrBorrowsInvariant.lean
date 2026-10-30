module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.DeadLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA

structure Value.EndHardShrResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Ξ : BC.LftCtx)
    (source : Value) (allowDead : Bool := false) : Prop where
  wellFormed :
    (source.endHardShrBorrows Ξ).WellFormed D Δ Γ Α allowDead
  /-- The BC step back is stated at the empty index: every rule it uses either
      keeps the index or, at a visible shared loan, *grows* it, and
      `BC.Subtype.of_empty_alpha` lifts an `∅` derivation to any index. -/
  subtypeBack :
    BC.Subtype D Δ.toBC Γ ∅
      (source.endHardShrBorrows Ξ).toBC source.toBC
  shared :
    Value.SharedTransform D Δ Γ source
      (source.endHardShrBorrows Ξ)

private theorem Values.endHardShrBorrows_eq_map
    (Ξ : BC.LftCtx) (vs : List Value) :
    Values.endHardShrBorrows Ξ vs =
      vs.map (Value.endHardShrBorrows Ξ) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem Values.WellFormed.of_get {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed D Δ Γ Α vs[i] allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

theorem Value.Frozen.endHardShrBorrows_eq
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx} {v : Value}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α))
    (hfrozen : v.Frozen Γ) :
    v.endHardShrBorrows Ξ = v := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      v.Frozen Γ → v.endHardShrBorrows Ξ = v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hfrozen
        cases v with
        | lit annotation literal => rfl
        | fnPtr => rfl
        | ifThenElse s b child τ_i_0 τ =>
            simp only [Value.endHardShrBorrows]
            rw [ih (by simp_all; omega) hfrozen.1]
        | resBorrow | cyclicResBorrow => rfl
        | ghost current ηs =>
            simp only [Value.endHardShrBorrows]
            rw [ih (v := current) (by simp_all; omega) hfrozen]
        | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
            simp only [Value.endHardShrBorrows]
            rw [ih (by simp_all; omega) hfrozen.2.2.2.2.1]
        | activatedResLoan α p c β f current
        | activatedResBorrow α p β f current
        | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
            simp only [Value.endHardShrBorrows]
            rw [ih (by simp_all; omega) hfrozen.2.2.1]
        | var name inner =>
            change inner.Frozen Γ at hfrozen
            simp only [Value.endHardShrBorrows]
            congr 1
            apply ih ?_ hfrozen
            have hbound :
                sizeOf inner + 1 ≤ sizeOf (Value.var name inner) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            congr 1
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                vs.map (Value.endHardShrBorrows Ξ) = vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hfrozen hsize
                  rfl
              | cons v vs ihTail =>
                  intro hfrozen hsize
                  simp only [List.map_cons, List.cons.injEq]
                  exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                    ihTail hfrozen.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hfrozen hsize
        | mutLoan => rfl
        | cyclicMutLoan => rfl
        | mutBorrow _ _ _ _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.2.2
        | cyclicMutBorrow _ _ _ _ _ _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.2.2.2
        | deadMutBorrow _ _ _ _ _ => rfl
        | virtualMutLoan _ _ inner _ _ =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.1
        | fakeMutLoan _ inner
        | shrLoan _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2
        | shrBorrow _ α₀ _ _ _ =>
            have hnot : BC.LftLive Ξ α₀ := by
              by_contra hmem
              exact (hdead α₀ hmem).not_live (Γ.frozenLive hfrozen.1)
            simp [Value.endHardShrBorrows, hnot]
        | deadShrBorrow _ _ _ => rfl
        | box inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen
        | bot inner τ =>
            cases inner with
            | none => rfl
            | some inner =>
                change inner.Frozen Γ at hfrozen
                simp only [Value.endHardShrBorrows]
                congr 2
                apply ih ?_ hfrozen
                have hbound :
                    sizeOf inner + 1 ≤
                      sizeOf (Value.bot (some inner) τ) := by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec]
                  omega
                omega
        | adt T n? cons αs τs vs =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            congr 1
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                vs.map (Value.endHardShrBorrows Ξ) = vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hfrozen hsize
                  rfl
              | cons v vs ihTail =>
                  intro hfrozen hsize
                  simp only [List.map_cons, List.cons.injEq]
                  exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                    ihTail hfrozen.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hfrozen.1
              (by simp at hsize ⊢; omega)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

private theorem Values.AllValidLifetimes.of_get {Γ : BC.LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

/-- Ending hard shared borrows preserves validity. -/
theorem Value.AllValidLifetimes.endHardShrBorrows
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    {v : Value}
    (hvalid : v.AllValidLifetimes Γ) :
    (v.endHardShrBorrows Ξ).AllValidLifetimes Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        exact ⟨ih (sizeOf child) (by simp at hsize ⊢; omega) hvalid.1 rfl, hvalid.2⟩
    | resBorrow | cyclicResBorrow => exact hvalid
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.2.2.1 rfl,
          hvalid.2.2.2.2.2⟩
    | ghost current ηs =>
        exact ih (sizeOf current) (by simp at hsize ⊢; omega) (v := current) hvalid rfl
    | activatedResLoan α p c β f current | activatedResBorrow α p β f current =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.2.1 rfl,
          hvalid.2.2.2.2⟩
    | lit =>
        trivial
    | fnPtr => exact hvalid
    | var name inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | tuple vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        exact Values.AllValidLifetimes.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega)
              (Values.AllValidLifetimes.get hvalid i hiSource) rfl)
    | mutLoan =>
        exact hvalid
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2 rfl⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => exact hvalid
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact hvalid
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1,
          hvalid.2.2.2.2.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2.2.2 rfl⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | fakeMutLoan α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrLoan vis ℓ α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · simpa [Value.endHardShrBorrows, hmem] using
            (show (Value.deadShrBorrow none τ₀ τ).AllValidLifetimes Γ
              from ⟨trivial, hvalid.2.1, hvalid.2.2.2⟩)
        · simpa [Value.endHardShrBorrows, hmem] using hvalid
    | deadShrBorrow α τ₀ τ => exact hvalid
    | box inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | bot inner τ =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ih (v := inner) (sizeOf inner) (by
              simp at hsize ⊢
              omega) hvalid rfl
    | adt T n? cons αs τs vs ηs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        have hfields : Values.AllValidLifetimes Γ
            (vs.map (Value.endHardShrBorrows Ξ)) :=
          Values.AllValidLifetimes.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hiSource
                simp at hsize
                omega)
                (Value.AllValidLifetimes.read (Γ := LftCtx.ofBC Γ) hvalid
                  (.fieldAdt rfl (List.getElem?_eq_getElem hiSource)
                  rfl (.base rfl rfl))) rfl)
        cases αs with
        | none => exact ⟨hfields, hvalid.2⟩
        | some lfts => exact ⟨hvalid.1, hvalid.2.1, hfields, hvalid.2.2.2⟩


private theorem Read.sizeOf_le {v c : Value} {P : PathElems} (h : Read v P c) :
    sizeOf c ≤ sizeOf v := by
  induction P generalizing v with
  | nil =>
      have hc := h.det (.base rfl rfl)
      subst hc
      exact le_refl _
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      exact (ih hr).trans (Value.sizeOf_childAt hw).le

/-- **Ending hard shared borrows keeps forgettability** (LLBCα-native), in the plain contexts
    `ext(Γ₁)` above `Γ₀` that forgettability derivations from `ext(Γ₀)` visit. Every node keeps
    its rule; at a (reserved) mutable borrow the chain gains a first step from the new image of
    the content to the old one (`hstep`, given for every subvalue), and the hidden lifetimes are
    unchanged. -/
theorem ForgettableU.endHardShrBorrows {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) (hΓ : ∃ Γ₁, Γ = .ext Γ₁ ∧ BC.Ctx.Le Γ₀ Γ₁)
    (hstep : ∀ {P : PathElems} {c : Value}, Read v P c → ∀ Γ₂ : BC.LftCtx, BC.Ctx.Le Γ₀ Γ₂ →
      BC.ExtSubtype D Δ.toBC (.ext Γ₂) ∅ .regular (c.endHardShrBorrows Ξ).toBC c.toBC) :
    ForgettableU D Δ Γ μ Α Y U inside (v.endHardShrBorrows Ξ) := by
  revert hΓ hstep
  apply ForgettableU.rec (t := h)
    (motive := fun Γ μ Α Y U inside v _ =>
      (∃ Γ₁, Γ = .ext Γ₁ ∧ BC.Ctx.Le Γ₀ Γ₁) →
      (∀ {P : PathElems} {c : Value}, Read v P c → ∀ Γ₂ : BC.LftCtx, BC.Ctx.Le Γ₀ Γ₂ →
        BC.ExtSubtype D Δ.toBC (.ext Γ₂) ∅ .regular (c.endHardShrBorrows Ξ).toBC c.toBC) →
      ForgettableU D Δ Γ μ Α Y U inside (v.endHardShrBorrows Ξ))
  case fnPtr =>
    intros
    rename_i hv _ _
    subst hv
    exact .fnPtr rfl
  case ifThenElse =>
    intros
    rename_i hv _ hbc ih hΓ hst
    subst hv
    exact .ifThenElse rfl (ih hΓ (fun hr => hst (.ifThenElse rfl rfl hr))) hbc
  case lit =>
    intros
    rename_i hv _ _
    subst hv
    exact .lit rfl
  case var =>
    intros
    rename_i hv htv _ _
    subst hv
    exact .var rfl htv
  case tuple =>
    intros
    rename_i Γ μ Α Y U inside v vs Ys Us hv hlenY hsum hfund hlenU hsumU hUs _ ih hΓ hst
    subst hv
    simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
    refine .tuple rfl (by simp [hlenY]) hsum (fun i hi hi' => ?_) (by simp [hlenU]) hsumU hUs
      (fun i hi hi' hi'' => ?_)
    · have hv : i < vs.length := by simpa using hi
      simpa only [List.getElem_map, Value.endHardShrBorrows_hiddenOf] using hfund i hv hi'
    · have hv : i < vs.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hv hi' hi'' hΓ
        (fun hr => hst (.fieldTuple rfl (List.getElem?_eq_getElem hv) rfl hr))
  case mutBorrow =>
    intros
    rename_i Γ _ _ _ _ _ _ _ _ β _ _ _ hv hY hcs hch _ _ ih hΓ hst
    subst hv
    obtain ⟨Γ₁, rfl, hle⟩ := hΓ
    refine .mutBorrow rfl hY hcs ?_ (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) (ih ⟨Γ₁, rfl, hle⟩ (fun hr => hst (.derefMutBorrow rfl rfl hr)))
    refine Chain.cons ?_ hch
    rw [BC.ExtLftCtx.kill_ext]
    exact hst (.derefMutBorrow rfl rfl (.base rfl rfl)) _ (hle.trans (BC.Ctx.Le.kill_self Γ₁ β))
  case deadMutBorrow =>
    intros
    rename_i hv hnf _ _
    subst hv
    exact .deadMutBorrow rfl hnf
  case mutLoan =>
    intros
    rename_i hv hbc _ _
    subst hv
    exact .mutLoan rfl hbc
  case cyclicMutLoan =>
    intros
    rename_i hv hbc _ _
    subst hv
    exact .cyclicMutLoan rfl hbc
  case cyclicMutBorrow =>
    intros
    rename_i hv hY hcs hch _ ih hΓ hst
    subst hv
    refine .cyclicMutBorrow rfl hY hcs hch ?_
    rw [Value.endHardShrBorrows_hiddenOf]
    exact ih hΓ (fun hr => hst (.cyclicMutBorrow rfl rfl hr))
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih hΓ hst
    subst hv
    exact .virtualMutLoan rfl hbc (ih hΓ (fun hr => hst (.virtualMutLoan rfl rfl hr)))
  case fakeMutLoan =>
    intros
    rename_i hv hor _ ih hΓ hst
    subst hv
    exact .fakeMutLoan rfl hor (ih hΓ (fun hr => hst (.fakeMutLoan rfl rfl hr)))
  case shrLoan =>
    intros
    rename_i hv hguard _ ih hΓ hst
    subst hv
    exact .shrLoan rfl hguard (ih hΓ (fun hr => hst (.shrLoan rfl rfl hr)))
  case shrBorrow =>
    intros
    rename_i hv _ _
    subst hv
    simp only [Value.endHardShrBorrows]
    split
    · exact .deadShrBorrow rfl
    · exact .shrBorrow rfl
  case deadShrBorrow =>
    intros
    rename_i hv _ _
    subst hv
    exact .deadShrBorrow rfl
  case resLoan =>
    intros
    rename_i Γ _ _ _ _ _ _ _ _ _ _ _ α _ _ _ _ _ hv hY hcs hch _ _ hbc ih hΓ hst
    subst hv
    obtain ⟨Γ₁, rfl, hle⟩ := hΓ
    refine .resLoan rfl hY hcs ?_ (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) (ih ⟨Γ₁, rfl, hle⟩ (fun hr => hst (.resLoan rfl rfl hr))) hbc
    refine Chain.cons ?_ hch
    rw [BC.ExtLftCtx.kill_ext]
    exact hst (.resLoan rfl rfl (.base rfl rfl)) _ (hle.trans (BC.Ctx.Le.kill_self Γ₁ α))
  case resBorrow =>
    intros
    rename_i hv hbcT hbcF _ _
    subst hv
    exact .resBorrow rfl hbcT hbcF
  case activatedResLoan =>
    intros
    rename_i hv hnf hbc _ ih hΓ hst
    subst hv
    exact .activatedResLoan rfl hnf hbc (ih hΓ (fun hr => hst (.activatedResLoan rfl rfl hr)))
  case ghost =>
    intros
    rename_i hv _ ih hΓ hst
    subst hv
    exact .ghost rfl (ih hΓ (fun hr => hst (.ghost rfl rfl hr)))
  case activatedResBorrow =>
    intros
    rename_i hv hbc _ ih hΓ hst
    subst hv
    exact .activatedResBorrow rfl hbc (ih hΓ (fun hr => hst (.activatedResBorrow rfl rfl hr)))
  case cyclicResLoan =>
    intros
    rename_i hv hbc _ _
    subst hv
    exact .cyclicResLoan rfl hbc
  case cyclicResBorrow =>
    intros
    rename_i hv hbc _ _
    subst hv
    exact .cyclicResBorrow rfl hbc
  case box =>
    intros
    rename_i hv _ ih hΓ hst
    subst hv
    exact .box rfl (ih hΓ (fun hr => hst (.derefBox rfl rfl hr)))
  case adt =>
    intros
    rename_i Γ μ Α Y U inside v T T_d n cons αs? τs vs ηs γs Γ' Ys Us hv hd hshape hlenτ hn
      hlenvs hfold hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs _ ih hΓ hst
    subst hv hΓ'
    obtain ⟨Γ₁, rfl, hle⟩ := hΓ
    have hext : ∃ Γ₂, ((BC.ExtLftCtx.ext Γ₁).extendC (BC.LftOptConstraint.leEach μ ηs ∪
        BC.LftOptConstraint.leEach μ γs)).withConsumed
        (if cons = true then ((BC.ExtLftCtx.ext Γ₁).extendC
          (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).consumed
          else ∅) = .ext Γ₂ ∧ BC.Ctx.Le Γ₀ Γ₂ := by
      refine ⟨((BC.ExtLftCtx.ext Γ₁).extendC (BC.LftOptConstraint.leEach μ ηs ∪
        BC.LftOptConstraint.leEach μ γs)).ctx, ?_,
        hle.trans (BC.ExtLftCtx.ctxLe_extendC (.ext Γ₁) _)⟩
      cases cons with
      | true =>
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
          BC.ExtLftCtx.ext]
      | false =>
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
          BC.ExtLftCtx.ext]
    simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
    refine .adt rfl hd hshape hlenτ hn (by simpa using hlenvs) hfold hnil hγ hγcs rfl
      (by simp [hlenY])
      (by simp [hlenU]) (fun hc => ?_) (fun hc k hk hk' => ?_) hUs (fun k hk hk' hk'' => ?_)
    · obtain ⟨h₁, h₂, h₃⟩ := hconsY hc
      refine ⟨h₁, h₂, fun k hk hk' => ?_⟩
      have hv : k < vs.length := by simpa using hk
      simpa only [List.getElem_map, Value.endHardShrBorrows_hiddenOf] using h₃ k hv hk'
    · have hv : k < vs.length := by simpa using hk
      simpa only [List.getElem_map, Value.endHardShrBorrows_hiddenOf] using hnconsY hc k hv hk'
    · have hv : k < vs.length := by simpa using hk
      simpa only [List.getElem_map] using ih k hv hk' hk'' hext
        (fun hr => hst (.fieldAdt rfl (List.getElem?_eq_getElem hv) rfl hr))
  case bot =>
    intros
    rename_i v_inner _ hv _ _
    subst hv
    cases v_inner with
    | none => exact .bot rfl
    | some c => exact .bot rfl

/-- `ForgettableU.endHardShrBorrows` at `U = Y`. -/
theorem Forgettable.endHardShrBorrows {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) (hΓ : ∃ Γ₁, Γ = .ext Γ₁ ∧ BC.Ctx.Le Γ₀ Γ₁)
    (hstep : ∀ {P : PathElems} {c : Value}, Read v P c → ∀ Γ₂ : BC.LftCtx, BC.Ctx.Le Γ₀ Γ₂ →
      BC.ExtSubtype D Δ.toBC (.ext Γ₂) ∅ .regular (c.endHardShrBorrows Ξ).toBC c.toBC) :
    Forgettable D Δ Γ μ Α Y inside (v.endHardShrBorrows Ξ) :=
  ForgettableU.endHardShrBorrows h hΓ hstep

/-- The shared borrows of a well-formed value ended by `Value.endHardShrBorrows Ξ` have their
    current lifetimes dead, in any context weakening `Γ`. -/
theorem Value.WellFormed.endHardShr_dead {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {Ξ : BC.LftCtx} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) {Γ' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ.toLftCtx Γ') :
    ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ' : BC.Value}, Read v P (.shrBorrow ℓ α₀ τ₀ α τ') → ¬ BC.LftLive Ξ α₀ →
        BC.LftDead Γ' α :=
  fun hr hl => hle.lftDead (.leDead (hdead _ hl) (hwf.read_at hr hD).2.1)

theorem Value.endHardShrBorrows_result {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed)
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) :
    ∀ {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      v.WellFormed D Δ Γ Α allowDead → ∀ {Γv : BC.LftCtx}, v.AllValidLifetimes Γv →
      Value.EndHardShrResult D Δ Γ Α Ξ v allowDead := by
  intro Α allowDead v hwf Γv hval
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α allowDead with
  | h n ih =>
    have hstepOf : ∀ {w : Value} {Αw : BC.LftSet} {ad : Bool}, sizeOf w < n →
        w.WellFormed D Δ Γ Αw ad → w.AllValidLifetimes Γv →
        ∀ {P : PathElems} {c : Value}, Read w P c → ∀ Γ₂ : BC.LftCtx, BC.Ctx.Le Γ Γ₂ →
          BC.ExtSubtype D Δ.toBC (.ext Γ₂) ∅ .regular (c.endHardShrBorrows Ξ).toBC c.toBC := by
      intro w Αw ad hlt hw hv P c hr Γ₂ hle
      have hc := ih (sizeOf c) (lt_of_le_of_lt (Read.sizeOf_le hr) hlt) (hw.read_at hr)
        (hv.read hr) rfl
      exact BC.ExtSubtype.mono_ext hD hle (hc.wellFormed.weak hD).toBCWF hc.subtypeBack.toExt
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        have hc := ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 hval.1 rfl
        have ht : (Value.ifThenElse s b (child.endHardShrBorrows Ξ) τ_i_0 τ).WellFormed
            D Δ Γ Α allowDead :=
          ⟨hc.wellFormed, hwf.2.1, hc.shared.compatType hD hwf.2.2.1, hwf.2.2.2⟩
        refine ⟨ht, ?_, hc.shared.ifThenElse hD s b τ_i_0 τ hwf.to_allowDead ht.to_allowDead⟩
        cases b with
        | false =>
            simpa only [Value.endHardShrBorrows, Value.toBC, Bool.false_eq_true, if_false] using
              BC.SubtypeM.ifThenElse rfl rfl (.refl rfl) hc.subtypeBack
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC, if_true] using
              BC.SubtypeM.ifThenElse rfl rfl hc.subtypeBack (.refl rfl)
    | resBorrow | cyclicResBorrow =>
        exact ⟨hwf, .refl rfl, Value.SharedTransform.refl hwf.to_allowDead⟩
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hval.2.2.2.2.1 rfl
        have htarget :
            (Value.resLoan res ℓ α₀ α p (current.endHardShrBorrows Ξ) vis β₀ β f ts).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hrest⟩ := hwf
          refine ⟨ha, hb, hab, hcurrent.wellFormed, hcurrent.shared.compatType hD hcp,
            hpf, hs, ?_, hrest⟩
          intro hv
          obtain ⟨hd, ht, hf⟩ := hh hv
          have hf' : Forgettable₀ D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some α₀) Α) true
              (current.endHardShrBorrows Ξ) :=
            (hf.endHardShrBorrows ⟨Γ, rfl, BC.Ctx.Le.refl _⟩
              (hstepOf (by simp at hsize ⊢; omega) hc hval.2.2.2.2.1)).of_hiddenOf_eq
              (Value.endHardShrBorrows_hiddenOf _ _)
          exact ⟨hd, HasType.endHardShrBorrows hD (hc.weak hD)
            (hc.endHardShr_dead hD hdead (BC.Ctx.Le.refl _)) ht, hf'⟩
        refine ⟨htarget, ?_, hcurrent.shared.reservedShell
          (.loan res ℓ α₀ α p vis β₀ β f ts) hD hwf.to_allowDead htarget.to_allowDead⟩
        cases res with
        | false =>
            cases vis with
            | false => exact .refl (by simp only [Value.endHardShrBorrows, Value.toBC])
            | true => exact .refl (by simp only [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.SubtypeM.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
                (hcurrent.subtypeBack.mono_alpha (Finset.empty_subset _)) (.refl rfl)
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hval.2.2.2.1 rfl
        have hforget : Forgettable₀ D Δ (.ext Γ) Α_c true (current.endHardShrBorrows Ξ) :=
          (hwf.2.2.2.2.1.endHardShrBorrows ⟨Γ, rfl, BC.Ctx.Le.refl _⟩
            (hstepOf (by simp at hsize ⊢; omega) hwf.2.2.2.1 hval.2.2.2.1)).of_hiddenOf_eq
            (Value.endHardShrBorrows_hiddenOf _ _)
        have htarget :
            (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, hwf.2.2.1, hcurrent.wellFormed, hforget, hwf.2.2.2.2.2⟩
        refine ⟨htarget, ?_, hcurrent.shared.reservedShell
          (.cyclicLoan vis ℓ Α_c β₀ β f ts) hD hwf.to_allowDead htarget.to_allowDead⟩
        cases vis with
        | false | true => exact .refl (by simp only [Value.endHardShrBorrows, Value.toBC])
    | activatedResLoan α p c β f current ηs =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.1 hval.2.2.1 rfl
        have htarget :
            (Value.activatedResLoan α p c β f (current.endHardShrBorrows Ξ) ηs).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, hcurrent.wellFormed,
            HasType.endHardShrBorrows hD (hwf.2.2.1.weak hD)
              (hwf.2.2.1.endHardShr_dead hD hdead (BC.Ctx.Le.refl _)) hwf.2.2.2⟩
        exact ⟨htarget, .refl (by simp only [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.reservedShell (.activatedLoan α p c β f ηs) hD
            hwf.to_allowDead htarget.to_allowDead⟩
    | ghost current ηs =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega) (v := current) hwf hval rfl
        have htarget :
            (Value.ghost (current.endHardShrBorrows Ξ) ηs).WellFormed D Δ Γ Α allowDead :=
          hcurrent.wellFormed
        exact ⟨htarget, by simpa only [Value.endHardShrBorrows, Value.toBC] using
            hcurrent.subtypeBack,
          hcurrent.shared.ghost hD hwf.to_allowDead htarget.to_allowDead⟩
    | activatedResBorrow α p β f current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.1 hval.2.2.1 rfl
        have htarget :
            (Value.activatedResBorrow α p β f (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hcurrent.wellFormed,
            HasType.endHardShrBorrows hD (hwf.2.1.weak hD)
              (hwf.2.1.endHardShr_dead hD hdead (BC.Ctx.Le.refl _)) hwf.2.2⟩
        exact ⟨htarget, .refl (by simp only [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.reservedShell (.activatedBorrow α p β f) hD
            hwf.to_allowDead htarget.to_allowDead⟩
    | lit annotation lv =>
        exact ⟨trivial, .refl rfl,
          Value.SharedTransform.refl (Α := Α) (v := .lit annotation lv) trivial⟩
    | fnPtr f τs τ_fn τ_fn_0 =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl (Α := Α) (v := .fnPtr f τs τ_fn τ_fn_0) hwf.to_allowDead⟩
    | var name inner =>
        have hwrapWf : (Value.var name inner).WellFormed D Δ Γ Α allowDead := hwf
        obtain ⟨_, _, _, _, hfrozen, _⟩ := hwf
        have heq :=
          Value.Frozen.endHardShrBorrows_eq (Γ := Γ.hiddenAsFrozen)
            (fun α h => match hdead α h with | .mem hm => .mem hm) hfrozen
        change inner.endHardShrBorrows Ξ = inner at heq
        have hwhole :
            (Value.var name inner).endHardShrBorrows Ξ =
              .var name inner := by
          simp only [Value.endHardShrBorrows, heq]
        refine ⟨?_, ?_, ?_⟩
        · rw [hwhole]
          exact hwrapWf
        · rw [hwhole]
          exact .refl rfl
        · rw [hwhole]
          exact Value.SharedTransform.refl hwrapWf.to_allowDead
    | tuple vs =>
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.WellFormed.get hwf i hi)
              (Values.AllValidLifetimes.get hval i hi) rfl
        have htargetWf :
            Values.WellFormed D Δ Γ Α
              (vs.map (Value.endHardShrBorrows Ξ)) allowDead :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        exact {
          wellFormed := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map,
              Value.WellFormed] using htargetWf
          subtypeBack := by
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .tuple rfl rfl (by simp) (fun i hi => by
              have hiSource : i < vs.length := by
                simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).subtypeBack)
          shared := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using
              Value.SharedTransform.tuples
                (vs := vs)
                (vs' := vs.map (Value.endHardShrBorrows Ξ))
                hD (by simp)
                (fun i hi => by
                  simpa only [List.getElem_map] using
                    (hresults i hi).shared)
                (Values.WellFormed.to_allowDead hwf)
                (Values.WellFormed.to_allowDead htargetWf)
        }
    | mutLoan vis ℓ α₀ α τ_f τs =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 hval.2.2.2.2.2.2 rfl
        have htype :=
          HasType.endHardShrBorrows hD (hwf.2.2.2.1.weak hD)
            (hwf.2.2.2.1.endHardShr_dead hD hdead (BC.Ctx.Le.refl _)) hwf.2.2.1
        have htargetWf :
            (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, htype, hcurrent.wellFormed, hwf.2.2.2.2⟩
        exact ⟨htargetWf,
          .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
          Value.SharedTransform.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
            hwf.to_allowDead htargetWf.to_allowDead hcurrent.shared.segLive⟩
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 hval.2.2.2.2 rfl
        have hcompat :=
          hcurrent.shared.compatType hD hwf.2.1
        have htargetWf :
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hcompat, hwf.2.2.1, hcurrent.wellFormed, hwf.2.2.2.2⟩
        exact ⟨htargetWf, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.SubtypeM.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hcurrent.subtypeBack.mono_alpha (Finset.empty_subset _)),
          hcurrent.shared.mutBorrow hD ℓ α₀ α τ_p_0 τ_p
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) hwf.1 hval.2.2.1 rfl
        have htyped' :
            HasType D Δ (Γ.kill (some α₀)) Α
              (inner.endHardShrBorrows Ξ) τ_f :=
          HasType.endHardShrBorrows hD (hwf.1.weak hD)
            (hwf.1.endHardShr_dead hD hdead (by
              rw [LftCtx.kill_toLftCtx]
              exact BC.Ctx.Le.kill_self Γ.toLftCtx _))
            hwf.2.2.1
        have hforget :
            Forgettable₀ D Δ (.ext Γ) Α true
              (inner.endHardShrBorrows Ξ) :=
          (hwf.2.2.2.2.1.endHardShrBorrows ⟨Γ, rfl, BC.Ctx.Le.refl _⟩
            (hstepOf (by simp at hsize ⊢; omega) hwf.1 hval.2.2.1)).of_hiddenOf_eq
            (Value.endHardShrBorrows_hiddenOf _ _)
        have htargetWf :
            (Value.virtualMutLoan α₀ α
              (inner.endHardShrBorrows Ξ) τ_f τs).WellFormed
                D Δ Γ Α allowDead :=
          ⟨hinner.wellFormed, hwf.2.1, htyped',
            hwf.2.2.2.1, hforget,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        exact ⟨htargetWf,
          .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
          hinner.shared.virtualMutLoan α₀ α τ_f τs
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf hval.2 rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.SubtypeM.mutLoan rfl rfl (.refl rfl)
              hinner.subtypeBack,
          hinner.shared.fakeMutLoan hD α hwf.to_allowDead
            hinner.wellFormed.to_allowDead⟩
    | shrLoan vis ℓ α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf.2 hval.2 rfl
        have htargetWf :
            (Value.shrLoan vis ℓ α
              (inner.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hinner.wellFormed⟩
        refine ⟨htargetWf, ?_,
          hinner.shared.shrLoan hD vis ℓ α hwf.to_allowDead
            htargetWf.to_allowDead⟩
        /- `Value.toBC` does not reduce at a shared loan until `vis` is a
           literal, and at `vis = false` there is no BC node at all. -/
        cases vis with
        | false =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              hinner.subtypeBack
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.SubtypeM.shrLoan rfl rfl (.refl rfl)
                hinner.subtypeBack.of_empty_alpha
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · have hfixed := hdead α₀ hmem
          have hcurrent : BC.LftDead Γ α :=
            .leDead hfixed hwf.2.1
          have htargetWf :
              (Value.deadShrBorrow none τ₀ τ).WellFormed D Δ Γ Α allowDead :=
            ⟨hwf.1.shrBorrow_reanchor (.deadLe hfixed) (.deadLe .empty), .empty, hwf.2.2.2,
              hwf.2.2.1⟩
          exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using htargetWf,
            by
              simp only [Value.endHardShrBorrows, hmem, not_false_eq_true, ↓reduceIte,
                Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hcurrent) (.refl rfl),
            by
              simpa [Value.endHardShrBorrows, hmem] using
                Value.SharedTransform.killShrBorrow
                  hD hfixed hwf.to_allowDead htargetWf.to_allowDead⟩
        · exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using hwf,
            by
              simp only [Value.endHardShrBorrows, hmem, not_true_eq_false, ↓reduceIte]
              exact .refl rfl,
            by simpa [Value.endHardShrBorrows, hmem] using
              Value.SharedTransform.refl hwf.to_allowDead⟩
    | deadShrBorrow α τ₀ τ =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | box inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf hval rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.SubtypeM.box rfl rfl hinner.subtypeBack,
          hinner.shared.box hD hwf.to_allowDead
            hinner.wellFormed.to_allowDead⟩
    | bot inner τ =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.1 hval rfl
            have hcompat :=
              hinner.shared.compatType hD hwf.2.1
            have hforget :
                Forgettable₀ D Δ (.ext Γ) Α false
                  (inner.endHardShrBorrows Ξ) :=
              (hwf.1.endHardShrBorrows ⟨Γ, rfl, BC.Ctx.Le.refl _⟩
                (hstepOf (by simp at hsize ⊢; omega) hwf.2.2.1 hval)).of_hiddenOf_eq
                (Value.endHardShrBorrows_hiddenOf _ _)
            have htargetWf :
                (Value.bot
                  (some (inner.endHardShrBorrows Ξ)) τ).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hforget, hcompat, hinner.wellFormed, hwf.2.2.2⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.bot τ hwf.to_allowDead
                htargetWf.to_allowDead⟩
    | adt T n? cons αs τs vs ηs =>
        have hvsAdt : Values.AllValidLifetimes Γv vs := by
          cases αs with
          | none => exact hval.1
          | some _ => exact hval.2.2.1
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) (Values.WellFormed.get hwf.2.1 i hi)
              (Values.AllValidLifetimes.get hvsAdt i hi) rfl
        have hfieldsWf :
            Values.WellFormed D Δ Γ Α
              (vs.map (Value.endHardShrBorrows Ξ)) allowDead :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        have htargetWf :
            (Value.adt T n? cons αs τs
              (vs.map (Value.endHardShrBorrows Ξ)) ηs).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ,
            hnnlt, hηs, hctor⟩, hfw, hwfa⟩ := hwf
          simp only [Value.WellFormed]
          refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hηs, ?_⟩,
            hfieldsWf, hwfa⟩
          · intro τf hτf
            obtain ⟨hlenvs, hcompat, htyped⟩ := hctor τf hτf
            refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
              fun hconsFalse => ⟨(htyped hconsFalse).1, (htyped hconsFalse).2.1,
                fun k hk hk' => ?_⟩⟩
            · have hkSource : k < vs.length := by simpa using hk
              have hset :
                  (vs.map (Value.endHardShrBorrows Ξ))[k]'hk =
                    vs[k].endHardShrBorrows Ξ := by
                simp only [List.getElem_map]
              rw [hset]
              exact (hresults k hkSource).shared.compatType hD
                (hcompat k hkSource hk')
            · have hkSource : k < vs.length := by simpa using hk
              have hsub_v :=
                (htyped hconsFalse).2.2 k hkSource hk'
              have hset :
                  (vs.map (Value.endHardShrBorrows Ξ))[k]'hk =
                    vs[k].endHardShrBorrows Ξ := by
                simp only [List.getElem_map]
              rw [hset]
              have hkw := Values.WellFormed.get hfw k hkSource
              exact HasType.endHardShrBorrows hD (hkw.weak hD)
                (hkw.endHardShr_dead hD hdead (BC.Ctx.Le.refl _)) hsub_v
        refine {
          wellFormed := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using htargetWf
          subtypeBack := ?_
          shared := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using
              Value.SharedTransform.adts
                (vs := vs)
                (vs' := vs.map (Value.endHardShrBorrows Ξ))
                hD (by simp)
                (fun i hi => by
                  simpa only [List.getElem_map] using
                    (hresults i hi).shared)
                hwf.to_allowDead htargetWf.to_allowDead
        }
        /- Folded conversion ignores fields; constructor conversion transports them. -/
        cases cons with
        | false =>
            cases αs with
            | none => exact .refl (by simp [Value.endHardShrBorrows, Value.toBC])
            | some lfts => exact .refl (by simp [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .cons rfl rfl rfl (fun _ _ => .refl rfl)
              (by simp)
              (fun k hk => by
                have hkSource : k < vs.length := by simpa using hk
                simpa only [List.getElem_map] using
                  (hresults k hkSource).subtypeBack)

end BorrowCheck.LLBCA

end
