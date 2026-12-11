module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Environment
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.Tys.ValidLifetimes.of_getElem?
    {Γ : LftCtx} {τs : List BC.Ty} {i : Nat} {τ : BC.Ty}
    (hal : BC.Tys.ValidLifetimes Γ τs)
    (hget : τs[i]? = some τ) :
    τ.ValidLifetimes Γ := by
  exact hal τ (List.mem_of_getElem? hget)

/-- **Under `Env.ClosedCycles`, BC can never reach a cyclic mutable loan.**

    A cyclic mutable loan lies inside its own cyclic mutable borrow, and a
    cyclic mutable borrow's retained value is hidden from BC (`Value.toBC` maps
    it to a plain mutable borrow), so it can only be entered through a `cycle`
    projection. Any path that avoids `cycle` therefore cannot end on a cyclic
    mutable loan — which is what makes the hidden-cyclic alternative of the
    `ToBC` inversions refutable *here*, where the concrete-loan refutation
    (dead vs. live) fails because a cyclic loan's lifetime is optional. -/
theorem Env.ClosedCycles.cyclicMutLoan_absurd {Ω : Env} {π : Path}
    (hclosed : Env.ClosedCycles Ω) (hnc : PathElem.cycle ∉ π.projs)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) : False := by
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, _, hpos, hprefix⟩ := hclosed.1 hread
  exact hnc (hprefix.subset (by simp))

/-- The hidden-loan alternatives of the `ToBC` inversions, refuted together: a
    hidden concrete mutable loan by the dead/live clash on its current lifetime,
    a hidden *cyclic* one — whose lifetime is optional, so that clash is
    unavailable — by `Env.ClosedCycles`. -/
theorem hiddenLoan_absurd {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Ω : Env}
    {allowDead : Bool}
    {π : Path} {v : Value} {τ : BC.Ty}
    (hclosed : Env.ClosedCycles Ω)
    (hnc : PathElem.cycle ∉ π.projs) (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hal : Value.AllValidLifetimes Γ v)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) : False := by
  rcases h with hhid | hcyc
  · exact hhid.absurd hwf hal
  · obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, -⟩ := hcyc
    exact hclosed.cyclicMutLoan_absurd hnc hread

/-- The *three* hidden-loan alternatives of the `ToBC` inversions, refuted
    together at the empty subtyping index. A hidden **shared** loan is
    refuted outright: at `allowDead = false` `Value.WellFormed` justifies one
    only by an enclosing shared loan recorded in `Α`, and `Α = ∅` here. The
    deadness disjunct is unavailable in that mode, which is exactly the
    property it was introduced for — outside `Reorg-EndLifetimes` a hidden
    shared loan is only ever reachable *underneath* a visible one, so it is
    never reachable at an `Α = ∅` position. -/
theorem hidden_absurd_empty {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {τ : BC.Ty}
    (hclosed : Env.ClosedCycles Ω)
    (hnc : PathElem.cycle ∉ π.projs) (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ ∅) (hal : Value.AllValidLifetimes Γ v)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨ v.HiddenShrLoan τ) :
    False := by
  rcases h with hhid | hcyc | hshr
  · exact hiddenLoan_absurd hclosed hnc hread hwf hal (Or.inl hhid)
  · exact hiddenLoan_absurd hclosed hnc hread hwf hal (Or.inr hcyc)
  · obtain ⟨ℓ, α, w, rfl, -⟩ := hshr
    simp only [Value.WellFormed] at hwf
    rcases hwf.1 trivial with ⟨hmode, -⟩ | ⟨γ, hγ, -⟩
    · exact Bool.false_ne_true hmode
    · simp at hγ

private theorem reserved_mutBorrow_absurd {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {α : Option Lifetime} {p c : BC.Ty}
    (h : v.ReservedImage (.mutBorrow α p c))
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hlocal : v.ClosedCycles) : False := by
  cases v with
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
          | true => simp [Value.ReservedImage, Value.toBC] at h
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResLoan vis =>
      cases vis with
      | false => exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResBorrow => exact hlocal.cyclicResBorrow_elim
  | resBorrow res =>
      cases res with
      | false => exact ((hwf.2.2.2.1 rfl).not_live hal.2.1).elim
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | activatedResLoan | activatedResBorrow =>
      simp [Value.ReservedImage, Value.toBC] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | box | adt | variants | bot | ifThenElse | fnPtr =>
      simp [Value.ReservedImage] at h

private theorem BC.lifetimes_sub_foldl {τs : List BC.Ty} {τ : BC.Ty} (h : τ ∈ τs) :
    τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  have key : ∀ (l : List BC.Ty) (acc : Finset Lifetime),
      acc ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ∧
      ∀ τ ∈ l, τ.lifetimes ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro l
    induction l with
    | nil => exact fun acc => ⟨Finset.Subset.refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (acc ∪ x.lifetimes)
        refine ⟨fun a ha => h1 (Finset.mem_union_left _ ha), fun τ hτ => ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact fun a ha => h1 (Finset.mem_union_right _ ha)
        · exact h2 τ hτ
  exact (key τs ∅).2 τ h

/-- A BC access reaches a component of the accessed type. -/
theorem BC.Access.lifetimes_subset {Γ : LftCtx} {σ τ : BC.Ty} {P : BC.Projs}
    {k : BC.Capa} {Pi : BC.PathElems} (h : BC.Ty.PlaceProj Γ σ P k τ Pi) :
    τ.lifetimes ⊆ σ.lifetimes := by
  induction h with
  | base _ hτ _ =>
      subst hτ
      exact Finset.Subset.refl _
  | derefBox hv _ _ _ ih =>
      subst hv
      simpa only [BC.Ty.lifetimes] using ih
  | derefMutBorrow hv _ _ _ _ ih =>
      subst hv
      exact fun a ha => by simp [BC.Ty.lifetimes, ih ha]
  | derefShrBorrow hv _ _ _ _ ih =>
      subst hv
      exact fun a ha => by simp [BC.Ty.lifetimes, ih ha]
  | enterMutLoan hv _ _ _ _ ih =>
      subst hv
      exact fun a ha => by simp [BC.Ty.lifetimes, ih ha]
  | enterShrLoan hv _ _ _ _ ih =>
      subst hv
      exact fun a ha => by simp [BC.Ty.lifetimes, ih ha]
  | enterResLoan hv _ _ _ _ _ ih =>
      subst hv
      exact fun a ha => by simp [BC.Ty.lifetimes, ih ha]
  | fieldTuple hv hl _ _ _ ih =>
      subst hv
      exact fun a ha => by
        simp only [BC.Ty.lifetimes]
        exact BC.lifetimes_sub_foldl (List.mem_of_getElem? hl) (ih ha)
  | fieldCons hv hl _ _ _ ih =>
      subst hv
      exact fun a ha => by
        simp only [BC.Ty.lifetimes]
        exact BC.lifetimes_sub_foldl (List.mem_of_getElem? hl) (ih ha)

/-- A lifetime dead in `Γ` and not among `X` is dead in `Γ ∪ {X, ∅}`. -/
theorem BC.LftDead.extend_nil_of_not_mem {Γ : LftCtx} {X : List Lifetime}
    {α : Option Lifetime} (hd : BC.LftDead Γ α) (hX : ∀ a, α = some a → a ∉ X) :
    BC.LftDead (Γ.extend X []) α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hnot =>
      cases hdeq
      exact .dead rfl fun h => ((BC.LftCtx.extend_nil_live Γ X _).1 h).elim hnot (hX _ rfl)

private theorem BC.LftLiveNonempty.extend_nil {Γ : LftCtx} {X : List Lifetime}
    {α : Option Lifetime} (h : BC.LftLiveOpt Γ α) :
    BC.LftLiveOpt (Γ.extend X []) α := by
  cases α with
  | none => exact h.elim
  | some a => exact BC.LftCtx.live_extend_nil h

/-- A named binding resolved by `Env.findVarPos`. -/
theorem Env.named_mem_of_findVarPos {Ω : Env} {x : String} {i : Nat} {v : Value}
    (hf : Ω.findVarPos x = some i) (hl : Ω.lookup i = some v) :
    (BC.Binder.named x, v) ∈ Ω.bindings := by
  unfold Env.findVarPos at hf
  obtain ⟨hi, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
  have hget := Env.curFrame_bindings_getElem? hi
  rw [List.getElem?_eq_getElem hi] at hget
  unfold Env.lookup at hl
  rw [← hget] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  have hb : Ω.curFrame.bindings[i].1 = .named x := by simpa using hpred
  have hp : Ω.curFrame.bindings[i] = (BC.Binder.named x, v) := Prod.ext hb hl
  rw [← hp]
  exact Env.mem_bindings_of_mem_curFrame (List.getElem_mem hi)

/-- A lifetime dead in `Γ` and outside `X` is dead in a context whose live lifetimes are those
    of `Γ` and `X`. -/
private theorem BC.LftDead.of_liveIff {Γ Ξ : LftCtx} {X : List Lifetime}
    (hΞ : ∀ x, x ∈ Ξ.live ↔ x ∈ Γ.live ∨ x ∈ X) {α : Option Lifetime} (hd : BC.LftDead Γ α)
    (hX : ∀ a, α = some a → a ∉ X) : BC.LftDead Ξ α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hnot => cases hdeq; exact .dead rfl fun h => ((hΞ _).1 h).elim hnot (hX _ rfl)

/-- A nonempty lifetime live in `Γ` is live in a context whose live lifetimes are those of `Γ`
    and `X`. -/
private theorem BC.LftLiveNonempty.of_liveIff {Γ Ξ : LftCtx} {X : List Lifetime}
    (hΞ : ∀ x, x ∈ Ξ.live ↔ x ∈ Γ.live ∨ x ∈ X) {α : Option Lifetime}
    (h : BC.LftLiveOpt Γ α) : BC.LftLiveOpt Ξ α := by
  cases α with
  | none => exact h.elim
  | some a => exact (hΞ a).2 (Or.inl h)

/-- **BC `mut` access is matched by LLBCα place evaluation.**

    The only shape BC cannot see and LLBCα cannot cross with a `mut` capability
    is a *hidden* shared loan: `toBC`'s hidden-SL case erases the wrapper, so
    BC walks straight through, while `PlaceProj-Enter-SharedLoan` refuses `mut`
    whatever the loan's visibility. `Value.WellFormed` at the default mode
    excludes that shape at an `Α = ∅` position — a hidden shared loan then
    needs `∃ γ ∈ Α`, which forces an enclosing *visible* shared loan — and the
    recursion only ever reaches such positions, since it descends through
    borrows and boxes, never into a shared loan. -/
private theorem placeEval_toBC_mut {Δ : TyVarCtx} {Γ Ξ : LftCtx} {X : List Lifetime} {Ω : Env}
    {σ : BC.Ty} {P : BC.Projs} {k : BC.Capa}
    {τ : BC.Ty} {Pi : BC.PathElems}
    (hD : BC.DeclCtx.WellFormed D)
    (hclosed : Env.ClosedCycles Ω)
    (hΞ : ∀ x, x ∈ Ξ.live ↔ x ∈ Γ.live ∨ x ∈ X)
    (hacc : BC.Ty.PlaceProj Γ σ P k τ Pi) :
    k = .mut → (∀ a ∈ σ.lifetimes, a ∉ X) → ∀ (v : Value) (pre : Path),
      EnvRead Ω pre v → PathElem.cycle ∉ pre.projs →
      v.WellFormed D Δ Ξ ∅ → Value.AllValidLifetimes Ξ v →
      v.ClosedCycles → (v.toBC = σ) →
      ∃ v', PlaceEval Ξ Ω pre v P .mut v'
        ⟨pre.pos, pre.projs ++ BC.PathElems.toLLBCA Pi⟩ ∧ (v'.toBC = τ) ∧
        v.UnfoldedPath (BC.PathElems.toLLBCA Pi) ∧
        MutRead v (BC.PathElems.toLLBCA Pi) v' := by
  induction hacc with
  | base hP hτ hPi =>
      intro _ _ v pre _ _ _ _ _ hto
      subst hP
      subst hτ
      subst hPi
      exact ⟨v, by simpa using
        PlaceEval.base (Ω := Ω) (π := pre) rfl rfl, hto, .nil rfl,
        .base rfl rfl⟩
  | derefBox hv hP hPi _ ih =>
      intro hk hnh v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_box_inv hwf.fnPtrShaped hto with ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) v_inner (pre ++ [PathElem.deref])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.derefBox rfl rfl (.base rfl rfl)))
            (by simpa using hnc) hwf hal
            (hlocal.read_without_cycle (.derefBox rfl rfl (.base rfl rfl)) (by simp)) hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe, hto',
          .step rfl rfl (by simp) hup, .derefBox rfl rfl hrd⟩
      · rcases hhidden with hh | hh | hh | hr
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (hr.not_plain hwf hal trivial).elim
  | derefMutBorrow hv hP hPi _ _ ih =>
      intro hk hnh v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv (α := some _) hwf.fnPtrShaped hto with
        ⟨ℓ, α₀, τ_p₀, v_cur, rfl, hto_cur⟩ | ⟨τ_p_0, τ_c_0, v?, rfl⟩ | ⟨ℓ, Α_c, τ_p_0, τ_c_0, v_c, rfl⟩ | hhidden
      · obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) v_cur (pre ++ [PathElem.deref])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            (by simpa using hwf.2.2.2.1) hal.2.2.2.2
            (hlocal.read_without_cycle (.derefMutBorrow rfl rfl (.base rfl rfl)) (by simp)) hto_cur
        refine ⟨v', ?_, hto', .step rfl rfl (by simp) hup,
          .derefMutBorrow rfl rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
            (v := .mutBorrow ℓ α₀ _ τ_p₀ _ v_cur)
            rfl rfl (Or.inl rfl) hpe
      · have hnone := hwf.deadMutBorrow_lifetime_eq_none hal
        simp at hnone
      · /- A cyclic mutable borrow is a *dead* borrow, so it is refuted exactly
           like a dead mutable borrow: its lifetime is dead by well-formedness
           and live by `Value.AllValidLifetimes`. -/
        exact (hwf.2.1.not_live (BC.LftValid_some.mp hal.1)).elim
      · rcases hhidden with ⟨_, _, _, _, rfl⟩ | hh | hh | hh | hr
        · /- A pinned mutable borrow's current view is dead by well-formedness. -/
          exact (hwf.2.2.2.2.2.2.not_live (BC.LftValid_some.mp hal.2.1)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (reserved_mutBorrow_absurd hr hwf hal hlocal).elim
  | derefShrBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterMutLoan hv hdead hP hPi _ ih =>
      intro hk hnh v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hwf.fnPtrShaped hto with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨ℓ, Α_c, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α', v_inner, rfl, hα, hto_inner⟩ | hhidden
      · rw [BC.LftVar.monadLift_eq_some_free] at hα
        subst hα
        exact ((BC.LftDead.of_liveIff hΞ hdead fun b hb => by
          cases hb
          exact hnh _ (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
          |>.not_live hal.2.1).elim
      · /- A *visible* cyclic mutable loan cannot be refuted by the dead/live
           clash — its lifetime is optional — but `Env.ClosedCycles` puts it
           inside its own cyclic mutable borrow, which BC cannot enter. -/
        exact (hclosed.cyclicMutLoan_absurd hnc hread).elim
      · rw [BC.LftVar.monadLift_eq_some_free] at hα
        subst hα
        exact ((BC.LftDead.of_liveIff hΞ hdead fun b hb => by
          cases hb
          exact hnh _ (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
          |>.not_live hal.2.1).elim
      · rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
        subst hα
        obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) v_inner (pre ++ [PathElem.loan])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            hwf hal.2 (hlocal.read_without_cycle (.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp)) hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.enterFakeMutLoan (Ω := Ω) (π := pre) rfl hpe,
          hto', .step rfl rfl (by simp) hup, .fakeMutLoan rfl rfl hrd⟩
      · rcases hhidden with hh | hh | hh | hr
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · have hl := toBC_allLive (hwf.weak hD) hal hto
          rcases hr.outer_cases hwf hal with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨β, f, he⟩ | ⟨_, _, _, he⟩
          · cases he
          · cases he
          · injection he with ha hf
            rw [BC.Ty.ValidLifetimes_mutLoan] at hl
            cases hdead with
            | emptyDead hdeq => cases hdeq; cases ha
            | dead hdeq hnot =>
                cases hdeq
                have hdX := BC.LftDead.of_liveIff hΞ (BC.LftDead.dead (Γ := Γ) rfl hnot)
                  fun b hb => by
                    cases hb
                    exact hnh _ (by
                      simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
                exact (BC.LftDead.not_live hdX (by simpa using hl.1)).elim
          · cases he
  | enterShrLoan _ hkne _ _ _ _ =>
      intro hk
      exact absurd hk hkne
  | enterResLoan hv hlive hcap hP hPi hi ih =>
      intro hk hnh v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      apply Value.toBC_cases hto
      case resLoanReserved =>
        intro ℓ α₀ α p current vis β₀ β f ts he ht
        subst v
        injection ht with _ _ hc _ _
        subst hc
        obtain ⟨v', hpe, hto', hup, hrd⟩ := ih hk (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) current (pre ++ [PathElem.loan])
          (hread.append (.resLoan rfl rfl (.base rfl rfl)))
          (by simpa using hnc) (by simpa using hwf.2.2.2.1) hal.2.2.2.2.1
          (hlocal.read_without_cycle (.resLoan rfl rfl (.base rfl rfl)) (by simp)) rfl
        refine ⟨v', ?_, hto', .step rfl rfl (by simp) hup, .resLoan rfl rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.enterReservedLoan (Ω := Ω) (π := pre) rfl (.inl rfl) hpe
      case activatedResLoan =>
        intros; rename_i he ht
        subst v
        injection ht with ha
        subst_free
        exact (BC.LftDead.iff_not_liveNonempty.mp hwf.1 (BC.LftLiveNonempty.of_liveIff hΞ hlive)).elim
      case mutLoanHidden =>
        intros; rename_i he ht
        subst v
        exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
        intros; rename_i he ht
        subst v
        exact (hclosed.cyclicMutLoan_absurd hnc hread).elim
      case cyclicResLoanHidden =>
        intros; rename_i he ht
        subst v
        exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      case shrLoanHidden =>
        intros; rename_i he hinner ht
        exact (hidden_absurd_empty hclosed hnc hread hwf hal
          (.inr (.inr ⟨_, _, _, he, hinner⟩))).elim
      case litUntagged | litHidden =>
        intros; rename_i he ht
        simp only [reduceCtorEq] at ht
      case fnPtr =>
        intros; rename_i he ht
        subst v
        exact (Value.WellFormed.visibleFnPtr_foreign_absurd hwf (by rw [← ht]; rfl)).elim
      case var | tuple | mutLoanVisible | mutBorrow | adt | variants | cons | deadMutBorrow
        | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
        | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanVisible
        | resBorrowReserved | resBorrowMutable
        | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow | box | bot
        | litVisible | ifThenElseTrue | ifThenElseFalse =>
        intros
        simp only [reduceCtorEq] at *
      case resLoanHidden =>
        intros
        subst_vars
        exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      intro hk hnh v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_tuple_inv hwf.fnPtrShaped hto with ⟨vs, rfl, hlen, htos⟩ | hhidden
      · obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk (fun a ha => hnh a (by
              simp only [BC.Ty.lifetimes]
              exact BC.lifetimes_sub_foldl (List.mem_of_getElem? hlookup) ha))
            vs[component] (pre ++ [PathElem.field component])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
            (by simpa using hnc)
            (Values.WellFormed.get hwf component hiVs)
            (Values.AllValidLifetimes.get hal component hiVs)
            (hlocal.read_without_cycle (.fieldTuple rfl (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl))
              (by simp [Value.childAt, List.getElem?_eq_getElem hiVs]))
            htoComponent
        refine ⟨v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (by simp) hup,
          .fieldTuple rfl (List.getElem?_eq_getElem hiVs) rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldTuple (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · rcases hhidden with hh | hh | hh | hr
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (hr.not_plain hwf hal trivial).elim

  | @fieldCons _ target _ _ _ _ _ component _ _ _ _ _
      hv hlookup hP hPi _ ih =>
      intro hk hnh v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_cons_inv hwf.fnPtrShaped hto with ⟨αs?, vs, ηs, ζ, φ, rfl, hlen, htos⟩ | hhidden
      · have hnone : αs? = none := by
          obtain ⟨Td, hd, hshape, _⟩ := hwf
          exact hshape.mp rfl
        subst αs?
        have hvs := hwf.adt_values
        have halvs := hal.2
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk (fun a ha => hnh a (by
              simp only [BC.Ty.lifetimes]
              exact BC.lifetimes_sub_foldl (List.mem_of_getElem? hlookup) ha))
            vs[component] (pre ++ [PathElem.field component])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
            (by simpa using hnc)
            (Values.WellFormed.get hvs component hiVs)
            (Values.AllValidLifetimes.get halvs component hiVs)
            (hlocal.read_without_cycle (.fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl))
              (by simp [Value.childAt, List.getElem?_eq_getElem hiVs]))
            htoComponent
        refine ⟨v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (fun hv _ => by
              injection hv with _ hn hc _ _ _ _ _ _
              subst hn
              subst hc
              exact rfl) hup,
          .fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldAdt (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · rcases hhidden with hh | hh | hh | hr
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (hr.not_plain hwf hal trivial).elim

/-- The lifetimes of the BC view of a named binding are not hidden (`hidden_wf`). -/
theorem Env.HiddenWf.not_mem_named {Γ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {x : String} {v : Value} (hmem : (BC.Binder.named x, v) ∈ Ω.bindings) :
    ∀ a ∈ v.toBC.lifetimes, a ∉ Ω.hidden := by
  intro a ha hh
  have h := hhw.2.2.1 x v hmem
  have : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
  rw [h] at this
  exact Finset.notMem_empty a this

/-- **A BC `mut` environment access is matched by an LLBCα place evaluation.**
    The LLBCα side holds in `Γ ∪ {hidden(Ω), ∅}`; `hidden_wf` keeps the lifetimes BC sees out of
    `hidden(Ω)`, so BC's dead loans are dead there too. -/
theorem access_toBC_mut_supported {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Ty} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      (v.toBC = τ) ∧ Value.AllValidLifetimes (Γ.extend Ω.hidden []) v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes (Γ.extend Ω.hidden []) v_bind :=
        Value.AllValidLifetimes.hctx_iff.mp <| hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hwell : v_bind.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hnh : ∀ a ∈ v_bind.toBC.lifetimes, a ∉ Ω.hidden :=
        hhw.not_mem_named (Env.named_mem_of_findVarPos hf_l hl_l)
      have hto := hto_eq
      subst hto
      obtain ⟨v, hpe, hto_v, hup, hread⟩ :=
        placeEval_toBC_mut hwf.declsWf hclosed (Env.hctx_live_mem_iff _ _) hacc rfl hnh v_bind
          ⟨i_l, []⟩ (EnvRead.base hl_l (.base rfl rfl)) (by simp)
          hwell (Value.AllValidLifetimes.hctx_iff.mpr hal) (hclosed.root hl_l) rfl
      refine ⟨v, i_l, .base hf_l hl_l (by simpa using (hpe.changeCtx_of_ne_deref
          (Γ' := Env.hctx Γ Ω) (fun _ h => by cases h))),
        hto_v, Value.AllValidLifetimes.read hal hread.toRead, ?_, ?_⟩
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hup
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hread

/-- The original exact mutable-access guarantee, without exposing its
    additional proof-only relocation certificate. -/
theorem access_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Ty} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      (v.toBC = τ) ∧ Value.AllValidLifetimes (Γ.extend Ω.hidden []) v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ := by
  obtain ⟨v, i, hp, ht, hl, hu, hm⟩ := access_toBC_mut_supported hwf hhw hclosed hbc
  exact ⟨v, i, hp, ht, hl, hu⟩

/-- `access_toBC_mut` under a prefix of held intermediate values. -/
theorem access_toBC_mut_held_supported {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {held : List Value} {p : BC.Place} {τ : BC.Ty}
    {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω))
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      (v.toBC = τ) ∧
      Value.AllValidLifetimes (Γ.extend (Env.consAnonList held Ω).hidden []) v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes (Γ.extend (Env.consAnonList held Ω).hidden []) v_bind :=
        Value.AllValidLifetimes.hctx_iff.mp <| hpr2 ▸ hwf.allLive pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hwell : v_bind.WellFormed D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ :=
        hpr2 ▸ hwf.bindingsWf pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hnh : ∀ a ∈ v_bind.toBC.lifetimes, a ∉ (Env.consAnonList held Ω).hidden :=
        hhw.not_mem_named (mem_consAnonList_of_mem (Env.named_mem_of_findVarPos hf_l hl_l))
      have hto := hto_eq
      subst hto
      obtain ⟨v, hpe, hto_v, hup, hread⟩ :=
        placeEval_toBC_mut hwf.declsWf hclosed (Env.hctx_live_mem_iff _ _) hacc rfl hnh v_bind
          ⟨i_l, []⟩ (EnvRead.base hl_l (.base rfl rfl)) (by simp)
          hwell (Value.AllValidLifetimes.hctx_iff.mpr hal) (hclosed.root hl_l) rfl
      have hpe' := hpe.changeCtx_of_ne_deref (Γ' := Env.hctx Γ Ω)
        (fun _ h => by cases h)
      refine ⟨v, i_l, .base hf_l hl_l (by simpa using hpe'),
        hto_v, Value.AllValidLifetimes.read hal hread.toRead, ?_, ?_⟩
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hup
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hread

theorem access_toBC_mut_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {held : List Value} {p : BC.Place} {τ : BC.Ty}
    {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω))
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      (v.toBC = τ) ∧
      Value.AllValidLifetimes (Γ.extend (Env.consAnonList held Ω).hidden []) v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ := by
  obtain ⟨v, i, hp, ht, hl, hu, hm⟩ := access_toBC_mut_held_supported hwf hhw hclosed hbc
  exact ⟨v, i, hp, ht, hl, hu⟩

theorem bcAccess_allLive {Γ : LftCtx} {σ τ : BC.Ty}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Ty.PlaceProj Γ σ P k τ Pi)
    (hal : σ.ValidLifetimes Γ) :
    τ.ValidLifetimes Γ := by
  induction h with
  | base hP hτ hPi =>
      subst hP; subst hτ; subst hPi
      exact hal
  | derefBox hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_box] at hal
      exact ih hal
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hal
      exact ih hal.2.2
  | derefShrBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_shrBorrow] at hal
      exact ih hal.2
  | enterMutLoan hv hdead hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_mutLoan] at hal
      exact ih hal.2
  | enterShrLoan hv hk hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_shrLoan] at hal
      exact ih hal.2
  | enterResLoan hv hl hk hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_resLoan] at hal
      exact ih hal.2.2.2.1
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_tuple] at hal
      exact ih (BC.Tys.ValidLifetimes.of_getElem? hal hlookup)
  | fieldCons hv hlookup hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Ty.ValidLifetimes_cons] at hal
      exact ih (BC.Tys.ValidLifetimes.of_getElem? hal hlookup)

theorem access_toBC_allLive {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {k : BC.Capa} {τ : BC.Ty} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hbc : BC.Env.PlaceProj Γ Ω.toBC p k τ ⟨i_r, Pi⟩) :
    τ.ValidLifetimes Γ := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ :=
        Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes (Γ.extend Ω.hidden []) v_bind :=
        Value.AllValidLifetimes.hctx_iff.mp <| hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hwell : v_bind.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hnh : ∀ a ∈ v_bind.toBC.lifetimes, a ∉ Ω.hidden :=
        hhw.not_mem_named (Env.named_mem_of_findVarPos hf_l hl_l)
      have hto := hto_eq
      subst hto
      have hσ := toBC_allLive (hwell.weak hwf.declsWf) hal rfl
      refine bcAccess_allLive hacc ?_
      unfold BC.Ty.ValidLifetimes at hσ ⊢
      rw [BC.Ty.allLifetimes_iff_lifetimes (by simp [BC.LftVar.toFree?]) (fun _ => trivial)] at hσ ⊢
      intro a ha
      have hlive : a ∈ (Γ.extend Ω.hidden []).live := by
        simpa [BC.LftVar.toFree?, BC.LftLive] using hσ a ha
      simpa [BC.LftVar.toFree?, BC.LftLive] using
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hlive).resolve_right (hnh a ha)

/-- The value a BC environment access reaches avoids the hidden lifetimes: it is part of the BC
    view of a named binding (`hidden_wf`). -/
theorem BC.EnvAccess.not_mem_hidden {Γ : LftCtx} {Ω : Env} {held : List Value}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hbc : BC.Env.PlaceProj Γ Ω.toBC p k τ π) :
    ∀ a ∈ τ.lifetimes, a ∉ (Env.consAnonList held Ω).hidden := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      have hnh : ∀ a ∈ v_bind.toBC.lifetimes, a ∉ (Env.consAnonList held Ω).hidden :=
        hhw.not_mem_named (mem_consAnonList_of_mem (Env.named_mem_of_findVarPos hf_l hl_l))
      subst hto_eq
      exact fun a ha => hnh a (BC.Access.lifetimes_subset hacc ha)

/-- A held value whose BC view is valid in `Γ` avoids the hidden lifetimes, which are unknown to
    `Γ` (`hidden_wf`). -/
theorem Env.HiddenWf.held_toBC_of_valid {Γ : LftCtx} {Ω : Env} {v : Value}
    (hhw : Env.HiddenWf Γ Ω) (hval : ∀ a ∈ v.toBC.lifetimes, a ∈ Γ.lifetimes) :
    Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅ := by
  ext a
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hh ha
  have hm : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes := Finset.mem_inter.mpr ⟨hh, hval a ha⟩
  rw [hhw.2.1] at hm
  exact Finset.notMem_empty a hm

end BorrowCheck.LLBCA

end
