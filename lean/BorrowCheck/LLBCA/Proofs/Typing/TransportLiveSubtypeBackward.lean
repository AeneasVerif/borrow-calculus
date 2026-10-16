/- Exact materialization with independent lifetime-validity support and an
   immutable-anchor potential for pending reserved futures. The no-hard and
   same-context interfaces below are specializations of the general core. -/
module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenValidity
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
noncomputable def Value.liveTransportWork : Value → Nat
  | .lit none lv => 1 + sizeOf lv
  | .lit (some (s, vis)) lv => (if vis then 2 else 1) + sizeOf s + sizeOf lv
  | .ifThenElse s b v _ τ => 1 + sizeOf s + sizeOf b + v.liveTransportWork + sizeOf τ
  | .var name v => 1 + sizeOf name + v.liveTransportWork
  | .tuple vs => 2 + Values.liveTransportWork vs + vs.length
  | .mutLoan _ _ α₀ α f ts => 1 + sizeOf α₀ + sizeOf α + bcValueWork f + bcListWork ts
  | .mutBorrow _ α₀ α _ p v => 1 + sizeOf α₀ + sizeOf α + sizeOf p + v.liveTransportWork
  | .deadMutBorrow α _ p _ c => 1 + sizeOf α + sizeOf p + sizeOf c
  | .cyclicMutLoan _ _ _ α f ts => 1 + sizeOf α + bcValueWork f + bcListWork ts
  | .cyclicMutBorrow _ _ β _ p _ c v => 1 + sizeOf β + sizeOf p + sizeOf c + v.liveTransportWork
  | .virtualMutLoan α₀ α v f ts =>
      1 + sizeOf α₀ + sizeOf α + v.liveTransportWork + bcValueWork f + bcListWork ts + ts.length
  | .fakeMutLoan α v | .shrLoan _ _ α v => 1 + sizeOf α + v.liveTransportWork
  | .shrBorrow _ α₀ τ₀ α τ => 1 + sizeOf α₀ + sizeOf τ₀ + sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ => 1 + sizeOf α + sizeOf τ
  /- A settled (`res = false`) loan's current is never transported again, so it
     does not count: settling may enlarge it (see `resLoanLeft`). -/
  | .resLoan res _ α₀ α p v _ β₀ β f ts =>
      (if res then 2 + v.liveTransportWork else 1) + sizeOf α₀ + sizeOf α + sizeOf β₀ +
        sizeOf β + bcValueWork p + bcValueWork f + bcListWork ts
  | .resBorrow res _ α₀ α p ts β₀ β _ f =>
      (if res then 2 else 1) + sizeOf α₀ + sizeOf α + sizeOf β₀ + sizeOf β +
        bcValueWork p + bcListWork ts + bcValueWork f
  | .activatedResLoan α p c β f v =>
      2 + sizeOf α + sizeOf p + sizeOf c + bcValueWork (.mutLoan β f) + v.liveTransportWork
  | .activatedResBorrow α p β f v =>
      2 + sizeOf α + bcValueWork (.mutBorrow β f p) + v.liveTransportWork
  | .cyclicResLoan _ _ _ β₀ β f ts v =>
      1 + sizeOf β₀ + sizeOf β + bcValueWork f + bcListWork ts + v.liveTransportWork
  | .cyclicResBorrow _ _ β₀ β _ f p ts =>
      1 + sizeOf β₀ + sizeOf β + bcValueWork f + bcValueWork p + bcListWork ts
  | .box v => 1 + v.liveTransportWork
  | .adt T n _ αs ts vs =>
      3 + sizeOf T + sizeOf n + sizeOf αs + bcListWork ts + Values.liveTransportWork vs + vs.length
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) τ => 1 + v.liveTransportWork + sizeOf τ
  | .fnPtr _ τs τ_fn _ => 1 + bcListWork τs + bcValueWork τ_fn

noncomputable def Values.liveTransportWork : List Value → Nat
  | [] => 0
  | v :: vs => v.liveTransportWork + Values.liveTransportWork vs
end

mutual
/-- Number of pending (`res = true`) reserved loans. The outer component of the
    lexicographic transport measure: Subtype-ReservedLoan-Left transports the
    current value to an intermediate whose BC work is not bounded by the
    source's, but it consumes one pending reservation. -/
def Value.resTrueCount : Value → Nat
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ => v.resTrueCount
  | .tuple vs | .adt _ _ _ _ _ vs => Values.resTrueCount vs
  | .resLoan res _ _ _ _ v _ _ _ _ _ => (if res then 1 else 0) + v.resTrueCount

def Values.resTrueCount : List Value → Nat
  | [] => 0
  | v :: vs => v.resTrueCount + Values.resTrueCount vs
end

@[simp] private theorem Values.resTrueCount_append_one (vs : List Value) (v : Value) :
    Values.resTrueCount (vs ++ [v]) = Values.resTrueCount vs + v.resTrueCount := by
  induction vs with
  | nil => simp [Values.resTrueCount]
  | cons head tail ih => simp only [List.cons_append, Values.resTrueCount, ih, Nat.add_assoc]

@[simp] private theorem Values.liveTransportWork_append_one (vs : List Value) (v : Value) :
    Values.liveTransportWork (vs ++ [v]) = Values.liveTransportWork vs + v.liveTransportWork := by
  induction vs with
  | nil => simp [Values.liveTransportWork]
  | cons head tail ih => simp only [List.cons_append, Values.liveTransportWork, ih, Nat.add_assoc]


/-- A filter bounded by a dead lifetime retargets to `∅`: all its members are dead. -/
private theorem alphaRetarget_filterLe_dead {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} (hd : BC.LftDead Γ μ) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ μ Α) ∅ :=
  fun _ hβ => Or.inl (hd.leDead (BC.LftSet.le_of_mem_filterLe hβ))

private theorem subtypeSequence.append_one {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
  hseq.snoc hsub

private theorem exists_freshLoanOutside (Λ : Finset LoanId) :
    ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat),
      k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        simp at hk
    | cons x xs ih =>
        intro k hk
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

private theorem Values.resTrueCount_get_le (vs : List Value) (i : Nat)
    (hi : i < vs.length) :
    vs[i].resTrueCount ≤ Values.resTrueCount vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Values.resTrueCount]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.resTrueCount]
          have hi' : i < vs.length := by simpa using hi
          have := ih i hi'
          omega

private theorem Values.liveTransportWork_get_le (vs : List Value) (i : Nat)
    (hi : i < vs.length) :
    vs[i].liveTransportWork ≤ Values.liveTransportWork vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Values.liveTransportWork]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.liveTransportWork]
          have hi' : i < vs.length := by simpa using hi
          exact Nat.le_trans (ih i hi') (Nat.le_add_left _ _)

private theorem bcListWork_le_tuple (τs : List BC.Value) :
    bcListWork τs ≤ bcValueWork (.tuple τs) := by
  induction τs with
  | nil =>
      simp [bcListWork, bcValueWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork,
        BC.Value.tuple.sizeOf_spec, List.cons.sizeOf_spec] at ih ⊢
      omega

/-- A sharper bound than `bcListWork_le_tuple`, without the tuple wrapper's
    constant: it is needed for the ADT cases, whose `liveTransportWork` already
    charges the type-argument lists. -/
private theorem bcListWork_le_sizeOf (τs : List BC.Value) :
    bcListWork τs ≤ 4 * sizeOf τs := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork, List.cons.sizeOf_spec] at ih ⊢
      omega

private theorem Values.WellFormed.append_one {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value} {v : Value}
    (hvs : Values.WellFormed D Δ Γ Α vs allowDead)
    (hv : v.WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α (vs ++ [v]) allowDead := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

private theorem Values.NoHardPending.append_one {Alpha : Finset Lifetime}
    {vs : List Value} {v : Value}
    (hvs : Values.NoHardPending Alpha vs)
    (hv : v.NoHardPending Alpha) :
    Values.NoHardPending Alpha (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

private theorem tupleLoanSet_mono {vs ws : List Value}
    (hmem : ∀ v, v ∈ vs → v ∈ ws) :
    (Value.tuple vs).loanSet ⊆ (Value.tuple ws).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet_tuple, List.mem_toFinset] at hℓ ⊢
  induction vs with
  | nil => simp [Values.loans] at hℓ
  | cons v vs ih =>
      simp only [Values.loans, List.mem_append] at hℓ
      cases hℓ with
      | inl hv =>
          exact Values.loans_of_mem (hmem v (by simp)) hv
      | inr hvs =>
          exact ih (fun w hw => hmem w (by simp [hw])) hvs

private theorem loanSet_get_subset_tuple (vs : List Value)
    (i : Nat) (hi : i < vs.length) :
    vs[i].loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_getElem?_eq_some
    (List.getElem?_eq_getElem hi) hℓ


private theorem Literal.singleton_inv {lv : Literal} {lit : BC.Literal.Val}
    (h : lv.toBC = .val lit) : lv = ⟨true, lit⟩ := by
  cases lv with
  | mk transparent actual =>
      cases transparent with
      | false =>
          cases actual with
          | bool | u32 | i32 => simp [Literal.toBC, BC.Literal.Val.ty] at h
      | true =>
          simp only [Literal.toBC, BC.Literal.Ty.val.injEq] at h
          subst actual
          rfl

private theorem Literal.materialize_tf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {lv : Literal} {l : BC.Literal.Ty}
    (h : BC.SubtypeTF D Δ.toBC Γ Α (.lit lv.toBC) (.lit l)) :
    ∃ lv', Subtype D Δ Γ Α Λ (.lit none lv) (.lit none lv') ∧
      lv'.toBC = l ∧ sizeOf lv' = sizeOf lv := by
  cases h with
  | refl he => exact ⟨lv, .refl rfl, BC.Value.lit.inj he, rfl⟩
  | literalValue hs ht =>
      rename_i actual
      obtain rfl := Literal.singleton_inv (BC.Value.lit.inj hs)
      exact ⟨⟨false, actual⟩, .literalValue rfl rfl, (BC.Value.lit.inj ht).symm, rfl⟩
  | symbolicElim hs | symbolicSubtype hs | symbolicLeft hs | ifThenElse hs
  | mutBorrow hs | shrBorrow hs | mutLoan hs | shrLoan hs | resLoan hs | resBorrow hs
  | resLoanLeft hs | resBorrowLeft hs | shrLoanSubsumed hs | box hs | tuple hs
  | mutLoanDeadLeft hs | shrLoanDeadLeft hs | adt hs | cons hs | consAdt hs
  | adtStruct hs | adtStructAdt hs | fnPtr hs => cases hs
  | bot hs ht | mutLoanRight hs ht | mutLoanSame hs ht | shrLoanRight hs ht => cases ht
  | resLoanRight ht | resBorrowRight ht => cases ht

/-- **Guided erasure (GL), in the form the reserved-loan transport consumes.**
    A content relaxation `τ ≤_F σ` factors through an *erasure* `e` of `τ`: `e`
    drops the shared loans of `τ` subsumed at `F` (unfolding ADTs where the
    derivation does), so `e ≤_∅ σ`, and `e` mentions no lifetime `τ` does not. -/
private theorem BC.Subtype.guidedErase {Δ : BC.TyVarCtx} {Γ : LftCtx} {F : BC.LftSet}
    {τ σ : BC.Value} (hD : D.WellFormed) (hw : τ.WellFormedL D Δ) (hl₀ : τ.LCv [])
    (hl₁ : σ.LCv []) (h : BC.Subtype D Δ Γ F τ σ) :
    ∃ e, BC.Subtype D Δ Γ F τ e ∧ BC.Subtype D Δ Γ ∅ e σ ∧
      ∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ' :=
  _root_.BorrowCheck.BC.Subtype.guidedEraseRec hD hw hl₀ hl₁ h

/-- The filter of an index below a lifetime holds free lifetimes only, which
    sanitizing fixes. -/
private theorem filterLe_image_sanitize (Γ : LftCtx) (μ : Option BC.LftVar) (A : BC.LftSet) :
    (BC.LftSet.filterLe Γ μ A).image (BC.LftVar.sanitize []) = BC.LftSet.filterLe Γ μ A := by
  cases μ with
  | none => simp [BC.LftSet.filterLe]
  | some α =>
      simp only [BC.LftSet.filterLe, Finset.image_image]
      rfl


private theorem sizeOf_le_coe (a : Option Lifetime) :
    1 ≤ sizeOf a ∧ sizeOf a ≤ sizeOf (a >>= fun x => pure (BC.LftVar.free x)) := by
  cases a with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some a =>
      change 1 ≤ 1 + sizeOf a ∧ 1 + sizeOf a ≤ 1 + (1 + sizeOf a)
      omega

private theorem sizeOf_coe_some (a : Lifetime) :
    sizeOf ((some a) >>= fun x => pure (BC.LftVar.free x)) = 2 + sizeOf a := by
  change 1 + (1 + sizeOf a) = 2 + sizeOf a
  omega


private theorem coeLfts_eq_map (as : List (Option Lifetime)) :
    (do let a ← as; pure (BC.LftVar.ofOpt a)) = as.map BC.LftVar.ofOpt := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

private theorem sizeOf_le_map_ofOpt (as : List (Option Lifetime)) :
    sizeOf as ≤ sizeOf (as.map BC.LftVar.ofOpt) := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
      have ha := (sizeOf_le_coe a).2
      rw [BC.LftVar.monadLift_eq_ofOpt] at ha
      simp only [List.map_cons, List.cons.sizeOf_spec]
      omega



/-- A dead lifetime is free or `∅`: bound lifetimes are never dead. -/
private theorem lft_free_of_dead {Γ : LftCtx} {α : Option BC.LftVar} (h : BC.LftDead Γ α) :
    ∃ a : Option Lifetime, α = (a >>= fun x => pure (BC.LftVar.free x)) := by
  rcases α with _ | ⟨α⟩ | b
  · exact ⟨none, rfl⟩
  · exact ⟨some α, rfl⟩
  · cases h

set_option maxHeartbeats 400000 in
theorem transportSubtypeBackwardCoreH {Δ : TyVarCtx}
    {Γ Γ' Γh : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (hto : (v.toBC = τ))
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimesH Γ' Γh ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha)) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- `transportSubtypeBackwardCoreH` with a single validity context. -/
theorem transportSubtypeBackwardCore {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimes Γ')
    (hto : (v.toBC = τ))
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimes Γ' ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha)) := by
  have hcore := transportSubtypeBackwardCoreH (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto hallτ' hsub
  refine ⟨?_, ?_⟩
  · obtain ⟨v', hs, he, hw, hv, hc⟩ := hcore.1
    exact ⟨v', hs, he, hw, hv.valid, hc⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨v', hs, he, hw, hv, hc⟩ := hcore.2 hΛ₀ hallτs hseq
    exact ⟨v', hs, he, hw, hv.valid, hc⟩

/-- The no-hard specialization of exact materialization.
    Validity may instead be required in an independent original or frozen-only
    context Γ'. The result retains its physical subtyping sequence, permissive
    WF at the supplied observer index, and every checking-context hard-count
    bound. `transportSubtypeBackwardCore` handles hard pending endpoints too. -/
theorem transportNoHardSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hnh : v.NoHardPendingIn Γ)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  obtain ⟨v', hs, he, hw, hv, hc⟩ := (transportSubtypeBackwardCore hD hΛ hwf hvalid
    hto (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ)).2 hΛ₀ hallτs hseq
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv, ?_⟩
  intro Alpha hdead
  have hz : v.hardCount Alpha = 0 := by
    rw [Value.hardCount_eq_countP, List.countP_eq_zero]
    intro a ha
    simp only [decide_eq_true_eq]
    intro hmem
    exact (hdead a hmem).not_live (hlive a ha)
  have hb := hc Alpha hdead
  rw [hz] at hb
  exact Nat.le_trans hb (Nat.zero_le _)

/-- Same-context retargeting is an instance of no-hard materialization: source
    validity supplies all mandatory runtime endpoint liveness. The original
    exact sequence, validity, WF and hard-count guarantees are unchanged. -/
theorem transportLiveSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry
end BorrowCheck.LLBCA

end
