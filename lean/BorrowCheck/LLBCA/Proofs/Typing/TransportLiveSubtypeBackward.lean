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
public import BorrowCheck.LLBCA.Proofs.Typing.ToChainAvoid
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.ExtTransFreeCut
public import BorrowCheck.BC.Proofs.ExtSnapErase
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Proofs.Typing.CyclicSet
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.BC.Proofs.ExistsFields

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/- The work measure ignores the stored type annotations that re-typing a value by
   LLBCα subtyping rewrites without transporting anything: the layout and type
   arguments of a constructor application, the current type `τ_c` of a dead or
   cyclic mutable borrow and of an activated reserved loan, and the type of a
   `⊥` wrapper (which costs nothing). Re-folding a stored typing therefore never
   increases it. -/
mutual
noncomputable def Value.liveTransportWork : Value → Nat
  | .lit none lv => 1 + sizeOf lv
  | .lit (some (s, vis)) lv => (if vis then 2 else 1) + sizeOf s + sizeOf lv
  | .ifThenElse s b v _ τ => 1 + sizeOf s + sizeOf b + v.liveTransportWork + sizeOf τ
  | .var name v => 1 + sizeOf name + v.liveTransportWork
  | .tuple vs => 2 + Values.liveTransportWork vs + vs.length
  | .mutLoan _ _ α₀ α f ts => 1 + sizeOf α₀ + sizeOf α + bcValueWork f + bcListWork ts
  | .mutBorrow _ α₀ α _ p v => 1 + sizeOf α₀ + sizeOf α + sizeOf p + v.liveTransportWork
  | .deadMutBorrow α _ p _ _ _ => 1 + sizeOf α + sizeOf p
  | .cyclicMutLoan _ _ _ α f ts => 1 + sizeOf α + bcValueWork f + bcListWork ts
  | .cyclicMutBorrow _ _ β _ p _ _ v => 1 + sizeOf β + sizeOf p + v.liveTransportWork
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
  | .activatedResLoan α p _ β f v _ =>
      2 + sizeOf α + sizeOf p + bcValueWork (.mutLoan β f) + v.liveTransportWork
  | .activatedResBorrow α p β f v =>
      2 + sizeOf α + bcValueWork (.mutBorrow β f p) + v.liveTransportWork
  | .cyclicResLoan _ _ _ β₀ β f ts v =>
      1 + sizeOf β₀ + sizeOf β + bcValueWork f + bcListWork ts + v.liveTransportWork
  | .cyclicResBorrow _ _ β₀ β _ f p ts =>
      1 + sizeOf β₀ + sizeOf β + bcValueWork f + bcValueWork p + bcListWork ts
  | .box v => 1 + v.liveTransportWork
  | .ghost v _ => 1 + v.liveTransportWork
  | .adt T n _ _ _ vs _ =>
      3 + sizeOf T + sizeOf n + Values.liveTransportWork vs + vs.length
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) _ => v.liveTransportWork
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
  | .lit _ _ | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .ghost v _ | .bot (some v) _ => v.resTrueCount
  | .tuple vs | .adt _ _ _ _ _ vs _ => Values.resTrueCount vs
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
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ (.ext Γ) Α τ_f (τs ++ [τ']) :=
  hseq.snoc (by rw [BC.ExtLftCtx.seal_ext]; exact hsub.toExt)

private theorem subtypeSequence.append_one_ext {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ_f τs)
    (hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ (.ext Γ) Α τ_f (τs ++ [τ']) :=
  hseq.snoc (by rw [BC.ExtLftCtx.seal_ext]; exact hsub)

private theorem toExtSeal {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.ExtSubtype D Δ.toBC (BC.ExtLftCtx.ext Γ.toLftCtx).seal Α .regular τ τ' := by
  rw [BC.ExtLftCtx.seal_ext]
  exact h.toExt

private theorem toExtSealE {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    BC.ExtSubtype D Δ.toBC (BC.ExtLftCtx.ext Γ.toLftCtx).seal Α .regular τ τ' := by
  rw [BC.ExtLftCtx.seal_ext]
  exact h

private theorem extMutLoanE {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {α β : Option Lifetime} {τ τ' : BC.Value} (hβ : BC.LftLe Γ α β)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (.mutLoan α τ) (.mutLoan β τ') :=
  .mutLoan rfl rfl hβ ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
    (toExtSealE h)

private theorem extMutBorrowE {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value} (hβ : BC.LftGe Γ α β)
    (hp : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p)
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) (BC.LftSet.filterLe Γ α Α) .regular τ_c τ'_c) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
  .mutBorrow rfl rfl hβ ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
    (toExtSealE hp) hc

/-- A chain of shared-borrow steps (`BC.ExtShrStep`) retypes a live shared borrow. -/
private theorem shrBorrowChain {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value} {p q : Option Lifetime × BC.Value}
    (h : Relation.TransGen (BC.ExtShrStep D Δ.toBC Γ) p q) :
    ∀ {Λ : Finset LoanId},
      Subtype D Δ (.ext Γ) Α Λ (.shrBorrow ℓ α₀ τ₀ p.1 p.2) (.shrBorrow ℓ α₀ τ₀ q.1 q.2) := by
  induction h with
  | single hs =>
      intro Λ
      exact .shrBorrow rfl rfl hs.1 (by rw [BC.ExtLftCtx.seal_ext]; exact hs.2)
  | tail _ hs ih =>
      intro Λ
      exact .transRule ih (.shrBorrow rfl rfl hs.1 (by rw [BC.ExtLftCtx.seal_ext]; exact hs.2))

/-- A chain of shared-borrow steps (`BC.ExtShrStep`) retypes a dead shared borrow. -/
private theorem deadShrBorrowChain {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ₀ : BC.Value} {p q : Option Lifetime × BC.Value}
    (h : Relation.TransGen (BC.ExtShrStep D Δ.toBC Γ) p q) :
    ∀ {Λ : Finset LoanId},
      Subtype D Δ (.ext Γ) Α Λ (.deadShrBorrow p.1 τ₀ p.2) (.deadShrBorrow q.1 τ₀ q.2) := by
  induction h with
  | single hs =>
      intro Λ
      exact .deadShrBorrow rfl rfl hs.1 (by rw [BC.ExtLftCtx.seal_ext]; exact hs.2)
  | tail _ hs ih =>
      intro Λ
      exact .transRule ih
        (.deadShrBorrow rfl rfl hs.1 (by rw [BC.ExtLftCtx.seal_ext]; exact hs.2))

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

private theorem bcListWork_get_le (τs : List BC.Value) (i : Nat) (hi : i < τs.length) :
    bcValueWork τs[i] ≤ bcListWork τs := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => simp [bcListWork]
      | succ i =>
          have := ih i (by simpa using hi)
          simp only [bcListWork, List.getElem_cons_succ]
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

/-- LLBCα subtyping is antitone in the set of loan identifiers reserved by
    the surrounding value. -/
private theorem Subtype.antiLoanSet {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ Λ' : Finset LoanId}
    {v v' : Value}
    (hΛ : Λ ⊆ Λ')
    (hsub : Subtype D Δ (.ext Γ) Α Λ' v v') :
    Subtype D Δ (.ext Γ) Α Λ v v' :=
  hsub.narrowLoans hΛ

/-- The single move a concrete mutable loan whose current lifetime is dead can
    always make: append the BC target type to its stored future chain and hide
    it. `Subtype-MutableLoan` permits the visibility flip to `false` precisely
    because `Γ ⊢ dead(α)`, and `toBC`'s hidden-ML case then converts the result to
    the bare appended view, so the resulting BC image is exactly `τ'`.

    This is what lets the backward transport dispense with a `MutLoansLive`
    precondition: instead of ruling out a BC step that drops a loan wrapper, the
    transport answers it by hiding the loan. -/
private theorem hideMutLoanStep {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ τ_f τ' : BC.Value} {τs : List BC.Value}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ (some α))
    (hwf : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.mutLoan vis ℓ α₀ α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hwfτ' : BC.Value.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    Subtype D Δ (.ext Γ) Α Λ (.mutLoan vis ℓ α₀ α τ_f τs)
        (.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])) ∧
      ((Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).AllValidLifetimesH Γ' Γh := by
  subst hτ
  have hseq : subtypeSequence D Δ (.ext Γ) Α τ_f (τs ++ [τ']) :=
    subtypeSequence.append_one_ext hwf.2.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Value.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.AllValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.mutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[τ'], rfl⟩ hseq
      (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨hwf.1, fun _ => hdead, hseq, hwf.2.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩⟩

/-- The cyclic counterpart of `hideMutLoanStep`. A cyclic mutable loan stores
    no value either, so the same move applies: append the BC target type to the
    stored chain and hide the loan. Its current lifetime is optional, so the
    deadness hypothesis is stated at `BC.LftDead Γ α` directly. -/
private theorem hideCyclicMutLoanStep {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ τ_f τ' : BC.Value} {τs : List BC.Value}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ α)
    (hwf : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hwfτ' : BC.Value.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    Subtype D Δ (.ext Γ) Α Λ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
        (.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])) ∧
      ((Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).AllValidLifetimesH Γ' Γh := by
  subst hτ
  have hseq : subtypeSequence D Δ (.ext Γ) Α τ_f (τs ++ [τ']) :=
    subtypeSequence.append_one_ext hwf.2.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Value.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.AllValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.cyclicMutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[τ'], rfl⟩ hseq
      (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨fun _ => hdead, hwf.2.1, hseq, hwf.2.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩⟩

private theorem hideReservedLoanStep {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {p f σ τ : BC.Value} {c : Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).WellFormed D Δ Γ Α true)
    (hv : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).AllValidLifetimesH Γ' Γh)
    (ht : BC.Value.AllValidLifetimes Γ' τ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular σ τ)
    (hσ : σ = latestFuture f ts := by assumption) :
    ∃ out, Subtype D Δ (.ext Γ) Α Λ (.resLoan false ℓ α₀ α p c false β₀ β f ts) out ∧
      out.toBC = τ ∧ out.WellFormed D Δ Γ Α true ∧
      out.liveTransportWork ≤
        (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).liveTransportWork + bcValueWork τ ∧
      out.AllValidLifetimesH Γ' Γh ∧
      (∀ Alpha : Finset Lifetime, (∀ a ∈ Alpha, BC.LftDead Γ (some a)) →
        out.hardCount Alpha ≤ (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).hardCount Alpha) ∧
      out.resTrueCount ≤ (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).resTrueCount ∧
      out.hiddenAdt ⊆ (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).hiddenAdt ∧
      out.cyclicSet ⊆ (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).cyclicSet ∧
      out.retained = (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).retained := by
  subst σ
  have hseq := hw.2.2.2.2.2.2.1.snoc (by rw [BC.ExtLftCtx.seal_ext]; exact hs)
  have hh := hw.2.2.2.2.2.2.2.1 rfl
  have hstep : Subtype D Δ (.ext Γ) Α Λ (.resLoan false ℓ α₀ α p c false β₀ β f ts)
      (.resLoan false ℓ α₀ α p c false β₀ β f (ts ++ [τ])) :=
    .resLoan rfl rfl (.refl rfl) (.refl rfl) (toExtSeal (BC.Subtype.refl' _)) (.refl rfl)
      (List.prefix_append _ _) hseq (fun _ => hh.1) (fun _ => hh.2.2)
      (fun _ => hh.2.1) hw.2.2.2.2.2.2.2.2.1
  refine ⟨_, hstep, ?_, hw.subtype hD hstep, ?_, ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    by simp only [Value.hiddenAdt, subset_refl],
    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
  · simp only [Value.toBC, latestFuture_append_one]
  · simp only [Value.liveTransportWork, bcListWork_append_one]
    omega
  · refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
      hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ?_⟩
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hv.2.2.2.2.2.2.2 σ hσ
    · exact List.mem_singleton.mp hσ ▸ ht

private theorem hideCyclicReservedLoanStep {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {β₀ β : Lifetime}
    {f σ τ : BC.Value} {c : Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).WellFormed D Δ Γ Α true)
    (hv : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).AllValidLifetimesH Γ' Γh)
    (ht : BC.Value.AllValidLifetimes Γ' τ)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular σ τ)
    (hσ : σ = latestFuture f ts := by assumption) :
    ∃ out, Subtype D Δ (.ext Γ) Α Λ (.cyclicResLoan false ℓ Α_c β₀ β f ts c) out ∧
      out.toBC = τ ∧ out.WellFormed D Δ Γ Α true ∧
      out.liveTransportWork ≤ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).liveTransportWork + bcValueWork τ ∧
      out.AllValidLifetimesH Γ' Γh ∧
      (∀ Alpha : Finset Lifetime, (∀ a ∈ Alpha, BC.LftDead Γ (some a)) →
        out.hardCount Alpha ≤ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).hardCount Alpha) ∧
      out.resTrueCount ≤ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).resTrueCount ∧
      out.hiddenAdt ⊆ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).hiddenAdt ∧
      out.cyclicSet ⊆ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).cyclicSet ∧
      out.retained = (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).retained := by
  subst σ
  have hseq := hw.2.2.1.snoc (by rw [BC.ExtLftCtx.seal_ext]; exact hs)
  have hstep : Subtype D Δ (.ext Γ) Α Λ (.cyclicResLoan false ℓ Α_c β₀ β f ts c)
      (.cyclicResLoan false ℓ Α_c β₀ β f (ts ++ [τ]) c) :=
    .cyclicResLoan rfl rfl (.refl rfl) (List.prefix_append _ _) hseq hw.2.1 (.refl rfl)
      hw.2.2.2.2.1
  refine ⟨_, hstep, ?_, hw.subtype hD hstep, ?_, ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    by simp only [Value.hiddenAdt, subset_refl],
    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
  · simp only [Value.toBC, latestFuture_append_one]
  · simp only [Value.liveTransportWork, bcListWork_append_one]
    omega
  · refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, ?_⟩
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hv.2.2.2.2.2 σ hσ
    · exact List.mem_singleton.mp hσ ▸ ht

private theorem Values.noHard_of_get {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].NoHardPendingIn Γ) :
    Values.NoHardPendingIn Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi))⟩

theorem Value.AllValidLifetimes.noHardPendingIn {Γ : LftCtx} {v : Value}
    (hvalid : v.AllValidLifetimes Γ) : v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit | fnPtr => trivial
      | ifThenElse s b w τ_i_0 τ =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.1 rfl
      | var name w | box w =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid rfl
      | tuple vs =>
          apply Values.noHard_of_get
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.AllValidLifetimes.get hvalid i hi) rfl
      | mutLoan =>
          exact ⟨hvalid.1, hvalid.2.1⟩
      | mutBorrow ℓ α₀ α p₀ p w =>
          exact ⟨hvalid.1, ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.2 rfl⟩
      | deadMutBorrow α τ_p_0 p τ_c_0 c => trivial
      | deadShrBorrow α τ₀ τ => trivial
      | cyclicMutLoan => exact hvalid.1
      | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c w =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.2.2.2 rfl
      | virtualMutLoan α₀ α w f ts =>
          exact ⟨hvalid.1, hvalid.2.1,
            ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.1 rfl⟩
      | fakeMutLoan α w | shrLoan vis ℓ α w =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2 rfl
      | shrBorrow => exact hvalid.1
      | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
          exact ⟨hvalid.1, hvalid.2.2.1, hvalid.2.2.1,
            ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.2.1 rfl⟩
      | resBorrow => exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1⟩
      | activatedResLoan α p c β f w | activatedResBorrow α p β f w =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.1 rfl
      | ghost w ηs =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid rfl
      | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
          exact ⟨hvalid.1, hvalid.2.1,
            ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.1 rfl⟩
      | cyclicResBorrow => exact hvalid.1
      | adt T c cons αs ts vs =>
          have hlvs : Values.AllValidLifetimes Γ vs := by
            cases αs with
            | none => exact hvalid.1
            | some αs => exact hvalid.2.2.1
          apply Values.noHard_of_get
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.adt.sizeOf_spec] at hsize
            omega) (Values.AllValidLifetimes.get hlvs i hi) rfl
      | bot inner τ =>
          cases inner with
          | none => trivial
          | some w =>
              exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid rfl

private theorem lift_eq_ofOpt_iff {a b : Option Lifetime} :
    (a >>= fun x => pure (BC.LftVar.free x)) = BC.LftVar.ofOpt b ↔ a = b := by
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj]

/-- `subst_free`, also for equations between a coerced lifetime and an image of
    `Value.toBC` (`LftVar.ofOpt`). -/
local macro "subst_lft" : tactic =>
  `(tactic| ((try simp only [BC.LftVar.monadLift_inj, BC.LftVar.monadLift_eq_some_free,
      BC.LftVar.some_free_eq_monadLift, BC.LftVar.monadLift_eq_none,
      BC.LftVar.none_eq_monadLift, lift_eq_ofOpt_iff] at *); subst_vars))

/-- Head inversion of the validity of a BC type, lifetimes in normal form. -/
local macro "avl_simp" " at " h:ident : tactic =>
  `(tactic| simp only [BC.Value.AllValidLifetimes_mutBorrow, BC.Value.AllValidLifetimes_shrBorrow,
    BC.Value.AllValidLifetimes_mutLoan, BC.Value.AllValidLifetimes_shrLoan,
    BC.Value.AllValidLifetimes_resBorrow, BC.Value.AllValidLifetimes_resLoan,
    BC.Value.AllValidLifetimes_box, BC.Value.AllValidLifetimes_tuple,
    BC.Value.AllValidLifetimes_adt, BC.Value.AllValidLifetimes_cons,
    BC.Value.AllValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftLiveOptV_ofOpt, BC.LftLiveOptV_free] at $h:ident)

/-- `X ⊆ Y` for a component `X` of a constructor application `Y` (lifetimes of a BC type or
    hidden lifetimes of a value). -/
local macro "sub_comp" : tactic =>
  `(tactic| (intro x hx; first
    | (simp only [BC.Value.lifetimes, Value.hiddenAdt, Finset.mem_union, hx, or_true, true_or]; done)
    | (simp [BC.Value.lifetimes, Value.hiddenAdt, hx]; done)
    | (simp only [latestFuture] at hx
       simp only [BC.Value.lifetimes, Finset.mem_union, hx, or_true, true_or]; done)
    | (simp at hx; simp [BC.Value.lifetimes, Value.hiddenAdt, hx])))

/-- `sub_comp` for a binary union on the left (`simp only` unfolds it first). -/
local macro "sub_comp2" : tactic =>
  `(tactic| (simp only [BC.Value.lifetimes]; exact Finset.union_subset (by sub_comp) (by sub_comp)))

/-- `avl_simp`, on the goal. -/
local macro "avl_simp_goal" : tactic =>
  `(tactic| simp only [BC.Value.AllValidLifetimes_mutBorrow, BC.Value.AllValidLifetimes_shrBorrow,
    BC.Value.AllValidLifetimes_mutLoan, BC.Value.AllValidLifetimes_shrLoan,
    BC.Value.AllValidLifetimes_resBorrow, BC.Value.AllValidLifetimes_resLoan,
    BC.Value.AllValidLifetimes_box, BC.Value.AllValidLifetimes_tuple,
    BC.Value.AllValidLifetimes_adt, BC.Value.AllValidLifetimes_cons,
    BC.Value.AllValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftLiveOptV_ofOpt, BC.LftLiveOptV_free])

set_option maxHeartbeats 1000000 in
/- Joint single-step and future-sequence materialization. No-hard source
    evidence excludes dead physical reservation endpoints in the checking
    context, independently of lifetime-validity support. Pending loans can hide
    their reservation view at `none` while retaining the physical current; activated
    wrappers retain or materialize their stored typed child as needed.

    The work bound funds successive exact materializations, including the
    stored mutable view of an activated wrapper. It does not justify arbitrary
    ending order when hard pending endpoints remain. -/
theorem materializeReservedBorrowMutable {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {res allowDead : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β β' : Option Lifetime}
    {p f₀ f p' f' : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α allowDead)
    (hv : (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimesH Γ' Γh)
    (hd : BC.LftDead Γ (some α))
    (hb : BC.LftGe Γ β β')
    (hp : BC.ExtSubtype D Δ.toBC (.ext Γ) (BC.LftSet.filterLe Γ (some β₀) Α) .regular
      (latestFuture p ts) p')
    (hf : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f' f)
    (htarget : BC.Value.AllValidLifetimes Γ' (.mutBorrow β' f' p')) :
    Subtype D Δ (.ext Γ) Α Λ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f') ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').toBC =
      .mutBorrow β' f' p' ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').WellFormed D Δ Γ Α true ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').AllValidLifetimesH Γ' Γh ∧
    (∀ Alpha : Finset Lifetime,
      (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').hardCount Alpha =
        (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).hardCount Alpha) := by
  have hs := hw.2.2.2.2.1.snoc (toExtSealE hp)
  have hstep : Subtype D Δ (.ext Γ) Α Λ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f') :=
    .resBorrow rfl rfl (.refl rfl) hb (List.prefix_append _ _) hs (toExtSealE hf)
      (fun _ => hd)
  refine ⟨hstep, ?_, (hw.to_allowDead).subtype hD hstep, ?_, fun _ => rfl⟩
  · simp only [Value.toBC, latestFuture_append_one]
  · refine ⟨hv.1, hv.2.1, hv.2.2.1, (by have h := htarget; avl_simp at h; exact h.1), hv.2.2.2.2.1,
      hv.2.2.2.2.2.1, (by have h := htarget; avl_simp at h; exact h.2.1), ?_⟩
    intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact hv.2.2.2.2.2.2.2 τ hτ
    · exact List.mem_singleton.mp hτ ▸ (by have h := htarget; avl_simp at h; exact h.2.2)

private theorem Literal.singleton_inv {lv : Literal} {lit : BC.Literal.Val}
    (h : lv.toBC = .val lit) : lv = ⟨true, lit⟩ := by
  cases lv with
  | mk transparent actual =>
      cases transparent with
      | false =>
          cases actual with
          | bool | int => simp [Literal.toBC, BC.Literal.Val.ty] at h
      | true =>
          simp only [Literal.toBC, BC.Literal.Ty.val.injEq] at h
          subst actual
          rfl

private theorem Literal.materialize_tf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {lv : Literal} {l : BC.Literal.Ty}
    (h : BC.ExtSubtypeTF D Δ.toBC Γ Α (.lit lv.toBC) (.lit l)) :
    ∃ lv', Subtype D Δ (.ext Γ) Α Λ (.lit none lv) (.lit none lv') ∧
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

private theorem sizeOf_le_coe (a : Option Lifetime) :
    1 ≤ sizeOf a ∧ sizeOf a ≤ sizeOf (BC.LftVar.ofOpt a) := by
  cases a with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some a =>
      change 1 ≤ 1 + sizeOf a ∧ 1 + sizeOf a ≤ 1 + (1 + sizeOf a)
      omega

private theorem sizeOf_coe_some (a : Lifetime) :
    sizeOf (BC.LftVar.ofOpt (some a)) = 2 + sizeOf a ∧
      sizeOf (some (BC.LftVar.free a)) = 2 + sizeOf a ∧
      sizeOf (BC.LftVar.free a) = 1 + sizeOf a := by
  refine ⟨?_, ?_, ?_⟩
  · change 1 + (1 + sizeOf a) = 2 + sizeOf a
    omega
  · change 1 + (1 + sizeOf a) = 2 + sizeOf a
    omega
  · rfl

private theorem coeLfts_eq_map (as : List (Option Lifetime)) :
    (do let a ← as; pure (BC.LftVar.ofOpt a)) = as.map BC.LftVar.ofOpt := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

private theorem liveLfts_of_validOrBound {Γ : LftCtx} {βs : List (Option Lifetime)}
    (h : ∀ α ∈ βs.map BC.LftVar.ofOpt, BC.LftLiveOptV Γ α) :
    ∀ α ∈ βs, BC.LftLiveOpt Γ α :=
  fun _ hα => BC.LftLiveOptV_ofOpt.mp (h _ (List.mem_map_of_mem hα))

private theorem mem_foldl_hiddenAdt_iff {x : Lifetime} {vs : List Value}
    {acc : Finset Lifetime} :
    x ∈ vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc ↔ x ∈ acc ∨ ∃ v ∈ vs, x ∈ v.hiddenAdt := by
  induction vs generalizing acc with
  | nil => simp
  | cons w ws ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨w, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, hx⟩
      · rintro (h | ⟨v, rfl | hv, hx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨v, hv, hx⟩

private theorem hiddenAdt_tuple_get (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vs[i].hiddenAdt ⊆ (Value.tuple vs).hiddenAdt := fun x hx => by
  simp only [Value.hiddenAdt, mem_foldl_hiddenAdt_iff]
  exact Or.inr ⟨vs[i], List.getElem_mem hi, hx⟩

private theorem hiddenAdt_tuple_pointwise {vs ws : List Value} (hlen : ws.length = vs.length)
    (h : ∀ i (hi : i < ws.length), ws[i].hiddenAdt ⊆ (vs[i]'(hlen ▸ hi)).hiddenAdt) :
    (Value.tuple ws).hiddenAdt ⊆ (Value.tuple vs).hiddenAdt := fun x hx => by
  simp only [Value.hiddenAdt, mem_foldl_hiddenAdt_iff] at hx ⊢
  rcases hx with hx | ⟨w, hw, hx⟩
  · simp at hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact Or.inr ⟨_, List.getElem_mem _, h i hi hx⟩

private theorem lifetimes_tuple_get (τs : List BC.Value) (i : Nat) (hi : i < τs.length) :
    τs[i].lifetimes ⊆ (BC.Value.tuple τs).lifetimes := fun x hx => by
  simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff]
  exact Or.inr ⟨τs[i], List.getElem_mem hi, hx⟩

private theorem lifetimes_cons_get (T : String) (n : Nat) (τs μs : List BC.Value) (i : Nat)
    (hi : i < μs.length) :
    μs[i].lifetimes ⊆ (BC.Value.cons T n τs μs).lifetimes := fun x hx => by
  simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff]
  exact Or.inr ⟨μs[i], List.getElem_mem hi, hx⟩

private theorem hiddenAdt_adt_get {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} (vs : List Value)
    (ηs : List Lifetime) (i : Nat) (hi : i < vs.length) :
    vs[i].hiddenAdt ⊆ (Value.adt T n cons αs τs vs ηs).hiddenAdt := fun x hx => by
  simp only [Value.hiddenAdt, Finset.mem_union, mem_foldl_hiddenAdt_iff]
  exact Or.inl (Or.inr ⟨vs[i], List.getElem_mem hi, hx⟩)

private theorem hiddenAdt_adt_pointwise {T T' : String} {n n' : Nat} {cons cons' : Bool}
    {αs αs' : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {ηs : List Lifetime} {vs ws : List Value} (hlen : ws.length = vs.length)
    (h : ∀ i (hi : i < ws.length), ws[i].hiddenAdt ⊆ (vs[i]'(hlen ▸ hi)).hiddenAdt) :
    (Value.adt T' n' cons' αs' τs' ws ηs).hiddenAdt ⊆
      (Value.adt T n cons αs τs vs ηs).hiddenAdt := fun x hx => by
  simp only [Value.hiddenAdt, Finset.mem_union, mem_foldl_hiddenAdt_iff] at hx ⊢
  rcases hx with (hx | ⟨w, hw, hx⟩) | hx
  · simp at hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact Or.inl (Or.inr ⟨_, List.getElem_mem _, h i hi hx⟩)
  · exact Or.inr hx

/-- Lists with pointwise equal retained lists have equal summed retained lists (the
    `retained` of a tuple or of an ADT value). -/
private theorem retained_foldl_congr {vs ws : List Value} (hlen : ws.length = vs.length)
    (h : ∀ i (hi : i < ws.length), ws[i].retained = (vs[i]'(hlen ▸ hi)).retained) :
    ws.foldl (fun acc v => acc + v.retained) 0 = vs.foldl (fun acc v => acc + v.retained) 0 := by
  have hmap : ws.map Value.retained = vs.map Value.retained :=
    List.ext_getElem (by simp only [List.length_map, hlen]) (fun i h1 _ => by
      simp only [List.getElem_map]
      exact h i (by simpa only [List.length_map] using h1))
  have e : ∀ l : List Value, l.foldl (fun acc v => acc + v.retained) 0 =
      (l.map Value.retained).foldl (· + ·) 0 := fun l => by rw [List.foldl_map]
  rw [e ws, e vs, hmap]

/-- A free lifetime of a type that is disjoint from the hidden lifetimes of `v` is not
    hidden in `v`. -/
private theorem notHidden_of_disjoint {τ : BC.Value} {v : Value} {β : Option Lifetime}
    (h : Disjoint τ.lifetimes v.hiddenOf.toFinset)
    (hβ : ∀ a, β = some a → a ∈ τ.lifetimes) : v.NotHidden β :=
  fun a ha hmem => Finset.disjoint_left.mp h (hβ a ha) (Multiset.mem_toFinset.mpr hmem)

/-- The lifetime arguments and the lifetimes of the type arguments of a folded ADT type are
    lifetimes of the type. -/
private theorem mem_adt_lifetimes {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {x : Lifetime} (hx : x ∈ optLftSet αs ∪ tyLftsUnion τs) :
    x ∈ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes := by
  simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    BC.Values.mem_foldl_lifetimes_iff]
  rcases Finset.mem_union.mp hx with h | h
  · refine Or.inl ⟨_, List.mem_map_of_mem (mem_optLftSet.mp h), ?_⟩
    simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
  · obtain ⟨τ, hτ, hxτ⟩ := mem_tyLftsUnion.mp h
    exact Or.inr (Or.inr ⟨τ, hτ, hxτ⟩)

/-- Subtyping keeps the hidden lists, hence their pairwise distinctness. -/
private theorem Value.HiddenDistinct.of_subtype {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (h : Subtype D Δ Γ Α Λ v v') (hd : v.HiddenDistinct) :
    v'.HiddenDistinct := by
  show v'.hiddenAdtM.Nodup
  rw [h.hiddenAdtM_eq]
  exact hd

/-- A subtyped-value sequence keeps the pairwise distinctness of the hidden lists. -/
private theorem Value.HiddenDistinct.of_seq {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v') (hd : v.HiddenDistinct) :
    v'.HiddenDistinct := by
  show v'.hiddenAdtM.Nodup
  rw [h.hiddenAdtM_eq]
  exact hd

/-- `hidden(w) ⊆ Γ.hidden` follows from `hidden(v) ⊆ Γ.hidden` when both components of
    `hidden(w)` are below those of `hidden(v)`. -/
private theorem hiddenIn_of_le {Γ : LftCtx} {v w : Value}
    (h : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) (hadt : w.hiddenAdt ⊆ v.hiddenAdt)
    (hret : w.retained ≤ v.retained) : ∀ a ∈ w.hiddenOf, a ∈ Γ.hidden :=
  fun a ha => h a (Multiset.mem_of_le (Value.hiddenOf_le hadt hret) ha)

/-- `hidden(w) ⊆ Γ.hidden` for a direct component `w` of a non-aggregate value `v`, from
    `hidden(v) ⊆ Γ.hidden`. -/
local macro "hid_comp " h:term : tactic =>
  `(tactic| exact hiddenIn_of_le $h (by sub_comp)
      (by simp only [Value.retained, le_refl, Multiset.le_add_right]))

/-- A chain binding nothing is one extended subtyping step in `ext(Γ₀)`. -/
private theorem chain_zero_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Α : BC.LftSet}
    {a b : BC.Value}
    (h : Chain D Δ (.ext Γ₀) ((0 : Multiset Lifetime) : LftMultiset) Α .regular a b) :
    BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α .regular a b := by
  refine h.induction_back_ext (fun x => BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α .regular x b)
    (BC.ExtSubtype.refl_ext b) (fun X hX a c hac hcb => ?_)
  have hX0 : X = ∅ := by
    ext γ
    simp only [Finset.notMem_empty, iff_false]
    intro hγ
    have h0 := hX γ hγ
    simp [LftMultiset.count_ofMultiset] at h0
  subst hX0
  exact BC.ExtSubtype.trans_ext hac hcb

/-- The stored futures of a virtual mutable loan avoid the hidden lists of its content, given
    that its latest future (the one in its image) does. Proof-only. -/
private theorem virtualMutLoan_futures_avoid {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {α₀ α : Lifetime} {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (_hwf : (Value.virtualMutLoan α₀ α v τ_f τs).WellFormed D Δ Γ Α true)
    (_hnh : Disjoint (latestFuture τ_f τs).lifetimes v.hiddenAdt) :
    ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v.hiddenAdt := by
  -- TODO(exadt-w4): only the latest future is in the image (`mutLoan α (latestFuture τ_f τs)`);
  -- no invariant relates the earlier futures to `hidden_adt(v)` (Session 48 A).
  sorry

/-- The conclusion of the exact materialization `key` of `transportSubtypeBackwardCoreH` for
    the source `v` and the target `τ'`. Proof-only. -/
abbrev TransportKeyConcl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' Γh Γ : LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (v : Value) (τ' : BC.Value) : Prop :=
  ∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ (v'.toBC = τ') ∧
    v'.WellFormed D Δ Γ Α true ∧
    v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
    v'.AllValidLifetimesH Γ' Γh ∧
    (∀ (Alpha : Finset Lifetime),
      (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
      v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
    v'.resTrueCount ≤ v.resTrueCount ∧
    v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained

/-- The single-step component of `key` (in `transportSubtypeBackwardCoreH`) at the measure
    `(k, n)`. Proof-only. -/
abbrev TransportKeyAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' Γh : LftCtx) (k n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value},
    v.loanSet ⊆ Λ →
    (v.toBC = τ) → v.WellFormed D Δ Γ Α true →
    v.AllValidLifetimesH Γ' Γh →
    BC.Value.AllValidLifetimes Γ' τ' →
    BC.ExtSubtypeTF D Δ.toBC Γ Α τ τ' →
    v.liveTransportWork + bcValueWork τ' < n →
    v.resTrueCount ≤ k →
    Disjoint τ.lifetimes v.hiddenAdt →
    Disjoint τ'.lifetimes v.hiddenAdt →
    v.HiddenDistinct →
    (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v τ'

/-- `key`'s single-step component is monotone in the work bound. Proof-only. -/
private theorem TransportKeyAt.mono {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k m n : Nat}
    (h : TransportKeyAt D Δ Γ' Γh k n) (hmn : m ≤ n) : TransportKeyAt D Δ Γ' Γh k m :=
  fun hΛ hto hwf hvalid hallτ' hsub hsize hk hnhτ hnhτ' hdist hhidΓ =>
    h hΛ hto hwf hvalid hallτ' hsub (by omega) hk hnhτ hnhτ' hdist hhidΓ

/-- Typed transport (`Key′`, `transportTyped`) at the measure `(k, n)`, for every positional
    typing. Proof-only. -/
abbrev TransportTypedAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' Γh : LftCtx) (k n : Nat) : Prop :=
  ∀ {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value},
    HasTypeY D Δ Γe Α Y U v τ₁ →
    ∀ {Γ : LftCtx} {Λ : Finset LoanId} {τ' : BC.Value},
      Γe.ctx = Γ → Γe.exists = ∅ →
      v.loanSet ⊆ Λ → v.WellFormed D Δ Γ Α true → v.AllValidLifetimesH Γ' Γh →
      BC.Value.AllValidLifetimes Γ' τ' → BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ τ' →
      v.liveTransportWork + bcValueWork τ' < n → v.resTrueCount ≤ k →
      Disjoint τ'.lifetimes v.hiddenAdt → v.HiddenDistinct →
      (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
      TransportKeyConcl D Δ Γ' Γh Γ Α Λ v τ'

/-- Key′ at a Subtype-MutableLoan-Same step (`τ₁ ≤ τ''` wrapped in a mutable loan of the
    target): transport to `τ''` at a smaller measure, then FakeMutableLoan-Right. Proof-only. -/
private theorem transportTyped_mutLoanSame {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (ihn : ∀ m < n, TransportTypedAt D Δ Γ' Γh k m)
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId}
    {α : Option Lifetime} {τ'' : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅) (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Value.AllValidLifetimes Γ' (.mutLoan α τ''))
    (hinner : BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ τ'')
    (hsize : v.liveTransportWork + bcValueWork (.mutLoan α τ'') < n) (hk : v.resTrueCount ≤ k)
    (hnhτ' : Disjoint (BC.Value.mutLoan α τ'').lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.mutLoan α τ'') := by
  have hlt : bcValueWork τ'' < bcValueWork (.mutLoan α τ'') := by
    simp only [bcValueWork, BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
    omega
  obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
    ihn (v.liveTransportWork + bcValueWork τ'' + 1) (by omega) ht hctx hex hΛ hwf hvalid
      (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by omega) hk
      (Disjoint.mono (by sub_comp) subset_rfl hnhτ') hdist hhidΓ
  exact ⟨.fakeMutLoan α v',
    .fakeMutLoanRight rfl rfl hsubV,
    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
    by
      simp only [Value.liveTransportWork, bcValueWork,
        BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
      have := sizeOf_le_coe α
      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
    fun Alpha hdead => hclean' Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc',
    by simpa only [Value.hiddenAdt] using hhid',
    by simpa only [Value.cyclicSet] using hcyc',
    by simp only [Value.retained, hret']⟩

/-- Key′ at a Subtype-SharedLoan-Right step: transport to the payload type in `Α ∪ {α}` (the
    typing relaxed upwards by `HasType.mono_alpha`), then SharedLoan-Right with a fresh loan.
    Proof-only. -/
private theorem transportTyped_shrLoanRight {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {k n : Nat} (ihn : ∀ m < n, TransportTypedAt D Δ Γ' Γh k m)
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId}
    {α : Option Lifetime} {τ'' : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅) (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Value.AllValidLifetimes Γ' (.shrLoan α τ''))
    (hinner : BC.ExtSubtypeTF D Δ.toBC Γ (insert α Α) τ₁ τ'')
    (hsize : v.liveTransportWork + bcValueWork (.shrLoan α τ'') < n) (hk : v.resTrueCount ≤ k)
    (hnhτ' : Disjoint (BC.Value.shrLoan α τ'').lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.shrLoan α τ'') := by
  have hlt : bcValueWork τ'' < bcValueWork (.shrLoan α τ'') := by
    simp only [bcValueWork, BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
    omega
  have hty : HasType D Δ Γ (insert α Α) v τ₁ := by
    have h := (ht.toHasType hex hdist).mono_alpha (Finset.subset_insert α Α)
    rw [hctx] at h
    exact h
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
  obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
    ihn (v.liveTransportWork + bcValueWork τ'' + 1) (by omega) hty rfl rfl
      (Finset.Subset.trans hΛ (Finset.subset_insert ℓ Λ))
      (hwf.mono_alpha (Finset.subset_insert _ _)) hvalid
      (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by omega) hk
      (Disjoint.mono (by sub_comp) subset_rfl hnhτ') hdist hhidΓ
  exact ⟨.shrLoan true ℓ _ v',
    .shrLoanRight rfl rfl hfresh (fun hmem => hfresh (hΛ hmem)) (by simp) hsubV,
    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp, hwf'⟩,
    by
      simp only [Value.liveTransportWork, bcValueWork,
        BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
      have := sizeOf_le_coe α
      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
    fun Alpha hdead => hclean' Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc',
    by simpa only [Value.hiddenAdt] using hhid',
    by simpa only [Value.cyclicSet] using hcyc',
    by simp only [Value.retained, hret']⟩

/-- Typed forgettability: a value typed at `τ₁` (in a context over `Γ` binding nothing) whose
    type `τ₁` is forgettable is forgettable at its own hidden budget. N3 under the root typing
    (`HasTypeY.forgetA` at `Y = U = hidden(v)`, nothing bound by the final forgettability).
    Proof-only. -/
private theorem typedForgettable₀ (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {inside : Bool}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅)
    (hwf : v.WellFormed D Δ Γ Α true) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α inside τ₁) :
    Forgettable₀ D Δ (.ext Γ) Α inside v := by
  have hty : HasType D Δ Γ Α v τ₁ := by
    have h := ht.toHasType hex hdist
    rw [hctx] at h
    exact h
  obtain ⟨hside, hBS⟩ : TransportSide Γ v ∧ BelowNone Γ Α v.hiddenOf.toFinset := by
    -- TODO(exadt-w4): `HasTypeY.forgetA` needs `TransportSide Γ v` (no mutable borrow or
    -- reserved loan of `v` has a hidden current lifetime, no visible shared loan a hidden
    -- lifetime) and, in the binder form of its index side condition (Q5), no hidden lifetime
    -- of `v` below a lifetime of `Α` (`BelowNone`; it holds when `Α` holds no hidden
    -- lifetime); neither follows from the well-formedness of `v` (Q6(a) of
    -- `exadt-budget-questions.md`). The budget side condition is met: the forgettability of
    -- `τ₁` binds nothing (D-PROV P1).
    sorry
  have h := HasTypeY.forgetA hD hty rfl rfl
    (fun Γ'' w _ => chainTransportW hD (sizeOf w + 1) w (Nat.lt_succ_self _))
    none Α Α (v.hiddenOf.toFinset) 0 inside true hwf
    (.of_kept fun _ hβ => Or.inr hβ) (.of_kept fun _ hβ => Or.inr hβ)
    (fun a ha => Multiset.mem_toFinset.mpr (by simpa using ha))
    (fun a ha => Multiset.mem_toFinset.mpr ha) (.zero fun _ h => by cases h) hBS hhidΓ hside
    hdist le_rfl
    (fun a ha => hhidΓ a (Multiset.mem_toFinset.mp ha))
    (chainForget.of_extForgettable hforget) (by simp)
  simpa only [add_zero] using h

/-- Key′ at a Subtype-MutableLoan-Right step. With no lifetime or a dead one the kill is
    trivial and the step is a Subtype-MutableLoan-Same step; with a live one, VirtualMutableLoan-
    Right. Proof-only. -/
private theorem transportTyped_mutLoanRight (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ' Γh : LftCtx} {k n : Nat} (ihn : ∀ m < n, TransportTypedAt D Δ Γ' Γh k m)
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId}
    {α : Option Lifetime} {τ'' : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅) (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Value.AllValidLifetimes Γ' (.mutLoan α τ''))
    (hinner : BC.ExtSubtypeTF D Δ.toBC ((Γ : BC.LftCtx).kill α) Α τ₁ τ'')
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α true τ₁)
    (hsize : v.liveTransportWork + bcValueWork (.mutLoan α τ'') < n) (hk : v.resTrueCount ≤ k)
    (hnhτ' : Disjoint (BC.Value.mutLoan α τ'').lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.mutLoan α τ'') := by
  have hty : HasType D Δ Γ Α v τ₁ := by
    have h := ht.toHasType hex hdist
    rw [hctx] at h
    exact h
  have hwfτ₁ : BC.Value.WellFormed D Δ.toBC τ₁ := hty.wf_fwd hD (hwf.weak hD).toBCWF
  rcases α with _ | α
  case none =>
    exact transportTyped_mutLoanSame ihn ht hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
      hnhτ' hdist hhidΓ
  case some =>
    by_cases hlv : BC.LftLive Γ α
    case pos =>
      have hforgetV₀ : Forgettable₀ D Δ (.ext Γ) Α true v :=
        typedForgettable₀ hD ht hctx hex hwf hdist hhidΓ hforget
      by_cases hαH : α ∉ Γ.hidden
      case pos =>
        -- VirtualMutableLoan-Right over `v` itself: its typing at `τ₁` moved from `Γ` into
        -- `kill(Γ, α)` (no hidden lifetime of `v` is below the non-hidden `α`, so the kill gives
        -- them no new upper bound) and composed with the step `τ₁ ≤ τ''` there
        have hR : ExtConeLe v.hiddenOf.toFinset (.ext Γ.toLftCtx)
            (.ext (BC.LftCtx.kill Γ.toLftCtx (some α))) :=
          ⟨rfl, rfl, rfl, BC.Ctx.Le.kill_self Γ.toLftCtx (some α),
            BC.ExtLftCtx.Cone.kill_of_notBelow fun x hx hle => absurd hle
              (LftCtx.not_le_of_hidden (hhidΓ x (Multiset.mem_toFinset.mp hx)) fun y hy => by
                cases hy
                exact hαH)⟩
        have htk : HasType D Δ (BC.LftCtx.kill Γ.toLftCtx (some α)) Α v τ₁ :=
          HasTypeY.mono_cone hD hty hR (LLBCA.LftSet.Retarget.refl' _) le_rfl
            (fun x hx => Multiset.mem_toFinset.mpr hx) (fun x hx => Multiset.mem_toFinset.mpr hx)
            ⟨_, _, _, hwf⟩
        have htk' : HasType D Δ (Γ.kill (some α)) Α v τ'' := by
          rw [LftCtx.kill_toLftCtx]
          exact htk.trans_ext hinner.toExtSubtype
        have hwfτ'' : τ''.WellFormed D Δ.toBC := hinner.toExtSubtype.wf_fwd hD hwfτ₁
        exact ⟨.virtualMutLoan α α v _ [],
          .virtualMutLoanRight rfl rfl hlv (.refl rfl) hforgetV₀
            (HasType.kill_ctx (Γ₀ := Γ.toLftCtx) htk') trivial,
          (by simp only [Value.toBC, latestFuture]; rfl),
          ⟨hwf, BC.LftLe.refl rfl, htk', trivial, hforgetV₀, hwfτ'', by simp⟩,
          by
            simp only [Value.liveTransportWork, bcValueWork,
              bcListWork, List.length_nil,
              BC.Value.mutLoan.sizeOf_spec,
              Option.some.sizeOf_spec, BC.LftVar.free.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_some]
            omega,
          ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
              (by have h := hallτ'; avl_simp at h; exact h.1),
            hvalid, (by have h := hallτ'; avl_simp at h; exact h.2), by simp⟩,
          fun Alpha hdead => by
            have hαnot : α ∉ Alpha := fun hα => (hdead α hα).not_live hlv
            simp [Value.hardCount, hαnot],
          Nat.le_of_eq (by simp only [Value.resTrueCount]),
          by simp only [Value.hiddenAdt, subset_refl],
          by simp only [Value.cyclicSet, subset_refl],
          by simp only [Value.retained]⟩
      case neg =>
        -- TODO(exadt-w4): Key′ at Subtype-MutableLoan-Right with a live HIDDEN lifetime `α`
        -- (closed above when `α` is not hidden): the VirtualMutableLoan-Right step needs
        -- `has_type(kill(Γ, α), Α, v, τ'')`, the typing of `v` at `τ₁` moved from `Γ` into
        -- `kill(Γ, α)`, which kills the hidden lifetimes of `v` below `α` and so gives them new
        -- upper bounds (`ConeOn hidden(v) Γ kill(Γ, α)` fails). Missing: that the loan lifetime
        -- of a BC step on an image is not hidden (or no hidden lifetime of `v` is below it).
        sorry
    case neg =>
      have hdead : BC.LftDead Γ (some α) := .mem hlv
      exact transportTyped_mutLoanSame ihn ht hctx hex hΛ hwf hvalid hallτ'
        (hinner.mono hD (BC.Ctx.Le.kill_dead_reverse hdead) hwfτ₁) hsize hk hnhτ' hdist hhidΓ

/-- Key′ at a ReservedLoan-Right step: ActivatedReservedLoan-Right, with the typing of `v` at
    the reserved mutable loan `τ₁ ≤ mut_loan β τ_f` from the source typing and the step.
    Proof-only. -/
private theorem transportTyped_resLoanRight (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ' Γh : LftCtx}
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId}
    {α β : Option Lifetime} {p c f : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Value.AllValidLifetimes Γ' (.resLoan α p c β f))
    (hdead : BC.LftDead Γ α) (hpc : BC.Compat D p c) (hcf : BC.Compat D c f)
    (hcont : BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ (.mutLoan β f))
    (hdist : v.HiddenDistinct) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.resLoan α p c β f) := by
  have hty : HasType D Δ Γ Α v τ₁ := by
    have h := ht.toHasType hex hdist
    rw [hctx] at h
    exact h
  have htyped : HasType D Δ Γ Α v (.mutLoan β f) := hty.trans_ext hcont.toExtSubtype
  have hstep : Subtype D Δ (.ext Γ) Α Λ v (.activatedResLoan α p c β f v []) :=
    .activatedResLoanRight rfl hdead hpc hcf htyped
  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
    ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
      (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid,
      (by have h := hallτ'; avl_simp at h; exact h.2.2.1),
      (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1),
      (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)⟩,
    fun _ _ => Nat.le_refl _, Nat.le_refl _,
    by simp only [Value.hiddenAdt, subset_refl],
    by simp only [Value.cyclicSet, subset_refl],
    by simp only [Value.retained, Multiset.coe_nil, add_zero]⟩
  simp only [Value.liveTransportWork, bcValueWork,
    BC.Value.mutLoan.sizeOf_spec, BC.Value.resLoan.sizeOf_spec,
    BC.LftVar.monadLift_eq_ofOpt]
  have := sizeOf_le_coe α
  have := sizeOf_le_coe β
  omega

/-- Key′ at a ReservedBorrow-Right step: ActivatedReservedBorrow-Right at no reservation, then
    the permitted increase of the reservation. Proof-only. -/
private theorem transportTyped_resBorrowRight {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (hD : D.WellFormed)
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId}
    {α β : Option Lifetime} {p f : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Value.AllValidLifetimes Γ' (.resBorrow α p β f))
    (hcont : BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ (.mutBorrow β f p))
    (hdist : v.HiddenDistinct) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.resBorrow α p β f) := by
  have hty : HasType D Δ Γ Α v τ₁ := by
    have h := ht.toHasType hex hdist
    rw [hctx] at h
    exact h
  have htyped : HasType D Δ Γ Α v (.mutBorrow β f p) := hty.trans_ext hcont.toExtSubtype
  have hfirst : Subtype D Δ (.ext Γ) Α Λ v (.activatedResBorrow none p β f v) :=
    .activatedResBorrowRight rfl htyped
  have houter : BC.Subtype D Δ.toBC Γ Α
      (.resBorrow none p β f) (.resBorrow α p β f) :=
    .resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)
  have hsecond : Subtype D Δ (.ext Γ) Α (Λ ∪ v.loanSet)
      (.activatedResBorrow none p β f v) (.activatedResBorrow α p β f v) :=
    .activatedResBorrow rfl rfl (BC.Subtype.toExt houter) (.refl rfl) htyped
  have hstep := Subtype.transRule hfirst hsecond
  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
    ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
      (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid,
      (by have h := hallτ'; avl_simp at h; exact h.2.2.1),
      (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
    fun _ _ => Nat.le_refl _, Nat.le_refl _,
    by simp only [Value.hiddenAdt, subset_refl],
    by simp only [Value.cyclicSet, subset_refl],
    by simp only [Value.retained]⟩
  simp only [Value.liveTransportWork, bcValueWork,
    BC.Value.mutBorrow.sizeOf_spec, BC.Value.resBorrow.sizeOf_spec,
    BC.LftVar.monadLift_eq_ofOpt]
  have := sizeOf_le_coe α
  have := sizeOf_le_coe β
  omega

/-- Key′ at a Subtype-Bot step: Subtype-Bot on the value as a whole, forgettable by
    `typedForgettable₀`, compatible with the bottom annotation through `τ₁`. Proof-only. -/
private theorem transportTyped_bot (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId} {τ_b : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α false τ₁)
    (hcompat : BC.Compat D τ_b τ₁) (hwbR : BC.Value.WellFormed D Δ.toBC τ_b)
    (hdist : v.HiddenDistinct) (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.bot τ_b) := by
  have hty : HasType D Δ Γ Α v τ₁ := by
    have h := ht.toHasType hex hdist
    rw [hctx] at h
    exact h
  have hforgetV : Forgettable₀ D Δ (.ext Γ) Α false v :=
    typedForgettable₀ hD ht hctx hex hwf hdist hhidΓ hforget
  have hcv : CompatType D v τ_b :=
    BC.Compat.trans (hty.wf_compat hD (hwf.weak hD).toBCWF) (BC.Compat.symm hcompat)
  exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl) hforgetV hcv,
    (by simp only [Value.toBC]), ⟨hforgetV, hcv, hwf, hwbR⟩,
    by
      simp only [Value.liveTransportWork, bcValueWork, BC.Value.bot.sizeOf_spec]
      omega, hvalid,
    fun _ _ => Nat.le_refl _, Nat.le_refl _,
    by simp only [Value.hiddenAdt, subset_refl],
    by simp only [Value.cyclicSet, subset_refl],
    by simp only [Value.retained]⟩

/-- Key′ to a bottom target `⊥ τ_b` reached by any step, for a value forgettable on its own
    (Subtype-Bot; the shape compatibility of `τ_b` with the image of `v` through the typing and
    the step). Proof-only. -/
private theorem transportTyped_botTarget (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ₁ : BC.Value}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) {Γ : LftCtx} {Λ : Finset LoanId} {τ_b : BC.Value}
    (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅)
    (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hstep : BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ (.bot τ_b))
    (hforgetV : Forgettable₀ D Δ (.ext Γ) Α false v) (hdist : v.HiddenDistinct) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.bot τ_b) := by
  have hty : HasType D Δ Γ Α v τ₁ := by
    have h := ht.toHasType hex hdist
    rw [hctx] at h
    exact h
  have hwτ₁ : BC.Value.WellFormed D Δ.toBC τ₁ := hty.wf_fwd hD (hwf.weak hD).toBCWF
  have hwτ' : (BC.Value.bot τ_b).WellFormed D Δ.toBC := hstep.toExtSubtype.wf_fwd hD hwτ₁
  have hc₂ : BC.Compat D τ₁ (.bot τ_b) :=
    (hstep.toExtSubtype.wellFormedL_compat hD (BC.Value.WellFormed.closed _ hwτ₁)).2 hwτ₁.toL
  have hcv : CompatType D v τ_b :=
    BC.Compat.bot_right (BC.Compat.trans (hty.wf_compat hD (hwf.weak hD).toBCWF) hc₂)
  exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl) hforgetV hcv,
    (by simp only [Value.toBC]), ⟨hforgetV, hcv, hwf, BC.Value.WellFormed.bot_iff.mp hwτ'⟩,
    by
      simp only [Value.liveTransportWork, bcValueWork, BC.Value.bot.sizeOf_spec]
      omega, hvalid,
    fun _ _ => Nat.le_refl _, Nat.le_refl _,
    by simp only [Value.hiddenAdt, subset_refl],
    by simp only [Value.cyclicSet, subset_refl],
    by simp only [Value.retained]⟩

/-- Rebuilding the mutable-loan and shared-loan wrappers of a borrow spine around a transport
    of its core (FakeMutableLoan-Right; SharedLoan-Right with a fresh loan, the core transported
    at the index extended by the loan lifetime). Reserved-loan wrappers and reserved cores are
    not rebuilt. Proof-only. -/
private theorem transportTyped_wrapMutLoans {Δ : TyVarCtx} {Γ' Γh : LftCtx} {Γ : LftCtx}
    {Α₀ : BC.LftSet} {v : Value} {β : Option Lifetime} {p c : BC.Value}
    (core : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}, Α₀ ⊆ Α → v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ' (.mutBorrow β p c) →
      TransportKeyConcl D Δ Γ' Γh Γ Α Λ v (.mutBorrow β p c)) :
    ∀ {a : BC.Value}, MutSpine a β p c → ∀ {Α : BC.LftSet} {Λ : Finset LoanId}, Α₀ ⊆ Α →
      v.loanSet ⊆ Λ → BC.Value.AllValidLifetimes Γ' a →
      TransportKeyConcl D Δ Γ' Γh Γ Α Λ v a := by
  intro a h
  induction h with
  | mutBorrow he =>
    intro Α Λ hΑ hΛ hall
    rename_i core
    subst he
    exact core hΑ hΛ hall
  | @mutLoan a a' p c α β he _ ih =>
    intro Α Λ hΑ hΛ hall
    rename_i core
    subst he
    have hall' := hall
    rw [BC.Value.AllValidLifetimes_mutLoan] at hall'
    obtain ⟨⟨γ, rfl, hγ⟩, hall₁⟩ := hall'
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
      ih core hΑ hΛ hall₁
    exact ⟨.fakeMutLoan γ v',
      .fakeMutLoanRight rfl rfl hsubV,
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
      by
        simp only [Value.liveTransportWork, bcValueWork,
          BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
        have := sizeOf_le_coe γ
        omega, ⟨(by have h := hall; avl_simp at h; exact h.1), hvalid'⟩,
      fun Alpha hdead => hclean' Alpha hdead,
      by simpa only [Value.resTrueCount] using hrc',
      by simpa only [Value.hiddenAdt] using hhid',
      by simpa only [Value.cyclicSet] using hcyc',
      by simp only [Value.retained, hret']⟩
  | @shrLoan a a' p c α β he _ ih =>
    intro Α Λ hΑ hΛ hall
    rename_i core
    subst he
    obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
      ih core (hΑ.trans (Finset.subset_insert α Α)) (hΛ.trans (Finset.subset_insert ℓ Λ))
        (by have h := hall; avl_simp at h; exact h.2)
    exact ⟨.shrLoan true ℓ _ v',
      .shrLoanRight rfl rfl hfresh (fun hmem => hfresh (hΛ hmem)) (by simp) hsubV,
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp, hwf'⟩,
      by
        simp only [Value.liveTransportWork, bcValueWork,
          BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
        have := sizeOf_le_coe α
        omega, ⟨(by have h := hall; avl_simp at h; exact h.1), hvalid'⟩,
      fun Alpha hdead => hclean' Alpha hdead,
      by simpa only [Value.resTrueCount] using hrc',
      by simpa only [Value.hiddenAdt] using hhid',
      by simpa only [Value.cyclicSet] using hcyc',
      by simp only [Value.retained, hret']⟩
  | resBorrow he | resLoan he _ _ | resLoanCore he =>
    intro _ _ _ _ _
    -- TODO(exadt-w4): Key′ at a binding HasType-Tail at a dead mutable borrow whose chain
    -- keeps the borrow spine but ends under a reserved-loan wrapper, or with a
    -- reserved-borrow / reserved-loan core, created by the typing chain itself: the wrapper
    -- would have to be rebuilt around the dead borrow by ActivatedReservedLoan-Right (a typing
    -- of the borrow at the loan's future), and a reserved core is not the image of a dead
    -- mutable borrow.
    sorry

/-- Transporting the components of a tuple or of a constructor application one by one, the
    `i`-th component transported with the loans of the other source components and of the
    earlier transported components excluded (the loan sets of Subtype-Tuple and Subtype-Adt).
    Proof-only. -/
private theorem transportFields_build {Δ : TyVarCtx} {Γ' Γh : LftCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {vs : List Value} {τs' : List BC.Value}
    (hlen : τs'.length = vs.length) (hΛ : (Value.tuple vs).loanSet ⊆ Λ)
    (hcomp : ∀ i (hi : i < vs.length) (hi' : i < τs'.length) (Λ' : Finset LoanId),
      vs[i].loanSet ⊆ Λ' → TransportKeyConcl D Δ Γ' Γh Γ Α Λ' vs[i] τs'[i]) :
    ∃ outs : List Value, ∃ hlenOut : outs.length = vs.length,
      (∀ k (hk : k < vs.length),
        Subtype D Δ (.ext Γ) Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (outs.take k)).loanSet) vs[k] (outs[k]'(by omega))) ∧
      (∀ k (hk : k < outs.length), outs[k].toBC = τs'[k]'(by omega)) ∧
      Values.WellFormed D Δ Γ Α outs true ∧
      Values.liveTransportWork outs ≤ Values.liveTransportWork vs + bcListWork τs' ∧
      Values.AllValidLifetimesH Γ' Γh outs ∧
      (∀ (Alpha : Finset Lifetime), (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        Values.hardCount Alpha outs ≤ Values.hardCount Alpha vs) ∧
      Values.resTrueCount outs ≤ Values.resTrueCount vs ∧
      (∀ i (hi : i < outs.length), outs[i].hiddenAdt ⊆ (vs[i]'(by omega)).hiddenAdt) ∧
      (∀ i (hi : i < outs.length), outs[i].cyclicSet ⊆ (vs[i]'(by omega)).cyclicSet) ∧
      (∀ i (hi : i < outs.length), outs[i].retained = (vs[i]'(by omega)).retained) := by
  classical
  have build : ∀ i, (hi : i ≤ vs.length) →
      ∃ outs : List Value,
        outs.length = i ∧
        (∀ j (hj : j < i) (hjOut : j < outs.length),
          Subtype D Δ (.ext Γ) Α (Λ ∪ (Value.tuple (outs.take j)).loanSet)
            (vs.get ⟨j, by omega⟩) (outs.get ⟨j, hjOut⟩)) ∧
        (∀ j (hj : j < i) (hjOut : j < outs.length),
          ((outs.get ⟨j, hjOut⟩).toBC = (τs'.get ⟨j, by omega⟩))) ∧
        Values.WellFormed D Δ Γ Α outs true ∧
        Values.liveTransportWork outs ≤
          Values.liveTransportWork (vs.take i) + bcListWork (τs'.take i) ∧
        Values.AllValidLifetimesH Γ' Γh outs ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          Values.hardCount Alpha outs ≤ Values.hardCount Alpha (vs.take i)) ∧
        Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
        (∀ j (hj : j < i) (hjOut : j < outs.length),
          (outs.get ⟨j, hjOut⟩).hiddenAdt ⊆ (vs.get ⟨j, by omega⟩).hiddenAdt) ∧
        (∀ j (hj : j < i) (hjOut : j < outs.length),
          (outs.get ⟨j, hjOut⟩).cyclicSet ⊆ (vs.get ⟨j, by omega⟩).cyclicSet) ∧
        (∀ j (hj : j < i) (hjOut : j < outs.length),
          (outs.get ⟨j, hjOut⟩).retained = (vs.get ⟨j, by omega⟩).retained) := by
    intro i hi
    induction i with
    | zero =>
        exact ⟨[], rfl, (fun _ hj _ => by omega), (fun _ hj _ => by omega), trivial,
          by simp [Values.liveTransportWork, bcListWork], trivial,
          (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
          (fun _ hj _ => by omega), (fun _ hj _ => by omega)⟩
    | succ i ihi =>
        have hiElem : i < vs.length := by omega
        have hiTarget : i < τs'.length := by omega
        obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
            hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := ihi (by omega)
        have hΛi : vs[i].loanSet ⊆ Λ ∪ (Value.tuple outs).loanSet := by
          intro ℓ hℓ
          exact Finset.mem_union_left _ (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
        obtain ⟨out, hsubOut, htoOut, hwfOne, hworkOne, hvalidOne, hcleanOne, hrcOne, hhidOne,
            hcycOne, hretOne⟩ := hcomp i hiElem hiTarget _ hΛi
        have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
          rfl
        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
          Values.WellFormed.append_one hwfOut hwfOne, ?_,
          Values.AllValidLifetimesH.append_one hvalidOut hvalidOne, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj hjOut
          by_cases hji : j < i
          · convert hsubsOut j hji (by omega) using 1
            · rw [List.take_append_of_le_length (by omega)]
            · simp only [List.get_eq_getElem]
              exact List.getElem_append_left (by omega)
          · have hjiEq : j = i := by omega
            subst j
            have htakeOut : outs.take i = outs := (List.take_eq_self_iff outs).mpr (by omega)
            simpa [hlenOut, htakeOut,
              List.take_append_of_le_length (show i ≤ outs.length by omega)] using hsubOut
        · intro j hj hjOut
          by_cases hji : j < i
          · convert htosOut j hji (by omega) using 1
            simp only [List.get_eq_getElem]
            exact congrArg Value.toBC (List.getElem_append_left (by omega))
          · have hjiEq : j = i := by omega
            subst j
            simpa [hlenOut] using htoOut
        · have htakeTargets : τs'.take (i + 1) = τs'.take i ++ [τs'[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hiTarget]
            rfl
          rw [Values.liveTransportWork_append_one, htakeVs, htakeTargets,
            Values.liveTransportWork_append_one, bcListWork_append_one]
          omega
        · intro Alpha hdead
          have h1 := hcleanOut Alpha hdead
          have h2 := hcleanOne Alpha hdead
          rw [htakeVs, Values.hardCount_append_one, Values.hardCount_append_one]
          omega
        · rw [htakeVs, Values.resTrueCount_append_one, Values.resTrueCount_append_one]
          omega
        · intro j hj hjOut
          by_cases hji : j < i
          · have h := hhidOut j hji (by omega)
            simp only [List.get_eq_getElem] at h ⊢
            rw [List.getElem_append_left (by omega)]
            exact h
          · have hjiEq : j = i := by omega
            subst j
            simpa [hlenOut] using hhidOne
        · intro j hj hjOut
          by_cases hji : j < i
          · have h := hcycOut j hji (by omega)
            simp only [List.get_eq_getElem] at h ⊢
            rw [List.getElem_append_left (by omega)]
            exact h
          · have hjiEq : j = i := by omega
            subst j
            simpa [hlenOut] using hcycOne
        · intro j hj hjOut
          by_cases hji : j < i
          · have h := hretOut j hji (by omega)
            simp only [List.get_eq_getElem] at h ⊢
            rw [List.getElem_append_left (by omega)]
            exact h
          · have hjiEq : j = i := by omega
            subst j
            simpa [hlenOut] using hretOne
  obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
      hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := build vs.length (by omega)
  have htakeVs : vs.take vs.length = vs := (List.take_eq_self_iff vs).mpr (by omega)
  have htakeTargets : τs'.take vs.length = τs' := (List.take_eq_self_iff τs').mpr (by omega)
  rw [htakeVs, htakeTargets] at hworkOut
  rw [htakeVs] at hrcOut
  refine ⟨outs, hlenOut, fun k hk => ?_, fun k hk => htosOut k (by omega) hk, hwfOut, hworkOut,
    hvalidOut, fun Alpha hdead => ?_, hrcOut, fun i hi => hhidOut i (by omega) hi,
    fun i hi => hcycOut i (by omega) hi, fun i hi => hretOut i (by omega) hi⟩
  · apply Subtype.antiLoanSet (hsub := hsubsOut k hk (by omega))
    intro ℓ hℓ
    simp only [Finset.mem_union] at hℓ ⊢
    rcases hℓ with (hbase | hprefix)
    · rcases hbase with hbase | hother
      · exact Or.inl hbase
      · exact Or.inl (hΛ (tupleLoanSet_mono
          (fun w hw => by
            simp only [List.mem_append] at hw
            rcases hw with hw | hw
            · exact List.mem_of_mem_take hw
            · exact List.mem_of_mem_drop hw)
          hother))
    · exact Or.inr hprefix
  · have h := hcleanOut Alpha hdead
    rwa [htakeVs] at h

/-- Assembling the transports of the components of a tuple into a transport of the tuple
    (Subtype-Tuple), the `i`-th component transported with the loans of the earlier transported
    components excluded. Proof-only. -/
private theorem transportTuple_assemble {Δ : TyVarCtx} {Γ' Γh : LftCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {vs : List Value} {τs' : List BC.Value}
    (hlen : τs'.length = vs.length) (hΛ : (Value.tuple vs).loanSet ⊆ Λ)
    (hcomp : ∀ i (hi : i < vs.length) (hi' : i < τs'.length) (Λ' : Finset LoanId),
      vs[i].loanSet ⊆ Λ' → TransportKeyConcl D Δ Γ' Γh Γ Α Λ' vs[i] τs'[i]) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.tuple vs) (.tuple τs') := by
  obtain ⟨outs, hlenOut, hsubs, htos, hwfOut, hworkOut, hvalidOut, hcleanOut, hrcOut, hhidOut,
      hcycOut, hretOut⟩ := transportFields_build hlen hΛ hcomp
  have hbcWork := bcListWork_le_tuple τs'
  exact ⟨.tuple outs,
    .tuple rfl rfl hlenOut.symm (fun i hi => hsubs i hi),
    (by
      simp only [Value.toBC]
      exact congrArg BC.Value.tuple
        (Values.toBC_map_eq (by omega) (fun i hi => htos i hi))),
    hwfOut,
    by
      simp only [Value.liveTransportWork]
      omega,
    hvalidOut,
    fun Alpha hdead => by
      have h := hcleanOut Alpha hdead
      simpa only [Value.hardCount] using h,
    by simpa only [Value.resTrueCount] using hrcOut,
    hiddenAdt_tuple_pointwise hlenOut hhidOut,
    cyclicSet_tuple_pointwise hlenOut hcycOut,
    by
      simp only [Value.retained]
      exact retained_foldl_congr hlenOut hretOut⟩

private theorem card_filter_succ' {n : Nat} (Xs : Fin (n + 1) → Finset Lifetime)
    (γ : Lifetime) :
    (Finset.univ.filter (fun i => γ ∈ Xs i)).card =
      (if γ ∈ Xs 0 then 1 else 0) +
        (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.succ)).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]

/-- **A wrapped mutable borrow of a dead lifetime along a chain** (`MutSpine.step` at every
    step): unless some step is a stop (ExtSubtype-Bot, or the forgettability premise of
    ExtSubtype-MutableLoan-Right), the last type is a wrapped mutable borrow `(β', p', c')` with
    `β' ≤ β`, the content moved forward by a chain at `∅` within the chain's budget (the content
    indices are below the dead `β`, hence dead), and the promise backward by at most one step.
    Proof-only. -/
private theorem mutSpine_chain_aux {Γ₀ : BC.LftCtx} {Α : BC.LftSet} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, BC.ExtSubtype D Δ.toBC ⟨Γ₀, Xs i, ∅⟩ Α .regular (τs i.castSucc) (τs i.succ)) →
      ∀ (β : Option Lifetime) (p c : BC.Value), MutSpine (τs 0) β p c → BC.LftDead Γ₀ β →
      (∃ (β' : Option Lifetime) (p' c' : BC.Value), MutSpine (τs (Fin.last n)) β' p' c' ∧
        BC.LftLe Γ₀ β' β ∧ Chain D Δ (.ext Γ₀) Y ∅ .regular c c' ∧ MutPSeg D Δ Γ₀ p' p) ∨
      (∃ (i : Fin n) (β' : Option Lifetime) (p' c' : BC.Value),
        MutSpine (τs i.castSucc) β' p' c' ∧ MutStop D Δ Γ₀ ⟨Γ₀, Xs i, ∅⟩ β' p' c') := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y _ _ β p c hR _
    exact Or.inl ⟨β, p, c, hR, BC.LftLe.refl rfl, Chain.refl _, Or.inl rfl⟩
  | succ n ih =>
    intro τs Xs Y hY hsteps β p c hR hβd
    let Ytl : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.succ)).card⟩
    have hYtl : ∀ γ, (if γ ∈ Xs 0 then 1 else 0) + Ytl.count γ ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [card_filter_succ'] at h
      exact h
    rcases MutSpine.step (hsteps 0) rfl hR with
      ⟨β₁, p₁, c₁, hR₁, hβ₁, ⟨X₀, hX₀, hseg⟩, hp₁⟩ | hstop
    case inr =>
      exact Or.inr ⟨0, β, p, c, hR, hstop⟩
    case inl =>
      have hβ₁d : BC.LftDead Γ₀ β₁ := hβd.leDead hβ₁
      rcases ih (fun i => τs i.succ) (fun i => Xs i.succ) Ytl (fun _ => le_rfl)
          (fun i => hsteps i.succ) β₁ p₁ c₁ hR₁ hβ₁d with
        ⟨β', p', c', hR', hβ', hch, hp'⟩ | ⟨i, β', p', c', hR', hstop⟩
      case inr =>
        exact Or.inr ⟨i.succ, β', p', c', hR', hstop⟩
      case inl =>
        refine Or.inl ⟨β', p', c', by simpa only [Fin.succ_last] using hR', hβ'.trans hβ₁, ?_,
          MutPSeg.trans hp' hp₁⟩
        have hX₀' : X₀ ⊆ Xs 0 := hX₀
        rcases hseg with rfl | ⟨C, Αk, hΑk, hs⟩
        case inl =>
          exact hch.mono_budget (fun γ => by have := hYtl γ; omega)
        case inr =>
          have hs' : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X₀, ∅⟩ ∅ .regular c c₁ :=
            (BC.ExtSubtype.drop_consumed (Finset.empty_subset C) hs).retarget_alpha
              (fun y hy => Or.inl (hβd.leDead (hΑk y hy)))
          refine Chain.append (Y₁ := ⟨fun γ => if γ ∈ X₀ then 1 else 0⟩)
            (Chain.of_step_ext (X := X₀) (fun γ hγ => by simp [hγ]) hs') hch (fun γ => ?_)
          have h₁ := hYtl γ
          have h₂ : (if γ ∈ X₀ then 1 else 0) ≤ (if γ ∈ Xs 0 then 1 else 0) := by
            by_cases hγ : γ ∈ X₀
            case pos => simp [hγ, hX₀' hγ]
            case neg => simp [hγ]
          change (if γ ∈ X₀ then 1 else 0) + Ytl.count γ ≤ Y.count γ
          omega

/-- A step from a reserved loan of initial lifetime `α` and future `(β, f)` that stays a reserved
    loan: the target's initial lifetime is below `α` and its future loan above the source's
    (ExtSubtype-ReservedLoan keeps the future under `seal`, so this binds nothing). Proof-only. -/
private def ResStay (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Α : BC.LftSet)
    (b : BC.Value) (α β : Option Lifetime) (f : BC.Value) : Prop :=
  ∃ (α' β' : Option Lifetime) (p' c' f' : BC.Value), b = .resLoan α' p' c' β' f' ∧
    BC.LftLe Γ₀ α' α ∧
    BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α .regular (.mutLoan β f) (.mutLoan β' f')

/-- A derivation that leaves the reserved-loan shape: it goes through a type that is not a
    reserved loan. Proof-only. -/
private def ResLeft (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Α : BC.LftSet)
    (b : BC.Value) : Prop :=
  ∃ mid : BC.Value, (∀ (α β : Option Lifetime) (p c f : BC.Value), mid ≠ .resLoan α p c β f) ∧
    Relation.ReflTransGen
      (fun x y => ∃ X C : Finset Lifetime, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, C⟩ Α .regular x y) mid b

/-- **One step from a reserved loan**: it stays a reserved loan (`ResStay`) or leaves the shape
    (`ResLeft`). Proof-only. -/
private theorem resLoan_step {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) (hm : m = .regular)
    {α β : Option Lifetime} {p c f : BC.Value} (ha : a = .resLoan α p c β f) :
    ResStay D Δ Γ.ctx Α b α β f ∨ ResLeft D Δ Γ.ctx Α b := by
  revert ha f c p β α hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular → ∀ (α β : Option Lifetime) (p c f : BC.Value),
      a = .resLoan α p c β f → ResStay D Δ Γ.ctx Α b α β f ∨ ResLeft D Δ Γ.ctx Α b)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | shrBorrow | box | tuple | adt | cons | consAdt | adtStruct
    | symbolicElim | symbolicSubtype | ifThenElse | mutBorrow | mutLoan | resBorrow
    | resBorrowActivate | resBorrowRight | resLoanDeadRight | shrLoan | shrLoanSubsumed
    | mutLoanDeadLeft | shrLoanDeadLeft =>
    intros
    subst_vars
    contradiction
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    subst_vars
    exact absurd hrep
      (MutSpineHead.replaceDead_ne_fnPtr (show MutSpineHead (BC.Value.resLoan _ _ _ _ _) from trivial))
  case bot | mutLoanRight | mutLoanSame | shrLoanRight | resLoanActivate =>
    intros
    subst_vars
    refine Or.inr ⟨_, ⟨?_, Relation.ReflTransGen.refl⟩⟩
    intro _ _ _ _ _ h
    cases h
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ α β p c f ha
    subst he₀ he₁ ha
    exact Or.inl ⟨α, β, p, c, f, rfl, BC.LftLe.refl rfl,
      BC.ExtSubtype.refl_ext (.mutLoan β f)⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm α β p c f ha
    rcases ih₀ hm α β p c f ha with ⟨α₁, β₁, p₁, c₁, f₁, rfl, hα₁, hf₁⟩ | ⟨mid, hmid, hr⟩
    case inl =>
      rcases ih₁ hm α₁ β₁ p₁ c₁ f₁ rfl with ⟨α₂, β₂, p₂, c₂, f₂, rfl, hα₂, hf₂⟩ | hleft
      case inl =>
        exact Or.inl ⟨α₂, β₂, p₂, c₂, f₂, rfl, hα₂.trans hα₁, BC.ExtSubtype.trans_ext hf₁ hf₂⟩
      case inr => exact Or.inr hleft
    case inr =>
      subst hm
      exact Or.inr ⟨mid, hmid, hr.tail ⟨_, _, s₁⟩⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge hle _ _ _ hf _ _ _ hm
      α₀ β₀ p₀ c₀ f₀ ha
    subst he₀ he₁ hm
    injection ha with hα hp hc hβ hf'
    simp only [BC.LftVar.monadLift_inj] at hα hβ
    subst hα hp hc hβ hf'
    exact Or.inl ⟨α', β', τ'_p, τ'_c, τ'_f, rfl, hge,
      .mutLoan rfl rfl hle ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
        (by rw [BC.ExtLftCtx.seal_ext]; exact hf.unseal)⟩

/-- **A reserved loan along a chain** (`resLoan_step` at every step): the last type is a
    reserved loan whose initial lifetime is below the first one and whose future loan is above
    the first one's, or some step leaves the reserved-loan shape. Proof-only. -/
private theorem resLoan_chain_aux {Γ₀ : BC.LftCtx} {Α : BC.LftSet} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime),
      (∀ i, BC.ExtSubtype D Δ.toBC ⟨Γ₀, Xs i, ∅⟩ Α .regular (τs i.castSucc) (τs i.succ)) →
      ∀ (α β : Option Lifetime) (p c f : BC.Value), τs 0 = .resLoan α p c β f →
      ResStay D Δ Γ₀ Α (τs (Fin.last n)) α β f ∨
        ∃ i : Fin n, ResLeft D Δ Γ₀ Α (τs i.succ) := by
  intro n
  induction n with
  | zero =>
    intro τs Xs _ α β p c f h0
    exact Or.inl ⟨α, β, p, c, f, h0, BC.LftLe.refl rfl, BC.ExtSubtype.refl_ext (.mutLoan β f)⟩
  | succ n ih =>
    intro τs Xs hsteps α β p c f h0
    rcases resLoan_step (hsteps 0) rfl h0 with ⟨α₁, β₁, p₁, c₁, f₁, h1, hα₁, hf₁⟩ | hleft
    case inr => exact Or.inr ⟨0, hleft⟩
    case inl =>
      rcases ih (fun i => τs i.succ) (fun i => Xs i.succ) (fun i => hsteps i.succ) α₁ β₁ p₁ c₁
          f₁ h1 with ⟨α₂, β₂, p₂, c₂, f₂, h2, hα₂, hf₂⟩ | ⟨i, hleft⟩
      case inl =>
        refine Or.inl ⟨α₂, β₂, p₂, c₂, f₂, by simpa only [Fin.succ_last] using h2,
          hα₂.trans hα₁, BC.ExtSubtype.trans_ext hf₁ hf₂⟩
      case inr => exact Or.inr ⟨i.succ, hleft⟩

/-- **Typed transport** (`Key′`): `key` driven by a positional typing `v ≤ τ₁` of the source
    followed by one binding-free trans-free step `τ₁ ≤ τ'`, instead of a step from the image of
    `v`. It needs no disjointness of the image of `v` from its hidden lists: every annotation
    it creates comes from the target `τ'`. Derived from `key` at the same measure, by induction
    on the typing (the typing is repeated as a premise: the generic steps that wrap the
    target recurse on the same typing at a smaller measure, `ihn`). Proof-only. -/
private theorem transportTypedStep (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {k n : Nat} (hkey : TransportKeyAt D Δ Γ' Γh k n)
    (ihn : ∀ m < n, TransportTypedAt D Δ Γ' Γh k m)
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value}
    {τ₁ : BC.Value} (ht : HasTypeY D Δ Γe Α Y U v τ₁) :
    HasTypeY D Δ Γe Α Y U v τ₁ →
    ∀ {Γ : LftCtx} {Λ : Finset LoanId} {τ' : BC.Value},
      Γe.ctx = Γ → Γe.exists = ∅ →
      v.loanSet ⊆ Λ → v.WellFormed D Δ Γ Α true → v.AllValidLifetimesH Γ' Γh →
      BC.Value.AllValidLifetimes Γ' τ' → BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ τ' →
      v.liveTransportWork + bcValueWork τ' < n → v.resTrueCount ≤ k →
      Disjoint τ'.lifetimes v.hiddenAdt → v.HiddenDistinct →
      (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
      TransportKeyConcl D Δ Γ' Γh Γ Α Λ v τ' := by
  induction ht
  case exact v τ hτ _ _ =>
    intro _ Γ Λ τ' _ _ hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hτ
    have hnhτ : Disjoint v.toBC.lifetimes v.hiddenAdt := by
      by_cases hτ' : τ' = v.toBC
      case pos =>
        rw [← hτ']
        exact hnhτ'
      case neg =>
        -- TODO(exadt-w4): residual of Key′ (Session 48 A): `key` needs the image of an
        -- Exact leaf free of the leaf's own hidden lists. Only the target side is known;
        -- below a binding-free Tail removing a hidden lifetime the image names, the
        -- facts `key` consumes (the nested Left targets of the RL / ARL / ARB nodes of
        -- the leaf vs. `hidden_adt` of their contents) are not given by any invariant.
        sorry
    exact hkey hΛ rfl hwf hvalid hallτ' hstep hsize hk hnhτ hnhτ' hdist hhidΓ
  case tail Y₂ v τ₀ τ₁ ht₀ hch _ _ _ hbind _ _ ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    by_cases hY₂ : Y₂ = 0
    case pos =>
      subst hY₂
      have hc₀ := chain_zero_ext (hch.toExt hctx hex)
      have hwv : BC.Value.WellFormed D Δ.toBC v.toBC := (hwf.weak hD).toBCWF
      have hwτ₀ : BC.Value.WellFormed D Δ.toBC τ₀ :=
        ((ht₀.toChain hex).toExt hctx hex).wf_fwd hD hwv
      have hstep₀ := BC.ExtSubtype.toExtTransFreeRec hD hwτ₀
          (BC.ExtSubtype.trans_ext hc₀ hstep.toExtSubtype)
      exact ih ht₀ hctx hex hΛ hwf hvalid hallτ' hstep₀ hsize hk hnhτ' hdist hhidΓ
    case neg =>
      rename_i Γx Αx Yx Ux Y₁ U₁ _ _ _ _ _
      -- a step wrapping the target is handled as for every typing; otherwise the typing chain
      -- and the step are followed from the image of `v`
      have spineRoute : TransportKeyConcl D Δ Γ' Γh Γ Αx Λ v τ' := by
        obtain ⟨ηs, hB, hbud⟩ := hbind hY₂
        -- the typing chain followed by the step, from the image of `v`, binds within `ηs`
        have hfull : Chain D Δ (.ext Γ) (U₁ + Y₂) Αx .regular v.toBC τ' :=
          ((Chain.append (Y := ((U₁ + Y₂ : Multiset Lifetime) : LftMultiset)) (ht₀.toChain hex) hch
            (fun γ => by simp [Multiset.count_add])).toExt hctx hex).snoc hstep.toExtSubtype
        cases hB with
        | deadMutBorrow hv =>
          rename_i α τ_p_0 τ_p τ_c_0 τ_c
          subst hv
          have hαd : BC.LftDead (Γ : BC.LftCtx) α := hwf.2.1
          obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := hfull
          have hsteps' : ∀ i, BC.ExtSubtype D Δ.toBC ⟨Γ, Xs i, ∅⟩ Αx .regular (τs i.castSucc)
              (τs i.succ) := by
            intro i
            have h := hsteps i
            rw [Chain.ext_ctx] at h
            exact h
          have hR0 : MutSpine (τs 0) α τ_p τ_c := .mutBorrow (by rw [h0]; simp only [Value.toBC])
          rcases mutSpine_chain_aux n τs Xs _ hcov hsteps' α τ_p τ_c hR0 hαd with
            ⟨β', p', c', hR', hβ', hcc, hp'⟩ | hstop
          case inr =>
            by_cases hbot : ∃ τ_b, τ' = .bot τ_b
            case pos =>
              -- the chain ends at a bottom type: Subtype-Bot, a dead mutable borrow being
              -- forgettable on its own (Forgettable-DeadMutableBorrow)
              obtain ⟨τ_b, rfl⟩ := hbot
              exact transportTyped_botTarget hD htSelf hctx hex hwf hvalid hstep
                (.deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)) hdist
            case neg =>
              -- TODO(exadt-w4): Key′ at a binding HasType-Tail at a dead mutable borrow whose chain
              -- (typing chain, then the step) stops on the borrow (ExtSubtype-Bot, or
              -- ExtSubtype-MutableLoan-Right forgetting it) and does not end at a bottom type
              -- (closed above): after a stop the chain continues (e.g. under a mutable loan, then
              -- ExtSubtype-MutableLoan-Dead-Left) and the borrow may reappear; this continuation is
              -- not followed.
              sorry
          case inl =>
            rw [hn] at hR'
            -- mutable-loan wrappers created by the typing chain are rebuilt around the dead
            -- borrow (FakeMutableLoan-Right)
            refine transportTyped_wrapMutLoans (Α₀ := Αx) (fun {Α₁ Λ₁} hΑ₁ hΛ₁ hallτc => ?_) hR'
              (subset_refl _) hΛ hallτ'
            have hpE : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p' τ_p := by
              rcases hp' with rfl | hp'
              case inl => exact BC.ExtSubtype.refl_ext p'
              case inr => exact hp'
            have hcη : Chain D Δ (.ext Γ) (ηs : Multiset Lifetime) ∅ .regular τ_c c' :=
              hcc.mono_budget (fun γ => by
                simpa using Multiset.le_iff_count.mp hbud γ)
            have hsubR : Subtype D Δ (.ext Γ) Α₁ Λ₁ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs)
                (.deadMutBorrow β' τ_p_0 p' τ_c_0 c' ηs) :=
              .deadMutBorrow rfl rfl hβ' (toExtSealE hpE) hcη
            exact ⟨_, hsubR, (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
              (hwf.mono_alpha hΑ₁).subtype hD hsubR,
              by
                simp only [Value.liveTransportWork, bcValueWork,
                  BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                have := sizeOf_le_coe β'
                omega,
              ⟨(by have h := hallτc; avl_simp at h; exact h.1), hvalid.2.1,
                (by have h := hallτc; avl_simp at h; exact h.2.1), hvalid.2.2.2.1,
                (by have h := hallτc; avl_simp at h; exact h.2.2)⟩,
              fun _ _ => Nat.zero_le _,
              by simp only [Value.resTrueCount, Nat.zero_le],
              by simp only [Value.hiddenAdt, subset_refl],
              by simp only [Value.cyclicSet, subset_refl],
              by simp only [Value.retained]⟩
        | activatedResLoan hv =>
          rename_i α β τ_p τ_c τ_f v_l
          subst hv
          have hαd : BC.LftDead (Γ : BC.LftCtx) α := hwf.1
          -- Subtype-ActivatedReservedLoan takes the chain from the image as is
          have hfullη : Chain D Δ (.ext Γ) (ηs : Multiset Lifetime) Αx .regular
              (.resLoan α τ_p τ_c β τ_f) τ' := by
            have h := hfull.mono_budget (Y' := ((ηs : Multiset Lifetime) : LftMultiset))
              (fun γ => by simpa using Multiset.le_iff_count.mp hbud γ)
            simpa only [Value.toBC] using h
          obtain ⟨n, τs, Xs, h0, hn, -, hsteps⟩ := id hfullη
          have hsteps' : ∀ i, BC.ExtSubtype D Δ.toBC ⟨Γ, Xs i, ∅⟩ Αx .regular (τs i.castSucc)
              (τs i.succ) := by
            intro i
            have h := hsteps i
            rw [Chain.ext_ctx] at h
            exact h
          rcases resLoan_chain_aux n τs Xs hsteps' α β τ_p τ_c τ_f h0 with
            ⟨α', β', p', c', f', hlast, hα', hf'⟩ | ⟨i, hleft⟩
          case inr =>
            by_cases hbot : ∃ τ_b, τ' = .bot τ_b
            case pos =>
              -- the chain ends at a bottom type: Subtype-Bot, the loan forgotten through its
              -- typing (`typedForgettable₀`) from the forgettability of its type, read back
              -- from the bottom type along the step
              obtain ⟨τ_b, rfl⟩ := hbot
              have hwτ₁ : BC.Value.WellFormed D Δ.toBC τ₁ := by
                have h := htSelf.toHasType hex hdist
                rw [hctx] at h
                exact h.wf_fwd hD (hwf.weak hD).toBCWF
              have hforget₁ : BC.ExtForgettable D Δ.toBC (.ext Γ) none Αx false τ₁ :=
                BC.ExtForgettable.of_extSubtype hD hwτ₁ hstep.toExtSubtype
                  (fun β hβ => Or.inr (Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩)) (.bot rfl)
              exact transportTyped_botTarget hD htSelf hctx hex hwf hvalid hstep
                (typedForgettable₀ hD htSelf hctx hex hwf hdist hhidΓ hforget₁) hdist
            case neg =>
              -- TODO(exadt-w4): Key′ at a binding HasType-Tail at an activated reserved loan
              -- whose chain (typing chain, then the step) leaves the reserved-loan shape and
              -- does not end at a bottom type (closed above), e.g. by
              -- ExtSubtype-ReservedLoan-Activate inside the typing chain: the target is reached
              -- only through ActivatedReservedLoan-Left (a ghost of the payload at the loan's
              -- own future, whose further transport needs the payload's image disjoint from its
              -- hidden lists, the Exact residual's fact) with the activation's forgettability
              -- premise for the original borrow part in one context binding part of `ηs` (the
              -- typing chain may change that part over several binding steps).
              sorry
          case inl =>
            rw [hn] at hlast
            subst hlast
            have ht : HasType D Δ Γ Αx v_l (.mutLoan β' f') := hwf.2.2.2.trans_ext hf'
            have hsubR : Subtype D Δ (.ext Γ) Αx Λ (.activatedResLoan α τ_p τ_c β τ_f v_l ηs)
                (.activatedResLoan α' p' c' β' f' v_l ηs) :=
              .activatedResLoan rfl rfl hfullη (hαd.leDead hα') (.refl rfl) ht
            refine ⟨_, hsubR, by simp only [Value.toBC], hwf.subtype hD hsubR, ?_,
              ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
                (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid.2.2.1,
                (by have h := hallτ'; avl_simp at h; exact h.2.2.1),
                (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1),
                (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)⟩,
              fun _ _ => Nat.le_refl _, Nat.le_refl _,
              by simp only [Value.hiddenAdt, subset_refl],
              by simp only [Value.cyclicSet, subset_refl],
              by simp only [Value.retained]⟩
            simp only [Value.liveTransportWork, bcValueWork,
              BC.Value.mutLoan.sizeOf_spec, BC.Value.resLoan.sizeOf_spec,
              BC.LftVar.monadLift_eq_ofOpt]
            have := sizeOf_le_coe α'
            omega
      cases hstep
      case mutLoanSame hinner hsrc htgt =>
        subst hsrc htgt
        exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
          hnhτ' hdist hhidΓ
      case mutLoanRight hinner hforget hsrc htgt =>
        subst hsrc htgt
        exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
          hforget hsize hk hnhτ' hdist hhidΓ
      case shrLoanRight hinner hsrc htgt =>
        subst hsrc htgt
        exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
          hnhτ' hdist hhidΓ
      case resLoanRight hpc hcf _ _ hdead hcont htgt =>
        subst htgt
        exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
          hdist
      case resBorrowRight _ hcont htgt =>
        subst htgt
        exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
      case bot hcompat hwb hforget hsrc htgt =>
        subst hsrc htgt
        exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
      case refl | literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft
          | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft
          | resBorrowLeft | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt
          | cons | consAdt | adtStruct | adtStructAdt | fnPtr =>
        exact spineRoute
  case shrLoanHidden source w τ ℓ α hs ht₀ ih =>
    intro _ Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs
    have hΛInner : w.loanSet ⊆ insert ℓ Λ := by
      intro x hx
      exact Finset.mem_insert_of_mem (hΛ (by
        rw [Value.loanSet_shrLoan]
        exact Finset.mem_insert_of_mem hx))
    obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
      ih ht₀ hctx hex hΛInner hwf.2 hvalid.2 hallτ' hstep (by
          simp only [Value.liveTransportWork] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (by simpa only [Value.hiddenAdt] using hnhτ')
        (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist)
        (by hid_comp hhidΓ)
    refine ⟨.shrLoan false ℓ α w',
      .shrLoan rfl rfl (BC.LftLe.refl rfl) (fun h => nomatch h)
        (fun _ => Or.inl ⟨rfl, rfl⟩) (by simpa using hsubV),
      (by simpa only [Value.toBC] using hto'), ⟨hwf.1, hwf'⟩, ?_, ⟨hvalid.1, hvalid'⟩,
      fun Alpha hdead => by simpa only [Value.hardCount] using hclean' Alpha hdead,
      by simpa only [Value.resTrueCount] using hrc',
      by simpa only [Value.hiddenAdt] using hhid',
      by simpa only [Value.cyclicSet] using hcyc',
      by simp only [Value.retained, hret']⟩
    simp only [Value.liveTransportWork]
    omega
  case ghost source w τ ηs hs ht₀ ih =>
    intro _ Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs
    obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
      ih ht₀ hctx hex (by simpa only [Value.loanSet, Value.loans] using hΛ) hwf hvalid hallτ'
        hstep (by
          simp only [Value.liveTransportWork] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (by simpa only [Value.hiddenAdt] using hnhτ')
        (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist)
        (by hid_comp hhidΓ)
    refine ⟨.ghost w' ηs, .ghost rfl rfl hsubV,
      (by simpa only [Value.toBC] using hto'), hwf', ?_, hvalid',
      fun Alpha hdead => by simpa only [Value.hardCount] using hclean' Alpha hdead,
      by simpa only [Value.resTrueCount] using hrc',
      by simpa only [Value.hiddenAdt] using hhid',
      by simpa only [Value.cyclicSet] using hcyc',
      by simp only [Value.retained, hret']⟩
    simp only [Value.liveTransportWork]
    omega
  case box Γx Α Yx Ux source w target τ hs htg ht₀ ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    have boxStep : ∀ {τb' : BC.Value}, τ' = .box τb' → BC.ExtSubtypeTF D Δ.toBC Γ Α τ τb' →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.box w) τ' := by
      intro τb' hτ' hinner
      subst hτ'
      obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
        ih ht₀ hctx hex hΛ hwf hvalid (by avl_simp at hallτ'; exact hallτ') hinner (by
            simp only [Value.liveTransportWork, bcValueWork, BC.Value.box.sizeOf_spec] at hsize ⊢
            omega) (by simpa only [Value.resTrueCount] using hk)
          (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ')
          (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
      exact ⟨.box v', .box rfl rfl hsubV, (by simp only [Value.toBC, hto']), hwf',
        by
          simp only [Value.liveTransportWork, bcValueWork, BC.Value.box.sizeOf_spec] at hwork' ⊢
          omega,
        hvalid', fun Alpha hdead => hclean' Alpha hdead,
        by simpa only [Value.resTrueCount] using hrc',
        by simpa only [Value.hiddenAdt] using hhid',
        by simpa only [Value.cyclicSet] using hcyc',
        by simp only [Value.retained, hret']⟩
    cases hstep
    case refl heq => exact boxStep heq.symm (.refl rfl)
    case box hinner hsrc htgt =>
      injection hsrc with hsrc
      subst hsrc
      exact boxStep htgt hinner
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
        | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons | consAdt
        | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case ifThenElseTrue Γx Α Yx Ux Yv Uv source w target τi0 τo τw s hs htg _ _ _ _ _ ht₀ ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    have iteStep : ∀ {a b : BC.Value}, τ' = .ifThenElse s a b →
        BC.ExtSubtypeTF D Δ.toBC Γ Α τw a → BC.ExtSubtypeTF D Δ.toBC Γ Α τo b →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.ifThenElse s true w τi0 τo) τ' := by
      intro a b hτ' h₀ h₁
      subst hτ'
      obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
        ih ht₀ hctx hex (by simpa only [Value.loanSet, Value.loans] using hΛ) hwf.1 hvalid.1
          (by have h := hallτ'; avl_simp at h; exact h.1) h₀ (by
            simp only [Value.liveTransportWork, bcValueWork,
              BC.Value.ifThenElse.sizeOf_spec] at hsize ⊢
            omega) (by simpa only [Value.resTrueCount] using hk)
          (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ')
          (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
      refine ⟨.ifThenElse _ true inner' _ _, .ifThenElse rfl rfl hs (h₁.toExtSubtype),
        ?_, hwf.subtype hD (.ifThenElse rfl rfl hs (h₁.toExtSubtype)), ?_,
        ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.2)⟩, ?_,
        by simpa only [Value.resTrueCount] using hrc,
        by simpa only [Value.hiddenAdt] using hhid,
        by simpa only [Value.cyclicSet] using hcyc,
        by simp only [Value.retained, hret]⟩
      · simp only [Value.toBC, ↓reduceIte, he']
      · simp only [Value.liveTransportWork, bcValueWork,
          BC.Value.ifThenElse.sizeOf_spec] at hwork ⊢
        omega
      · intro Alpha hdead
        simpa only [Value.hardCount] using hcount Alpha hdead
    cases hstep
    case refl heq => exact iteStep heq.symm (.refl rfl) (.refl rfl)
    case ifThenElse h₀ h₁ hsrc htgt =>
      injection hsrc with hs₀ hsrc₀ hsrc₁
      subst hs₀ hsrc₀ hsrc₁
      exact iteStep htgt h₀ h₁
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | mutBorrow | shrBorrow
        | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons
        | consAdt | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case ifThenElseFalse Γx Α Yx Ux Yv Uv source w target τi0 τo τw s hs htg _ _ _ _ _ ht₀ ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    have iteStep : ∀ {a b : BC.Value}, τ' = .ifThenElse s a b →
        BC.ExtSubtypeTF D Δ.toBC Γ Α τo a → BC.ExtSubtypeTF D Δ.toBC Γ Α τw b →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.ifThenElse s false w τi0 τo) τ' := by
      intro a b hτ' h₀ h₁
      subst hτ'
      obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
        ih ht₀ hctx hex (by simpa only [Value.loanSet, Value.loans] using hΛ) hwf.1 hvalid.1
          (by have h := hallτ'; avl_simp at h; exact h.2) h₁ (by
            simp only [Value.liveTransportWork, bcValueWork,
              BC.Value.ifThenElse.sizeOf_spec] at hsize ⊢
            omega) (by simpa only [Value.resTrueCount] using hk)
          (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ')
          (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
      refine ⟨.ifThenElse _ false inner' _ _, .ifThenElse rfl rfl hs (h₀.toExtSubtype),
        ?_, hwf.subtype hD (.ifThenElse rfl rfl hs (h₀.toExtSubtype)), ?_,
        ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.1)⟩, ?_,
        by simpa only [Value.resTrueCount] using hrc,
        by simpa only [Value.hiddenAdt] using hhid,
        by simpa only [Value.cyclicSet] using hcyc,
        by simp only [Value.retained, hret]⟩
      · simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, he']
      · simp only [Value.liveTransportWork, bcValueWork,
          BC.Value.ifThenElse.sizeOf_spec] at hwork ⊢
        omega
      · intro Alpha hdead
        simpa only [Value.hardCount] using hcount Alpha hdead
    cases hstep
    case refl heq => exact iteStep heq.symm (.refl rfl) (.refl rfl)
    case ifThenElse h₀ h₁ hsrc htgt =>
      injection hsrc with hs₀ hsrc₀ hsrc₁
      subst hs₀ hsrc₀ hsrc₁
      exact iteStep htgt h₀ h₁
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | mutBorrow | shrBorrow
        | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons
        | consAdt | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case tuple Γx Α Yx Ux source target vs τs Ys Us hs htg hlen hlenY _ _ hlenU _ _ htyps ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    have tupleStep : ∀ {τs' : List BC.Value}, τ' = .tuple τs' →
        (hlen' : τs.length = τs'.length) →
        (∀ i (hi : i < τs.length), BC.ExtSubtypeTF D Δ.toBC Γ Α τs[i] τs'[i]) →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.tuple vs) τ' := by
      intro τs' hτ' hlen' hcomponents
      subst hτ'
      change Values.WellFormed D Δ Γ Α vs true at hwf
      change Values.AllValidLifetimesH Γ' Γh vs at hvalid
      have hallτs := hallτ'
      avl_simp at hallτs
      refine transportTuple_assemble (by omega) hΛ (fun i hi hi' Λ' hΛ' => ?_)
      exact ih i hi (by omega) (by omega) (by omega) (htyps i hi (by omega) (by omega) (by omega))
        (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
        (by simpa [BC.ExtLftCtx.withConsumed] using hex)
        hΛ' (Values.WellFormed.get hwf i hi) (Values.AllValidLifetimesH.get hvalid i hi)
        (BC.Values.AllValidLifetimes.get hallτs i hi') (hcomponents i (by omega))
        (by
          have hvWork := Values.liveTransportWork_get_le vs i hi
          have hτSize := BC.Value.getElem_size_lt τs' i hi'
          simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
          omega)
        (le_trans (Values.resTrueCount_get_le vs i hi)
          (by simpa only [Value.resTrueCount] using hk))
        (Disjoint.mono (lifetimes_tuple_get τs' i hi') (hiddenAdt_tuple_get vs i hi) hnhτ')
        (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
        (Read.hiddenOf_mem hhidΓ (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
    cases hstep
    case refl heq => exact tupleStep heq.symm rfl (fun _ _ => .refl rfl)
    case tuple hlen' hcomp hsrc htgt =>
      injection hsrc with hsrc
      subst hsrc
      exact tupleStep htgt hlen' hcomp
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
        | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons | consAdt
        | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case bot Γx Α Yx Ux Y₁ w target τ_b τc X htg _ _ _ _ _ _ hforget₀ hcompat _ =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst htg
    have hforgetV : Forgettable₀ D Δ (.ext Γ) Α false w := by
      rw [hctx] at hforget₀
      exact hforget₀
    have botStep : ∀ {τ_b' : BC.Value}, τ' = .bot τ_b' → CompatType D w τ_b' →
        BC.Value.WellFormed D Δ.toBC τ_b' →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ w τ' := by
      intro τ_b' hτ' hcv hwbR
      subst hτ'
      exact ⟨.bot (some w) _, .bot rfl rfl (.refl rfl) hforgetV hcv,
        (by simp only [Value.toBC]), ⟨hforgetV, hcv, hwf, hwbR⟩,
        by
          simp only [Value.liveTransportWork, bcValueWork, BC.Value.bot.sizeOf_spec]
          omega, hvalid,
        fun _ _ => Nat.le_refl _, Nat.le_refl _,
        by simp only [Value.hiddenAdt, subset_refl],
        by simp only [Value.cyclicSet, subset_refl],
        by simp only [Value.retained]⟩
    cases hstep
    case refl heq =>
      have hty : HasType D Δ Γ Α w (.bot τ_b) := by
        have h := htSelf.toHasType hex hdist
        rw [hctx] at h
        exact h
      exact botStep heq.symm hcompat
        (BC.Value.WellFormed.bot_iff.mp (hty.wf_fwd hD (hwf.weak hD).toBCWF))
    case bot hcompat' hwb _ hsrc htgt =>
      subst hsrc
      exact botStep htgt (BC.Compat.trans hcompat (BC.Compat.symm (BC.Compat.bot_right hcompat')))
        hwb
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
        | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons
        | consAdt | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case mutBorrow Γx Α Yx Ux Y_c U_c source target ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hs htg hαβ
      _ hprom _ _ _ _ hUY _ ht₀ _ =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    rw [hctx] at hαβ ht₀
    have hle₀ : BC.LftLe Γ α (some α₀) := hwf.1
    have hpromE : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p := by
      have h := hprom.unseal
      rw [hctx] at h
      exact h
    have hwτ₁ : BC.Value.WellFormed D Δ.toBC (.mutBorrow β τ'_p τ'_c) :=
      (hctx ▸ htSelf.toHasType hex hdist).wf_fwd hD (hwf.weak hD).toBCWF
    have ht₁ : HasTypeY D Δ Γx (BC.LftSet.filterLe Γ (some α₀) Α) Y_c U_c v_c τ'_c :=
      ht₀.retarget_alpha hUY (S := Y_c.toFinset ∪ Γx.consumed ∪ v_c.hiddenOf.toFinset) hex
        (fun γ hγ => by simp [hγ]) (fun γ hγ => by simp [hγ]) (fun γ hγ => by simp [hγ])
        (fun x hx => by
          obtain ⟨hv, hxα, y, hy, hxy⟩ := BC.LftSet.mem_filterLe.mp hx
          exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv, .trans hxα hle₀, y, hy, hxy⟩)))
    have mbStep : ∀ {γ : Option Lifetime} {τ''_p τ''_c : BC.Value},
        τ' = .mutBorrow γ τ''_p τ''_c → BC.LftGe Γ β γ →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ''_p τ'_p →
        BC.ExtSubtypeTF D Δ.toBC Γ (BC.LftSet.filterLe Γ (some α₀) Α) τ'_c τ''_c →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) τ' := by
      intro γ τ''_p τ''_c hτ' hβγ hp hc
      subst hτ'
      have hwτ' : BC.Value.WellFormed D Δ.toBC (.mutBorrow γ τ''_p τ''_c) :=
        hstep.toExtSubtype.wf_fwd hD hwτ₁
      have hallτ's := hallτ'
      avl_simp at hallτ's
      have hΛInner : v_c.loanSet ⊆ insert ℓ Λ := by
        intro x hx
        exact Finset.mem_insert_of_mem (hΛ (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert_of_mem hx))
      obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
        ihn (v_c.liveTransportWork + bcValueWork τ''_c + 1) (by
            simp only [Value.liveTransportWork, bcValueWork,
              BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
            omega) ht₁ hctx hex hΛInner hwf.2.2.2.1 hvalid.2.2.2.2 hallτ's.2.2 hc (by omega)
          (by simpa only [Value.resTrueCount] using hk)
          (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ')
          (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
      have hcompat' : BC.Compat D τ''_c τ''_p :=
        BC.Compat.symm (BC.Value.WellFormed.mutBorrow_iff.mp hwτ').1
      exact ⟨.mutBorrow ℓ α₀ γ τ_p_0 τ''_p v',
        .mutBorrow rfl rfl (BC.LftLe.trans hβγ hαβ) (toExtSealE (BC.ExtSubtype.trans_ext hp hpromE))
          hsubV,
        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']),
        ⟨BC.LftLe.trans hβγ (BC.LftLe.trans hαβ hle₀),
          (by simpa only [CompatType, hto'] using hcompat'),
          BC.ExtSubtype.trans_ext hp (BC.ExtSubtype.trans_ext hpromE hwf.2.2.1), hwf',
          (BC.Value.WellFormed.mutBorrow_iff.mp hwτ').2.1⟩,
        by
          simp only [Value.liveTransportWork, bcValueWork,
            BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
          have := sizeOf_le_coe γ
          omega,
        ⟨hvalid.1, hallτ's.1, hvalid.2.2.1, hallτ's.2.1, hvalid'⟩,
        fun Alpha hdead => by
          have h := hclean' Alpha hdead
          simp only [Value.hardCount]
          omega,
        by simpa only [Value.resTrueCount] using hrc',
        by simpa only [Value.hiddenAdt] using hhid',
        by simpa only [Value.cyclicSet] using hcyc',
        by simp only [Value.retained, hret']⟩
    cases hstep
    case refl heq =>
      exact mbStep heq.symm (BC.LftLe.refl rfl)
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_ext _ _))
        (.refl rfl)
    case mutBorrow _ hβγ hp hc hsrc htgt =>
      injection hsrc with hsrcα hsrcp hsrcc
      simp only [BC.LftVar.monadLift_inj] at hsrcα
      subst hsrcα hsrcp hsrcc
      exact mbStep htgt hβγ hp.toExtSubtype
        (hc.retarget_alpha (BC.AlphaRetarget.filterLe_le (BC.LftLe.trans hαβ hle₀)))
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | shrBorrow
        | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons
        | consAdt | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case resLoan Γx Α Yx Ux Y_c U_c source target ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f
      τ_s v_c hs htg hαα' hββ' _ hprom hfut _ _ _ _ _ _ hUY _ ht₀ _ =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    rw [hctx] at hαα' hββ' ht₀
    have hle₀ : BC.LftLe Γ α (some α₀) := hwf.1
    have hpromE : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p := by
      have h := hprom.unseal
      rw [hctx] at h
      exact h
    have hfutE : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (latestFuture τ_f τ_s) τ'_f := by
      have h := hfut.unseal
      rw [hctx] at h
      exact h
    have ht₁ : HasTypeY D Δ Γx (BC.LftSet.filterLe Γ (some α₀) Α) Y_c U_c v_c τ'_c :=
      ht₀.retarget_alpha hUY (S := Y_c.toFinset ∪ Γx.consumed ∪ v_c.hiddenOf.toFinset) hex
        (fun γ hγ => by simp [hγ]) (fun γ hγ => by simp [hγ]) (fun γ hγ => by simp [hγ])
        (fun x hx => by
          obtain ⟨hv, hxα, y, hy, hxy⟩ := BC.LftSet.mem_filterLe.mp hx
          exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv, .trans hxα hle₀, y, hy, hxy⟩)))
    have rlStep : ∀ {α'' β'' : Option Lifetime} {τ''_p τ''_c τ''_f : BC.Value},
        τ' = .resLoan α'' τ''_p τ''_c β'' τ''_f → BC.LftGe Γ α' α'' → BC.LftLe Γ β' β'' →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ''_p τ'_p →
        BC.ExtSubtypeTF D Δ.toBC Γ (BC.LftSet.filterLe Γ (some α₀) Α) τ'_c τ''_c →
        BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ'_f τ''_f →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s) τ' := by
      intro α'' β'' τ''_p τ''_c τ''_f hτ' hα'' hβ'' hp hc hf
      subst hτ'
      have hallτ's := hallτ'
      avl_simp at hallτ's
      have hΛc : v_c.loanSet ⊆ insert ℓ Λ := by
        intro l hl
        exact Finset.mem_insert_of_mem (hΛ (by
          simpa only [Value.loanSet, Value.loans, List.toFinset_cons,
            List.toFinset_append, Finset.mem_insert, Finset.mem_union]
            using Or.inr hl))
      obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
        ihn (v_c.liveTransportWork + bcValueWork τ''_c + 1) (by
            simp only [Value.liveTransportWork, bcValueWork, ↓reduceIte,
              BC.Value.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
            omega) ht₁ hctx hex hΛc hwf.2.2.2.1 hvalid.2.2.2.2.1 hallτ's.2.2.2.1 hc (by omega)
          (by simp only [Value.resTrueCount] at hk; omega)
          (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ')
          (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
      have hseq := subtypeSequence.append_one_ext hwf.2.2.2.2.2.2.1
        (BC.ExtSubtype.trans_ext hfutE hf)
      have hsubR : Subtype D Δ (.ext Γ) Α Λ
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s)
          (.resLoan true ℓ α₀ α'' τ''_p v' true β₀ β'' τ_f (τ_s ++ [τ''_f])) :=
        .resLoan rfl rfl (BC.LftLe.trans hα'' hαα') (BC.LftLe.trans hββ' hβ'')
          (toExtSealE (BC.ExtSubtype.trans_ext hp hpromE)) hsubV (List.prefix_append _ _) hseq
          (by simp) (by simp) (by simp) (by simp)
      refine ⟨_, hsubR, ?_, hwf.subtype hD hsubR, ?_, ?_, ?_, ?_,
        by simpa only [Value.hiddenAdt] using hhid',
        by simpa only [Value.cyclicSet] using hcyc',
        by simp only [Value.retained, hret']⟩
      · simp only [Value.toBC, hto', latestFuture_append_one, BC.LftVar.monadLift_eq_ofOpt]
      · simp only [Value.liveTransportWork, bcListWork_append_one, ↓reduceIte,
          bcValueWork, BC.Value.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
        have := sizeOf_le_coe α''
        have := sizeOf_le_coe β''
        omega
      · refine ⟨hvalid.1, hallτ's.1, hvalid.2.2.1, hallτ's.2.1, hvalid', hallτ's.2.2.1,
          hvalid.2.2.2.2.2.2.1, ?_⟩
        intro σ hσ
        rcases List.mem_append.mp hσ with hσ | hσ
        · exact hvalid.2.2.2.2.2.2.2 σ hσ
        · exact List.mem_singleton.mp hσ ▸ hallτ's.2.2.2.2
      · intro Alpha hdead
        have hh := hclean' Alpha hdead
        simp only [Value.hardCount]
        omega
      · simp only [Value.resTrueCount]
        omega
    cases hstep
    case refl heq =>
      exact rlStep heq.symm (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_ext _ _)) (.refl rfl)
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_ext _ _))
    case resLoan _ hα'' hβ'' hp hc hf hsrc htgt =>
      injection hsrc with hsrcα hsrcp hsrcc hsrcβ hsrcf
      simp only [BC.LftVar.monadLift_inj] at hsrcα hsrcβ
      subst hsrcα hsrcp hsrcc hsrcβ hsrcf
      exact rlStep htgt hα'' hβ'' hp.toExtSubtype
        (hc.retarget_alpha (BC.AlphaRetarget.filterLe_le (BC.LftLe.trans hαα' hle₀)))
        hf.toExtSubtype
    case resLoanLeft =>
      -- TODO(exadt-w4): Key′ at HasType-ReservedLoan followed by ReservedLoan-Left. `key`
      -- settles the loan by transporting its content to an erasure of the step's current
      -- type, at a smaller count of pending reservations (`ihk`, not available to Key′,
      -- which runs at a fixed count), and needs the content's image free of its hidden
      -- lists, which the typing does not give.
      sorry
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
        | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons
        | consAdt | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case cyclicMutBorrow Γx Α Yx Ux Y₂ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hs htg hαβ _ hprom _ _ hY₂h _ _ hY₂disj hch _ _ htc _ =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    rw [hctx] at hαβ
    have hpromE : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p := by
      have h := hprom.unseal
      rw [hctx] at h
      exact h
    have hchE : Chain D Δ (.ext Γ) Y₂ ∅ .regular τ_c τ'_c := hch.toExt hctx hex
    have htcE : HasType D Δ Γ ∅ v_c τ'_c := by
      have h : HasType D Δ Γx.ctx ∅ v_c τ'_c := htc
      rw [hctx] at h
      exact h
    have cmbStep : ∀ {γ : Option Lifetime} {τ''_p τ''_c : BC.Value},
        τ' = .mutBorrow γ τ''_p τ''_c → BC.LftGe Γ β γ →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ''_p τ'_p →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_c τ''_c →
        Y₂.toFinset ∩ (optLftSet [α, γ] ∪ τ_p.lifetimes ∪ τ''_p.lifetimes) = ∅ →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ
          (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) τ' := by
      intro γ τ''_p τ''_c hτ' hβγ hp hc hY
      subst hτ'
      have hallτ's := hallτ'
      avl_simp at hallτ's
      have hsubR : Subtype D Δ (.ext Γ) Α Λ
          (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
          (.cyclicMutBorrow ℓ Α_c γ τ_p_0 τ''_p τ_c_0 τ''_c v_c) :=
        .cyclicMutBorrow rfl rfl (BC.LftLe.trans hβγ hαβ)
          (toExtSealE (BC.ExtSubtype.trans_ext hp hpromE)) (hchE.snoc hc) hY₂h hY (.refl rfl)
          (HasType.trans_ext htcE hc)
      refine ⟨_, hsubR, by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt],
        hwf.subtype hD hsubR, ?_,
        ⟨hallτ's.1, hvalid.2.1, hvalid.2.2.1, hallτ's.2.1, hvalid.2.2.2.2.1, hallτ's.2.2,
          hvalid.2.2.2.2.2.2⟩,
        fun _ _ => Nat.le_refl _, Nat.le_refl _,
        by simp only [Value.hiddenAdt, subset_refl],
        by simp only [Value.cyclicSet, subset_refl],
        by simp only [Value.retained]⟩
      simp only [Value.liveTransportWork, bcValueWork,
        BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
      have := sizeOf_le_coe γ
      omega
    cases hstep
    case refl heq =>
      exact cmbStep heq.symm (BC.LftLe.refl rfl)
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_ext _ _))
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_ext _ _)) hY₂disj
    case mutBorrow _ hβγ hp hc hsrc htgt =>
      injection hsrc with hsrcα hsrcp hsrcc
      simp only [BC.LftVar.monadLift_inj] at hsrcα
      subst hsrcα hsrcp hsrcc
      rename_i γ τ''_p τ''_c _
      have hc' : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_c τ''_c :=
        (hc.retarget_alpha (alphaRetarget_filterLe_dead (hwf.2.1.leDead hαβ))).toExtSubtype
      by_cases hY : Y₂.toFinset ∩ (optLftSet [α, γ] ∪ τ_p.lifetimes ∪ τ''_p.lifetimes) = ∅
      case pos =>
        exact cmbStep htgt hβγ hp.toExtSubtype hc' hY
      case neg =>
        -- TODO(exadt-w4): Key′ at HasType-CyclicMutableBorrow (binding chain `Y₂`) followed by
        -- Subtype-MutableBorrow: Subtype-CyclicMutableBorrow needs the new lifetime and promise
        -- of the target to avoid `Y₂ ⊆ hidden(v_c)`. The target avoids `hidden_adt(v_c)`; its
        -- meeting with the retained part of `Y₂` is excluded by no hypothesis (as for the
        -- hidden-lifetime MutableLoan-Right case).
        sorry
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | shrBorrow
        | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt | cons
        | consAdt | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case cons Γx Α Yx Ux source target T nc αs? τs υs ηs τs' Ys Us hs htg hlen _ _ _ _ _ _ htyps
      ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg
    obtain ⟨T_d, hd, hshape, -, -, -, hconsη, -⟩ := hwf.1
    have hnone := hshape.mp rfl
    subst hnone
    /- The fields, transported along their typings (structural recursion) to the targets `μs`
       of their steps. -/
    have fieldsStep : ∀ {μs : List BC.Value} (hlenμ : μs.length = υs.length),
        BC.Values.AllValidLifetimes Γ' μs →
        (∀ k (hk : k < τs'.length) (hk' : k < μs.length),
          BC.ExtSubtypeTF D Δ.toBC Γ Α τs'[k] μs[k]) →
        Values.liveTransportWork υs + bcListWork μs < n →
        (∀ k (hk : k < μs.length) (hk' : k < υs.length),
          Disjoint μs[k].lifetimes υs[k].hiddenAdt) →
        ∃ outs : List Value, ∃ hlenOut : outs.length = υs.length,
          (∀ k (hk : k < υs.length),
            Subtype D Δ (.ext Γ) Α
              ((Λ ∪ (Value.tuple (υs.take k ++ υs.drop (k + 1))).loanSet) ∪
                (Value.tuple (outs.take k)).loanSet) υs[k] (outs[k]'(by omega))) ∧
          (∀ k (hk : k < outs.length), outs[k].toBC = μs[k]'(by omega)) ∧
          Values.WellFormed D Δ Γ Α outs true ∧
          Values.liveTransportWork outs ≤ Values.liveTransportWork υs + bcListWork μs ∧
          Values.AllValidLifetimesH Γ' Γh outs ∧
          (∀ (Alpha : Finset Lifetime), (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            Values.hardCount Alpha outs ≤ Values.hardCount Alpha υs) ∧
          Values.resTrueCount outs ≤ Values.resTrueCount υs ∧
          (∀ i (hi : i < outs.length), outs[i].hiddenAdt ⊆ (υs[i]'(by omega)).hiddenAdt) ∧
          (∀ i (hi : i < outs.length), outs[i].cyclicSet ⊆ (υs[i]'(by omega)).cyclicSet) ∧
          (∀ i (hi : i < outs.length), outs[i].retained = (υs[i]'(by omega)).retained) := by
      intro μs hlenμ hallμs hfields hsizeμ hnhμ
      exact transportFields_build hlenμ hΛ (fun i hi hi' Λ' hΛ' =>
        ih i hi (by omega) (by omega) (by omega) (htyps i hi (by omega) (by omega) (by omega))
          (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
          (by simpa [BC.ExtLftCtx.withConsumed] using hex)
          hΛ' (Values.WellFormed.get hwf.2.1 i hi) (Values.AllValidLifetimesH.get hvalid.1 i hi)
          (BC.Values.AllValidLifetimes.get hallμs i hi') (hfields i (by omega) hi')
          (by
            have hvWork := Values.liveTransportWork_get_le υs i hi
            have hbc := bcListWork_get_le μs i hi'
            omega)
          (le_trans (Values.resTrueCount_get_le υs i hi)
            (by simpa only [Value.resTrueCount] using hk))
          (hnhμ i hi' hi)
          (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
          (Read.hiddenOf_mem hhidΓ (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))))
    have consStep : ∀ {τs'' μs : List BC.Value}, τ' = .cons T nc τs'' μs →
        (hlenτ : τs.length = τs''.length) → (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs''[j]) →
        (hlenμ : μs.length = υs.length) →
        (∀ k (hk : k < τs'.length) (hk' : k < μs.length),
          BC.ExtSubtypeTF D Δ.toBC Γ Α τs'[k] μs[k]) →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.adt T nc true none τs υs ηs) τ' := by
      intro τs'' μs hτ' hlenτ hargs hlenμ hfields
      subst hτ'
      have hallμs : BC.Values.AllValidLifetimes Γ' μs := by
        avl_simp at hallτ'
        exact hallτ'
      have hbcWork := bcListWork_le_sizeOf μs
      obtain ⟨outs, hlenOut, hsubs, htos, -, hworkOut, hvalidOut, hcleanOut, hrcOut, hhidOut,
          hcycOut, hretOut⟩ := fieldsStep hlenμ hallμs hfields
        (by
          simp only [Value.liveTransportWork, bcValueWork, BC.Value.cons.sizeOf_spec] at hsize
          omega)
        (fun k hk hk' => Disjoint.mono (lifetimes_cons_get _ _ _ _ k hk)
          (hiddenAdt_adt_get υs ηs k hk') hnhτ')
      have hsubR : Subtype D Δ (.ext Γ) Α Λ (.adt T nc true none τs υs ηs)
          (.adt T nc true none τs'' outs ηs) :=
        .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp) hlenOut.symm
          (fun k hk => hsubs k hk) (by simp)
      refine ⟨_, hsubR,
        (by
          simp only [Value.toBC]
          exact congrArg (BC.Value.cons T nc τs'')
            (Values.toBC_map_eq (by omega) (fun k hk => htos k hk))),
        hwf.subtype hD hsubR, ?_, ⟨hvalidOut, hvalid.2⟩, ?_, ?_,
        hiddenAdt_adt_pointwise hlenOut hhidOut, cyclicSet_adt_pointwise hlenOut hcycOut,
        by
          simp only [Value.retained]
          exact retained_foldl_congr hlenOut hretOut⟩
      · simp only [Value.liveTransportWork, bcValueWork, BC.Value.cons.sizeOf_spec]
        omega
      · intro Alpha hdead
        have h := hcleanOut Alpha hdead
        simpa only [Value.hardCount] using h
      · simpa only [Value.resTrueCount] using hrcOut
    cases hstep
    case refl heq =>
      exact consStep heq.symm rfl (fun j hj => BC.Compat.refl rfl) hlen
        (fun _ _ _ => .refl rfl)
    case cons hlenτ hargs hlenμ _ hfields hsrc htgt =>
      injection hsrc with hsrcT hsrcn hsrcτ hsrcμ
      subst hsrcT hsrcn hsrcτ hsrcμ
      exact consStep htgt hlenτ hargs (by omega) (fun k hk _ => hfields k hk)
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat hwb hdist hhidΓ
    case consAdt τf hd' hlenα hlenτ hargs _ hnlt hnoex hft hlenυ hfields hsrc htgt =>
      injection hsrc with hsrcT hsrcn hsrcτ hsrcμ
      subst hsrcT hsrcn hsrcτ hsrcμ htgt hft
      rename_i αs' τs'' _
      obtain rfl := hd.unique hd'
      -- a constructor without existential lifetimes hides no lifetime
      obtain rfl : ηs = [] := by
        rcases hconsη rfl with h | h
        · exact h
        · simpa [hnoex] using h
      /- The fields keep their values: each is typed at its declared field type by its typing
         followed by the step. -/
      have hhasType : ∀ k (hk : k < υs.length)
          (hk' : k < (T_d.fieldTypes nc αs' τs'' []).length),
          HasType D Δ Γ Α υs[k] (T_d.fieldTypes nc αs' τs'' [])[k] := by
        intro k hk hk'
        have hdk : υs[k].HiddenDistinct :=
          hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
        have h := (htyps k hk (by omega) (by omega) (by omega)).toHasType
          (by simpa [BC.ExtLftCtx.withConsumed] using hex) hdk
        simp only [BC.ExtLftCtx.withConsumed, hctx] at h
        exact h.trans_ext (hfields k (by omega)).toExtSubtype
      have hsubR : Subtype D Δ (.ext Γ) Α Λ (.adt T nc true none τs υs [])
          (.adt T nc false (some αs') τs'' υs []) :=
        .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp) rfl (fun k _ => .refl rfl)
          (fun _ => ⟨T_d, αs', rfl, hd, hlenα, hnlt, by simp [hnoex], by simp,
            fun τf hτf k hk hk' => by
              subst hτf
              exact hhasType k (by simpa using hk) hk'⟩)
      refine ⟨_, hsubR, (by simp only [Value.toBC, coeLfts_eq_map]), hwf.subtype hD hsubR, ?_,
        ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
        by simp only [Value.hiddenAdt, subset_refl],
        by simp only [Value.cyclicSet, subset_refl],
        by simp only [Value.retained]⟩
      · simp only [Value.liveTransportWork]
        omega
      · simp only [Value.AllValidLifetimesH] at hvalid ⊢
        rw [BC.Value.AllValidLifetimes_adt] at hallτ'
        refine ⟨liveLfts_of_validOrBound hallτ'.1, ?_, hvalid⟩
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact hallτ'.2 _ (List.getElem_mem hj)
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
        | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | adt
        | adtStruct | adtStructAdt | fnPtr =>
      simp only [reduceCtorEq] at *
  case fold Γx Α Yx Ux source target T T_d nc αs? αs' τs τs' υs ηs τf Ys Us hs htg hd hnlt
      hlenα hlenτ hcompat hηlen _ _ _ _ hηdisj hft _ _ _ _ _ _ _ _ htyps ih =>
    intro htSelf Γ Λ τ' hctx hex hΛ hwf hvalid hallτ' hstep hsize hk hnhτ' hdist hhidΓ
    subst hs htg hft
    obtain ⟨T_d₀, hd₀, hshape, -, hlenτs, -⟩ := hwf.1
    have hnone := hshape.mp rfl
    subst hnone
    obtain rfl := hd.unique hd₀
    have hwτ₁ : BC.Value.WellFormed D Δ.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
      (hctx ▸ htSelf.toHasType hex hdist).wf_fwd hD (hwf.weak hD).toBCWF
    have hwτs' : ∀ t ∈ τs', t.WellFormed D Δ.toBC := (BC.Value.WellFormed.adt_iff.mp hwτ₁).2.1
    /- Each field is typed at its declared field type by its own typing. -/
    have hfieldTy : ∀ k (hk : k < υs.length)
        (hk' : k < (T_d.fieldTypes nc αs' τs' (ηs.map some)).length),
        HasType D Δ Γ Α υs[k] (T_d.fieldTypes nc αs' τs' (ηs.map some))[k] := by
      intro k hk hk'
      have hdk : υs[k].HiddenDistinct :=
        hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
      have h := (htyps k hk hk' (by omega) (by omega)).toHasType
        (by simpa [BC.ExtLftCtx.withConsumed] using hex) hdk
      simp only [BC.ExtLftCtx.withConsumed, hctx] at h
      exact h
    /- Folding the constructor application at the target's arguments (Subtype-Adt to a folded
       value); the fields keep their values. -/
    have foldStep : ∀ {αs'' : List (Option Lifetime)} {τs'' : List BC.Value},
        τ' = .adt T (αs''.map BC.LftVar.ofOpt) τs'' → αs''.length = T_d.lifetimes.length →
        (hlenτ'' : τs.length = τs''.length) → (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs''[j]) →
        (∀ k (hk : k < υs.length)
          (hk' : k < (T_d.fieldTypes nc αs'' τs'' (ηs.map some)).length),
          HasType D Δ Γ Α υs[k] (T_d.fieldTypes nc αs'' τs'' (ηs.map some))[k]) →
        TransportKeyConcl D Δ Γ' Γh Γ Α Λ (.adt T nc true none τs υs ηs) τ' := by
      intro αs'' τs'' hτ' hlenα'' hlenτ'' hargs hty
      subst hτ'
      have hηd : ηs.toFinset ∩ (optLftSet αs'' ∪ tyLftsUnion τs'') = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxη hx
        exact Finset.disjoint_left.mp hnhτ' (mem_adt_lifetimes hx)
          (by simp only [Value.hiddenAdt, Finset.mem_union]; exact Or.inr hxη)
      have hsubR : Subtype D Δ (.ext Γ) Α Λ (.adt T nc true none τs υs ηs)
          (.adt T nc false (some αs'') τs'' υs ηs) :=
        .adt rfl rfl (by simp) (by simp) hlenτ'' hargs (by simp) rfl (fun k _ => .refl rfl)
          (fun _ => ⟨T_d, αs'', rfl, hd, hlenα'', hnlt, hηlen, fun _ => hηd,
            fun τf hτf k hk hk' => by
              subst hτf
              exact hty k (by simpa using hk) hk'⟩)
      refine ⟨_, hsubR, (by simp only [Value.toBC, coeLfts_eq_map]), hwf.subtype hD hsubR, ?_,
        ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
        by simp only [Value.hiddenAdt, subset_refl],
        by simp only [Value.cyclicSet, subset_refl],
        by simp only [Value.retained]⟩
      · simp only [Value.liveTransportWork]
        omega
      · simp only [Value.AllValidLifetimesH] at hvalid ⊢
        rw [BC.Value.AllValidLifetimes_adt] at hallτ'
        refine ⟨liveLfts_of_validOrBound hallτ'.1, ?_, hvalid⟩
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact hallτ'.2 _ (List.getElem_mem hj)
    cases hstep
    case refl heq =>
      exact foldStep heq.symm hlenα hlenτ hcompat hfieldTy
    case adt T_d' αsx αs'' τsx τs'' hd' hlenα' hlenτ' hwτs'' _ hlft hargs hcall hsrc htgt =>
      injection hsrc with hsrcT hsrcα hsrcτ
      rw [BC.LftVar.map_ofOpt_inj] at hsrcα
      subst hsrcT hsrcα hsrcτ
      obtain rfl := hd.unique hd'
      have hτE : ∀ j (hj : j < τs'.length),
          BC.ExtSubtypeV D Δ.toBC (.ext Γ) (T_d.extAdtMode j .regular)
            (T_d.tyVarVariance j) τs'[j] τs''[j] := by
        intro j hj
        unfold BC.TypeDecl.extAdtMode
        split
        · exact (hcall j hj ‹_›).toExtV
        · exact (hargs j hj).toExtSubtypeV
      have hwτs'' : ∀ t ∈ τs'', t.WellFormed D Δ.toBC := fun t ht => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        exact hwτs'' j hj
      have hcompArgs : ∀ j (hj : j < τs'.length), BC.Compat D τs'[j] τs''[j] := by
        intro j hj
        exact BC.Compat.ofShapeRec
          ((BC.Value.WellFormedL.adt_iff.mp hwτ₁.toL).2 _ (List.getElem_mem hj))
          (hwτs'' _ (List.getElem_mem (by omega))).toL
          (BC.Value.WellFormed.closed _ (hwτs' _ (List.getElem_mem hj)))
          (BC.Value.WellFormed.closed _ (hwτs'' _ (List.getElem_mem (by omega))))
          (hargs j hj).toExtSubtypeV.toShape
      have hfsub := BC.TypeDecl.fieldTypes_extSubtype_regular (Α := Α) (n := nc) hD hd
        (ηs.map some) hlenα' hlft (by omega) hlenτ' hτE hwτs' hwτs''
      exact foldStep htgt (by omega) (by omega)
        (fun j hj => (hcompat j hj).trans (hcompArgs j (by omega)))
        (fun k hk hk' => (hfieldTy k hk (by simpa [BC.TypeDecl.fieldTypes] using hk')).trans_ext
          (hfsub k (by simpa [BC.TypeDecl.fieldTypes] using hk')))
    case adtStructAdt T' T_d' αsx αs'' τsx τs'' hd' hone hnoex _ hlenα'' hlenτ' hargs _ _
        hfields hsrc htgt =>
      injection hsrc with hsrcT hsrcα hsrcτ
      rw [BC.LftVar.map_ofOpt_inj] at hsrcα
      subst hsrcT hsrcα hsrcτ
      obtain rfl := hd.unique hd'
      -- a structure: the constructor is `0` and has no existential lifetime
      obtain rfl : nc = 0 := by omega
      obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa [hnoex] using hηlen)
      exact foldStep htgt hlenα'' (by omega)
        (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
        (fun k hk hk' => (hfieldTy k hk (by simpa [BC.TypeDecl.fieldTypes] using hk')).trans_ext
          (hfields k (by simpa [BC.TypeDecl.fieldTypes] using hk')).toExtSubtype)
    case adtStruct T' T_d' αsx τsx τs'' μs τf' hd' _ hone hnoex hlenτ' hargs hft' hlenυ' _ _
        hfields hsrc htgt =>
      injection hsrc with hsrcT hsrcα hsrcτ
      rw [BC.LftVar.map_ofOpt_inj] at hsrcα
      subst hsrcT hsrcα hsrcτ htgt hft'
      obtain rfl := hd.unique hd'
      -- a structure: the constructor is `0` and has no existential lifetime
      obtain rfl : nc = 0 := by omega
      obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa [hnoex] using hηlen)
      /- Unfolding back to the constructor application: the fields, typed at the declared field
         types, are transported along their typings to the fields of the target. -/
      have hlenf := fieldTypes_length (T_d := T_d) (n := 0) (αs := αs') (τs := τs')
        (γs := [])
      have hlenf' := fieldTypes_length (T_d := T_d) (n := 0) (αs := αs') (τs := τs')
        (γs := List.map some [])
      have hlenμ : μs.length = υs.length := by omega
      have hallμs : BC.Values.AllValidLifetimes Γ' μs := by
        avl_simp at hallτ'
        exact hallτ'
      have hbcWork := bcListWork_le_sizeOf μs
      have hsizeμ : Values.liveTransportWork υs + bcListWork μs < n := by
        simp only [Value.liveTransportWork, bcValueWork, BC.Value.cons.sizeOf_spec] at hsize
        omega
      obtain ⟨outs, hlenOut, hsubs, htos, -, hworkOut, hvalidOut, hcleanOut, hrcOut, hhidOut,
          hcycOut, hretOut⟩ := transportFields_build hlenμ hΛ (fun i hi hi' Λ' hΛ' =>
        ih i hi (by omega) (by omega) (by omega) (htyps i hi (by omega) (by omega) (by omega))
          (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
          (by simpa [BC.ExtLftCtx.withConsumed] using hex)
          hΛ' (Values.WellFormed.get hwf.2.1 i hi) (Values.AllValidLifetimesH.get hvalid.1 i hi)
          (BC.Values.AllValidLifetimes.get hallμs i hi') (hfields i (by omega))
          (by
            have hvWork := Values.liveTransportWork_get_le υs i hi
            have hbc := bcListWork_get_le μs i hi'
            omega)
          (le_trans (Values.resTrueCount_get_le υs i hi)
            (by simpa only [Value.resTrueCount] using hk))
          (Disjoint.mono (lifetimes_cons_get _ _ _ _ i hi') (hiddenAdt_adt_get υs [] i hi) hnhτ')
          (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
          (Read.hiddenOf_mem hhidΓ (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))))
      have hsubR : Subtype D Δ (.ext Γ) Α Λ (.adt T 0 true none τs υs [])
          (.adt T 0 true none τs'' outs []) :=
        .adt rfl rfl (by simp) (by simp) (by omega)
          (fun j hj => (hcompat j hj).trans (hargs j (by omega))) (by simp) hlenOut.symm
          (fun k hk => hsubs k hk) (by simp)
      refine ⟨_, hsubR,
        (by
          simp only [Value.toBC]
          exact congrArg (BC.Value.cons T 0 τs'')
            (Values.toBC_map_eq (by omega) (fun k hk => htos k hk))),
        hwf.subtype hD hsubR, ?_, ⟨hvalidOut, hvalid.2⟩, ?_, ?_,
        hiddenAdt_adt_pointwise hlenOut hhidOut, cyclicSet_adt_pointwise hlenOut hcycOut,
        by
          simp only [Value.retained]
          exact retained_foldl_congr hlenOut hretOut⟩
      · simp only [Value.liveTransportWork, bcValueWork, BC.Value.cons.sizeOf_spec]
        omega
      · intro Alpha hdead
        have h := hcleanOut Alpha hdead
        simpa only [Value.hardCount] using h
      · simpa only [Value.resTrueCount] using hrcOut
    case mutLoanSame hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanSame ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case mutLoanRight hinner hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_mutLoanRight hD ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner
        hforget hsize hk hnhτ' hdist hhidΓ
    case shrLoanRight hinner hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_shrLoanRight ihn htSelf hctx hex hΛ hwf hvalid hallτ' hinner hsize hk
        hnhτ' hdist hhidΓ
    case resLoanRight hpc hcf _ _ hdead hcont htgt =>
      subst htgt
      exact transportTyped_resLoanRight hD htSelf hctx hex hwf hvalid hallτ' hdead hpc hcf hcont
        hdist
    case resBorrowRight _ hcont htgt =>
      subst htgt
      exact transportTyped_resBorrowRight hD htSelf hctx hex hwf hvalid hallτ' hcont hdist
    case bot hcompat' hwb hforget hsrc htgt =>
      subst hsrc htgt
      exact transportTyped_bot hD htSelf hctx hex hwf hvalid hforget hcompat' hwb hdist hhidΓ
    case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
        | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
        | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | cons | consAdt
        | fnPtr =>
      simp only [reduceCtorEq] at *

/-- Key′ at every measure, by strong induction on the work bound. Proof-only. -/
private theorem transportTypedAll (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {k : Nat} : ∀ n, TransportKeyAt D Δ Γ' Γh k n → TransportTypedAt D Δ Γ' Γh k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro hkey Γe Α Y U v τ₁ ht
    exact transportTypedStep hD hkey (fun m hm => ihn m hm (hkey.mono hm.le)) ht ht

/-- **Typed transport** (`Key′`): `key` driven by a positional typing `v ≤ τ₁` of the source
    followed by one binding-free trans-free step `τ₁ ≤ τ'`, instead of a step from the image of
    `v` (`transportTypedStep`). Proof-only. -/
private theorem transportTyped (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {k n : Nat} (hkey : TransportKeyAt D Δ Γ' Γh k n)
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value}
    {τ₁ : BC.Value} (ht : HasTypeY D Δ Γe Α Y U v τ₁) :
    ∀ {Γ : LftCtx} {Λ : Finset LoanId} {τ' : BC.Value},
      Γe.ctx = Γ → Γe.exists = ∅ →
      v.loanSet ⊆ Λ → v.WellFormed D Δ Γ Α true → v.AllValidLifetimesH Γ' Γh →
      BC.Value.AllValidLifetimes Γ' τ' → BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ τ' →
      v.liveTransportWork + bcValueWork τ' < n → v.resTrueCount ≤ k →
      Disjoint τ'.lifetimes v.hiddenAdt → v.HiddenDistinct →
      (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
      TransportKeyConcl D Δ Γ' Γh Γ Α Λ v τ' :=
  transportTypedAll hD n hkey ht

set_option maxHeartbeats 400000 in
/-- The exact materialization `key` of `transportSubtypeBackwardCoreH`: at the lexicographic
    measure `(k, n)` (pending reservations, then work), the transport of one trans-free step
    (first component, `TransportKeyAt`) and of a subtype sequence (second component).
    Proof-only. -/
theorem transportKey (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α) :
    ∀ k n,
      (∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Value},
        v.loanSet ⊆ Λ →
        (v.toBC = τ) → v.WellFormed D Δ Γ Α true →
        v.AllValidLifetimesH Γ' Γh →
        BC.Value.AllValidLifetimes Γ' τ' →
        BC.ExtSubtypeTF D Δ.toBC Γ Α τ τ' →
        v.liveTransportWork + bcValueWork τ' < n →
        v.resTrueCount ≤ k →
        Disjoint τ.lifetimes v.hiddenAdt →
        Disjoint τ'.lifetimes v.hiddenAdt →
        v.HiddenDistinct →
        (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
        ∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ (v'.toBC = τ') ∧
          v'.WellFormed D Δ Γ Α true ∧
          v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
          v'.AllValidLifetimesH Γ' Γh ∧
          (∀ (Alpha : Finset Lifetime),
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
          v'.resTrueCount ≤ v.resTrueCount ∧
          v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained) ∧
      (∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
        {v : Value} {τ : BC.Value} {τs : List BC.Value},
        Λ₀ ⊆ Λ →
        v.loanSet ⊆ Λ →
        (v.toBC = τ) → v.WellFormed D Δ Γ Α true →
        v.AllValidLifetimesH Γ' Γh →
        (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
        subtypeSequence D Δ (.ext Γ) Α τ τs →
        v.liveTransportWork + bcListWork τs + τs.length < n →
        v.resTrueCount ≤ k →
        Disjoint τ.lifetimes v.hiddenAdt →
        (∀ σ ∈ τs, Disjoint σ.lifetimes v.hiddenAdt) →
        v.HiddenDistinct →
        (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
        ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
          (v'.toBC = (latestFuture τ τs)) ∧
          v'.WellFormed D Δ Γ Α true ∧
          v'.liveTransportWork ≤ v.liveTransportWork + bcListWork τs ∧
          v'.AllValidLifetimesH Γ' Γh ∧
          (∀ (Alpha : Finset Lifetime),
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
          v'.resTrueCount ≤ v.resTrueCount ∧
          v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ihk n
    induction n with
    | zero =>
        constructor
        · intro Γ Α Λ v τ τ' hΛ hto hwf hvalid
            hallτ' hsub hsize hk hnhτ hnhτ' _ _
          omega
        · intro Γ Α Λ₀ Λ v τ τs hΛ₀ hΛ hto hwf
            hvalid hallτs hseq hsize hk hnhτ hnhτs _ _
          omega
    | succ n ih =>
        constructor
        · intro Γ Α Λ v τ τ' hΛ hto hwf hvalid
            hallτ' hsub hsize hk hnhτ hnhτ' hdist hhidΓ
          /- The BC types at both ends of the subtyping derivation are well
             formed: `τ` because it is the conversion of the well-formed source
             value, `τ'` because subtyping preserves well-formedness. -/
          have hwfτ : BC.Value.WellFormedL D Δ.toBC τ := hto ▸ hwf.toBC
          /- Kept across the case analysis on the trans-free derivation: the
             hidden-ML branches of `toBC` need the BC step as a whole, not the
             rule that produced it. -/
          have hsubBC : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ' := hsub.toExtSubtype
          have hwfτ' : BC.Value.WellFormedL D Δ.toBC τ' :=
            (BC.ExtSubtype.wellFormedL_compat hD hsubBC).1.mp hwfτ
          have hwfτC : BC.Value.WellFormed D Δ.toBC τ := hto ▸ (hwf.weak hD).toBCWF
          have hwfτ'C : BC.Value.WellFormed D Δ.toBC τ' :=
            hsubBC.wf_fwd hD hwfτC
          /- The source type is live wherever the source value is valid. -/
          have hallτ : BC.Value.AllValidLifetimes Γ' τ := toBC_allLiveH (hwf.weak hD) hvalid hto
          /- `toBC`'s hidden-SL case produces no BC wrapper at all, so a hidden
             LLBCα shared loan is a possible source of *every* BC shape: it
             reappears as an extra alternative in every `ToBC` inversion below,
             exactly as the two hidden mutable-loan rules do. Peel it and
             recurse on the *same* BC step: the payload converts to the same
             `τ`, `Subtype-SharedLoan` re-hides the loan at its own lifetime, so
             the source's own well-formedness (`hwf.1`) discharges the rule's
             target-side condition verbatim, and `Value.liveTransportWork` charges
             the wrapper `1 + sizeOf α`, so the measure strictly decreases even
             though the target is untouched. -/
          have hiddenShrLoan : ∀ {ℓ : LoanId} {α : Option Lifetime} {w : Value}
              {τ_inner : BC.Value},
              v = .shrLoan false ℓ α w → (w.toBC = τ_inner) → τ = τ_inner →
              ∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ (v'.toBC = τ') ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ (Alpha : Finset Lifetime),
                  (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v'.hiddenAdt ⊆ v.hiddenAdt ∧
                v'.cyclicSet ⊆ v.cyclicSet ∧
                v'.retained = v.retained := by
            intro ℓ α w τ_inner hv htoInner hτ
            subst hτ
            subst hv
            have hΛInner : w.loanSet ⊆ insert ℓ Λ := by
              intro k hk
              exact Finset.mem_insert_of_mem (hΛ (by
                rw [Value.loanSet_shrLoan]
                exact Finset.mem_insert_of_mem hk))
            obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
              ih.1 (Λ := insert ℓ Λ) hΛInner htoInner hwf.2
                hvalid.2 hallτ' hsub (by
                  simp only [Value.liveTransportWork] at hsize
                  omega) (by simpa only [Value.resTrueCount] using hk)
                (by simpa only [Value.hiddenAdt] using hnhτ)
                (by simpa only [Value.hiddenAdt] using hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
            refine ⟨.shrLoan false ℓ α w',
              .shrLoan rfl rfl (BC.LftLe.refl rfl) (fun h => nomatch h)
                (fun _ => Or.inl ⟨rfl, rfl⟩)
                (by simpa using hsubV),
              (by simpa only [Value.toBC] using hto'), ⟨hwf.1, hwf'⟩, ?_,
              ⟨hvalid.1, hvalid'⟩,
              fun Alpha hdead => by
                simpa only [Value.hardCount] using hclean' Alpha hdead,
              by simpa only [Value.resTrueCount] using hrc',
              by simpa only [Value.hiddenAdt] using hhid',
              by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
            simp only [Value.liveTransportWork]
            omega
          /- A ghost holder is transparent for `toBC`, so, as for a hidden shared loan, it is a
             possible source of every BC shape. Peel it, recurse on the same BC step, and
             rewrap with Subtype-Ghost; `Value.liveTransportWork` charges the wrapper `1`. -/
          have ghostLayer : ∀ {w : Value} {ηs : List Lifetime} {τ_inner : BC.Value},
              v = .ghost w ηs → (w.toBC = τ_inner) → τ = τ_inner →
              ∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ (v'.toBC = τ') ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ (Alpha : Finset Lifetime),
                  (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v'.hiddenAdt ⊆ v.hiddenAdt ∧
                v'.cyclicSet ⊆ v.cyclicSet ∧
                v'.retained = v.retained := by
            intro w ηs τ_inner hv htoInner hτ
            subst hτ
            subst hv
            obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
              ih.1 (Λ := Λ) (by simpa only [Value.loanSet, Value.loans] using hΛ) htoInner hwf
                hvalid hallτ' hsub (by
                  simp only [Value.liveTransportWork] at hsize
                  omega) (by simpa only [Value.resTrueCount] using hk)
                (by simpa only [Value.hiddenAdt] using hnhτ)
                (by simpa only [Value.hiddenAdt] using hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
            refine ⟨.ghost w' ηs, .ghost rfl rfl hsubV,
              (by simpa only [Value.toBC] using hto'), hwf', ?_, hvalid',
              fun Alpha hdead => by
                simpa only [Value.hardCount] using hclean' Alpha hdead,
              by simpa only [Value.resTrueCount] using hrc',
              by simpa only [Value.hiddenAdt] using hhid',
              by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
            simp only [Value.liveTransportWork]
            omega
          have symbolicLeft : ∀ {s : SymbolId} {l : BC.Literal.Ty},
              τ = .symbolic s l → BC.ExtSubtypeTF D Δ.toBC Γ Α (.lit l) τ' →
              ∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ v'.toBC = τ' ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v'.hiddenAdt ⊆ v.hiddenAdt ∧
                v'.cyclicSet ⊆ v.cyclicSet ∧
                v'.retained = v.retained := by
            intro s l hτ hcont
            subst hτ
            apply Value.toBC_cases hto
            case fnPtr =>
                intro _ _ _ _ hv he
                subst hv
                exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
            case litVisible =>
                intro s' lv hv he
                subst hv
                cases he
                obtain ⟨out, hs, he, hw, hwork, hlive, hcount, hrc, hhid, hcyc, hret⟩ :=
                  ih.1 (v := .lit (some (s, false)) lv) (Λ := Λ)
                    (by simp [Value.loanSet, Value.loans])
                    (by simp only [Value.toBC]) trivial trivial hallτ' hcont (by
                      simp [Value.liveTransportWork] at hsize ⊢
                      omega) (by simp only [Value.resTrueCount]; omega)
                    (by simp [Value.hiddenAdt]) (by simp [Value.hiddenAdt]) (by simp [Value.HiddenDistinct, Value.hiddenAdtM])
                      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
                refine ⟨out, .transRule (.symbolicElim rfl rfl)
                  (by simpa [Value.loanSet, Value.loans] using hs),
                  he, hw, ?_, hlive, ?_, by simpa only [Value.resTrueCount] using hrc,
                  by simpa only [Value.hiddenAdt] using hhid,
                  by simpa only [Value.cyclicSet] using hcyc,
                  by simp only [Value.retained, hret]⟩
                · simp [Value.liveTransportWork] at hwork ⊢
                  omega
                · intro Alpha hdead
                  simpa only [Value.hardCount] using hcount Alpha hdead
            case mutLoanHidden =>
                intros
                rename_i hv he
                subst hv
                obtain ⟨hs, he', hw', hl'⟩ :=
                  hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                simp only [Value.liveTransportWork, bcListWork_append_one]
                omega
            case cyclicMutLoanHidden =>
                intros
                rename_i hv he
                subst hv
                obtain ⟨hs, he', hw', hl'⟩ :=
                  hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                simp only [Value.liveTransportWork, bcListWork_append_one]
                omega
            case resLoanHidden =>
                intros
                rename_i hv he
                subst hv
                exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
            case cyclicResLoanHidden =>
                intros
                rename_i hv he
                subst hv
                exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
            case shrLoanHidden =>
                intros
                rename_i hv he ht
                exact hiddenShrLoan hv he ht
            case ghost =>
                intros
                rename_i hv htoInner
                exact ghostLayer hv htoInner rfl
            case tuple =>
                intro vs ts hv ht hlen hfields
                cases ht
            case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                | cyclicResLoanVisible | cyclicResBorrow | box | bot | ifThenElseTrue | ifThenElseFalse =>
                intros
                rename_i he
                cases he
          cases hsub with
          | symbolicLeft hs hc => exact symbolicLeft hs hc
          | symbolicElim hs ht =>
              subst ht
              exact symbolicLeft hs (.refl rfl)
          | literalValue hsource htarget =>
              subst hsource; subst htarget
              rename_i actual
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litUntagged =>
                  intro lv hv he
                  subst hv
                  obtain rfl := Literal.singleton_inv (BC.Value.lit.inj he).symm
                  refine ⟨.lit none ⟨false, actual⟩, .literalValue rfl rfl, ?_,
                    trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType]
                  · simp [Value.liveTransportWork]
              case litHidden =>
                  intro s lv hv he
                  subst hv
                  obtain rfl := Literal.singleton_inv (BC.Value.lit.inj he).symm
                  refine ⟨.lit (some (s, false)) ⟨false, actual⟩,
                    .symbolicSubtype rfl rfl (.literalValue rfl rfl), ?_,
                    trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType]
                  · simp [Value.liveTransportWork]
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case resLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case tuple =>
                  intro vs ts hv ht hlen hfields
                  cases ht
              case var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                  | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot | litVisible
                  | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
          | symbolicSubtype hsource htarget hinner =>
              subst hsource; subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible =>
                  intro s' lv hv he
                  subst hv
                  cases he
                  obtain ⟨lv', hs, htype, hsizeLit⟩ := Literal.materialize_tf (Λ := Λ) hinner
                  refine ⟨.lit (some (_, true)) lv', .symbolicSubtype rfl rfl hs, ?_,
                    trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, htype]
                  · simp only [Value.liveTransportWork, hsizeLit]
                    omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case resLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case tuple =>
                  intro vs ts hv ht hlen hfields
                  cases ht
              case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                  | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
          | ifThenElse hsource htarget h₀ h₁ =>
              subst hsource; subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case ifThenElseTrue =>
                  intro s inner τinner τ_i_0 τother hv htoInner he
                  subst hv
                  cases he
                  have hΛinner : inner.loanSet ⊆ Λ := by
                    simpa only [Value.loanSet, Value.loans] using hΛ
                  obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    ih.1 hΛinner htoInner hwf.1 hvalid.1 (by have h := hallτ'; avl_simp at h; exact h.1) h₀ (by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.ifThenElse.sizeOf_spec] at hsize ⊢
                      omega) (by simpa only [Value.resTrueCount] using hk)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  refine ⟨.ifThenElse _ true inner' _ _, .ifThenElse rfl rfl hs (h₁.toExtSubtype),
                    ?_, hwf.subtype hD (.ifThenElse rfl rfl hs (h₁.toExtSubtype)), ?_,
                    ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.2)⟩, ?_, by simpa only [Value.resTrueCount] using hrc,
                    by simpa only [Value.hiddenAdt] using hhid,
                    by simpa only [Value.cyclicSet] using hcyc,
                  by simp only [Value.retained, hret]⟩
                  · simp only [Value.toBC, ↓reduceIte, he']
                  · simp only [Value.liveTransportWork, bcValueWork,
                      BC.Value.ifThenElse.sizeOf_spec] at hwork ⊢
                    omega
                  · intro Alpha hdead
                    simpa only [Value.hardCount] using hcount Alpha hdead
              case ifThenElseFalse =>
                  intro s inner τinner τ_i_0 τother hv htoInner he
                  subst hv
                  cases he
                  have hΛinner : inner.loanSet ⊆ Λ := by
                    simpa only [Value.loanSet, Value.loans] using hΛ
                  obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    ih.1 hΛinner htoInner hwf.1 hvalid.1 (by have h := hallτ'; avl_simp at h; exact h.2) h₁ (by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.ifThenElse.sizeOf_spec] at hsize ⊢
                      omega) (by simpa only [Value.resTrueCount] using hk)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  refine ⟨.ifThenElse _ false inner' _ _, .ifThenElse rfl rfl hs (h₀.toExtSubtype),
                    ?_, hwf.subtype hD (.ifThenElse rfl rfl hs (h₀.toExtSubtype)), ?_,
                    ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.1)⟩, ?_, by simpa only [Value.resTrueCount] using hrc,
                    by simpa only [Value.hiddenAdt] using hhid,
                    by simpa only [Value.cyclicSet] using hcyc,
                  by simp only [Value.retained, hret]⟩
                  · simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, he']
                  · simp only [Value.liveTransportWork, bcValueWork,
                      BC.Value.ifThenElse.sizeOf_spec] at hwork ⊢
                    omega
                  · intro Alpha hdead
                    simpa only [Value.hardCount] using hcount Alpha hdead
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case resLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case tuple =>
                  intro vs ts hv ht hlen hfields
                  cases ht
              case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                  | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot | litVisible =>
                  intros
                  rename_i he
                  cases he
          | refl heq =>
              subst heq
              exact ⟨v, .refl rfl, hto, hwf, by omega, hvalid,
                fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  subset_rfl, subset_rfl, rfl⟩
          | resLoanRight htarget hdead hpc hcf hcont hwpR hwcR =>
              subst htarget
              rename_i α β p c f
              have htyped : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular v.toBC (.mutLoan _ f) :=
                hto ▸ hcont.toExtSubtype
              have hstep : Subtype D Δ (.ext Γ) Α Λ v (.activatedResLoan α p c β f v []) :=
                .activatedResLoanRight rfl hdead hpc hcf (HasType.of_ext htyped)
              refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
                ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid,
                  (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)⟩,
                fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained, Multiset.coe_nil, add_zero]⟩
              simp only [Value.liveTransportWork, bcValueWork,
                BC.Value.mutLoan.sizeOf_spec, BC.Value.resLoan.sizeOf_spec,
                BC.LftVar.monadLift_eq_ofOpt]
              have := sizeOf_le_coe α
              have := sizeOf_le_coe β
              omega
          | resBorrowRight htarget hcont hwfR =>
              subst htarget
              rename_i α β p f
              have htyped : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular v.toBC (.mutBorrow _ f p) :=
                hto ▸ hcont.toExtSubtype
              have hfirst : Subtype D Δ (.ext Γ) Α Λ v (.activatedResBorrow none p β f v) :=
                .activatedResBorrowRight rfl (HasType.of_ext htyped)
              have houter : BC.Subtype D Δ.toBC Γ Α
                  (.resBorrow none p β f) (.resBorrow α p β f) :=
                .resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)
              have hsecond : Subtype D Δ (.ext Γ) Α (Λ ∪ v.loanSet)
                  (.activatedResBorrow none p β f v) (.activatedResBorrow α p β f v) :=
                .activatedResBorrow rfl rfl (BC.Subtype.toExt houter) (.refl rfl)
                  (HasType.of_ext htyped)
              have hstep := Subtype.transRule hfirst hsecond
              refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
                ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid,
                  (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
                fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              simp only [Value.liveTransportWork, bcValueWork,
                BC.Value.mutBorrow.sizeOf_spec, BC.Value.resBorrow.sizeOf_spec,
                BC.LftVar.monadLift_eq_ofOpt]
              have := sizeOf_le_coe α
              have := sizeOf_le_coe β
              omega
          | resLoan hsource htarget hα hβ hp hc hf hwpR =>
              subst hsource
              subst htarget
              rename_i α α' β β' p p' c c' f f'
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case resLoanReserved =>
                  intro ℓ α₀ a p₀ current vis β₀ b f₀ ts hv he
                  subst hv
                  injection he with ha hp₀ hc₀ hb hf₀
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  subst hc₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have hΛc : current.loanSet ⊆ insert ℓ Λ := by
                    intro k hk
                    exact Finset.mem_insert_of_mem (hΛ (by
                      simpa only [Value.loanSet, Value.loans, List.toFinset_cons,
                        List.toFinset_append, Finset.mem_insert, Finset.mem_union]
                        using Or.inr hk))
                  obtain ⟨current', hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    ih.1 hΛc rfl hwf.2.2.2.1 hvalid.2.2.2.2.1
                      (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1) (hc.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)) (by
                        simp only [Value.liveTransportWork, bcValueWork, ↓reduceIte,
                          BC.Value.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simp only [Value.resTrueCount] at hk; omega)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  have hseq := subtypeSequence.append_one_ext hwf.2.2.2.2.2.2.1 hf.toExtSubtype
                  have hstep : Subtype D Δ (.ext Γ) Α Λ
                      (.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
                      (.resLoan true ℓ α₀ α' p' current' true β₀ β' f₀ (ts ++ [f'])) :=
                    .resLoan rfl rfl hα hβ (toExtSealE hp.toExtSubtype) hs
                      (List.prefix_append _ _) hseq (by simp) (by simp) (by simp) (by simp)
                  refine ⟨_, hstep, ?_, hwf.subtype hD hstep, ?_, ?_, ?_, ?_,
                    by simpa only [Value.hiddenAdt] using hhid,
                    by simpa only [Value.cyclicSet] using hcyc,
                  by simp only [Value.retained, hret]⟩
                  · simp only [Value.toBC, he', latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one, ↓reduceIte,
                      bcValueWork, BC.Value.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork ⊢
                    have := sizeOf_le_coe α'
                    have := sizeOf_le_coe β'
                    omega
                  · refine ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1,
                      (by have h := hallτ'; avl_simp at h; exact h.2.1), hl', (by have h := hallτ'; avl_simp at h; exact h.2.2.1), hvalid.2.2.2.2.2.2.1, ?_⟩
                    intro σ hσ
                    rcases List.mem_append.mp hσ with hσ | hσ
                    · exact hvalid.2.2.2.2.2.2.2 σ hσ
                    · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)
                  · intro Alpha hdead
                    have hh := hcount Alpha hdead
                    simp only [Value.hardCount]
                    omega
                  · simp only [Value.resTrueCount]
                    omega
              case activatedResLoan =>
                  intro a p₀ c₀ b f₀ inner ηs hv he
                  subst hv
                  injection he with ha hp₀ hc₀ hb hf₀
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  subst hc₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have ht := hwf.2.2.2.trans_ext
                    (extMutLoanE hβ hf.toExtSubtype)
                  have hstep : Subtype D Δ (.ext Γ) Α Λ
                      (.activatedResLoan a p c b f inner ηs)
                      (.activatedResLoan α' p' c' β' f' inner ηs) :=
                    .activatedResLoan rfl rfl (Chain.of_ext (hsubBC))
                      (BC.LftDead.leDead hwf.1 hα) (.refl rfl) ht
                  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hvalid.2.2.1,
                      (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec, BC.Value.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe α'
                  omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resBorrowReserved | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | resBorrow hsource htarget hα hβ hp hf hwfR =>
              subst hsource
              subst htarget
              rename_i α α' β β' p p' f f'
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case resBorrowReserved =>
                  intro ℓ α₀ a p₀ ts β₀ b fpin f₀ hv he
                  subst hv
                  injection he with ha hp₀ hb hf₀
                  simp only [BC.LftVar.monadLift_eq_some_free] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  by_cases hdeadTarget : BC.LftDead Γ α'
                  · have hdeadSource := hdeadTarget.leDead hα
                    have htyped : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular
                        (Value.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f).toBC (.mutBorrow β' f' p') :=
                      BC.ExtSubtype.trans_ext
                        (.resBorrowActivate (by simp only [Value.toBC]; rfl) rfl (by decide)
                          hdeadSource (BC.ExtLftCtx.notForbidden_ext _ _))
                        (extMutBorrowE hβ hf.toExtSubtype hp.toExtSubtype)
                    have hstep : Subtype D Δ (.ext Γ) Α Λ
                        (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
                        (.activatedResBorrow α' p' β' f' (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)) :=
                      .activatedResBorrowRight rfl (HasType.of_ext htyped)
                    refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
                      ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hvalid, (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
                      fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Value.mutBorrow.sizeOf_spec, BC.Value.resBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                    have := sizeOf_le_coe α'
                    have := sizeOf_le_coe a
                    omega
                  · cases α' with
                    | none => exact (hdeadTarget .empty).elim
                    | some a' =>
                      have ha'Live : BC.LftLive Γ a' := by
                        by_contra hn
                        exact hdeadTarget (.mem hn)
                      have hseq := subtypeSequence.append_one_ext
                        hwf.2.2.2.2.1
                        (hp.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.2.1)).toExtSubtype
                      have hstep : Subtype D Δ (.ext Γ) Α Λ
                          (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
                          (.resBorrow true ℓ α₀ a' p₀ (ts ++ [p']) β₀ β' fpin f') :=
                        .resBorrow rfl rfl hα hβ (List.prefix_append _ _) hseq (toExtSealE hf.toExtSubtype)
                          (by simp)
                      refine ⟨_, hstep, ?_, hwf.subtype hD hstep, ?_, ?_,
                        fun Alpha hdead => by
                          have ha' : a' ∉ Alpha :=
                            fun hm => (hdead a' hm).not_live ha'Live
                          simp only [Value.hardCount, if_neg ha']
                          omega,
                        Nat.le_refl _, by simp only [Value.hiddenAdt, subset_refl], by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                      · simp only [Value.toBC, latestFuture_append_one,
                          BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
                      · simp only [Value.liveTransportWork, bcListWork_append_one,
                          bcValueWork, BC.Value.resBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                        have := sizeOf_le_coe β'
                        have := sizeOf_coe_some a'
                        omega
                      · refine ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2.1),
                          hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.2.2), ?_⟩
                        intro σ hσ
                        rcases List.mem_append.mp hσ with hσ | hσ
                        · exact hvalid.2.2.2.2.2.2.2 σ hσ
                        · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2.2.1)
              case activatedResBorrow =>
                  intro a p₀ b f₀ inner hv he
                  subst hv
                  injection he with ha hp₀ hb hf₀
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have hpMB : BC.ExtSubtype D Δ.toBC (.ext Γ) (BC.LftSet.filterLe Γ b Α) .regular
                      p p' :=
                    hp.toExtSubtype
                  have ht := hwf.2.2.trans_ext (extMutBorrowE hβ hf.toExtSubtype hpMB)
                  have hstep : Subtype D Δ (.ext Γ) Α Λ
                      (.activatedResBorrow a p b f inner)
                      (.activatedResBorrow α' p' β' f' inner) :=
                    .activatedResBorrow rfl rfl (hsubBC) (.refl rfl) ht
                  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep, ?_,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hvalid.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Value.mutBorrow.sizeOf_spec, BC.Value.resBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe α'
                  omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resLoanReserved | activatedResLoan
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | resLoanLeft hsource hpc hcf hcs hce hforget hcont hwpR =>
              subst hsource
              rename_i α β p c f e
              have hcurrent : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular e p ∧
                  BC.ExtForgettable D Δ.toBC (.ext Γ) none ∅ true e := by
                cases hforget with
                | mutBorrow he _ hs hf =>
                    injection he with h1 h2 h3
                    subst_free
                    rw [BC.ExtLftCtx.kill_ext] at hs
                    exact ⟨hs, hf⟩
                | lit he | var he | tuple he | box he | shrBorrow he
                    | mutLoan he | shrLoan he | resBorrow he | resLoan he
                    | adt he | cons he | consExists he | struct he | bot he | symbolic he
                    | ifThenElse he | fnPtr he =>
                    cases he
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case resLoanReserved =>
                  intro ℓ α₀ a p₀ current vis β₀ b f₀ ts hv he
                  subst hv
                  injection he with ha hp₀ hc₀ hb hf₀
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  subst hc₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have hwc : BC.Value.WellFormedL D Δ.toBC current.toBC :=
                    hwf.2.2.2.1.toBC
                  /- Relax the content to a *valid* erasure `e₀` of itself (GL), then
                     transport `current` there; this consumes the pending reservation,
                     so the outer measure decreases however large `e₀` is. -/
                  obtain ⟨e₀, hce₀, he₀e, hvalid₀, hlft₀⟩ :=
                    _root_.BorrowCheck.BC.ExtSubtype.guidedErase hD (hwf.2.2.2.1.weak hD).toBCWF
                      hcs
                  have hwe₀ : BC.Value.WellFormed D Δ.toBC e₀ :=
                    hce₀.wf_fwd hD (hwf.2.2.2.1.weak hD).toBCWF
                  have he₀p : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular e₀ p :=
                    BC.ExtSubtype.trans_ext he₀e hcurrent.1
                  have hfe₀ : BC.ExtForgettable D Δ.toBC (.ext Γ) none ∅ true e₀ :=
                    BC.ExtForgettable.of_extSubtype hD hwe₀ he₀e (fun _ _ => Or.inl rfl) hcurrent.2
                  have hΛc : current.loanSet ⊆ insert ℓ Λ := by
                    intro l hl
                    exact Finset.mem_insert_of_mem (hΛ (by
                      simpa only [Value.loanSet, Value.loans, List.toFinset_cons,
                        List.toFinset_append, Finset.mem_insert, Finset.mem_union]
                        using Or.inr hl))
                  have hkc : current.resTrueCount < k := by
                    simp only [Value.resTrueCount, ↓reduceIte] at hk
                    omega
                  have hnhc : Disjoint current.toBC.lifetimes current.hiddenAdt :=
                    Disjoint.mono (by sub_comp) (by sub_comp) hnhτ
                  obtain ⟨current', hs, he', hw', -, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    (ihk _ hkc (current.liveTransportWork + bcValueWork e₀ + 1)).1
                      (Λ := insert ℓ Λ) hΛc rfl hwf.2.2.2.1 hvalid.2.2.2.2.1
                      (hvalid₀ Γ' (toBC_allLiveH (hwf.2.2.2.1.weak hD) hvalid.2.2.2.2.1 rfl))
                      (BC.ExtSubtype.toExtTransFreeRec hD (hwf.2.2.2.1.weak hD).toBCWF
                        (BC.ExtSubtype.retarget_alpha_ext hce₀ (BC.AlphaRetarget.filterLe_le hwf.1)))
                      (Nat.lt_succ_self _) (Nat.le_refl _) hnhc (Disjoint.mono hlft₀ subset_rfl hnhc) (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  have hdc : current'.HiddenDistinct := by
                    show current'.hiddenAdtM.Nodup
                    rw [hs.hiddenAdtM_eq]
                    simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist
                  have hretA : AlphaRetargetHidden Γ current'.hiddenOf.toFinset
                      (BC.LftSet.filterLe Γ (some α₀) Α) (BC.LftSet.filterLe Γ (some α₀) Α) :=
                    .of_kept fun _ hβ => Or.inr hβ
                  have hfc : Forgettable₀ D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some α₀) Α) true
                      current' :=
                    transportForgettableBackward_budget_w hD hw' hretA (le_refl _) hdc
                      (hiddenIn_of_le (by hid_comp hhidΓ) hhid hret.le)
                      he'
                      (hfe₀.change_alpha (Α' := BC.LftSet.filterLe Γ (some α₀) Α)
                        (fun _ _ => Or.inl rfl))
                  have hfirst : Subtype D Δ (.ext Γ) Α Λ
                      (.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
                      (.resLoan false ℓ α₀ none p current' true β₀ b f₀ ts) :=
                    .resLoan rfl rfl (.deadLe .empty) (.refl rfl) (toExtSeal (BC.Subtype.refl' _))
                      hs ⟨[], by simp⟩ hwf.2.2.2.2.2.2.1
                      (fun _ => .empty) (fun _ => hfc)
                      (fun _ => HasType.of_ext (by rw [he']; exact he₀p)) (by simp)
                  have hl : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                      ts).AllValidLifetimesH Γ' Γh :=
                    ⟨hvalid.1, trivial, hvalid.2.2.1, hvalid.2.2.2.1, hl', hvalid.2.2.2.2.2⟩
                  have hkf : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                      ts).resTrueCount < k := by
                    simp only [Value.resTrueCount, ↓reduceIte, Bool.false_eq_true] at hk ⊢
                    omega
                  have hhid₁ : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                      ts).hiddenAdt ⊆ (Value.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts).hiddenAdt := by
                    simpa only [Value.hiddenAdt] using hhid
                  have hcyc₁ : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                      ts).cyclicSet ⊆ (Value.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts).cyclicSet := by
                    simpa only [Value.cyclicSet] using hcyc
                  obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hhid₂, hcyc₂, hret₂⟩ :=
                    (ihk _ hkf ((Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                        ts).liveTransportWork + bcValueWork τ' + 1)).1
                      (v := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
                      (Λ := Λ ∪ _) Finset.subset_union_right (by simp only [Value.toBC])
                      (hwf.subtype hD hfirst) hl hallτ' hcont (Nat.lt_succ_self _)
                      (Nat.le_refl _) (Disjoint.mono (by sub_comp2) hhid₁ hnhτ)
                      (Disjoint.mono subset_rfl hhid₁ hnhτ')
                      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdc)
                      (hiddenIn_of_le hhidΓ hhid₁ (by simp only [Value.retained, hret, le_refl]))
                  have hstep := Subtype.trans hfirst hs₂
                    (Finset.union_subset Finset.subset_union_left
                      (Finset.Subset.trans hΛ Finset.subset_union_left))
                  refine ⟨out, hstep, he₂, hw₂, ?_, hl₂, ?_, ?_, hhid₂.trans hhid₁, hcyc₂.trans hcyc₁,
                    by simp only [Value.retained] at hret₂ ⊢; rw [hret₂, hret]⟩
                  · simp only [Value.liveTransportWork, ↓reduceIte, Bool.false_eq_true,
                      Option.none.sizeOf_spec] at hwork₂ ⊢
                    omega
                  · intro Alpha hdead
                    have hh := hcount₂ Alpha hdead
                    have hc := hcount Alpha hdead
                    simp only [Value.hardCount] at hh ⊢
                    omega
                  · simp only [Value.resTrueCount, ↓reduceIte, Bool.false_eq_true] at hrc₂ ⊢
                    omega
              case activatedResLoan =>
                  intro a p₀ c₀ b f₀ inner ηs hv he
                  subst hv
                  injection he with ha hp₀ hc₀ hb hf₀
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  subst hc₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have hnhInner : Disjoint (BC.Value.mutLoan b f).lifetimes inner.hiddenAdt :=
                    Disjoint.mono (fun x hx => by
                      simp only [BC.Value.lifetimes, Finset.mem_union] at hx ⊢
                      rcases hx with hx | hx
                      · simp only [hx, or_true, true_or]
                      · simp only [hx, or_true]) (by sub_comp) hnhτ
                  /- The payload is transported to its stored type along its stored typing
                     (Key′), which binds hidden lifetimes of the payload where needed. -/
                  obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    transportTyped hD ih.1 hwf.2.2.2 rfl rfl hΛ hwf.2.2.1 hvalid.2.2.1
                      (by avl_simp_goal; exact ⟨(by have h := hallτ; avl_simp at h; exact h.2.1), (by have h := hallτ; avl_simp at h; exact h.2.2.2.2)⟩) (.refl rfl) (by
                        simp only [Value.liveTransportWork] at hsize
                        omega) (by simpa only [Value.resTrueCount] using hk) hnhInner (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  have hhid₀ : middle.hiddenAdt ⊆
                      (Value.activatedResLoan a p c b f inner ηs).hiddenAdt :=
                    hhid.trans (by simp only [Value.hiddenAdt, subset_refl])
                  have hhid₁ : (Value.ghost middle ηs).hiddenAdt ⊆
                      (Value.activatedResLoan a p c b f inner ηs).hiddenAdt := by
                    simpa only [Value.hiddenAdt] using hhid₀
                  have hcyc₁ : (Value.ghost middle ηs).cyclicSet ⊆
                      (Value.activatedResLoan a p c b f inner ηs).cyclicSet := by
                    simpa only [Value.cyclicSet] using hcyc
                  have hce₀ : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular c e :=
                    BC.ExtSubtype.retarget_alpha_ext hcs (alphaRetarget_filterLe_dead hwf.1)
                  have hcLCv : c.Closed := by
                    have h := (hwf.weak hD).toBC_closed
                    simp only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] at h
                    exact h.2.2.1
                  have hforgetα : BC.ExtForgettable D Δ.toBC (.ext Γ) none ∅ false
                      (.mutBorrow a p c) :=
                    .mutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)
                      (by
                        rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hwf.1]
                        exact BC.ExtSubtype.trans_ext hce₀ hcurrent.1)
                      ((BC.ExtForgettable.of_extSubtype hD
                        (BC.Value.WellFormed.resLoan_iff.mp hwfτC).2.2.2.1
                        hce₀ (fun _ h => absurd h (Finset.notMem_empty _))
                        hcurrent.2).change_alpha_inside.mu_plain ⟨rfl, rfl⟩ _)
                  have hfirst : Subtype D Δ (.ext Γ) Α Λ
                      (.activatedResLoan a p c b f inner ηs) (.ghost middle ηs) :=
                    .activatedResLoanLeft (X := ∅) rfl rfl (Multiset.zero_subset _)
                      ((Chain.empty_ctx _).symm ▸ hforgetα) hwf.1 hs he'
                  have hrc₀ : (Value.ghost middle ηs).resTrueCount ≤ k := by
                    simp only [Value.resTrueCount] at hk ⊢
                    omega
                  obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hhid₂, hcyc₂, hret₂⟩ :=
                    ih.1 (v := .ghost middle ηs) (Λ := Λ ∪ middle.loanSet)
                      (fun x hx => by
                        simp only [Value.loanSet, Value.loans] at hx
                        exact Finset.mem_union_right _ hx)
                      (by simpa only [Value.toBC] using he') hw' hl' hallτ' hcont (by
                        simp only [Value.liveTransportWork] at hsize ⊢
                        omega) hrc₀
                      (Disjoint.mono subset_rfl (by simpa only [Value.hiddenAdt] using hhid) hnhInner)
                      (Disjoint.mono subset_rfl hhid₁ hnhτ')
                      (hdist.of_subtype hfirst)
                      (hiddenIn_of_le hhidΓ hhid₁ (by simp only [Value.retained, hret, le_refl]))
                  have hstep := Subtype.trans hfirst hs₂
                    (Finset.union_subset Finset.subset_union_left
                      (Finset.Subset.trans hΛ Finset.subset_union_left))
                  refine ⟨out, hstep, he₂, hw₂, ?_, hl₂,
                    fun Alpha hdead => Nat.le_trans (hcount₂ Alpha hdead) (hcount Alpha hdead),
                    ?_, hhid₂.trans hhid₁, hcyc₂.trans hcyc₁,
                    by simp only [Value.retained] at hret₂ ⊢; rw [hret₂, hret]⟩
                  · simp only [Value.liveTransportWork] at hwork₂ ⊢
                    omega
                  · simp only [Value.resTrueCount] at hrc₂ ⊢
                    omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resBorrowReserved | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | resBorrowLeft hsource hdead hcont =>
              subst hsource
              rename_i α β p f
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case resBorrowReserved =>
                  intro ℓ α₀ a p₀ ts β₀ b fpin f₀ hv he
                  subst hv
                  injection he with ha hp₀ hb hf₀
                  simp only [BC.LftVar.monadLift_eq_some_free] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have hfirst : Subtype D Δ (.ext Γ) Α Λ
                      (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
                      (.resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f) :=
                    .resBorrow rfl rfl (.refl rfl) (.refl rfl) (List.prefix_refl _)
                      hwf.2.2.2.2.1 (toExtSeal (BC.Subtype.refl' _)) (fun _ => hdead)
                  have hsmall : (Value.resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f).liveTransportWork <
                      (Value.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f).liveTransportWork := by
                    simp only [Value.liveTransportWork, Bool.false_eq_true, ↓reduceIte]
                    omega
                  obtain ⟨out, hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    ih.1 (v := .resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f)
                      hΛ (by simp only [Value.toBC]) (hwf.subtype hD hfirst)
                      hvalid hallτ' hcont (by omega) (by simp only [Value.resTrueCount]; omega)
                      (by simp [Value.hiddenAdt]) (by simp [Value.hiddenAdt]) (by simp [Value.HiddenDistinct, Value.hiddenAdtM])
                      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained])
                  refine ⟨out, Subtype.trans hfirst hs
                    (Finset.union_subset (Finset.Subset.refl Λ) hΛ),
                    he', hw', by omega, hl', ?_, by simpa only [Value.resTrueCount] using hrc,
                    by simpa only [Value.hiddenAdt] using hhid,
                    by simpa only [Value.cyclicSet] using hcyc,
                  by simp only [Value.retained, hret]⟩
                  intro Alpha hdead
                  exact hcount Alpha hdead
              case activatedResBorrow =>
                  intro a p₀ b f₀ inner hv he
                  subst hv
                  injection he with ha hp₀ hb hf₀
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp₀
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf₀
                  have hnhInner : Disjoint (BC.Value.mutBorrow b f p).lifetimes inner.hiddenAdt :=
                    Disjoint.mono (fun x hx => by
                      simp only [BC.Value.lifetimes, Finset.mem_union] at hx ⊢
                      rcases hx with (hx | hx) | hx
                      · simp only [hx, or_true, true_or]
                      · simp only [hx, or_true]
                      · simp only [hx, or_true, true_or]) (by sub_comp) hnhτ
                  obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hhid, hcyc, hret⟩ :=
                    transportTyped hD ih.1 hwf.2.2 rfl rfl hΛ hwf.2.1 hvalid.2.2.1
                      (by avl_simp_goal; exact ⟨(by have h := hallτ; avl_simp at h; exact h.2.1), (by have h := hallτ; avl_simp at h; exact h.2.2.2), (by have h := hallτ; avl_simp at h; exact h.2.2.1)⟩) (.refl rfl) (by
                        simp only [Value.liveTransportWork] at hsize
                        omega) (by simpa only [Value.resTrueCount] using hk) hnhInner (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  have hhid₁ : middle.hiddenAdt ⊆ (Value.activatedResBorrow a p b f inner).hiddenAdt :=
                    hhid.trans (by sub_comp)
                  have hcyc₁ : middle.cyclicSet ⊆ (Value.activatedResBorrow a p b f inner).cyclicSet :=
                    by simpa only [Value.cyclicSet] using hcyc
                  have hfirst : Subtype D Δ (.ext Γ) Α Λ
                      (.activatedResBorrow a p b f inner) middle :=
                    .activatedResBorrowLeft rfl hdead hs he'
                  have hrc₀ : middle.resTrueCount ≤ k := by
                    simp only [Value.resTrueCount] at hk
                    omega
                  obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hhid₂, hcyc₂, hret₂⟩ :=
                    ih.1 (Λ := Λ ∪ middle.loanSet) Finset.subset_union_right
                      he' hw' hl' hallτ' hcont (by
                        simp only [Value.liveTransportWork] at hsize
                        omega) hrc₀ (Disjoint.mono subset_rfl hhid hnhInner)
                      (Disjoint.mono subset_rfl hhid₁ hnhτ')
                      (hdist.of_subtype hfirst)
                      (hiddenIn_of_le hhidΓ hhid₁ (by simp only [Value.retained, hret, le_refl]))
                  have hstep := Subtype.trans hfirst hs₂
                    (Finset.union_subset Finset.subset_union_left
                      (Finset.Subset.trans hΛ Finset.subset_union_left))
                  refine ⟨out, hstep, he₂, hw₂, ?_, hl₂,
                    fun Alpha hdead => Nat.le_trans (hcount₂ Alpha hdead) (hcount Alpha hdead),
                    ?_, hhid₂.trans hhid₁, hcyc₂.trans hcyc₁,
                    by simp only [Value.retained] at hret₂ ⊢; rw [hret₂, hret]⟩
                  · simp only [Value.liveTransportWork]
                    omega
                  · simp only [Value.resTrueCount]
                    omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resLoanReserved | activatedResLoan
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | bot hsource htarget hforget hcompat hwbR =>
              subst hsource
              subst htarget
              have hforgetV : Forgettable₀ D Δ (.ext Γ) Α false v :=
                transportForgettableBackward_budget hD hwf (le_refl _)
                  hdist hhidΓ
                  hto hforget
              have hwfb := BC.Value.WellFormed.bot_iff.mp hwfτ'C
              exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl)
                hforgetV (by simpa only [CompatType, hto] using BC.Compat.symm hcompat),
                (by simp only [Value.toBC]), ⟨hforgetV,
                  (by simpa only [CompatType, hto] using BC.Compat.symm hcompat), hwf, hwfb⟩,
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Value.bot.sizeOf_spec]
                  omega, hvalid,
                fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
          | mutLoanRight hsource htarget hinner hforget =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              rcases α with _ | α
              · obtain ⟨v', hsubV, hto', hwf', hwork',
                    hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                  ih.1 hΛ hto hwf hvalid (by have h := hallτ'; avl_simp at h; exact h.2)
                    hinner (by
                      simp only [bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                      omega) hk hnhτ (Disjoint.mono (by sub_comp) subset_rfl hnhτ') hdist hhidΓ
                exact ⟨.fakeMutLoan none v',
                  .fakeMutLoanRight rfl rfl hsubV,
                  (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none,
                      hto']), hwf',
                  by
                    simp only [Option.none.sizeOf_spec, Value.liveTransportWork, bcValueWork,
                      BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                    omega, ⟨trivial, hvalid'⟩,
                  fun Alpha hdead =>
                    hclean' Alpha hdead,
                  by simpa only [Value.resTrueCount] using hrc',
                  by simpa only [Value.hiddenAdt] using hhid',
                  by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              · by_cases hlv : BC.LftLive Γ α
                · have hdistV : v.HiddenDistinct := hdist
                  have hretV : AlphaRetargetHidden Γ v.hiddenOf.toFinset Α Α :=
                    .of_kept fun _ hβ => Or.inr hβ
                  have hforgetV₀ : Forgettable₀ D Δ (.ext Γ) Α true v :=
                    transportForgettableBackward_budget_w hD hwf hretV (le_refl _) hdistV
                      hhidΓ
                      hto
                      (hforget.change_alpha (Α' := Α) (fun _ _ => Or.inl rfl))
                  have ht : HasType D Δ (Γ.kill (some α)) Α v τ_inner :=
                    HasType.of_ext
                      (by simpa only [hto, LftCtx.kill_toLftCtx] using hinner.toExtSubtype)
                  exact ⟨.virtualMutLoan α α v _ [],
                    .virtualMutLoanRight rfl rfl hlv
                      (.refl rfl)
                      hforgetV₀ (HasType.kill_ctx (Γ₀ := Γ.toLftCtx) ht) trivial,
                    (by simp only [Value.toBC, latestFuture]; rfl),
                    ⟨hwf, BC.LftLe.refl rfl, ht,
                      trivial,
                      hforgetV₀,
                      (BC.Value.WellFormed.mutLoan_iff.mp hwfτ'C).1,
                      by simp⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        bcListWork, List.length_nil,
                        BC.Value.mutLoan.sizeOf_spec,
                        Option.some.sizeOf_spec, BC.LftVar.free.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
                      omega,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
                        (by have h := hallτ'; avl_simp at h; exact h.1),
                      hvalid, (by have h := hallτ'; avl_simp at h; exact h.2), by simp⟩,
                    fun Alpha hdead => by
                      have hαnot : α ∉ Alpha := fun hα =>
                        (hdead α hα).not_live hlv
                      simp [Value.hardCount, hαnot],
                    Nat.le_of_eq (by simp only [Value.resTrueCount]),
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                · have hdead : BC.LftDead Γ (some α) := .mem hlv
                  have hinner' :=
                    hinner.mono hD (BC.Ctx.Le.kill_dead_reverse hdead) hwfτC
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 hΛ hto hwf hvalid (by have h := hallτ'; avl_simp at h; exact h.2)
                      hinner' (by
                        simp only [bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) hk hnhτ (Disjoint.mono (by sub_comp) subset_rfl hnhτ') hdist hhidΓ
                  exact ⟨.fakeMutLoan (some α) v',
                    .fakeMutLoanRight rfl rfl hsubV,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                        hto']), hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec, Option.some.sizeOf_spec,
                        BC.LftVar.free.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] at hwork' ⊢
                      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simpa only [Value.resTrueCount] using hrc',
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
          | mutLoanSame hsource htarget hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              obtain ⟨v', hsubV, hto', hwf', hwork',
                  hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                ih.1 hΛ hto hwf hvalid (by have h := hallτ'; avl_simp at h; exact h.2) hinner
                  (by
                    simp only [bcValueWork,
                      BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                    omega) hk hnhτ (Disjoint.mono (by sub_comp) subset_rfl hnhτ') hdist hhidΓ
              exact ⟨.fakeMutLoan α v',
                .fakeMutLoanRight rfl rfl hsubV,
                (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                  have := sizeOf_le_coe α
                  omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                fun Alpha hdead =>
                  hclean' Alpha hdead,
                by simpa only [Value.resTrueCount] using hrc',
                by simpa only [Value.hiddenAdt] using hhid',
                by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
          | shrLoanRight hsource htarget hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
              obtain ⟨v', hsubV, hto', hwf', hwork',
                  hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                ih.1 (Finset.Subset.trans hΛ
                    (Finset.subset_insert ℓ Λ)) hto
                  (hwf.mono_alpha (Finset.subset_insert _ _)) hvalid (by have h := hallτ'; avl_simp at h; exact h.2)
                  hinner (by
                    simp only [bcValueWork,
                      BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                    omega) hk hnhτ (Disjoint.mono (by sub_comp) subset_rfl hnhτ') hdist hhidΓ
              exact ⟨.shrLoan true ℓ _ v',
                .shrLoanRight rfl rfl hfresh
                  (fun hmem => hfresh (hΛ hmem)) (by simp) hsubV,
                (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp, hwf'⟩,
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                  have := sizeOf_le_coe α
                  omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                fun Alpha hdead =>
                  hclean' Alpha hdead,
                by simpa only [Value.resTrueCount] using hrc',
                by simpa only [Value.hiddenAdt] using hhid',
                by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
          | mutBorrow hsource htarget hα hpromise hcurrent hwpR =>
              subst hsource
              subst htarget
              rename_i α β τ_p τ'_p τ_c τ'_c
              have hwfP : BC.Value.WellFormedL D Δ.toBC τ_p :=
                (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.1
              have hwfC : BC.Value.WellFormedL D Δ.toBC τ_c :=
                (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.2
              have hwfP' : BC.Value.WellFormedL D Δ.toBC τ'_p :=
                (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ').2.1
              have hwfC' : BC.Value.WellFormedL D Δ.toBC τ'_c :=
                (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ').2.2
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intro ℓ α₀ a p₀ ts β₀ b fpin f hv he
                  subst hv
                  injection he with ha hp hc
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hp
                  subst hc
                  obtain ⟨hstep, he', hw', hv', hcount⟩ :=
                    materializeReservedBorrowMutable hD hwf hvalid
                      (hwf.2.2.2.1 rfl) hα
                      (hcurrent.retarget_alpha
                        (BC.AlphaRetarget.filterLe_le hwf.2.1)).toExtSubtype
                      hpromise.toExtSubtype hallτ'
                  refine ⟨_, hstep, he', hw', ?_, hv', fun Alpha _ => (hcount Alpha).le,
                    by simp only [Value.resTrueCount, Nat.zero_le],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one,
                    bcValueWork, BC.Value.mutBorrow.sizeOf_spec, Bool.false_eq_true, ↓reduceIte, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe β
                  omega
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  /- A cyclic mutable borrow carries its own — necessarily dead
                     — lifetime, so BC's `Subtype-MutableBorrow` step is
                     mirrored **in place** by `Subtype-CyclicMutableBorrow`. No
                     `deadMutBorrow` wrapper is needed, hence no `Forgettable`
                     premise and no `τ_c ≤ τ_p` obligation. -/
                  injection htype with hαeq hpeq hceq
                  simp only [BC.LftVar.monadLift_inj] at hαeq
                  rw [eq_comm] at hαeq
                  subst hαeq
                  subst hpeq
                  subst hceq
                  subst hv
                  have hsubP : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p :=
                    hpromise.toExtSubtype
                  have hsubC : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_c τ'_c :=
                    (hcurrent.retarget_alpha (alphaRetarget_filterLe_dead hwf.2.1)).toExtSubtype
                  have htypeC := HasType.trans_ext hwf.2.2.1 hsubC
                  refine ⟨.cyclicMutBorrow _ _ β _ τ'_p _ τ'_c _,
                    .cyclicMutBorrow rfl rfl hα (toExtSealE hsubP) (Chain.of_ext (Y := (0 : Multiset Lifetime)) hsubC)
                      (Multiset.zero_le _) (by simp) (.refl rfl) htypeC, (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                    hwf.subtype hD (Subtype.cyclicMutBorrow (Λ := Λ) rfl rfl hα (toExtSealE hsubP)
                      (Chain.of_ext (Y := (0 : Multiset Lifetime)) hsubC) (Multiset.zero_le _) (by simp) (.refl rfl)
                      htypeC), ?_,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1, hvalid.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hvalid.2.2.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.2),
                      hvalid.2.2.2.2.2.2⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe β
                  omega
              case cyclicResBorrow =>
                  intro ℓ Α_c β₀ γ τ_fpin τ_f τ_base τs hv htype
                  subst hv
                  injection htype with hγ hf hc
                  simp only [BC.LftVar.monadLift_inj] at hγ
                  rw [eq_comm] at hγ
                  subst hγ
                  subst hf
                  subst hc
                  have hcur0 : BC.ExtSubtype D Δ.toBC (.ext Γ) (BC.LftSet.filterLe Γ (some β₀) Α)
                      .regular (latestFuture τ_base τs) τ'_c :=
                    (hcurrent.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)).toExtSubtype
                  have hseq := subtypeSequence.append_one_ext hwf.2.2.2.2.1 hcur0
                  have hstep : Subtype D Δ (.ext Γ) Α Λ
                      (.cyclicResBorrow ℓ Α_c β₀ γ τ_fpin τ_p τ_base τs)
                      (.cyclicResBorrow ℓ Α_c β₀ β τ_fpin τ'_p τ_base (τs ++ [τ'_c])) :=
                    .cyclicResBorrow rfl rfl hα (List.prefix_append _ _)
                      (toExtSealE hpromise.toExtSubtype) hseq
                  refine ⟨_, hstep, ?_, hwf.subtype hD hstep, ?_,
                    ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1, hvalid.2.2.2.1,
                        (by have h := hallτ'; avl_simp at h; exact h.2.1),
                      hvalid.2.2.2.2.2.1, ?_⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one,
                      bcValueWork, BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                    have := sizeOf_le_coe β
                    omega
                  · intro σ hσ
                    rcases List.mem_append.mp hσ with hσ | hσ
                    · exact hvalid.2.2.2.2.2.2 σ hσ
                    · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2.2)
              case mutBorrow =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i ℓ α₀ α τ_p_0 τ_p v_c τ_c
                  have hΛInner : v_c.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_mutBorrow]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf.2.2.2.1 hvalid.2.2.2.2 (by have h := hallτ'; avl_simp at h; exact h.2.2)
                      (hcurrent.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)) (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  have hcompat : BC.Compat D τ_c τ_p :=
                    htoInner ▸ hwf.2.1
                  have hcompat' : BC.Compat D τ'_c τ'_p :=
                    BC.Compat.trans
                      (BC.Compat.symm (hcurrent.toExtSubtype.toCompatRec hD hwfC))
                      (BC.Compat.trans hcompat
                        (BC.Compat.symm
                          (hpromise.toExtSubtype.toCompatRec hD hwfP')))
                  exact ⟨.mutBorrow ℓ α₀ β τ_p_0 τ'_p v',
                    .mutBorrow rfl rfl hα (toExtSealE hpromise.toExtSubtype) hsubV,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']),
                    ⟨BC.LftLe.trans hα hwf.1,
                      (by simpa only [CompatType, hto'] using hcompat'),
                      BC.ExtSubtype.trans_ext hpromise.toExtSubtype hwf.2.2.1, hwf',
                      (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ'C).2.1⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                      have := sizeOf_le_coe β
                      omega,
                    ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid'⟩,
                    fun Alpha hdead => by
                      have h := hclean' Alpha hdead
                      simp only [Value.hardCount]
                      omega,
                    by simpa only [Value.resTrueCount] using hrc',
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              case deadMutBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  have hcurrent :=
                    hcurrent.retarget_alpha (alphaRetarget_filterLe_dead hwf.2.1)
                  exact ⟨.deadMutBorrow β _ τ'_p _ τ'_c _,
                    .deadMutBorrow rfl rfl hα (toExtSealE hpromise.toExtSubtype)
                      (Chain.of_ext (hcurrent.toExtSubtype)),
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                    hwf.subtype hD (Subtype.deadMutBorrow (Λ := Λ) rfl rfl hα
                      (toExtSealE hpromise.toExtSubtype)
                      (Chain.of_ext (hcurrent.toExtSubtype))),
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      have := sizeOf_le_coe β
                      omega,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid.2.2.2.1,
                        (by have h := hallτ'; avl_simp at h; exact h.2.2)⟩,
                    fun _ _ => Nat.zero_le _,
                    by simp only [Value.resTrueCount, Nat.zero_le],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              case var =>
                  intros
                  rename_i hv htype
                  simp at htype
              case litUntagged | litHidden =>
                  intros
                  rename_i hv htype
                  simp at htype
              case tuple =>
                  intros
                  rename_i hv htype _ _
                  simp at htype
              case mutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case virtualMutLoan =>
                  intros
                  rename_i hv htype
                  simp at htype
              case fakeMutLoan =>
                  intros
                  rename_i hv _ htype
                  simp at htype
              case shrLoanVisible =>
                  intros
                  rename_i hv _ htype
                  simp at htype
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case shrBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case deadShrBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case box =>
                  intros
                  rename_i hv _ htype
                  simp at htype
              case bot =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i hv _ _ htype
                  simp at htype
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | shrBorrow hsource htarget hch =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              have hwfI : BC.Value.WellFormedL D Δ.toBC τ_inner :=
                BC.Value.WellFormedL.shrBorrow_iff.mp hwfτ
              have hwfI' : BC.Value.WellFormedL D Δ.toBC τ'_inner :=
                BC.Value.WellFormedL.shrBorrow_iff.mp hwfτ'
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case shrBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  rename_i ℓ α₀ τ₀ α τ_inner
                  exact ⟨.shrBorrow ℓ α₀ τ₀ β τ'_inner,
                    shrBorrowChain hch,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                    hwf.subtype hD (shrBorrowChain (Λ := Λ) hch),
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.shrBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      have := sizeOf_le_coe β
                      omega,
                    ⟨hvalid.1, hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              case deadShrBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  exact ⟨.deadShrBorrow β _ τ'_inner, deadShrBorrowChain hch,
                    (by simp only [Value.toBC,
                        BC.LftVar.monadLift_eq_ofOpt]),
                    hwf.subtype hD (deadShrBorrowChain (Λ := Λ) hch),
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.shrBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      have := sizeOf_le_coe β
                      omega,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                    fun _ _ => Nat.zero_le _,
                    by simp only [Value.resTrueCount, le_refl],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | mutLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  /- A cyclic mutable loan's current lifetime is already
                     optional, so — unlike a concrete one — it can be retargeted
                     in place at `∅`. The split is therefore on liveness of the
                     target, not on its shape: at a *live* target the loan stays
                     visible; at a dead one it is hidden and rewrapped as a fake
                     mutable loan, exactly as in the concrete case. -/
                  injection htype
                  subst_lft
                  rename_i ℓ Α_c current τ_f τs
                  by_cases hβlive : BC.LftLiveOpt Γ β
                  · have hseq :=
                      subtypeSequence.append_one_ext hwf.2.2.1 hinner.toExtSubtype
                    exact ⟨.cyclicMutLoan true ℓ Α_c β τ_f (τs ++ [τ'_inner]),
                      .cyclicMutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp),
                      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                          latestFuture_append_one]),
                      ⟨by simp, hwf.2.1, hseq, hwf.2.2.2.1, by
                          intro t ht
                          rcases List.mem_append.mp ht with ht | ht
                          · exact hwf.2.2.2.2 t ht
                          · simp only [List.mem_singleton] at ht
                            subst t
                            exact (BC.Value.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
                      by
                        simp only [Value.liveTransportWork, bcValueWork,
                          bcListWork_append_one,
                          BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                        have := sizeOf_le_coe β
                        omega,
                      ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1, hvalid.2.2.1, by
                        intro t ht
                        rcases List.mem_append.mp ht with ht | ht
                        · exact hvalid.2.2.2 t ht
                        · simp only [List.mem_singleton] at ht
                          subst t
                          exact (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                      fun Alpha hdead => by
                        have hβnot : β ∉ Alpha.image some := by
                          cases β with
                          | none => simp
                          | some β =>
                              simpa only [Finset.mem_image, Option.some.injEq,
                                exists_eq_right] using
                                (fun hβ => LftCtxWellFormed.not_live_of_dead
                                  (hdead β hβ) hβlive)
                        simp [Value.hardCount, hβnot],
                      by simp only [Value.resTrueCount, le_refl],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · /- The target lifetime is dead, hence so is the loan's own:
                       hide the loan and rewrap it as a fake mutable loan at
                       `β`, which reproduces the BC image `⌊β mut τ'⌋`. -/
                    have hdeadβ : BC.LftDead Γ β := by
                      cases β with
                      | none => exact BC.LftDead.empty
                      | some β => exact .mem hβlive
                    have hdeadCurrent : BC.LftDead Γ current :=
                      BC.LftDead.leDead hdeadβ hα
                    obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                      hideCyclicMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                        (BC.Value.WellFormed.mutLoan_iff.mp hwfτ'C).1
                        (by have h := hallτ'; avl_simp at h; exact h.2) hinner.toExtSubtype
                    refine ⟨.fakeMutLoan β
                        (.cyclicMutLoan false ℓ Α_c current τ_f (τs ++ [τ'_inner])),
                      .fakeMutLoanRight rfl rfl hsubV,
                      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf', ?_,
                      ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
                          hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                    simp only [Value.liveTransportWork, bcValueWork,
                      bcListWork_append_one,
                      BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                    have := sizeOf_le_coe β
                    omega
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case mutLoanVisible =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  rename_i ℓ α₀ current τ_f τs
                  cases β with
                  | none =>
                      /- BC retargets the loan at the empty lifetime, so `Lft-Le-Dead`
                         makes `current` dead. `Subtype-MutableLoan` may therefore hide
                         the loan, and `Subtype-FakeMutableLoan-Right` rebuilds the BC
                         image `⌊∅ mut τ'⌋` around the hidden loan's bare view. -/
                      have hdeadCurrent : BC.LftDead Γ (some current) :=
                        BC.LftDead.leDead BC.LftDead.empty hα
                      obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                        hideMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ'C).1
                          (by have h := hallτ'; avl_simp at h; exact h.2) hinner.toExtSubtype
                      refine ⟨.fakeMutLoan none
                          (.mutLoan false ℓ α₀ current τ_f (τs ++ [τ'_inner])),
                        .fakeMutLoanRight rfl rfl hsubV,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                            BC.LftVar.ofOpt_none, hto']), hwf', ?_,
                        ⟨trivial, hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                      simp only [Option.none.sizeOf_spec, Value.liveTransportWork, bcValueWork,
                        bcListWork_append_one,
                        BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      omega
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · have hseq :=
                          subtypeSequence.append_one_ext hwf.2.2.1 hinner.toExtSubtype
                        exact ⟨.mutLoan true ℓ α₀ β τ_f (τs ++ [τ'_inner]),
                          .mutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp),
                          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                              BC.LftVar.ofOpt_some, latestFuture_append_one]),
                          ⟨BC.LftLe.trans hwf.1 hα, by simp, hseq,
                            hwf.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hwf.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact (BC.Value.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
                          by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork_append_one,
                              BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                            have := sizeOf_coe_some β
                            omega,
                          ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1, by
                            intro t ht
                            rcases List.mem_append.mp ht with ht | ht
                            · exact hvalid.2.2.2 t ht
                            · simp only [List.mem_singleton] at ht
                              subst t
                              exact (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                          fun Alpha hdead => by
                            have hβnot : β ∉ Alpha := fun hβ =>
                              (hdead β hβ).not_live hβlive
                            simp only [Value.hardCount, if_neg hβnot]
                            omega,
                          by simp only [Value.resTrueCount, le_refl],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                      · /- The target lifetime is dead, hence so is `current`:
                           hide the loan and rewrap it as a fake mutable loan at
                           `β`, which reproduces the BC image `⌊β mut τ'⌋`. -/
                        have hdeadCurrent : BC.LftDead Γ (some current) :=
                          BC.LftDead.leDead (.mem hβlive) hα
                        obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                          hideMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                            (BC.Value.WellFormed.mutLoan_iff.mp hwfτ'C).1
                            (by have h := hallτ'; avl_simp at h; exact h.2) hinner.toExtSubtype
                        refine ⟨.fakeMutLoan (some β)
                            (.mutLoan false ℓ α₀ current τ_f
                              (τs ++ [τ'_inner])),
                          .fakeMutLoanRight rfl rfl hsubV,
                          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                              BC.LftVar.ofOpt_some, hto']), hwf', ?_,
                          ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                        simp only [Value.liveTransportWork, bcValueWork,
                          bcListWork_append_one,
                          BC.Value.mutLoan.sizeOf_spec,
                          Option.some.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
                        have := sizeOf_coe_some β
                        omega
              case virtualMutLoan =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  rename_i α₀ current v_inner τ_f τs
                  cases β with
                  | none =>
                      change v_inner.loanSet ⊆ Λ at hΛ
                      have hbase := hwf.2.2.1
                      have hcurrentDead :
                          BC.LftDead Γ (some current) :=
                        .mem (fun hlv =>
                          hα.not_le_none hlv)
                      have hfixedDead :
                          BC.LftDead Γ (some α₀) :=
                        .leDead hcurrentDead hwf.2.1
                      have hbaseΓ : HasType D Δ Γ Α v_inner τ_f := by
                        have hkΓ := LLBCA.LftCtx.kill_eq_of_dead hfixedDead
                        rw [hkΓ] at hbase
                        exact hbase
                      have hnhFut : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v_inner.hiddenAdt :=
                        virtualMutLoan_futures_avoid hwf (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                      have hdist₀ : v_inner.HiddenDistinct := by
                        simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist
                      have hhid₀ : ∀ a ∈ v_inner.hiddenOf, a ∈ Γ.hidden := by hid_comp hhidΓ
                      /- The content reaches its first future along its stored typing (Key′),
                         then the remaining futures by `key`'s sequence component. -/
                      obtain ⟨v₁, hs₁, hto₁, hwf₁, hwork₁, hvalid₁, hclean₁, hrc₁, hhid₁, hcyc₁,
                          hret₁⟩ :=
                        transportTyped hD ih.1 hbaseΓ rfl rfl hΛ hwf.1 hvalid.2.2.1
                          hvalid.2.2.2.1 (.refl rfl) (by
                            simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                            omega) (by simpa only [Value.resTrueCount] using hk)
                          (hnhFut τ_f List.mem_cons_self) hdist₀ hhid₀
                      obtain ⟨v_f, hseq₁, hto_f, hwf_f,
                          hwork_f₁, hvalid_f, hclean_f₁, hrc_f₁, hhid_f₁, hcyc_f₁, hret_f₁⟩ :=
                        ih.2 (Λ₀ := Λ ∪ v_inner.loanSet)
                          (Λ := Λ ∪ v_inner.loanSet ∪ v₁.loanSet) Finset.subset_union_left
                          Finset.subset_union_right hto₁ hwf₁ hvalid₁ hvalid.2.2.2.2
                          hwf.2.2.2.1 (by
                            simp only [Value.liveTransportWork, bcValueWork] at hsize hwork₁ ⊢
                            omega)
                          (le_trans hrc₁ (by simpa only [Value.resTrueCount] using hk))
                          (Disjoint.mono subset_rfl hhid₁ (hnhFut τ_f List.mem_cons_self))
                          (fun σ hσ => Disjoint.mono subset_rfl hhid₁
                            (hnhFut σ (List.mem_cons_of_mem _ hσ)))
                          (hdist₀.of_subtype hs₁)
                          (hiddenIn_of_le hhid₀ hhid₁ hret₁.le)
                      have hseqV : subtypedValSequence D Δ (.ext Γ) Α Λ v_inner (τ_f :: τs) v_f :=
                        ⟨v₁, hs₁, hto₁, ⟨_, hvalid₁.toValid hl⟩, hseq₁⟩
                      have hwork_f : v_f.liveTransportWork ≤
                          v_inner.liveTransportWork + bcListWork (τ_f :: τs) := by
                        simp only [bcListWork]
                        omega
                      have hclean_f : ∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          v_f.hardCount Alpha ≤ v_inner.hardCount Alpha :=
                        fun Alpha hdead => Nat.le_trans (hclean_f₁ Alpha hdead) (hclean₁ Alpha hdead)
                      have hrc_f : v_f.resTrueCount ≤ v_inner.resTrueCount := le_trans hrc_f₁ hrc₁
                      have hhid_f : v_f.hiddenAdt ⊆ v_inner.hiddenAdt := hhid_f₁.trans hhid₁
                      have hcyc_f : v_f.cyclicSet ⊆ v_inner.cyclicSet := hcyc_f₁.trans hcyc₁
                      have hret_f : v_f.retained = v_inner.retained := hret_f₁.trans hret₁
                      have hsubExpose :
                          Subtype D Δ (.ext Γ) Α Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            v_f :=
                        Subtype.virtualMutLoanDeadLeftRule
                          rfl hcurrentDead hseqV
                      have hΛFinal :
                          v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                        Finset.subset_union_right
                      have hhid_f' : v_f.hiddenAdt ⊆
                          (Value.virtualMutLoan α₀ current v_inner τ_f τs).hiddenAdt :=
                        hhid_f.trans (by sub_comp)
                      have hcyc_f' : v_f.cyclicSet ⊆
                          (Value.virtualMutLoan α₀ current v_inner τ_f τs).cyclicSet := by
                        simpa only [Value.cyclicSet] using hcyc_f
                      obtain ⟨v', hsubFinal, hto', hwf',
                          hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                        ih.1 hΛFinal hto_f hwf_f
                          hvalid_f (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork,
                              BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize hwork_f ⊢
                            omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk))
                          (Disjoint.mono (by sub_comp) hhid_f' hnhτ)
                          (Disjoint.mono (by sub_comp) hhid_f' hnhτ')
                          (Value.HiddenDistinct.of_seq hseqV (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist))
                          (hiddenIn_of_le (by hid_comp hhidΓ) hhid_f hret_f.le)
                      have hwrap :
                          Subtype D Δ (.ext Γ) Α (Λ ∪ v_f.loanSet) v_f
                            (.fakeMutLoan none v') :=
                        .fakeMutLoanRight rfl rfl hsubFinal
                      have hsubResult :
                          Subtype D Δ (.ext Γ) Α Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            (.fakeMutLoan none v') :=
                        Subtype.trans hsubExpose hwrap
                          (Finset.union_subset Finset.subset_union_left
                            (Finset.Subset.trans hΛ
                              Finset.subset_union_left))
                      exact ⟨.fakeMutLoan none v', hsubResult,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                            BC.LftVar.ofOpt_none, hto']), hwf',
                        by
                          simp only [Option.none.sizeOf_spec, Value.liveTransportWork, bcValueWork,
                            bcListWork,
                            BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork_f hwork' ⊢
                          omega, ⟨trivial, hvalid'⟩,
                        fun Alpha hdead => by
                          have h1 := hclean_f Alpha hdead
                          have h2 := hclean' Alpha hdead
                          simp only [Value.hardCount]
                          omega,
                        by simp only [Value.resTrueCount] at hk ⊢; omega,
                        by simpa only [Value.hiddenAdt] using hhid'.trans hhid_f',
                        by simpa only [Value.cyclicSet] using hcyc'.trans hcyc_f',
                        by simp only [Value.retained]; exact hret'.trans hret_f⟩
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · have hbase := HasType.kill_ctx (Γ₀ := Γ.toLftCtx) (α := some α₀) hwf.2.2.1
                        have hseq :=
                          subtypeSequence.append_one_ext hwf.2.2.2.1
                            hinner.toExtSubtype
                        exact ⟨.virtualMutLoan α₀ β v_inner
                            τ_f (τs ++ [τ'_inner]),
                          .virtualMutLoan rfl rfl hα
                            ⟨[τ'_inner], rfl⟩
                            (.refl rfl) hseq hbase
                            hwf.2.2.2.2.1,
                          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                              BC.LftVar.ofOpt_some, latestFuture_append_one]),
                          ⟨hwf.1, BC.LftLe.trans hwf.2.1 hα,
                            hwf.2.2.1, hseq, hwf.2.2.2.2.1,
                            hwf.2.2.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hwf.2.2.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact (BC.Value.WellFormed.mutLoan_iff.mp
                                  hwfτ'C).1⟩,
                          by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork_append_one, List.length_append,
                              List.length_singleton,
                              BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                            have := sizeOf_coe_some β
                            omega,
                          ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1,
                            hvalid.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hvalid.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                          fun Alpha hdead => by
                            have hβnot : β ∉ Alpha := fun hβ =>
                              (hdead β hβ).not_live hβlive
                            simp only [Value.hardCount, if_neg hβnot]
                            omega,
                          by simp only [Value.resTrueCount, le_refl],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                      · have hβdead : BC.LftDead Γ (some β) :=
                          .mem hβlive
                        have hcurrentDead :
                            BC.LftDead Γ (some current) :=
                          .leDead hβdead hα
                        have hfixedDead :
                            BC.LftDead Γ (some α₀) :=
                          .leDead hcurrentDead hwf.2.1
                        change v_inner.loanSet ⊆ Λ at hΛ
                        have hbase := hwf.2.2.1
                        have hbaseΓ : HasType D Δ Γ Α v_inner τ_f := by
                          have hkΓ := LLBCA.LftCtx.kill_eq_of_dead hfixedDead
                          rw [hkΓ] at hbase
                          exact hbase
                        have hnhFut : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v_inner.hiddenAdt :=
                          virtualMutLoan_futures_avoid hwf (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                        have hdist₀ : v_inner.HiddenDistinct := by
                          simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist
                        have hhid₀ : ∀ a ∈ v_inner.hiddenOf, a ∈ Γ.hidden := by hid_comp hhidΓ
                        /- The content reaches its first future along its stored typing (Key′),
                           then the remaining futures by `key`'s sequence component. -/
                        obtain ⟨v₁, hs₁, hto₁, hwf₁, hwork₁, hvalid₁, hclean₁, hrc₁, hhid₁, hcyc₁,
                            hret₁⟩ :=
                          transportTyped hD ih.1 hbaseΓ rfl rfl hΛ hwf.1 hvalid.2.2.1
                            hvalid.2.2.2.1 (.refl rfl) (by
                              simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                              omega) (by simpa only [Value.resTrueCount] using hk)
                            (hnhFut τ_f List.mem_cons_self) hdist₀ hhid₀
                        obtain ⟨v_f, hseq₁, hto_f, hwf_f,
                            hwork_f₁, hvalid_f, hclean_f₁, hrc_f₁, hhid_f₁, hcyc_f₁, hret_f₁⟩ :=
                          ih.2 (Λ₀ := Λ ∪ v_inner.loanSet)
                            (Λ := Λ ∪ v_inner.loanSet ∪ v₁.loanSet) Finset.subset_union_left
                            Finset.subset_union_right hto₁ hwf₁ hvalid₁ hvalid.2.2.2.2
                            hwf.2.2.2.1 (by
                              simp only [Value.liveTransportWork, bcValueWork] at hsize hwork₁ ⊢
                              omega)
                            (le_trans hrc₁ (by simpa only [Value.resTrueCount] using hk))
                            (Disjoint.mono subset_rfl hhid₁ (hnhFut τ_f List.mem_cons_self))
                            (fun σ hσ => Disjoint.mono subset_rfl hhid₁
                              (hnhFut σ (List.mem_cons_of_mem _ hσ)))
                            (hdist₀.of_subtype hs₁)
                            (hiddenIn_of_le hhid₀ hhid₁ hret₁.le)
                        have hseqV : subtypedValSequence D Δ (.ext Γ) Α Λ v_inner (τ_f :: τs) v_f :=
                          ⟨v₁, hs₁, hto₁, ⟨_, hvalid₁.toValid hl⟩, hseq₁⟩
                        have hwork_f : v_f.liveTransportWork ≤
                            v_inner.liveTransportWork + bcListWork (τ_f :: τs) := by
                          simp only [bcListWork]
                          omega
                        have hclean_f : ∀ (Alpha : Finset Lifetime),
                            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                            v_f.hardCount Alpha ≤ v_inner.hardCount Alpha :=
                          fun Alpha hdead => Nat.le_trans (hclean_f₁ Alpha hdead) (hclean₁ Alpha hdead)
                        have hrc_f : v_f.resTrueCount ≤ v_inner.resTrueCount := le_trans hrc_f₁ hrc₁
                        have hhid_f : v_f.hiddenAdt ⊆ v_inner.hiddenAdt := hhid_f₁.trans hhid₁
                        have hcyc_f : v_f.cyclicSet ⊆ v_inner.cyclicSet := hcyc_f₁.trans hcyc₁
                        have hret_f : v_f.retained = v_inner.retained := hret_f₁.trans hret₁
                        have hsubExpose :
                            Subtype D Δ (.ext Γ) Α Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs) v_f :=
                          Subtype.virtualMutLoanDeadLeftRule
                            rfl hcurrentDead hseqV
                        have hΛFinal :
                            v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                          Finset.subset_union_right
                        have hhid_f' : v_f.hiddenAdt ⊆
                            (Value.virtualMutLoan α₀ current v_inner τ_f τs).hiddenAdt :=
                          hhid_f.trans (by sub_comp)
                        have hcyc_f' : v_f.cyclicSet ⊆
                            (Value.virtualMutLoan α₀ current v_inner τ_f τs).cyclicSet := by
                          simpa only [Value.cyclicSet] using hcyc_f
                        obtain ⟨v', hsubFinal, hto', hwf',
                            hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                          ih.1 hΛFinal hto_f hwf_f
                            hvalid_f (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                              simp only [Value.liveTransportWork, bcValueWork,
                                bcListWork,
                                BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize hwork_f ⊢
                              omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk))
                            (Disjoint.mono (by sub_comp) hhid_f' hnhτ)
                            (Disjoint.mono (by sub_comp) hhid_f' hnhτ')
                          (Value.HiddenDistinct.of_seq hseqV (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist))
                          (hiddenIn_of_le (by hid_comp hhidΓ) hhid_f hret_f.le)
                        have hwrap :
                            Subtype D Δ (.ext Γ) Α (Λ ∪ v_f.loanSet) v_f
                              (.fakeMutLoan (some β) v') :=
                          .fakeMutLoanRight rfl rfl hsubFinal
                        have hsubResult :
                            Subtype D Δ (.ext Γ) Α Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs)
                              (.fakeMutLoan (some β) v') :=
                          Subtype.trans hsubExpose hwrap
                            (Finset.union_subset
                              Finset.subset_union_left
                              (Finset.Subset.trans hΛ
                                Finset.subset_union_left))
                        exact ⟨.fakeMutLoan (some β) v', hsubResult,
                          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                              BC.LftVar.ofOpt_some, hto']), hwf',
                          by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork,
                              BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork_f hwork' ⊢
                            have := sizeOf_coe_some β
                            have := Option.some.sizeOf_spec β
                            omega,
                          ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                          fun Alpha hdead => by
                            have h1 := hclean_f Alpha hdead
                            have h2 := hclean' Alpha hdead
                            simp only [Value.hardCount]
                            omega,
                          by simp only [Value.resTrueCount] at hk ⊢; omega,
                          by simpa only [Value.hiddenAdt] using hhid'.trans hhid_f',
                          by simpa only [Value.cyclicSet] using hcyc'.trans hcyc_f',
                        by simp only [Value.retained]; exact hret'.trans hret_f⟩
              case fakeMutLoan =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ Α true at hwf
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 hΛ htoInner hwf hvalid.2
                      (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  exact ⟨.fakeMutLoan β v',
                    .fakeMutLoan rfl rfl hα hsubV,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                      have := sizeOf_le_coe β
                      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | deadMutBorrow
                  | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resBorrowReserved | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case resLoanVisible =>
                  intro ℓ α₀ a p current β₀ b f τs hv htype
                  subst hv
                  injection htype with ha hf
                  simp only [BC.LftVar.monadLift_inj] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hf
                  have hseq := subtypeSequence.append_one_ext
                    hwf.2.2.2.2.2.2.1 hinner.toExtSubtype
                  have hhidden := hwf.2.2.2.2.2.2.2.1 rfl
                  have hstep : Subtype D Δ (.ext Γ) Α Λ
                      (.resLoan false ℓ α₀ a p current true β₀ b f τs)
                      (.resLoan false ℓ α₀ a p current true β₀ β f
                        (τs ++ [τ'_inner])) :=
                    .resLoan rfl rfl (.refl rfl) hα (toExtSeal (BC.Subtype.refl' _))
                      (.refl rfl) ⟨[τ'_inner], rfl⟩ hseq
                      (fun _ => hhidden.1) (fun _ => hhidden.2.2)
                      (fun _ => hhidden.2.1) (by simp)
                  refine ⟨_, hstep, ?_, hwf.subtype hD hstep, ?_, ?_,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one,
                      bcValueWork, BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                    have := sizeOf_le_coe β
                    omega
                  · rcases hvalid with ⟨hα₀, ha, hβ₀, hb, hc, hp, hf, hts⟩
                    refine ⟨hα₀, ha, hβ₀, (by have h := hallτ'; avl_simp at h; exact h.1), hc, hp, hf, ?_⟩
                    intro σ hσ
                    rcases List.mem_append.mp hσ with hσ | hσ
                    · exact hts σ hσ
                    · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2)
              case cyclicResLoanVisible =>
                  intro ℓ Α_c β₀ b f τs current hv htype
                  subst hv
                  injection htype with ha hf
                  simp only [BC.LftVar.monadLift_eq_some_free] at ha
                  rw [eq_comm] at ha
                  subst ha
                  subst hf
                  by_cases hdeadTarget : BC.LftDead Γ β
                  · have hd := hdeadTarget.leDead hα
                    have hseq := hwf.2.2.1.snoc (toExtSealE hinner.toExtSubtype)
                    have hs : Subtype D Δ (.ext Γ) Α Λ
                        (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
                        (.cyclicResLoan false ℓ Α_c β₀ b f (τs ++ [τ'_inner]) current) :=
                      .cyclicResLoan rfl rfl (.refl rfl) (List.prefix_append _ _) hseq (fun _ => hd)
                        (.refl rfl) hwf.2.2.2.2.1
                    have hstep : Subtype D Δ (.ext Γ) Α Λ
                        (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
                        (.fakeMutLoan β (.cyclicResLoan false ℓ Α_c β₀ b f (τs ++ [τ'_inner]) current)) :=
                      .fakeMutLoanRight rfl rfl hs
                    refine ⟨_, hstep, ?_, hwf.subtype hD hstep, ?_, ?_, fun _ _ => Nat.le_refl _,
                      Nat.le_refl _, by simp only [Value.hiddenAdt, subset_refl], by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                    · simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, latestFuture_append_one]
                    · simp only [Value.liveTransportWork, bcListWork_append_one, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      have := sizeOf_le_coe β
                      omega
                    · refine ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.1, hvalid.2.1, hvalid.2.2.1,
                        hvalid.2.2.2.1,
                        hvalid.2.2.2.2.1, ?_⟩
                      intro σ hσ
                      rcases List.mem_append.mp hσ with hσ | hσ
                      · exact hvalid.2.2.2.2.2 σ hσ
                      · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2)
                  · cases β with
                    | none => exact (hdeadTarget .empty).elim
                    | some b' =>
                      have hbLive : BC.LftLive Γ b' := by
                        by_contra hn
                        exact hdeadTarget (.mem hn)
                      have hseq := subtypeSequence.append_one_ext hwf.2.2.1 hinner.toExtSubtype
                      have hstep : Subtype D Δ (.ext Γ) Α Λ
                          (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
                          (.cyclicResLoan true ℓ Α_c β₀ b' f (τs ++ [τ'_inner]) current) :=
                        .cyclicResLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp) (.refl rfl)
                          hwf.2.2.2.2.1
                      refine ⟨_, hstep, ?_, hwf.subtype hD hstep, ?_, ?_,
                        fun Alpha hdead => by
                          have hb' : b' ∉ Alpha := fun hb' =>
                            (hdead b' hb').not_live hbLive
                          simp only [Value.hardCount, if_neg hb']
                          omega,
                        by simp only [Value.resTrueCount, le_refl],
                    by simp only [Value.hiddenAdt, subset_refl],
                    by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                      · simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                          latestFuture_append_one]
                      · simp only [Value.liveTransportWork, bcListWork_append_one,
                          bcValueWork, BC.Value.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                        have := sizeOf_coe_some b'
                        omega
                      · rcases hvalid with ⟨hβ₀, hb, hA, hc, hf, hts⟩
                        refine ⟨hβ₀, (by have h := hallτ'; avl_simp at h; exact h.1), hA, hc, hf, ?_⟩
                        intro σ hσ
                        rcases List.mem_append.mp hσ with hσ | hσ
                        · exact hts σ hσ
                        · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2)
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | shrLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case shrLoanVisible =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i ℓ α v_inner τ_inner
                  /- The payload is well formed at `insert α Α` while the BC
                     premise runs at `insert β Α`; `α ≤ β` retargets it. -/
                  obtain ⟨-, hwf⟩ := hwf
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  /- The target loan lifetime `β` occurs in `τ'`, hence is not hidden in
                     the payload (nor, by the transport's output, in the new payload). -/
                  have hβnh : v_inner.NotHidden β := by
                    intro a ha hmem
                    subst ha
                    rcases Multiset.mem_add.mp hmem with hadt | hret
                    · exact (Finset.disjoint_left.mp hnhτ') (a := a)
                        (by simp [BC.Value.lifetimes]) (by simpa only [Value.hiddenAdt, Finset.mem_val] using hadt)
                    · -- TODO(exadt-w3): `β ∉ retained(v_inner)`. The target loan lifetime `β`
                      -- occurs in `τ'`, which the hypotheses keep disjoint from
                      -- `hidden_adt(v_inner)` only; retained lists are unconstrained by
                      -- `hidden_wf` (the retained-lifetime clause is not preserved by
                      -- Reorg-Subtype-Exists, session 2026-10-26k). Needs the transport's
                      -- disjointness hypothesis restated over `hidden(v_inner)`.
                      exact sorry
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner
                      (hwf.change_alpha_core (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact Or.inr (Or.inr ⟨β, Finset.mem_insert_self _ _,
                            fun a ha hm => hβnh a ha (Multiset.mem_toFinset.mp hm),
                            by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hα⟩)
                        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hγ))))
                      hvalid.2 (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                      (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  exact ⟨.shrLoan true ℓ β v',
                    .shrLoan rfl rfl hα
                      (fun _ => Or.inr (fun a ha hmem => by
                        rcases Multiset.mem_add.mp hmem with hadt | hret
                        · exact hβnh a ha (Value.mem_hiddenOf_of_mem_hiddenAdt (hhid' hadt))
                        · exact hβnh a ha (Multiset.mem_add.mpr (Or.inr (hret' ▸ hret)))))
                      (fun h => by simp at h)
                      (by simpa using hsubV),
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp,
                        hwf'⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                      have := sizeOf_le_coe β
                      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | box hsource htarget hinner =>
              subst hsource
              subst htarget
              rename_i τb τb'
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case box =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ Α true at hwf
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 hΛ htoInner hwf
                      hvalid (by avl_simp at hallτ'; exact hallτ')
                      hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Value.box.sizeOf_spec] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  exact ⟨.box v', .box rfl rfl hsubV,
                    (by simp only [Value.toBC, hto']), hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Value.box.sizeOf_spec] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | fnPtr hsource htarget hsubFn =>
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case fnPtr =>
                  intro f τs τ_fn τ_fn_0 hv he
                  subst hv
                  subst he
                  have hsubV : Subtype D Δ (.ext Γ) Α Λ (.fnPtr f τs (.fnPtr _ _ _ _) τ_fn_0)
                      (.fnPtr f τs (.fnPtr _ _ _ _) τ_fn_0) :=
                    .fnPtr rfl rfl rfl hsubFn
                  exact ⟨_, hsubV, by simp only [Value.toBC], Value.WellFormed.subtype hD hwf hsubV,
                    by
                      simp only [Value.liveTransportWork]
                      omega, ⟨hvalid.1, hallτ', hvalid.2.2⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | box | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | tuple hsource htarget hlen hcomponents =>
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case tuple =>
                  intros
                  rename_i hv htype hlenTo htos
                  injection htype
                  subst_lft
                  rename_i τs' vs τs
                  classical
                  change Values.WellFormed D Δ Γ Α vs true at hwf
                  change Values.AllValidLifetimesH Γ' Γh vs at hvalid
                  avl_simp at hallτ'
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i)
                            (hjOut : j < outs.length),
                          Subtype D Δ (.ext Γ) Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i)
                            (hjOut : j < outs.length),
                          ((outs.get ⟨j, hjOut⟩).toBC = (τs'.get ⟨j, by omega⟩))) ∧
                        Values.WellFormed D Δ Γ Α outs true ∧
                        Values.liveTransportWork outs ≤
                          Values.liveTransportWork (vs.take i) +
                            bcListWork (τs'.take i) ∧
                        Values.AllValidLifetimesH Γ' Γh outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) ∧
                        Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).hiddenAdt ⊆ (vs.get ⟨j, by omega⟩).hiddenAdt) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).cyclicSet ⊆ (vs.get ⟨j, by omega⟩).cyclicSet) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).retained = (vs.get ⟨j, by omega⟩).retained) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.liveTransportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), (fun _ hj _ => by omega)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < τs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne, hrcOne, hhidOne, hcycOne, hretOne⟩ :=
                          ih.1 hΛi (htos i hiElem)
                            (Values.WellFormed.get hwf i hiElem)
                            (Values.AllValidLifetimesH.get hvalid i hiElem)
                            (BC.Values.AllValidLifetimes.get hallτ' i hiTarget)
                            (hcomponents i (by omega)) (by
                              have hvWork :=
                                Values.liveTransportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Value.getElem_size_lt τs' i hiTarget
                              simp only [Value.liveTransportWork,
                                bcValueWork] at hsize ⊢
                              omega)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                            (Disjoint.mono (lifetimes_tuple_get τs i (by omega))
                              (hiddenAdt_tuple_get vs i hiElem) hnhτ)
                            (Disjoint.mono (lifetimes_tuple_get τs' i hiTarget)
                              (hiddenAdt_tuple_get vs i hiElem) hnhτ')
                            (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hiElem) rfl (.base rfl rfl)))
                            (Read.hiddenOf_mem hhidΓ (.fieldTuple rfl (List.getElem?_eq_getElem hiElem) rfl (.base rfl rfl)))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut
                            hvalidOne,
                          ?_, ?_, ?_, ?_, ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut,
                              htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact congrArg Value.toBC (List.getElem_append_left (by omega))
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              τs'.take (i + 1) =
                                τs'.take i ++ [τs'[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.liveTransportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.liveTransportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Alpha hdead
                          have h1 := hcleanOut Alpha hdead
                          have h2 := hcleanOne Alpha hdead
                          have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.hardCount_append_one,
                            Values.hardCount_append_one]
                          omega
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.resTrueCount_append_one,
                            Values.resTrueCount_append_one]
                          omega
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hhidOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hhidOne
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hcycOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hcycOne
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hretOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hretOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : τs'.take vs.length = τs' :=
                    (List.take_eq_self_iff τs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  rw [htakeVs] at hrcOut
                  have hbcWork := bcListWork_le_tuple τs'
                  exact ⟨.tuple outs,
                    .tuple rfl rfl hlenOut.symm (fun i hi => by
                      apply Subtype.antiLoanSet
                        (hsub := hsubsOut i hi (by omega))
                      intro ℓ hℓ
                      simp only [Finset.mem_union] at hℓ ⊢
                      rcases hℓ with (hbase | hprefix)
                      · rcases hbase with hbase | hother
                        · exact Or.inl hbase
                        · exact Or.inl (hΛ (tupleLoanSet_mono
                            (fun w hw => by
                              simp only [List.mem_append] at hw
                              rcases hw with hw | hw
                              · exact List.mem_of_mem_take hw
                              · exact List.mem_of_mem_drop hw)
                            hother))
                      · exact Or.inr hprefix),
                    (by
                      simp only [Value.toBC]
                      exact congrArg BC.Value.tuple
                        (Values.toBC_map_eq (by omega)
                          (fun i hi => htosOut i (by omega) hi))),
                    hwfOut,
                    by
                      simp only [Value.liveTransportWork]
                      omega,
                    hvalidOut,
                    fun Alpha hdead => by
                      have h := hcleanOut Alpha hdead
                      simpa only [Value.hardCount, List.take_length] using h,
                    by simpa only [Value.resTrueCount] using hrcOut,
                    hiddenAdt_tuple_pointwise (by omega) (fun i hi => by
                      simpa only [List.get_eq_getElem] using hhidOut i (by omega) hi),
                    cyclicSet_tuple_pointwise (by omega) (fun i hi => by
                      simpa only [List.get_eq_getElem] using hcycOut i (by omega) hi),
                    by
                      simp only [Value.retained]
                      exact retained_foldl_congr (by omega) (fun i hi => by
                        simpa only [List.get_eq_getElem] using hretOut i (by omega) hi)⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | mutLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  /- Same as the concrete case: `Subtype-MutableLoan-Dead-Left`
                     makes the cyclic loan's current lifetime dead, so the loan
                     may be hidden and its BC image becomes the bare target. -/
                  injection htype
                  subst_lft
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep (Λ := Λ) rfl hdead hwf hvalid hwfτ'C
                      hallτ' hinner.toExtSubtype
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    bcListWork_append_one]
                  omega
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case mutLoanVisible =>
                  intros
                  rename_i hv htype
                  /- BC applied `Subtype-MutableLoan-Dead-Left`, so the loan's
                     current lifetime is dead: `Subtype-MutableLoan` may hide the
                     loan, and `toBC`'s hidden-ML case then makes its BC image the
                     bare target type. This is the case a `MutLoansLive`
                     precondition would have to rule out by contradiction. -/
                  injection htype
                  subst_lft
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep (Λ := Λ) rfl hdead hwf hvalid hwfτ'C hallτ'
                      hinner.toExtSubtype
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    bcListWork_append_one]
                  omega
              case virtualMutLoan =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  rename_i α₀ current v_inner τ_f τs
                  change v_inner.loanSet ⊆ Λ at hΛ
                  have hbase := hwf.2.2.1
                  have hfixedDead :
                      BC.LftDead Γ (some α₀) :=
                    .leDead hdead hwf.2.1
                  have hbaseΓ : HasType D Δ Γ Α v_inner τ_f := by
                    have hkΓ := LLBCA.LftCtx.kill_eq_of_dead hfixedDead
                    rw [hkΓ] at hbase
                    exact hbase
                  have hnhFut : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v_inner.hiddenAdt :=
                    virtualMutLoan_futures_avoid hwf (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                  have hdist₀ : v_inner.HiddenDistinct := by
                    simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist
                  have hhid₀ : ∀ a ∈ v_inner.hiddenOf, a ∈ Γ.hidden := by hid_comp hhidΓ
                  /- The content reaches its first future along its stored typing (Key′),
                     then the remaining futures by `key`'s sequence component. -/
                  obtain ⟨v₁, hs₁, hto₁, hwf₁, hwork₁, hvalid₁, hclean₁, hrc₁, hhid₁, hcyc₁,
                      hret₁⟩ :=
                    transportTyped hD ih.1 hbaseΓ rfl rfl hΛ hwf.1 hvalid.2.2.1
                      hvalid.2.2.2.1 (.refl rfl) (by
                        simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                      (hnhFut τ_f List.mem_cons_self) hdist₀ hhid₀
                  obtain ⟨v_f, hseq₁, hto_f, hwf_f,
                      hwork_f₁, hvalid_f, hclean_f₁, hrc_f₁, hhid_f₁, hcyc_f₁, hret_f₁⟩ :=
                    ih.2 (Λ₀ := Λ ∪ v_inner.loanSet)
                      (Λ := Λ ∪ v_inner.loanSet ∪ v₁.loanSet) Finset.subset_union_left
                      Finset.subset_union_right hto₁ hwf₁ hvalid₁ hvalid.2.2.2.2
                      hwf.2.2.2.1 (by
                        simp only [Value.liveTransportWork, bcValueWork] at hsize hwork₁ ⊢
                        omega)
                      (le_trans hrc₁ (by simpa only [Value.resTrueCount] using hk))
                      (Disjoint.mono subset_rfl hhid₁ (hnhFut τ_f List.mem_cons_self))
                      (fun σ hσ => Disjoint.mono subset_rfl hhid₁
                        (hnhFut σ (List.mem_cons_of_mem _ hσ)))
                      (hdist₀.of_subtype hs₁)
                      (hiddenIn_of_le hhid₀ hhid₁ hret₁.le)
                  have hseqV : subtypedValSequence D Δ (.ext Γ) Α Λ v_inner (τ_f :: τs) v_f :=
                    ⟨v₁, hs₁, hto₁, ⟨_, hvalid₁.toValid hl⟩, hseq₁⟩
                  have hwork_f : v_f.liveTransportWork ≤
                      v_inner.liveTransportWork + bcListWork (τ_f :: τs) := by
                    simp only [bcListWork]
                    omega
                  have hclean_f : ∀ (Alpha : Finset Lifetime),
                      (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                      v_f.hardCount Alpha ≤ v_inner.hardCount Alpha :=
                    fun Alpha hdead => Nat.le_trans (hclean_f₁ Alpha hdead) (hclean₁ Alpha hdead)
                  have hrc_f : v_f.resTrueCount ≤ v_inner.resTrueCount := le_trans hrc_f₁ hrc₁
                  have hhid_f : v_f.hiddenAdt ⊆ v_inner.hiddenAdt := hhid_f₁.trans hhid₁
                  have hcyc_f : v_f.cyclicSet ⊆ v_inner.cyclicSet := hcyc_f₁.trans hcyc₁
                  have hret_f : v_f.retained = v_inner.retained := hret_f₁.trans hret₁
                  have hsubExpose :
                      Subtype D Δ (.ext Γ) Α Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v_f :=
                    Subtype.virtualMutLoanDeadLeftRule
                      rfl hdead hseqV
                  have hΛFinal :
                      v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                    Finset.subset_union_right
                  have hhid_f' : v_f.hiddenAdt ⊆
                      (Value.virtualMutLoan α₀ current v_inner τ_f τs).hiddenAdt :=
                    hhid_f.trans (by sub_comp)
                  have hcyc_f' : v_f.cyclicSet ⊆
                      (Value.virtualMutLoan α₀ current v_inner τ_f τs).cyclicSet := by
                    simpa only [Value.cyclicSet] using hcyc_f
                  obtain ⟨v', hsubFinal, hto', hwf',
                      hwork', hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 hΛFinal hto_f hwf_f
                      hvalid_f hallτ' hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          bcListWork] at hsize hwork_f ⊢
                        omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk))
                      (Disjoint.mono (by sub_comp) hhid_f' hnhτ)
                      (Disjoint.mono (by sub_comp) hhid_f' hnhτ')
                          (Value.HiddenDistinct.of_seq hseqV (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist))
                          (hiddenIn_of_le (by hid_comp hhidΓ) hhid_f hret_f.le)
                  have hsubResult :
                      Subtype D Δ (.ext Γ) Α Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v' :=
                    Subtype.trans hsubExpose hsubFinal
                      (Finset.union_subset Finset.subset_union_left
                        (Finset.Subset.trans hΛ
                          Finset.subset_union_left))
                  exact ⟨v', hsubResult, hto', hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        bcListWork] at hwork_f hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead => by
                      have h1 := hclean_f Alpha hdead
                      have h2 := hclean' Alpha hdead
                      simp only [Value.hardCount]
                      omega,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    hhid'.trans hhid_f',
                    hcyc'.trans hcyc_f',
                    hret'.trans (by simp only [Value.retained]; exact hret_f)⟩
              case fakeMutLoan =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ Α true at hwf
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 hΛ htoInner hwf hvalid.2
                      hallτ' hinner (by
                        simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
                    hto', hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | deadMutBorrow
                  | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resBorrowReserved | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case resLoanVisible =>
                  intro ℓ a₀ a p current b₀ b f ts hv htype
                  subst hv
                  injection htype with hb hf
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf
                  have hseq := hwf.2.2.2.2.2.2.1.snoc (toExtSealE hinner.toExtSubtype)
                  have hh := hwf.2.2.2.2.2.2.2.1 rfl
                  have hs : Subtype D Δ (.ext Γ) Α Λ
                      (.resLoan false ℓ a₀ a p current true b₀ b f ts)
                      (.resLoan false ℓ a₀ a p current false b₀ b f (ts ++ [τ'])) :=
                    .resLoan rfl rfl (.refl rfl) (.refl rfl) (toExtSeal (BC.Subtype.refl' _))
                      (.refl rfl)
                      (List.prefix_append _ _) hseq (fun _ => hh.1) (fun _ => hh.2.2)
                      (fun _ => hh.2.1) (fun _ => hdead)
                  refine ⟨_, hs, ?_, hwf.subtype hD hs, ?_, ?_, fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by simp only [Value.hiddenAdt, subset_refl], by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one]
                    omega
                  · refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
                      hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1, hvalid.2.2.2.2.2.2.1, ?_⟩
                    intro σ hσ
                    rcases List.mem_append.mp hσ with hσ | hσ
                    · exact hvalid.2.2.2.2.2.2.2 σ hσ
                    · exact List.mem_singleton.mp hσ ▸ hallτ'
              case cyclicResLoanVisible =>
                  intro ℓ Α_c b₀ b f ts current hv htype
                  subst hv
                  injection htype with hb hf
                  simp only [BC.LftVar.monadLift_eq_some_free] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf
                  have hseq := hwf.2.2.1.snoc (toExtSealE hinner.toExtSubtype)
                  have hs : Subtype D Δ (.ext Γ) Α Λ
                      (.cyclicResLoan true ℓ Α_c b₀ b f ts current)
                      (.cyclicResLoan false ℓ Α_c b₀ b f (ts ++ [τ']) current) :=
                    .cyclicResLoan rfl rfl (.refl rfl) (List.prefix_append _ _) hseq (fun _ => hdead)
                      (.refl rfl) hwf.2.2.2.2.1
                  refine ⟨_, hs, ?_, hwf.subtype hD hs, ?_, ?_, fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by simp only [Value.hiddenAdt, subset_refl], by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.toBC, latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one]
                    omega
                  · refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
                      hvalid.2.2.2.2.1, ?_⟩
                    intro σ hσ
                    rcases List.mem_append.mp hσ with hσ | hσ
                    · exact hvalid.2.2.2.2.2 σ hσ
                    · exact List.mem_singleton.mp hσ ▸ hallτ'
          | shrLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case shrLoanVisible =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i ℓ α v_inner τ_inner
                  /- The dropped loan's lifetime is dead, so the payload's
                     well-formedness collapses from `insert α Α` back to `Α`,
                     which is the index the BC premise already runs at. -/
                  obtain ⟨-, hwf⟩ := hwf
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner
                      (hwf.change_alpha_core (.of_kept fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
                        · exact Or.inr hγ))
                      hvalid.2 hallτ' hinner (by
                        simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
                    hto', hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | shrLoanSubsumed hsource htarget hmem hle hinner =>
              /- `Subtype-SharedLoan-Subsumed` leaves the *target* alone and
                 peels a shared loan off the *source*, so the answer is
                 `Subtype-SharedLoan` re-hiding that loan: `toBC`'s hidden-SL case
                 then erases it from the BC view, and the rule's side condition
                 is exactly the BC rule's `β ∈ Α`, `α ≤ β`. The measure decreases
                 on the source (`Value.liveTransportWork` charges the wrapper), not
                 on the target. -/
              subst hsource
              subst htarget
              rename_i α β τ_inner
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case shrLoanVisible =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_lft
                  intro htoInner
                  rename_i ℓ α₁ v_inner τ₁
                  /- The payload is well formed at `insert α₁ Α`; the subsuming
                     `β ∈ Α` with `α₁ ≤ β` collapses that back to `Α`, which is
                     the index the BC premise runs at. -/
                  obtain ⟨-, hwf⟩ := hwf
                  have hΛInner : v_inner.loanSet ⊆ insert ℓ Λ := by
                    intro k hk
                    exact Finset.mem_insert_of_mem (hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk))
                  have hβnh : v_inner.NotHidden β := by
                    -- TODO(exadt-w3): the BC step's subsuming lifetime `β ∈ Α` is not hidden in
                    -- the payload (`β ∉ hidden(v_inner)`; with the transport's output
                    -- `hidden(v') ⊆ hidden(v_inner)` this also gives the target-side premise of
                    -- Subtype-SharedLoan). Not covered by the hypotheses on `τ` and `τ'`: the
                    -- recursion runs at indices `filter_le(Γ, μ, Α)`, whose members are not
                    -- lifetimes of the BC types and may be hidden lifetimes of the payload.
                    exact sorry
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hhid', hcyc', hret'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΛInner
                      htoInner
                      (hwf.change_alpha_core (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact Or.inr (Or.inr ⟨β, hmem,
                            fun a ha hm => hβnh a ha (Multiset.mem_toFinset.mp hm),
                            by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hle⟩)
                        · exact Or.inr (Or.inl hγ)))
                      hvalid.2 hallτ' hinner (by
                        simp only [Value.liveTransportWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ)
                        (Disjoint.mono (by sub_comp) (by sub_comp) hnhτ') (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hdist) (by hid_comp hhidΓ)
                  refine ⟨.shrLoan false ℓ α₁ v',
                    .shrLoan rfl rfl (BC.LftLe.refl rfl) (fun h => nomatch h)
                      (fun _ => Or.inr (Or.inr ⟨β, hmem, hle,
                        fun a ha hm => by
                          rcases Multiset.mem_add.mp hm with hadt | hret
                          · exact hβnh a ha (Value.mem_hiddenOf_of_mem_hiddenAdt (hhid' hadt))
                          · exact hβnh a ha (Multiset.mem_add.mpr (Or.inr (hret' ▸ hret)))⟩))
                      (by simpa using hsubV),
                    (by simpa only [Value.toBC] using hto'),
                    ⟨fun _ => hiddenJustify rfl (Or.inr ⟨β, hmem, hle⟩), hwf'⟩, ?_,
                    ⟨liveOptH_mono hl hvalid.1, hvalid'⟩,
                    fun Alpha hdead => by
                      simpa only [Value.hardCount] using hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    by simpa only [Value.hiddenAdt] using hhid',
                    by simpa only [Value.cyclicSet] using hcyc',
                  by simp only [Value.retained, hret']⟩
                  simp only [Value.liveTransportWork] at hwork' ⊢
                  omega
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | adt hsource htarget hdB hlenα hlft hlenτ hargs hcall hwTR hwSR =>
              rename_i T _ βs βs' τs' τs''
              subst hsource
              subst htarget
              clear ih hsize
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i _ nn αs τs vs ηs hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hτ
                  injection hτ with hT hβ hτs
                  subst hT; subst hτs
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst βs
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, -, hmatch⟩, hwfvs⟩ := hwf
                  simp only [Option.getD_some] at hmatch
                  obtain rfl := hd.unique hdB
                  have hτE : ∀ j (hj : j < τs'.length),
                      BC.ExtSubtypeV D Δ.toBC (.ext Γ) (T_d.extAdtMode j .regular)
                        (T_d.tyVarVariance j) τs'[j] τs''[j] := by
                    intro j hj
                    unfold BC.TypeDecl.extAdtMode
                    split
                    · exact (hcall j hj ‹_›).toExtV
                    · exact (hargs j hj).toExtSubtypeV
                  have hbcsub :
                      BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular
                        (.adt T (lfts.map BC.LftVar.ofOpt) τs')
                        (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
                    .adt rfl rfl hdB hlenα hlenτ hlft
                      (fun i _ => ⟨BC.ExtLftCtx.notForbidden_ext _ _,
                        BC.ExtLftCtx.notForbidden_ext _ _⟩)
                      (fun j _ => ⟨BC.ExtLftCtx.noForbidden_ext _ _,
                        BC.ExtLftCtx.noForbidden_ext _ _⟩)
                      (fun j hj => by rw [BC.ExtLftCtx.seal_ext]; exact hτE j hj)
                  have hlenβ' : βs'.length = T_d.lifetimes.length := by
                    have := hlenβ lfts rfl
                    omega
                  have hcC : ∀ t ∈ τs', t.Closed := fun t ht =>
                    BC.Value.WellFormed.closed _ (hwfvs.2 t ht)
                  have hcT : ∀ t ∈ τs'', t.Closed := fun t ht =>
                    BC.Value.WellFormed.closed _ ((BC.Value.WellFormed.adt_iff.mp hwfτ'C).2.1 t ht)
                  have hcompArgs : ∀ j (hj : j < τs'.length),
                      BC.Compat D τs'[j] τs''[j] := by
                    intro j hj
                    exact BC.Compat.ofShapeRec
                      ((BC.Value.WellFormedL.adt_iff.mp hwfτ).2 _ (List.getElem_mem hj))
                      ((BC.Value.WellFormedL.adt_iff.mp hwfτ').2 _ (List.getElem_mem (by omega)))
                      (hcC _ (List.getElem_mem hj)) (hcT _ (List.getElem_mem (by omega)))
                      (hargs j hj).toExtSubtypeV.toShape
                  have hokf : BC.SubstWfOk D T_d Δ.toBC τs' τs'' :=
                    ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                      (BC.Value.WellFormedL.adt_iff.mp hwfτ).2,
                      (BC.Value.WellFormedL.adt_iff.mp hwfτ').2,
                      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                        simp only [List.length_map] at h₀ h₁
                        simp only [List.getElem_map]
                        exact (hargs i h₀).toExtSubtypeV.toShape), hcC, hcT⟩
                  have hfsub : ∀ (m : Nat) k
                      (hk : k < (T_d.fieldTypes m lfts τs' (ηs.map some)).length),
                      BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular
                        (T_d.fieldTypes m lfts τs' (ηs.map some))[k]
                        ((T_d.fieldTypes m βs' τs'' (ηs.map some))[k]'(by
                          simpa only [BC.TypeDecl.fieldTypes,
                            List.length_map] using hk)) :=
                    fun m => BC.TypeDecl.fieldTypes_extSubtype_regular hD hd
                      (ηs.map some) hlenα hlft hlenτs.symm hlenτ hτE hwfvs.2
                      (BC.Value.WellFormed.adt_iff.mp hwfτ'C).2.1
                  have hlenf : ∀ m : Nat,
                      (T_d.fieldTypes m lfts τs' (ηs.map some)).length =
                        (T_d.fieldTypes m βs' τs'' (ηs.map some)).length := by
                    intro m; simp [BC.TypeDecl.fieldTypes]
                  have hhasType : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypes nn βs' τs'' (ηs.map some)).length),
                        HasType D Δ Γ Α vs[k]
                          (T_d.fieldTypes nn βs' τs'' (ηs.map some))[k] := by
                    intro k hk hk'
                    obtain ⟨hlenvf, _, hhas⟩ := hmatch _ rfl
                    have hsubμ := (hhas trivial).2.2 k hk (by
                      rw [hlenf nn]; exact hk')
                    exact hsubμ.trans_ext (hfsub nn k (by rw [hlenf nn]; exact hk'))
                  have hηlen : ηs.length = (T_d.ctorExists nn).length :=
                    ((hmatch _ rfl).2.2 trivial).2.1
                  have hcompatType : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypes nn βs' τs'' (ηs.map some)).length),
                        CompatType D vs[k]
                          (T_d.fieldTypes nn βs' τs'' (ηs.map some))[k] := by
                    intro k hk hk'
                    have hsubμ := hhasType k hk hk'
                    exact HasType.toCompatRec hD hsubμ
                      (Values.WellFormed.get hwfvs.1 k hk).toBC
                  obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ :=
                    BC.Value.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hd.unique hd'
                  refine ⟨.adt T nn false (some βs') τs'' vs ηs,
                    .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                      (fun xs ys hx hy => by
                        cases Option.some.inj hx
                        cases Option.some.inj hy
                        rw [coeLfts_eq_map, coeLfts_eq_map]
                        exact hbcsub)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => by
                        refine ⟨T_d, βs', rfl, hd, hlenβ', hnnlt, hηlen, ?_,
                          fun τf hτf k hk hk' => by
                          subst hτf
                          exact hhasType k (by simpa using hk) hk'⟩
                        intro h
                        cases h),
                    (by simp only [Value.toBC, coeLfts_eq_map]), ?_, ?_, ?_, ?_⟩
                  · refine ⟨⟨T_d, hd, by simp,
                      (by intro xs hx; cases Option.some.inj hx; exact hlenβ'), by omega,
                      hnnlt, (fun h => by cases h), fun τf hτf => ?_⟩,
                    hwfvs.1, (BC.Value.WellFormed.adt_iff.mp hwfτ'C).2.1⟩
                    simp only [Option.getD_some] at hτf
                    subst hτf
                    obtain ⟨hlenvf, _, _⟩ := hmatch _ rfl
                    refine ⟨by rw [hlenvf, hlenf nn], ?_, ?_⟩
                    · intro k hk hk'
                      exact hcompatType k hk hk'
                    · intro _
                      exact ⟨⟨βs', rfl⟩, hηlen, fun k hk hk' => hhasType k hk hk'⟩
                  · /- The folded ADT retains its actual field values; only its
                       lifetime and type-argument metadata changes, which the
                       work measure does not count. -/
                    simp only [Value.liveTransportWork]
                    omega
                  · simp only [Value.AllValidLifetimesH] at hvalid ⊢
                    rw [BC.Value.AllValidLifetimes_adt] at hallτ'
                    refine ⟨liveLfts_of_validOrBound hallτ'.1, ?_, hvalid.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact hallτ'.2 _ (List.getElem_mem hj)
                  · exact ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | adtStructAdt hsource htarget hdB hone hexB hlenβ hlenβ' hlenτ hcompArgs hwfArgs hfields
              hwSR =>
              rename_i T T_d βs βs' τs' τs''
              subst hsource; subst htarget
              clear ih hsize
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case adt =>
                  intros
                  rename_i Tv nn αs τs vs ηs hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hτ
                  injection hτ with hT hβ hτs
                  subst Tv; subst τs
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst βs
                  have hwfSource := hwf
                  obtain ⟨⟨Td, hd, hshape, hlenα, hlenτs, hnnlt, -, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl := hd.unique hdB
                  have hn0 : nn = 0 := by omega
                  subst nn
                  simp only [Option.getD_some] at hmatch
                  have hηs : ηs = [] := by
                    have h := ((hmatch _ rfl).2.2 trivial).2.1
                    rw [hexB] at h
                    exact List.eq_nil_of_length_eq_zero h
                  subst hηs
                  simp only [List.map_nil] at hmatch
                  have hlenβ'' : βs'.length = Td.lifetimes.length := by omega
                  have hlenf : (Td.fieldTypes 0 lfts τs' []).length =
                      (Td.fieldTypes 0 βs' τs'' []).length := by
                    simp only [BC.TypeDecl.fieldTypes, List.length_map]
                  have hhasType : ∀ k (hk : k < vs.length)
                      (hk' : k < (Td.fieldTypes 0 βs' τs'' []).length),
                      HasType D Δ Γ Α vs[k] (Td.fieldTypes 0 βs' τs'' [])[k] := by
                    intro k hk hk'
                    obtain ⟨hlenvf, _, hhas⟩ := hmatch _ rfl
                    exact ((hhas trivial).2.2 k hk (by omega)).trans_ext
                      (hfields k (by omega)).toExtSubtype
                  obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ :=
                    BC.Value.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hd.unique hd'
                  have hsubV : Subtype D Δ (.ext Γ) Α Λ
                      (.adt T 0 false (some lfts) τs' vs [])
                      (.adt T 0 false (some βs') τs'' vs []) :=
                    .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                      (fun xs ys hx hy => by
                        cases Option.some.inj hx
                        cases Option.some.inj hy
                        rw [coeLfts_eq_map, coeLfts_eq_map]
                        exact hsubBC)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => ⟨Td, βs', rfl, hd, hlenβ'', hnnlt, by simp [hexB], by simp,
                        fun τf hτf k hk hk' => by
                          subst hτf
                          exact hhasType k hk hk'⟩)
                  refine ⟨.adt T 0 false (some βs') τs'' vs [], hsubV,
                    (by simp only [Value.toBC, coeLfts_eq_map]),
                    hwfSource.subtype hD hsubV, ?_, ?_,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  · simp only [Value.liveTransportWork]
                    omega
                  · have hallA := hallτ'
                    rw [BC.Value.AllValidLifetimes_adt] at hallA
                    refine ⟨liveLfts_of_validOrBound hallA.1, ?_, hvalid.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact hallA.2 _ (List.getElem_mem hj)
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid', fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by simp only [Value.hiddenAdt, subset_refl], by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid', fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by simp only [Value.hiddenAdt, subset_refl], by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | consAdt hsource htarget hdB hlenβ' hlenτ hargs hwfArgs hnidx hexB hfieldTypes hlenυ
              hfields =>
              rename_i T _ n βs' τs' τs'' μs τf
              subst hsource
              subst htarget
              subst hfieldTypes
              clear ih hsize
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i _ _ αs τs vs ηs _ hv hlenv htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT; subst hn; subst hτs; subst hμ
                  subst hv
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, hconsη, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl := hd.unique hdB
                  -- a constructor application of a constructor without existential
                  -- lifetimes (`hexB`) hides no lifetime
                  obtain rfl : ηs = [] := by
                    rcases hconsη rfl with h | h
                    · exact h
                    · simpa [hexB] using h
                  have hnone := hshape.mp rfl
                  subst αs
                  have hlenβ'' : βs'.length = T_d.lifetimes.length := hlenβ'
                  have hhasType : ∀ k (hk : k < vs.length)
                      (hk' : k < (T_d.fieldTypes n βs' τs'' []).length),
                      HasType D Δ Γ Α vs[k]
                        (T_d.fieldTypes n βs' τs'' [])[k] :=
                    fun k hk hk' => by
                      exact HasType.of_ext (by
                        simpa only [htos k hk] using (hfields k (by omega)).toExtSubtype)
                  obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ :=
                    BC.Value.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hd.unique hd'
                  refine ⟨.adt T n false (some βs') τs'' vs [],
                    .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => by
                        exact ⟨T_d, βs', rfl, hd, hlenβ'', hnnlt, by simp [hexB], by simp,
                          fun τf hτf k hk hk' => by
                          subst hτf
                          exact hhasType k (by simpa using hk) hk'⟩),
                    (by simp only [Value.toBC, coeLfts_eq_map]), ?_, ?_, ?_, ?_⟩
                  · refine ⟨⟨T_d, hd, by simp,
                      (by intro xs hx; cases Option.some.inj hx; exact hlenβ''), by omega,
                      hnnlt, (fun h => by cases h), ?_⟩,
                    hwfvs.1, (BC.Value.WellFormed.adt_iff.mp hwfτ'C).2.1⟩
                    · dsimp only
                      intro τf hτf
                      simp only [Option.getD_some, List.map_nil] at hτf
                      subst hτf
                      refine ⟨by omega, ?_, ?_⟩
                      · intro k hk hk'
                        exact HasType.toCompatRec hD (hhasType k hk hk')
                          (Values.WellFormed.get hwfvs.1 k hk).toBC
                      · intro _
                        exact ⟨⟨βs', rfl⟩, by simp [hexB], fun k hk hk' => hhasType k hk hk'⟩
                  · simp only [Value.liveTransportWork]
                    omega
                  · simp only [Value.AllValidLifetimesH] at hvalid ⊢
                    rw [BC.Value.AllValidLifetimes_adt] at hallτ'
                    refine ⟨liveLfts_of_validOrBound hallτ'.1, ?_, hvalid⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact hallτ'.2 _ (List.getElem_mem hj)
                  · exact ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | cons hsource htarget hlenτ hargs hlenυ hfields hwTR =>
              rename_i T n τs' τs'' μs μs'
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i _ _ αs τs vs ηs _ hv hlenTo htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT; subst hn; subst hτs; subst hμ
                  subst hv
                  classical
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, hconsη, hmatch⟩, hwfvs⟩ := hwf
                  have hnone := hshape.mp rfl
                  subst αs
                  have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := hvalid.1
                  have hallμs' : BC.Values.AllValidLifetimes Γ' μs' := by
                    avl_simp at hallτ'; exact hallτ'
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ (.ext Γ) Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          ((outs.get ⟨j, hjOut⟩).toBC = (μs'.get ⟨j, by omega⟩))) ∧
                        Values.WellFormed D Δ Γ Α outs true ∧
                        Values.liveTransportWork outs ≤
                          Values.liveTransportWork (vs.take i) +
                            bcListWork (μs'.take i) ∧
                        Values.AllValidLifetimesH Γ' Γh outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) ∧
                        Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).hiddenAdt ⊆ (vs.get ⟨j, by omega⟩).hiddenAdt) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).cyclicSet ⊆ (vs.get ⟨j, by omega⟩).cyclicSet) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).retained = (vs.get ⟨j, by omega⟩).retained) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.liveTransportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), (fun _ hj _ => by omega)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < μs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne, hrcOne, hhidOne, hcycOne, hretOne⟩ :=
                          ih.1 hΛi (htos i hiElem)
                            (Values.WellFormed.get hwfvs.1 i hiElem)
                            (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                            (BC.Values.AllValidLifetimes.get hallμs' i hiTarget)
                            (hfields i (by omega)) (by
                              have hvWork :=
                                Values.liveTransportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Values.getElem_sizeOf_lt μs' i hiTarget
                              simp only [Value.liveTransportWork,
                                bcValueWork,
                                BC.Value.cons.sizeOf_spec] at hsize ⊢
                              omega)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                            (Disjoint.mono (lifetimes_cons_get _ _ _ _ i (by omega))
                              (hiddenAdt_adt_get vs ηs i hiElem) hnhτ)
                            (Disjoint.mono (lifetimes_cons_get _ _ _ _ i hiTarget)
                              (hiddenAdt_adt_get vs ηs i hiElem) hnhτ')
                            (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hiElem) rfl (.base rfl rfl)))
                            (Read.hiddenOf_mem hhidΓ (.fieldAdt rfl (List.getElem?_eq_getElem hiElem) rfl (.base rfl rfl)))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut
                            hvalidOne,
                          ?_, ?_, ?_, ?_, ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut, htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact congrArg Value.toBC (List.getElem_append_left (by omega))
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              μs'.take (i + 1) =
                                μs'.take i ++ [μs'[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.liveTransportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.liveTransportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Alpha hdead
                          have h1 := hcleanOut Alpha hdead
                          have h2 := hcleanOne Alpha hdead
                          have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.hardCount_append_one,
                            Values.hardCount_append_one]
                          omega
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.resTrueCount_append_one,
                            Values.resTrueCount_append_one]
                          omega
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hhidOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hhidOne
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hcycOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hcycOne
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hretOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hretOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : μs'.take vs.length = μs' :=
                    (List.take_eq_self_iff μs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  rw [htakeVs] at hrcOut
                  have hbcWork := bcListWork_le_sizeOf μs'
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ (.ext Γ) Α
                        ((Λ ∪ (Value.tuple
                            (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
                          (Value.tuple (outs.take k)).loanSet)
                        vs[k] (outs[k]'(by omega)) := by
                    intro k hk
                    apply Subtype.antiLoanSet
                      (hsub := hsubsOut k hk (by omega))
                    intro ℓ hℓ
                    simp only [Finset.mem_union] at hℓ ⊢
                    rcases hℓ with (hbase | hprefix)
                    · rcases hbase with hbase | hother
                      · exact Or.inl hbase
                      · exact Or.inl (hΛ (tupleLoanSet_mono
                          (fun w hw => by
                            simp only [List.mem_append] at hw
                            rcases hw with hw | hw
                            · exact List.mem_of_mem_take hw
                            · exact List.mem_of_mem_drop hw)
                          hother))
                    · exact Or.inr hprefix
                  have hcompatOut : ∀ k (hk : k < outs.length)
                      (hk' : k < (T_d.fieldTypes n
                        (List.replicate T_d.lifetimes.length none) τs'' (ηs.map some)).length),
                      CompatType D outs[k] (T_d.fieldTypes n
                        (List.replicate T_d.lifetimes.length none) τs'' (ηs.map some))[k] := by
                    intro k hk hk'
                    obtain ⟨_, ⟨_, hd', hlenTV, _, hlenμ, hcμ⟩, _⟩ :=
                      BC.Value.WellFormedL.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    have hto' : outs[k].toBC = μs'[k]'(by omega) :=
                      htosOut k (by omega) (by omega)
                    have hk'' : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none)
                        τs'' (T_d.existsArgs n none)).length := by
                      rw [fieldTypes_length_eq T_d n _ _ _ (ηs.map some) τs'' τs'']
                      exact hk'
                    have hlft := fieldTypes_compat_lfts (Δ := Δ) hD hd hlenTV
                      (BC.Value.WellFormed.cons_iff.mp hwfτ'C).1 k hk'' hk'
                    simpa only [CompatType, hto'] using (hcμ k hk'' (by omega)).symm.trans hlft
                  refine ⟨.adt T n true none τs'' outs ηs,
                    .adt rfl rfl (by simp) (by simp) hlenτ hargs
                      (by simp) (by omega) (fun k hk => hsubs k hk)
                      (by simp),
                    (by
                      simp only [Value.toBC]
                      exact congrArg (BC.Value.cons T n τs'')
                        (Values.toBC_map_eq (by omega)
                          (fun k hk => htosOut k (by omega) (by omega)))),
                    ?_, ?_, ?_, ?_, ?_,
                    hiddenAdt_adt_pointwise (by omega) (fun i hi => by
                      simpa only [List.get_eq_getElem] using hhidOut i (by omega) hi),
                    cyclicSet_adt_pointwise (by omega) (fun i hi => by
                      simpa only [List.get_eq_getElem] using hcycOut i (by omega) hi),
                    by
                      simp only [Value.retained]
                      exact retained_foldl_congr (by omega) (fun i hi => by
                        simpa only [List.get_eq_getElem] using hretOut i (by omega) hi)⟩
                  · refine ⟨⟨T_d, hd, by simp, by simp, by omega,
                      hnnlt, hconsη, ?_⟩, hwfOut, (BC.Value.WellFormed.cons_iff.mp hwfτ'C).1⟩
                    dsimp only
                    intro τf hτf
                    subst hτf
                    simp only [Option.getD_none]
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, _⟩, _⟩ :=
                      BC.Value.WellFormedL.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    refine ⟨?_, hcompatOut, by simp⟩
                    rw [fieldTypes_length_eq T_d n _ (List.replicate T_d.lifetimes.length none)
                      _ (T_d.existsArgs n none) τs'' τs'']
                    omega
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Value.cons.sizeOf_spec]
                    omega
                  · exact ⟨hvalidOut, hvalid.2⟩
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
                  · simpa only [Value.resTrueCount] using hrcOut
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
          | adtStruct hsource htarget hdB hlenαB hlen1 hexB hlenτsτs'' hhdr hftypes hlenυ hfields hwSR
              hwTR =>
              /- `Subtype-Adt-Struct` unfolds the source ADT `T⟨ᾱ⟩⟨τ̄⟩` into the
                 constructor `Cons(T, 0, τ̄', ῡ)`. The source LLBCα value is
                 a folded `.adt T 0 false … ᾱ τ̄ vs` (via `toBC`'s folded-ADT case, whose
                 well-formedness and `𝒟[T].constructors.length = 1` pin the index
                 to `0`). Retargeting field `i` from its conversion `μ_i` to
                 `ῡ_i` runs along the composite `μ_i ≤ 𝒟[T].fieldTypes 0 ᾱ τ̄ [i]
                 ≤ ῡ_i`: the first leg is the field's `HasType` derivation (from
                 the value's well-formedness), the second is the rule's own field
                 premise. Both start at the *source* arguments, so the two legs
                 compose by `Subtype-Trans` with no variance transport; the
                 composite uses the proved `Subtype.toTransFree`
                 before the field recursion. Since the retargeted field lands at
                 `ῡ_i`, a strict subterm of the target `Cons(T, 0, τ̄', ῡ)`,
                 the target-type charge `bcValueWork` drops and no
                 derivation-size budget is needed. -/
              rename_i T _ βs τs' τs'' υs τf
              subst hsource
              subst htarget
              subst hftypes
              apply Value.toBC_cases hto
              case fnPtr =>
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _,
                  by simp only [Value.hiddenAdt, subset_refl],
                  by simp only [Value.cyclicSet, subset_refl],
                  by simp only [Value.retained]⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i _ nn αs τs vs ηs hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hτ
                  injection hτ with hT hβ hτs'
                  subst hT; subst hτs'
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst βs
                  classical
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, -, hmatch⟩, hwfvs, _⟩ := hwf
                  simp only [Option.getD_some] at hmatch
                  obtain rfl := hd.unique hdB
                  obtain rfl : nn = 0 := by rw [hlen1] at hnnlt; omega
                  have hηs : ηs = [] := by
                    have h := ((hmatch _ rfl).2.2 trivial).2.1
                    rw [hexB] at h
                    exact List.eq_nil_of_length_eq_zero h
                  subst hηs
                  simp only [List.map_nil] at hmatch
                  obtain ⟨hlenvf, _, hhasvs⟩ := hmatch _ rfl
                  have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs :=
                    hvalid.2.2.1
                  have hallυs : BC.Values.AllValidLifetimes Γ' υs := by
                    avl_simp at hallτ'; exact hallτ'
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ (.ext Γ) Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          ((outs.get ⟨j, hjOut⟩).toBC = (υs.get ⟨j, by rw [← hlenυ, ← hlenvf]; omega⟩))) ∧
                        Values.WellFormed D Δ Γ Α outs true ∧
                        Values.liveTransportWork outs ≤
                          Values.liveTransportWork (vs.take i) +
                            bcListWork (υs.take i) ∧
                        Values.AllValidLifetimesH Γ' Γh outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) ∧
                        Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).hiddenAdt ⊆ (vs.get ⟨j, by omega⟩).hiddenAdt) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).cyclicSet ⊆ (vs.get ⟨j, by omega⟩).cyclicSet) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).retained = (vs.get ⟨j, by omega⟩).retained) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.liveTransportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), (fun _ hj _ => by omega)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiυ : i < υs.length := by
                          rw [← hlenυ, ← hlenvf]; exact hiElem
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hiField :
                            i < (T_d.fieldTypes 0 lfts τs' []).length := by
                          rw [← hlenvf]; exact hiElem
                        /- The field reaches the target's field type along its stored typing
                           at the source's field type and the rule's field premise (Key′). -/
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne, hrcOne, hhidOne, hcycOne, hretOne⟩ :=
                          transportTyped hD ih.1 ((hhasvs trivial).2.2 i hiElem hiField) rfl rfl hΛi
                            (Values.WellFormed.get hwfvs i hiElem)
                            (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                            (BC.Values.AllValidLifetimes.get hallυs i hiυ)
                            (hfields i hiField) (by
                              have hvWork :=
                                Values.liveTransportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Values.getElem_sizeOf_lt υs i hiυ
                              simp only [Value.liveTransportWork,
                                bcValueWork,
                                BC.Value.cons.sizeOf_spec] at hsize ⊢
                              omega)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                            (Disjoint.mono (lifetimes_cons_get _ _ _ _ i hiυ)
                              (hiddenAdt_adt_get vs [] i hiElem) hnhτ')
                            (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hiElem) rfl (.base rfl rfl)))
                            (Read.hiddenOf_mem hhidΓ (.fieldAdt rfl (List.getElem?_eq_getElem hiElem) rfl (.base rfl rfl)))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut
                            hvalidOne,
                          ?_, ?_, ?_, ?_, ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut, htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact congrArg Value.toBC (List.getElem_append_left (by omega))
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              υs.take (i + 1) =
                                υs.take i ++ [υs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiυ]
                            rfl
                          rw [Values.liveTransportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.liveTransportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Alpha hdead
                          have h1 := hcleanOut Alpha hdead
                          have h2 := hcleanOne Alpha hdead
                          have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.hardCount_append_one,
                            Values.hardCount_append_one]
                          omega
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.resTrueCount_append_one,
                            Values.resTrueCount_append_one]
                          omega
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hhidOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hhidOne
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hcycOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hcycOne
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · have h := hretOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rw [List.getElem_append_left (by omega)]
                            exact h
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using hretOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut, hrcOut, hhidOut, hcycOut, hretOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : υs.take vs.length = υs :=
                    (List.take_eq_self_iff υs).mpr (by
                      rw [← hlenυ, ← hlenvf])
                  rw [htakeVs, htakeTargets] at hworkOut
                  rw [htakeVs] at hrcOut
                  have hbcWork := bcListWork_le_sizeOf υs
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ (.ext Γ) Α
                        ((Λ ∪ (Value.tuple
                            (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
                          (Value.tuple (outs.take k)).loanSet)
                        vs[k] (outs[k]'(by omega)) := by
                    intro k hk
                    apply Subtype.antiLoanSet
                      (hsub := hsubsOut k hk (by omega))
                    intro ℓ hℓ
                    simp only [Finset.mem_union] at hℓ ⊢
                    rcases hℓ with (hbase | hprefix)
                    · rcases hbase with hbase | hother
                      · exact Or.inl hbase
                      · exact Or.inl (hΛ (tupleLoanSet_mono
                          (fun w hw => by
                            simp only [List.mem_append] at hw
                            rcases hw with hw | hw
                            · exact List.mem_of_mem_take hw
                            · exact List.mem_of_mem_drop hw)
                          hother))
                    · exact Or.inr hprefix
                  have hcompatOut : ∀ k (hk : k < outs.length)
                      (hk' : k < (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'' []).length),
                      CompatType D outs[k]
                        (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'' [])[k] := by
                    intro k hk hk'
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ :=
                      BC.Value.WellFormedL.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    have hto' : outs[k].toBC =
                        υs[k]'(by rw [← hlenυ, ← hlenvf]; omega) :=
                      htosOut k (by omega) (by omega)
                    have hk'' : k < (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none)
                        τs'' (T_d.existsArgs 0 none)).length := by
                      rw [fieldTypes_length_eq T_d 0 _ _ _ [] τs'' τs'']
                      exact hk'
                    have hfe : T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs''
                        (T_d.existsArgs 0 none) =
                        T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'' [] := by
                      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hexB,
                        BC.TypeDecl.fieldTypes_of_ctorExists_nil hexB]
                    have hc := (hcμ k hk'' (by omega)).symm
                    simp only [hfe] at hc
                    simpa only [CompatType, hto'] using hc
                  refine ⟨.adt T 0 true none τs'' outs [],
                    .adt rfl rfl (by simp) (by simp) hlenτsτs'' hhdr
                      (by simp) (by omega) (fun k hk => hsubs k hk)
                      (by simp),
                    (by
                      simp only [Value.toBC]
                      exact congrArg (BC.Value.cons T 0 τs'')
                        (Values.toBC_map_eq (by omega)
                          (fun k hk => htosOut k (by omega) (by omega)))),
                    ?_, ?_, ?_, ?_, ?_,
                    hiddenAdt_adt_pointwise (by omega) (fun i hi => by
                      simpa only [List.get_eq_getElem] using hhidOut i (by omega) hi),
                    cyclicSet_adt_pointwise (by omega) (fun i hi => by
                      simpa only [List.get_eq_getElem] using hcycOut i (by omega) hi),
                    by
                      simp only [Value.retained]
                      exact retained_foldl_congr (by omega) (fun i hi => by
                        simpa only [List.get_eq_getElem] using hretOut i (by omega) hi)⟩
                  · refine ⟨⟨T_d, hd, by simp, by simp, by omega,
                      by omega, by simp, ?_⟩,
                    hwfOut, (BC.Value.WellFormed.cons_iff.mp hwfτ'C).1⟩
                    dsimp only
                    intro τf hτf
                    subst hτf
                    simp only [Option.getD_none]
                    exact ⟨by rw [hlenOut, hlenvf]; simp [BC.TypeDecl.fieldTypes],
                      hcompatOut, by simp⟩
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Value.cons.sizeOf_spec]
                    omega
                  · exact ⟨hvalidOut, by simp⟩
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
                  · simpa only [Value.resTrueCount] using hrcOut
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case ghost =>
                  intros
                  rename_i hv htoInner
                  exact ghostLayer hv htoInner rfl
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hvalid hallτ' hsubBC
        · intro Γ Α Λ₀ Λ v τ τs hΛ₀ hΛ hto hwf
            hvalid hallτs hseq hsize hk hnhτ hnhτs hdist hhidΓ
          cases τs with
          | nil =>
              exact ⟨v, rfl, hto, hwf, by simp [bcListWork], hvalid,
                fun _ _ => Nat.le_refl _, Nat.le_refl _, subset_rfl, subset_rfl, rfl⟩
          | cons τ' τs =>
              have hwfτ : BC.Value.WellFormedL D Δ.toBC τ :=
                hto ▸ hwf.toBC
              obtain ⟨v₁, hsub₁, hto₁, hwf₁, hwork₁,
                  hvalid₁, hclean₁, hrc₁, hhid₁, hcyc₁, hret₁⟩ :=
                ih.1 hΛ hto hwf hvalid
                  (hallτs τ' (by simp)) (by
                    have hstep : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ' := by
                      simpa only [BC.ExtLftCtx.seal_ext] using hseq.1
                    have hwτ : BC.Value.WellFormed D Δ.toBC τ := hto ▸ (hwf.weak hD).toBCWF
                    exact BC.ExtSubtype.toExtTransFreeRec hD hwτ hstep) (by
                    simp only [bcListWork, List.length_cons] at hsize
                    omega) hk hnhτ (hnhτs τ' List.mem_cons_self) hdist hhidΓ
              have hsub₁Base : Subtype D Δ (.ext Γ) Α Λ₀ v v₁ :=
                hsub₁.antiLoanSet hΛ₀
              have hΛ₀Next :
                  Λ₀ ∪ v.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.union_subset
                  (Finset.Subset.trans hΛ₀ Finset.subset_union_left)
                  (Finset.Subset.trans hΛ Finset.subset_union_left)
              have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.subset_union_right
              obtain ⟨v_f, hrest, hto_f, hwf_f, hwork_f,
                  hvalid_f, hclean_f, hrc_f, hhid_f, hcyc_f, hret_f⟩ :=
                ih.2 hΛ₀Next hΛNext hto₁ hwf₁
                  hvalid₁ (fun t ht => hallτs t (by simp [ht])) hseq.2
                  (by
                    simp only [bcListWork, List.length_cons] at hsize
                    omega) (le_trans hrc₁ hk)
                  (Disjoint.mono subset_rfl hhid₁ (hnhτs τ' List.mem_cons_self))
                  (fun σ hσ => Disjoint.mono subset_rfl hhid₁
                    (hnhτs σ (List.mem_cons_of_mem _ hσ)))
                  (by
                    show v₁.hiddenAdtM.Nodup
                    rw [hsub₁.hiddenAdtM_eq]
                    exact hdist)
                  (hiddenIn_of_le hhidΓ hhid₁ hret₁.le)
              exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁,
                  ⟨Γh, Value.AllValidLifetimesH.toValid hl hvalid₁⟩, hrest⟩,
                hto_f, hwf_f,
                by simp only [bcListWork] at hwork_f ⊢; omega, hvalid_f,
                fun Alpha hdead =>
                  Nat.le_trans (hclean_f Alpha hdead)
                    (hclean₁ Alpha hdead),
                Nat.le_trans hrc_f hrc₁, hhid_f.trans hhid₁, hcyc_f.trans hcyc₁,
                hret_f.trans hret₁⟩

/-- **Typed transport** (`Key′`) with `key` discharged: a value positionally typed at `τ₁` (in
    a context over `Γ` binding nothing) followed by one binding-free trans-free step `τ₁ ≤ τ'`
    is retargeted to `τ'`, with `key`'s guarantees. No disjointness of the image of `v` from
    its hidden lists is needed. Proof-only entry point. -/
theorem transportTypedBackward (hD : D.WellFormed) {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value}
    {τ₁ τ' : BC.Value} {Γ : LftCtx} {Λ : Finset LoanId}
    (ht : HasTypeY D Δ Γe Α Y U v τ₁) (hctx : Γe.ctx = Γ) (hex : Γe.exists = ∅)
    (hΛ : v.loanSet ⊆ Λ) (hwf : v.WellFormed D Δ Γ Α true)
    (hvalid : v.AllValidLifetimesH Γ' Γh) (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hstep : BC.ExtSubtypeTF D Δ.toBC Γ Α τ₁ τ')
    (hnhτ' : Disjoint τ'.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    TransportKeyConcl D Δ Γ' Γh Γ Α Λ v τ' :=
  transportTyped hD
    ((transportKey (Δ := Δ) hD hl) v.resTrueCount (v.liveTransportWork + bcValueWork τ' + 1)).1
    ht hctx hex hΛ hwf hvalid hallτ' hstep (by omega) le_rfl hnhτ' hdist hhidΓ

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
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ')
    (hnhτ₀ : Disjoint τ.lifetimes v.hiddenAdt)
    (hnhτ'₀ : Disjoint τ'.lifetimes v.hiddenAdt) (hdist₀ : v.HiddenDistinct)
    (hhidΓ₀ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    (∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
      subtypeSequence D Δ (.ext Γ) Α τ τs →
      (∀ σ ∈ τs, Disjoint σ.lifetimes v.hiddenAdt) →
      ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimesH Γ' Γh ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
        v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained) := by
  /- Materialize in permissive mode first. The actual retargeting caller uses
     strictification to recover a strict source's original WF mode. -/
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  /- Lexicographic measure: pending reservations first (`k`), then work (`n`). -/
  have key := transportKey (Δ := Δ) hD hl
  have hwfτ : BC.Value.WellFormedL D Δ.toBC τ := hto ▸ hwf.toBC
  constructor
  · obtain ⟨v', hsub', hto', hwf', _, hvalid',
      hclean', -, hhid', hret'⟩ :=
    (key v.resTrueCount (v.liveTransportWork + bcValueWork τ' + 1)).1
      (Λ := Λ) hΛ hto hwf hvalid hallτ'
      (hsub.toTransFreeRec hD (hto ▸ (hwf.weak hD).toBCWF) (hto ▸ (hwf.weak hD).toBC_closed)
        ((hsub.closed_iff hD).mp (hto ▸ (hwf.weak hD).toBC_closed))).toExtTF (by omega) (Nat.le_refl _)
      hnhτ₀ hnhτ'₀ hdist₀ hhidΓ₀
    exact ⟨v', hsub', hto', hwf', hvalid', hclean', hhid', hret'⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq hnhτs
    obtain ⟨v', hseq', hto', hwf', _, hvalid',
        hclean', -, hhid', hcyc', hret'⟩ :=
      (key v.resTrueCount (v.liveTransportWork + bcListWork τs + τs.length + 1)).2
        hΛ₀ hΛ hto hwf hvalid hallτs hseq (by omega) (Nat.le_refl _) hnhτ₀ hnhτs hdist₀ hhidΓ₀
    exact ⟨v', hseq', hto', hwf', hvalid', hclean', hhid', hcyc', hret'⟩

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
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ')
    (hnhτ : Disjoint τ.lifetimes v.hiddenAdt)
    (hnhτ' : Disjoint τ'.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    (∃ v', Subtype D Δ (.ext Γ) Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
      subtypeSequence D Δ (.ext Γ) Α τ τs →
      (∀ σ ∈ τs, Disjoint σ.lifetimes v.hiddenAdt) →
      ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimes Γ' ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
        v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained) := by
  have hcore := transportSubtypeBackwardCoreH (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto hallτ' hsub hnhτ hnhτ' hdist hhidΓ
  refine ⟨?_, ?_⟩
  · obtain ⟨v', hs, he, hw, hv, hc, hr⟩ := hcore.1
    exact ⟨v', hs, he, hw, hv.valid, hc, hr⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq hnhτs
    obtain ⟨v', hs, he, hw, hv, hc, hh, hr⟩ := hcore.2 hΛ₀ hallτs hseq hnhτs
    exact ⟨v', hs, he, hw, hv.valid, hc, hh, hr⟩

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
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained := by
  obtain ⟨v', hs, he, hw, hv, hc, -, hr⟩ := (transportSubtypeBackwardCore hD hΛ hwf hvalid
    hto (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) (hfree τ List.mem_cons_self) (hfree τ List.mem_cons_self) hdist hhidΓ).2 hΛ₀ hallτs
      hseq (fun σ hσ => hfree σ (List.mem_cons_of_mem _ hσ))
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv, ?_, hr⟩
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
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained := by
  exact transportNoHardSubtypeSequenceBackward hD hΛ₀ hΛ hwf hvalid.noHardPendingIn
    hto hvalid hallτs hseq hfree hdist hhidΓ
end BorrowCheck.LLBCA

end
