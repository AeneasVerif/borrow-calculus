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
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.BC.Proofs.Basic

public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Proofs.Typing.FoldedFieldsRec
public import BorrowCheck.LLBCA.Proofs.Typing.ViewKept

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

open Classical in
mutual
noncomputable def Value.liveTransportWork : Value → Nat
  | .lit none lv => 1 + sizeOf lv
  | .lit (some (s, vis)) lv => (if vis then 2 else 1) + sizeOf s + sizeOf lv
  | .ifThenElse s b v _ τ => 1 + sizeOf s + sizeOf b + v.liveTransportWork + sizeOf τ
  | .var name v => 1 + sizeOf name + v.liveTransportWork
  | .tuple vs => 2 + Values.liveTransportWork vs + vs.length
  | .mutLoan _ _ α₀ α f ts => 1 + sizeOf α₀ + sizeOf α + bcValueWork f + bcListWork ts
  | .mutBorrow _ α₀ α _ p v => 1 + sizeOf α₀ + sizeOf α + sizeOf p + v.liveTransportWork
  | .pinnedMutBorrow _ α₀ β _ p c v =>
      1 + sizeOf α₀ + sizeOf β + sizeOf p + sizeOf c + v.liveTransportWork
  | .deadMutBorrow α _ p _ c none => 1 + sizeOf α + sizeOf p + sizeOf c
  | .deadMutBorrow α _ p _ c (some v) =>
      1 + sizeOf α + sizeOf p + sizeOf c + v.liveTransportWork
  | .cyclicMutLoan _ _ _ α f ts => 1 + sizeOf α + bcValueWork f + bcListWork ts
  | .cyclicMutBorrow _ _ β _ p _ c v => 1 + sizeOf β + sizeOf p + sizeOf c + v.liveTransportWork
  | .virtualMutLoan α₀ α v f ts =>
      1 + sizeOf α₀ + sizeOf α + v.liveTransportWork + bcValueWork f + bcListWork ts + ts.length
  | .fakeMutLoan α v | .shrLoan _ _ α v => 1 + sizeOf α + v.liveTransportWork
  | .shrBorrow _ α₀ τ₀ α τ => 1 + sizeOf α₀ + sizeOf τ₀ + sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ none => 1 + sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ (some v) => 1 + sizeOf α + sizeOf τ + v.liveTransportWork
  /- A settled (`res = false`) loan's current is never transported again, so it
     does not count: settling may enlarge it (see `resLoanLeft`). -/
  | .resLoan res _ α₀ α p v _ β₀ β f ts =>
      (if res then 2 + v.liveTransportWork else 1) + sizeOf α₀ + sizeOf α + sizeOf β₀ +
        sizeOf β + bcValueWork p + bcValueWork f + bcListWork ts
  | .resBorrow res _ α₀ α p ts β₀ β _ f =>
      (if res then 2 else 1) + sizeOf α₀ + sizeOf α + sizeOf β₀ + sizeOf β +
        bcValueWork p + bcListWork ts + bcValueWork f
  | .activatedResLoan _ _ _ β f v =>
      1 + (if v.toBC = .mutLoan (BC.LftVar.ofOpt β) f then 0 else bcValueWork (.mutLoan β f)) +
        v.liveTransportWork
  | .activatedResBorrow _ p β f v =>
      1 + (if v.toBC = .mutBorrow (BC.LftVar.ofOpt β) f p then 0 else bcValueWork (.mutBorrow β f p)) +
        v.liveTransportWork
  | .cyclicResLoan _ _ _ β₀ β f ts v =>
      1 + sizeOf β₀ + sizeOf β + bcValueWork f + bcListWork ts + v.liveTransportWork
  | .cyclicResBorrow _ _ β₀ β _ f p ts =>
      1 + sizeOf β₀ + sizeOf β + bcValueWork f + bcValueWork p + bcListWork ts
  | .box v => 1 + v.liveTransportWork
  /- The fields of an ADT node or a set of variants do not count: the transport realizes
     them through the `Value.adtCount` component of its measure (`reports/bc3-wC-m485.md`
     C1). -/
  | .adt T n _ αs ts vs _ _ _ =>
      3 + sizeOf T + sizeOf n + sizeOf (αs.map Prod.fst) + bcListWork ts + vs.length
  | .variants T n ts vs _ =>
      3 + sizeOf T + sizeOf n + bcListWork ts + vs.length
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
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.resTrueCount
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.resTrueCount vs
  | .resLoan res _ _ _ _ v _ _ _ _ _ => (if res then 1 else 0) + v.resTrueCount

def Values.resTrueCount : List Value → Nat
  | [] => 0
  | v :: vs => v.resTrueCount + Values.resTrueCount vs
end

mutual
/-- The loans of the unreserved reserved loans of a value (`res = false`), at every depth. -/
def Value.resFalseLoans : Value → List LoanId
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => []
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.resFalseLoans
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.resFalseLoans vs
  | .resLoan res ℓ _ _ _ v _ _ _ _ _ => (if res then [] else [ℓ]) ++ v.resFalseLoans

def Values.resFalseLoans : List Value → List LoanId
  | [] => []
  | v :: vs => v.resFalseLoans ++ Values.resFalseLoans vs
end

/-- The transport never reserves again an unreserved reserved loan: every unreserved loan of the
    source is an unreserved loan of the target. -/
def Value.ResKept (v v' : Value) : Prop :=
  ∀ r ∈ v.resFalseLoans, r ∈ v'.resFalseLoans

/-- What the transport keeps: the folded values (`Value.FoldsKept`), the unreserved loans
    (`Value.ResKept`), the dead and contained fold anchors (`Value.ACKept`), the fields of the
    folded values hiding a lifetime (`Value.FoldFieldsKeptV`, `reports/bc3-hcs-design-v17.md`
    R19.1) and R10.3 with the number of ADT nodes (`Value.FFKept`, `reports/bc3-wC-m485.md` C1). -/
def Value.TransportKeptF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v v' : Value) : Prop :=
  v.FoldsKept D Δ Γ Α v' ∧ v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' ∧
    v.FFKept D Δ Γ v' ∧ v.ViewKept Γ v'

theorem Value.ResKept.trans {v₀ v₁ v₂ : Value} (h₁ : v₀.ResKept v₁) (h₂ : v₁.ResKept v₂) :
    v₀.ResKept v₂ :=
  fun r h => h₂ r (h₁ r h)

theorem Value.TransportKeptF.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v₀ v₁ v₂ : Value} (hv₁ : v₀.VmlLive Γ → v₁.VmlLive Γ)
    (h₁ : v₀.TransportKeptF D Δ Γ Α v₁) (h₂ : v₁.TransportKeptF D Δ Γ Α v₂) :
    v₀.TransportKeptF D Δ Γ Α v₂ :=
  ⟨h₁.1.trans h₂.1, Value.ResKept.trans h₁.2.1 h₂.2.1, Value.ACKept.trans h₁.2.2.1 h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.trans hv₁ h₂.2.2.2.2.2⟩

/-- `Value.TransportKeptF` without the fold fields. -/
def Value.TransportKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v v' : Value) : Prop :=
  v.FoldsKept D Δ Γ Α v' ∧ v.ResKept v' ∧ v.ACKept v'

theorem Value.TransportKeptF.toTransportKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v v' : Value} (h : v.TransportKeptF D Δ Γ Α v') :
    v.TransportKept D Δ Γ Α v' :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem Values.mem_resFalseLoans {vs : List Value} {r : LoanId} :
    r ∈ Values.resFalseLoans vs ↔ ∃ v ∈ vs, r ∈ v.resFalseLoans := by
  induction vs with
  | nil => simp [Values.resFalseLoans]
  | cons v vs ih => simp [Values.resFalseLoans, ih]

theorem Values.resKept_of_get {vs outs : List Value} (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hj' : j < outs.length), vs[j].ResKept outs[j]) :
    ∀ r ∈ Values.resFalseLoans vs, r ∈ Values.resFalseLoans outs := by
  intro r hr
  obtain ⟨u, hu, hru⟩ := Values.mem_resFalseLoans.mp hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  exact Values.mem_resFalseLoans.mpr ⟨outs[j], List.getElem_mem _, h j hj (by omega) r hru⟩

theorem Values.acKept_of_get {vs outs : List Value} (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hj' : j < outs.length), vs[j].ACKept outs[j])
    {Γa : LftCtx} (hd : Values.AnchorsDead Γa vs) :
    Values.AnchorsDead Γa outs ∧
      (Values.AnchorsContained Γa vs → Values.AnchorsContained Γa outs) := by
  induction vs generalizing outs with
  | nil =>
      cases outs with
      | nil => exact ⟨trivial, fun _ => trivial⟩
      | cons => simp at hlen
  | cons v vs ih =>
      cases outs with
      | nil => simp at hlen
      | cons o os =>
          have h0 := h 0 (by simp) (by simp) hd.1
          have hr := ih (outs := os) (by simpa using hlen)
            (fun j hj hj' => h (j + 1) (by simpa using hj) (by simpa using hj')) hd.2
          exact ⟨⟨h0.1, hr.1⟩, fun hc => ⟨h0.2 hc.1, hr.2 hc.2⟩⟩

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
    {Α : BC.LftSet} {τ_f τ' : BC.Ty} {τs : List BC.Ty}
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

private theorem bcListWork_le_tuple (τs : List BC.Ty) :
    bcListWork τs ≤ bcValueWork (.tuple τs) := by
  induction τs with
  | nil =>
      simp [bcListWork, bcValueWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork,
        BC.Ty.tuple.sizeOf_spec, List.cons.sizeOf_spec] at ih ⊢
      omega

/-- A sharper bound than `bcListWork_le_tuple`, without the tuple wrapper's
    constant: it is needed for the ADT cases, whose `liveTransportWork` already
    charges the type-argument lists. -/
private theorem bcListWork_le_sizeOf (τs : List BC.Ty) :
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

/-- LLBCα subtyping is antitone in the set of loan identifiers reserved by
    the surrounding value. -/
private theorem Subtype.antiLoanSet {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ Λ' : Finset LoanId}
    {v v' : Value}
    (hΛ : Λ ⊆ Λ')
    (hsub : Subtype D Δ Γ Α Λ' v v') :
    Subtype D Δ Γ Α Λ v v' :=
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
    {τ τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ (some α))
    (hwf : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.mutLoan vis ℓ α₀ α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hwfτ' : BC.Ty.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    Subtype D Δ Γ Α Λ (.mutLoan vis ℓ α₀ α τ_f τs)
        (.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])) ∧
      ((Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).AllValidLifetimesH Γ' Γh := by
  subst hτ
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
    subtypeSequence.append_one hwf.2.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Ty.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.ValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.mutLoan rfl rfl (BC.LftLe.refl) ⟨[τ'], rfl⟩ hseq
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
    {τ τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ α)
    (hwf : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hwfτ' : BC.Ty.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    Subtype D Δ Γ Α Λ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
        (.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])) ∧
      ((Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).AllValidLifetimesH Γ' Γh := by
  subst hτ
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
    subtypeSequence.append_one hwf.2.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Ty.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.ValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.cyclicMutLoan rfl rfl (BC.LftLe.refl) ⟨[τ'], rfl⟩ hseq
      (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨fun _ => hdead, hwf.2.1, hseq, hwf.2.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩⟩

private theorem hideReservedLoanStep {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {p f σ τ : BC.Ty} {c : Value} {ts : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).WellFormed D Δ Γ Α true)
    (hHL : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).HiddenLive Γ)
    (hv : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).AllValidLifetimesH Γ' Γh)
    (ht : BC.Ty.ValidLifetimes Γ' τ)
    (hs : BC.Subtype D Δ.toBC Γ Α σ τ)
    (hσ : σ = latestFuture f ts := by assumption) :
    ∃ out, Subtype D Δ Γ Α Λ (.resLoan false ℓ α₀ α p c false β₀ β f ts) out ∧
      out.toBC = τ ∧ out.WellFormed D Δ Γ Α true ∧
      out.liveTransportWork ≤
        (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).liveTransportWork + bcValueWork τ ∧
      out.AllValidLifetimesH Γ' Γh ∧
      (∀ Alpha : Finset Lifetime, (∀ a ∈ Alpha, BC.LftDead Γ (some a)) →
        out.hardCount Alpha ≤ (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).hardCount Alpha) ∧
      out.resTrueCount ≤ (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).resTrueCount ∧
      Value.TransportKeptF D Δ Γ Α (.resLoan false ℓ α₀ α p c false β₀ β f ts) out := by
  subst σ
  have hseq := hw.2.2.2.2.2.2.1.snoc hs
  have hh := hw.2.2.2.2.2.2.2.1 rfl
  have hstep : Subtype D Δ Γ Α Λ (.resLoan false ℓ α₀ α p c false β₀ β f ts)
      (.resLoan false ℓ α₀ α p c false β₀ β f (ts ++ [τ])) :=
    .resLoan rfl rfl (.refl) (.refl) (.refl) (.refl rfl)
      (List.prefix_append _ _) hseq (fun _ => hh.1) (fun _ => hh.2.2)
      (fun _ => hh.2.1) hw.2.2.2.2.2.2.2.2.1
  refine ⟨_, hstep, ?_, (hw.subtype hD hstep hHL), ?_, ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.of_target fun _ _ _ h => (by cases h), fun _ h => h,
      fun hd => ⟨hd, id⟩, Value.FoldFieldsKeptV.of_sole rfl rfl (.refl _), ⟨Nat.le_refl _, id⟩,
      Value.ViewKept.of_resFalse (r := ℓ) (fun _ _ _ _ _ _ he => by cases he) rfl⟩⟩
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
    {f σ τ : BC.Ty} {c : Value} {ts : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).WellFormed D Δ Γ Α true)
    (hHL : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).HiddenLive Γ)
    (hv : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).AllValidLifetimesH Γ' Γh)
    (ht : BC.Ty.ValidLifetimes Γ' τ)
    (hs : BC.Subtype D Δ.toBC Γ Α σ τ)
    (hσ : σ = latestFuture f ts := by assumption) :
    ∃ out, Subtype D Δ Γ Α Λ (.cyclicResLoan false ℓ Α_c β₀ β f ts c) out ∧
      out.toBC = τ ∧ out.WellFormed D Δ Γ Α true ∧
      out.liveTransportWork ≤ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).liveTransportWork + bcValueWork τ ∧
      out.AllValidLifetimesH Γ' Γh ∧
      (∀ Alpha : Finset Lifetime, (∀ a ∈ Alpha, BC.LftDead Γ (some a)) →
        out.hardCount Alpha ≤ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).hardCount Alpha) ∧
      out.resTrueCount ≤ (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).resTrueCount ∧
      Value.TransportKeptF D Δ Γ Α (.cyclicResLoan false ℓ Α_c β₀ β f ts c) out := by
  subst σ
  have hseq := hw.2.2.1.snoc hs
  have hstep : Subtype D Δ Γ Α Λ (.cyclicResLoan false ℓ Α_c β₀ β f ts c)
      (.cyclicResLoan false ℓ Α_c β₀ β f (ts ++ [τ]) c) :=
    .cyclicResLoan rfl rfl (.refl) (List.prefix_append _ _) hseq hw.2.1
  refine ⟨_, hstep, ?_, (hw.subtype hD hstep hHL), ?_, ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.of_target fun _ _ _ => trivial, fun _ h => h, fun hd => ⟨hd, id⟩,
      Value.FoldFieldsKeptV.of_sole rfl rfl (.refl _), ⟨Nat.le_refl _, id⟩,
      Value.ViewKept.of_blocked (fun _ _ _ _ _ _ he => by cases he) trivial⟩⟩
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
      | deadMutBorrow α τ_p_0 p τ_c_0 c inner =>
          cases inner with
          | none => trivial
          | some w =>
              exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.2.2 rfl
      | deadShrBorrow α τ₀ τ inner =>
          cases inner with
          | none => trivial
          | some w =>
              exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2 rfl
      | cyclicMutLoan => exact hvalid.1
      | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c w =>
          exact ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.2.2.2 rfl
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c w =>
          exact ⟨hvalid.1, ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.2.2 rfl⟩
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
      | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
          exact ⟨hvalid.1, hvalid.2.1,
            ih (v := w) (sizeOf w) (by simp at hsize; omega) hvalid.2.2.2.1 rfl⟩
      | cyclicResBorrow => exact hvalid.1
      | adt T c cons αs ts vs =>
          have hlvs : Values.AllValidLifetimes Γ vs := by
            cases αs with
            | none => exact hvalid.2
            | some αs => exact hvalid.2.2.2.2
          apply Values.noHard_of_get
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.adt.sizeOf_spec] at hsize
            omega) (Values.AllValidLifetimes.get hlvs i hi) rfl
      | variants T c ts vs V =>
          apply Values.noHard_of_get
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.variants.sizeOf_spec] at hsize
            omega) (Values.AllValidLifetimes.get hvalid.1 i hi) rfl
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
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_shrBorrow,
    BC.Ty.ValidLifetimes_mutLoan, BC.Ty.ValidLifetimes_shrLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan,
    BC.Ty.ValidLifetimes_box, BC.Ty.ValidLifetimes_tuple,
    BC.Ty.ValidLifetimes_adt, BC.Ty.ValidLifetimes_cons,
    BC.Ty.ValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free] at $h:ident)

/-- `avl_simp`, on the goal. -/
local macro "avl_simp_goal" : tactic =>
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_shrBorrow,
    BC.Ty.ValidLifetimes_mutLoan, BC.Ty.ValidLifetimes_shrLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan,
    BC.Ty.ValidLifetimes_box, BC.Ty.ValidLifetimes_tuple,
    BC.Ty.ValidLifetimes_adt, BC.Ty.ValidLifetimes_cons,
    BC.Ty.ValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free])

/-- Closes a `Value.ACKept` goal whose target is the source, has no fold anchor or unfolds to
    the source's at the same position. -/
local macro "ac_kept_trivial" : tactic => `(tactic| first
  | exact Value.ACKept.refl _
  | exact fun _ => ⟨trivial, fun _ => trivial⟩
  | exact fun hd => ⟨hd, id⟩
  | exact fun hd => ⟨hd, fun hc => ⟨hd.mono fun _ hζ => hζ.kill_mono _, hc⟩⟩
  | (intro _ hd
     simp only [Value.AnchorsDead, Value.AnchorsContained, Values.AnchorsDead,
       Values.AnchorsContained] at hd ⊢
     simp_all))

/-- Closes a `Value.FoldFieldsKeptV` goal whose target has no folded value hiding a lifetime at
    its root or below. -/
local macro "ffk_leaf" : tactic => `(tactic| first
  | exact Value.FoldFieldsKeptV.refl _
  | exact Value.FoldFieldsKeptV.of_leaf rfl
  | exact Value.FoldFieldsKeptV.of_sole rfl rfl (.refl _)
  | exact Value.FoldFieldsKeptV.of_wrapSole rfl (.refl _)
  | exact Value.FoldFieldsKeptV.of_unwrapSole rfl (.refl _)
  | exact Value.FoldFieldsKeptV.of_wrapSole rfl (.of_leaf rfl)
  | exact Value.FoldFieldsKeptV.of_wrapSole rfl (.of_sole rfl rfl (.refl _))
  | exact Value.FoldFieldsKeptV.of_adt_header
  | exact Value.FoldFieldsKeptV.of_adt_plain (.inl rfl) (.inl rfl)
  | exact Value.FoldFieldsKeptV.of_adt_plain (.inl rfl) (.inr rfl)
  | exact Value.FoldFieldsKeptV.of_adt_plain (.inr rfl) (.inl rfl)
  | exact Value.FoldFieldsKeptV.of_adt_plain (.inr rfl) (.inr rfl))

/-- Closes a `Value.FFKept` goal whose target is the source, or has the source's ADT nodes and
    R10.3 by unfolding (`Value.adtCount`, `Value.FFAR`). -/
local macro "ffkept_trivial" : tactic => `(tactic| first
  | exact Value.FFKept.refl _
  | exact ⟨Nat.le_refl _, id⟩
  | exact ⟨Nat.le_refl _, fun hF => by simp only [Value.FFAR, Values.FFAR] at hF ⊢; exact hF⟩
  | exact ⟨Nat.le_refl _, fun _ => by simp [Value.FFAR, Values.FFAR]⟩
  | exact ⟨by simp only [Value.adtCount, Values.adtCount]; omega,
      fun hF => by simp only [Value.FFAR, Values.FFAR] at hF ⊢; exact hF⟩
  | exact ⟨by simp only [Value.adtCount, Values.adtCount]; omega,
      fun _ => by simp [Value.FFAR, Values.FFAR]⟩
  | exact ⟨by simp only [Value.adtCount, Values.adtCount]; omega,
      fun hF => by simp only [Value.FFAR, Values.FFAR] at hF ⊢; simp_all⟩)

/-- Closes a `Value.FFKept` goal of a target wrapping, as the source wraps it, a value kept by
    `h` (or wrapping the source itself kept by `h`). -/
local macro "ffkept_via " h:term : tactic => `(tactic| first
  | exact ($h).2.2.2.2.1
  | exact ⟨($h).2.2.2.2.1.1, fun hF => ($h).2.2.2.2.1.2 hF⟩
  | exact ⟨($h).2.2.2.2.1.1, fun hF => by
      simp only [Value.FFAR, Values.FFAR] at hF ⊢; exact ($h).2.2.2.2.1.2 hF⟩
  | exact ⟨by simp only [Value.adtCount, Values.adtCount]; have := ($h).2.2.2.2.1.1; omega,
      fun hF => by simp only [Value.FFAR, Values.FFAR] at hF ⊢; exact ($h).2.2.2.2.1.2 hF⟩
  | exact ⟨by simp only [Value.adtCount, Values.adtCount]; have := ($h).2.2.2.2.1.1; omega,
      fun hF => by simp only [Value.FFAR, Values.FFAR] at hF ⊢
                   exact ⟨($h).2.2.2.2.1.2 hF.1, hF.2⟩⟩
  | exact ⟨by simp only [Value.adtCount, Values.adtCount]; have := ($h).2.2.2.2.1.1; omega,
      fun hF => by simp only [Value.FFAR, Values.FFAR] at hF ⊢; simp_all⟩)

local macro "vk_trivial" : tactic => `(tactic| first
  | exact Value.ViewKept.refl _ _
  | (apply Value.ViewKept.of_blocked; (intro _ _ _ _ _ _ he; cases he); exact trivial)
  | (apply Value.ViewKept.of_resFalse; (intro _ _ _ _ _ _ he; cases he); rfl)
  | exact Value.ViewKept.of_pinnedMutBorrow
  | exact Value.ViewKept.of_cyclicMutBorrow
  | exact Value.ViewKept.of_var
  | exact Value.ViewKept.of_wrapShrLoan (.refl _ _)
  | exact Value.ViewKept.of_wrapFakeMutLoan (.refl _ _)
  | exact Value.ViewKept.of_wrapIfThenElse (.refl _ _)
  | exact Value.ViewKept.of_unwrapShrLoan (.refl _ _)
  | exact Value.ViewKept.of_unwrapFakeMutLoan (.refl _ _)
  | exact Value.ViewKept.of_unwrapIfThenElse (.refl _ _)
  | exact Value.ViewKept.of_shrLoan (.refl _ _)
  | exact Value.ViewKept.of_fakeMutLoan (.refl _ _)
  | exact Value.ViewKept.of_box (.refl _ _)
  | exact Value.ViewKept.of_mutBorrow (.refl _ _)
  | exact Value.ViewKept.of_ifThenElse (.refl _ _)
  | exact Value.ViewKept.of_resLoanTrue (.refl _ _)
  | exact Value.ViewKept.of_wrapFakeMutLoan (Value.ViewKept.of_blocked (fun _ _ _ _ _ _ he => by cases he) trivial)
  | (apply Value.ViewKept.of_leaf; (intro _ _ _ _ _ _ he; cases he);
      (intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  | (apply Value.ViewKept.of_wrap_leaf (E' := .loan);
      (intro _ _ _ _ _ _ he; cases he);
      (intro e d hd; cases e with
        | loan => exact ⟨rfl, Option.some.inj hd.symm⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd);
      (intro _ _ _ _ _ _ he; cases he);
      (intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))

local macro "vk_via " h:term : tactic => `(tactic| first
  | exact ($h).2.2.2.2.2
  | exact Value.ViewKept.of_box ($h).2.2.2.2.2
  | exact Value.ViewKept.of_mutBorrow ($h).2.2.2.2.2
  | exact Value.ViewKept.of_fakeMutLoan ($h).2.2.2.2.2
  | exact Value.ViewKept.of_shrLoan ($h).2.2.2.2.2
  | exact Value.ViewKept.of_resLoanTrue ($h).2.2.2.2.2
  | exact Value.ViewKept.of_ifThenElse ($h).2.2.2.2.2
  | exact Value.ViewKept.of_wrapShrLoan ($h).2.2.2.2.2
  | exact Value.ViewKept.of_wrapFakeMutLoan ($h).2.2.2.2.2
  | exact Value.ViewKept.of_wrapIfThenElse ($h).2.2.2.2.2
  | exact Value.ViewKept.of_unwrapShrLoan ($h).2.2.2.2.2
  | exact Value.ViewKept.of_unwrapFakeMutLoan ($h).2.2.2.2.2
  | exact Value.ViewKept.of_unwrapIfThenElse ($h).2.2.2.2.2
  | exact Value.ViewKept.of_unwrapArl ($h).2.2.2.2.2
  | exact Value.ViewKept.of_unwrapArb ($h).2.2.2.2.2
  | (apply Value.ViewKept.of_blocked; (intro _ _ _ _ _ _ he; cases he); exact trivial)
  | (apply Value.ViewKept.of_resFalse; (intro _ _ _ _ _ _ he; cases he); rfl)
  | (refine Value.ViewKept.trans (fun _ P _ _ _ _ _ hr => ?_) ?_ ($h).2.2.2.2.2
     · cases P with
       | nil => cases Read.det hr (.base rfl rfl)
       | cons e _ =>
           obtain ⟨_, hc, -⟩ := Read.cons_iff.mp hr
           cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
     · apply Value.ViewKept.of_leaf
       · intro _ _ _ _ _ _ he; cases he
       · intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | vk_trivial)

/-- Closes a `Value.FoldsKept` goal whose target meets `Value.FoldsOk` everywhere. -/
local macro "folds_kept_trivial" : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
  | exact Value.FoldsKept.refl _
  | exact Value.FoldsKept.of_target fun _ _ _ => trivial
  | exact Value.FoldsKept.of_target fun _ _ _ h => by cases h
  | exact fun _ _ _ _ _ _ h => h
  | exact fun _ _ _ _ _ _ h => by
      simp only [Value.FoldsOk] at h ⊢
      exact h.change_alpha_inside
  | exact fun _ h => h
  | (intro r hr; simp only [Value.resFalseLoans, Values.resFalseLoans, List.mem_append,
      List.not_mem_nil, List.mem_cons, ite_true, ite_false, Bool.false_eq_true, or_false,
      false_or] at hr ⊢; simp_all)
  | ac_kept_trivial
  | ffk_leaf
  | ffkept_trivial
  | vk_trivial))

/-- Closes a `Value.FoldsKept` goal that unfolds to the given one at the same index. -/
local macro "folds_kept_via " h:term : tactic =>
  `(tactic| (refine ⟨fun _ _ _ hle hl hΑ hv => ($h).1 hle hl hΑ hv, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | exact fun r hr => ($h).2.1 r hr
    | exact fun hd => ($h).2.2.1 hd
    | exact ($h).2.2.2.1
    | exact Value.FoldFieldsKeptV.of_sole rfl rfl ($h).2.2.2.1
    | exact Value.FoldFieldsKeptV.of_wrapSole rfl ($h).2.2.2.1
    | exact Value.FoldFieldsKeptV.of_unwrapSole rfl ($h).2.2.2.1
    | exact Value.FoldFieldsKeptV.of_leafSource rfl ($h).2.2.2.1
    | ffkept_via $h
    | vk_via $h
    | (intro r hr; have hk := ($h).2.1; simp only [Value.ResKept, Value.resFalseLoans,
        Values.resFalseLoans, List.mem_append, List.mem_cons, List.not_mem_nil] at hr hk ⊢;
       simp_all)
    | (intro _ hd
       have hk := ($h).2.2.1 hd
       simp only [Value.AnchorsDead, Value.AnchorsContained, Values.AnchorsDead,
         Values.AnchorsContained] at hd hk ⊢
       simp_all)))

set_option hygiene false in
/-- Closes a `Value.ResKept` goal from the transport hypotheses in scope. -/
local macro "res_kept" : tactic => `(tactic| first
  | exact fun r hr => hkept'.2.1 r hr
  | exact fun r hr => hkept.2.1 r hr
  | exact fun r hr => hkept'.2.1 r (hkept_f.2.1 r hr)
  | (intro r hr
     simp only [Value.ResKept, Value.resFalseLoans, Values.resFalseLoans, List.mem_append,
       List.mem_cons, List.not_mem_nil, ite_true, ite_false, Bool.false_eq_true] at hr ⊢
     first
       | exact hkept'.2.1 r hr
       | exact hkept.2.1 r hr
       | exact hkept'.2.1 r (hkept_f.2.1 r hr)
       | simp_all
       | (rcases hr with hr | hr <;> simp_all)))

set_option hygiene false in
/-- Closes a `Value.ACKept` goal from the transport hypotheses in scope. -/
local macro "ac_kept" : tactic => `(tactic| first
  | exact hkept'.2.2.1
  | exact hkept.2.2.1
  | exact Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1
  | exact fun hd => hkept'.2.2.1 hd
  | exact fun hd => hkept.2.2.1 hd
  | exact fun hd => ⟨(hkept'.2.2.1 hd).1, fun hc => ⟨(hkept'.2.2.1 hc.1).1, (hkept'.2.2.1 hd).2 hc.2⟩⟩
  | exact fun hd => ⟨(hkept.2.2.1 hd).1, fun hc => ⟨(hkept.2.2.1 hc.1).1, (hkept.2.2.1 hd).2 hc.2⟩⟩
  | exact fun hd => ⟨(hkept'.2.2.1 hd).1, fun hc => (hkept'.2.2.1 hd).2 hc.2⟩
  | exact fun hd => ⟨(hkept.2.2.1 hd).1, fun hc => (hkept.2.2.1 hd).2 hc.2⟩
  | exact fun hd => ⟨(hkept'.2.2.1 hd).1, fun hc =>
      ⟨(hkept'.2.2.1 hd).1.mono fun _ hζ => hζ.kill_mono _, (hkept'.2.2.1 hd).2 hc⟩⟩
  | exact fun hd => ⟨((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).1,
      fun hc => ((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).2 hc.2⟩
  | exact fun hd => ⟨((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).1,
      fun hc => ((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).2 hc⟩
  | ac_kept_trivial)

set_option hygiene false in
/-- Closes a `Value.FoldFieldsKeptV` goal from the transport hypotheses in scope. -/
local macro "ffk_kept" : tactic => `(tactic| first
  | exact hkept'.2.2.2.1
  | exact hkept.2.2.2.1
  | exact hkept_f.2.2.2.1.trans hkept'.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_sole rfl rfl hkept'.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_sole rfl rfl hkept.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_sole rfl rfl (hkept_f.2.2.2.1.trans hkept'.2.2.2.1)
  | exact Value.FoldFieldsKeptV.of_wrapSole rfl hkept'.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_wrapSole rfl hkept.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_unwrapSole rfl hkept'.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_unwrapSole rfl hkept.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_unwrapSole rfl (hkept_f.2.2.2.1.trans hkept'.2.2.2.1)
  | exact Value.FoldFieldsKeptV.of_leafSource rfl hkept'.2.2.2.1
  | exact Value.FoldFieldsKeptV.of_leafSource rfl hkept.2.2.2.1
  | ffk_leaf)

set_option hygiene false in
/-- Closes a `Value.FFKept ∧ Value.ViewKept` goal from the transport hypotheses in scope. -/
local macro "fff_kept" : tactic => `(tactic| refine ⟨by first
  | ffkept_via hkept'
  | ffkept_via hkept
  | exact hkept_f.2.2.2.2.1.trans hkept'.2.2.2.2.1
  | ffkept_trivial, by first
  | exact Value.ViewKept.of_vmlDead hcurrentDead
  | exact Value.ViewKept.of_vmlDead hdeadCurrent
  | exact Value.ViewKept.of_vmlDead hdead
  | vk_via hkept'
  | vk_via hkept
  | vk_trivial⟩)

set_option hygiene false in
/-- Closes the `Value.adtCount` bound of a recursive transport call: the input is a part of the
    source, or the output of an earlier call on a part of it. -/
local macro "adt_le" : tactic => `(tactic| first
  | exact hA
  | (simp only [Value.adtCount, Values.adtCount] at hA ⊢; omega)
  | exact Nat.le_trans hkept_f.2.2.2.2.1.1 (by simp only [Value.adtCount, Values.adtCount] at hA; omega)
  | exact Nat.le_trans hkept_f.2.2.2.2.1.1 hA
  | exact Nat.le_trans hkept₁.2.2.2.2.1.1 hA
  | exact Nat.le_trans hkept.2.2.2.2.1.1 (by simp only [Value.adtCount, Values.adtCount] at hA; omega)
  | exact Nat.le_trans (Values.adtCount_get_le _ _ _)
      (by simp only [Value.adtCount, Values.adtCount] at hA; omega))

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
    {p f₀ f p' f' : BC.Ty} {ts : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α allowDead)
    (hHL : (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).HiddenLive Γ)
    (hv : (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimesH Γ' Γh)
    (hd : BC.LftDead Γ (some α))
    (hb : BC.LftGe Γ β β')
    (hp : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ (some β₀) Α) (latestFuture p ts) p')
    (hf : BC.Subtype D Δ.toBC Γ ∅ f' f)
    (htarget : BC.Ty.ValidLifetimes Γ' (.mutBorrow β' f' p')) :
    Subtype D Δ Γ Α Λ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f') ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').toBC =
      .mutBorrow β' f' p' ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').WellFormed D Δ Γ Α true ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').AllValidLifetimesH Γ' Γh ∧
    (∀ Alpha : Finset Lifetime,
      (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f').hardCount Alpha =
        (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).hardCount Alpha) := by
  have hs := hw.2.2.2.2.1.snoc hp
  have hstep : Subtype D Δ Γ Α Λ (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f₀ f') :=
    .resBorrow rfl rfl (.refl) hb (List.prefix_append _ _) hs hf
      (fun _ => hd)
  refine ⟨hstep, ?_, ((hw.to_allowDead).subtype hD hstep hHL), ?_, fun _ => rfl⟩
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
    (h : BC.SubtypeTF D Δ.toBC Γ Α (.lit lv.toBC) (.lit l)) :
    ∃ lv', Subtype D Δ Γ Α Λ (.lit none lv) (.lit none lv') ∧
      lv'.toBC = l ∧ sizeOf lv' = sizeOf lv := by
  cases h with
  | refl he => exact ⟨lv, .refl rfl, BC.Ty.lit.inj he, rfl⟩
  | literalValue hs ht =>
      rename_i actual
      obtain rfl := Literal.singleton_inv (BC.Ty.lit.inj hs)
      exact ⟨⟨false, actual⟩, .literalValue rfl rfl, (BC.Ty.lit.inj ht).symm, rfl⟩
  | symbolicElim hs | symbolicSubtype hs | symbolicLeft hs | ifThenElse hs
  | mutBorrow hs | shrBorrow hs | mutLoan hs | shrLoan hs | resLoan hs | resBorrow hs
  | resLoanLeft hs | resBorrowLeft hs | shrLoanSubsumed hs | box hs | tuple hs
  | mutLoanDeadLeft hs | shrLoanDeadLeft hs | adt hs | cons hs | consAdt _ hs
  | adtStruct _ hs | adtStructAdt _ hs | fnPtr hs | variants hs | variantsAdt hs
  | variantsStruct hs | variantsCons hs => cases hs
  | consVariants _ ht | adtVariants _ ht => cases ht
  | bot hs ht | mutLoanRightForget hs ht | mutLoanRight hs ht | shrLoanRight hs ht => cases ht
  | resLoanRight ht | resBorrowRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht

private theorem bcValueWork_get_le_bcListWork (τs : List BC.Ty) (i : Nat) (hi : i < τs.length) :
    bcValueWork τs[i] ≤ bcListWork τs := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, bcListWork]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, bcListWork]
          have := ih i (by simpa using hi)
          omega

private theorem sizeOf_lookup_lt {V : List (Option (List BC.Ty))} {n : Nat} {μs : List BC.Ty}
    (h : BC.Variants.lookup V n = some μs) : sizeOf μs < sizeOf V := by
  have := List.sizeOf_lt_of_mem (BC.Variants.lookup_mem h)
  simp only [Option.some.sizeOf_spec] at this
  omega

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

private theorem sizeOf_le_map_ofOpt (as : List (Option Lifetime)) :
    sizeOf as ≤ sizeOf (as.map BC.LftVar.ofOpt) := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
      have ha := (sizeOf_le_coe a).2
      simp only [List.map_cons, List.cons.sizeOf_spec]
      omega

private theorem tysValidLifetimes_of_mem {Γ : LftCtx}
    {τs : List BC.Ty} (h : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Γ τ) :
    BC.Tys.ValidLifetimes Γ τs := by
  induction τs with
  | nil => exact BC.Tys.ValidLifetimes.ofUnfoldStep trivial
  | cons τ τs ih =>
      exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩)

private theorem liveLfts_of_validOrBound {Γ : LftCtx} {βs : List (Option Lifetime)}
    (h : ∀ α ∈ βs.map BC.LftVar.ofOpt, BC.LftValidV Γ α) :
    ∀ α ∈ βs, BC.LftValid Γ α :=
  fun _ hα => BC.LftValidV_ofOpt.mp (h _ (List.mem_map_of_mem hα))

private theorem Values.anchorsDead_of_forall_get {Γ : LftCtx} :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsDead Γ) →
      Values.AnchorsDead Γ vs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h 0 (by simp), Values.anchorsDead_of_forall_get fun k hk => h (k + 1) (by simpa using hk)⟩

private theorem Values.anchorsDead_get {Γ : LftCtx} :
    ∀ {vs : List Value}, Values.AnchorsDead Γ vs → ∀ k (hk : k < vs.length), vs[k].AnchorsDead Γ
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => Values.anchorsDead_get h.2 k (by simpa using hk)

/-- Subtyping sets no fold anchor: Subtype-Adt keeps the anchor or resets it. -/
theorem Subtype.anchorsDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v.AnchorsDead Γ → v'.AnchorsDead Γ := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v.AnchorsDead Γ → v'.AnchorsDead Γ)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case literalValue | mutLoan | cyclicMutLoan | deadMutBorrow | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | fnPtr | botBotEmpty | symbolicElim | symbolicSubtype | bot
  | botBotValue | deadMutBorrowValue | deadShrBorrowValue | mutBorrowDeadRight
  | shrBorrowDeadRight =>
    intros
    subst_vars
    trivial
  case cyclicMutBorrow | pinnedMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    assumption
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResBorrow
  | activatedResLoan | box | ifThenElse =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case fakeMutLoanDeadLeft | shrLoanDeadLeft | activatedResBorrowLeft | activatedResLoanLeft =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case activatedResBorrowRight | activatedResLoanRight =>
    intros
    subst_vars
    rename_i h
    exact h
  case virtualMutLoanRight | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case shrLoanRight =>
    intro _ _ v v' _ _ _ _ _ hv hv' _ _ _ _ ih h
    subst hv hv'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih h
    subst hv
    have hall : ∀ i (hi : i < vl.length), vl[i].AnchorsDead Γ := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ h
      | succ i ihi => exact ih i (by simp at hlen ⊢; omega) (ihi (by omega))
    exact hlast ▸ hall _ (by simp at hlen ⊢; omega)
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih h
    subst hv hv'
    exact Values.anchorsDead_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsDead_get h k (by omega))
  case adt =>
    intro _ _ v v' _ _ _ cons' _ _ _ _ vs vs' _ _ _ _ _ hv hv' _ _ _ _ _ _ _ hζ _ hlen _ _ ih h
    subst hv hv' hζ
    obtain ⟨hζ, hvs⟩ := h
    refine ⟨?_, ?_⟩
    · cases cons' with
      | true => exact BC.LftDead.emptyDead rfl
      | false => exact hζ
    exact Values.anchorsDead_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsDead_get hvs k (by omega))
  case variants =>
    intro _ _ v v' _ _ _ _ _ vs vs' _ _ _ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.anchorsDead_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsDead_get h k (by omega))
  case consVariants =>
    intro _ _ v v' _ _ _ _ vs vs' _ hv hv' _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.anchorsDead_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsDead_get h.2 k (by omega))
  case variantsCons =>
    intro _ _ v v' _ _ _ _ vs vs' _ hv hv' _ _ _ hlen _ ih h
    subst hv hv'
    exact ⟨BC.LftDead.emptyDead rfl, Values.anchorsDead_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsDead_get h k (by omega))⟩
  case variantsAdt =>
    intro _ _ v v' _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ hlen _ _ _ _ _ _ _ ih h
    subst hv hv'
    exact ⟨BC.LftDead.emptyDead rfl, Values.anchorsDead_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsDead_get h k (by omega))⟩

private theorem Values.anchorsHidden_of_forall_get :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsHidden) →
      Values.AnchorsHidden vs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h 0 (by simp), Values.anchorsHidden_of_forall_get fun k hk => h (k + 1) (by simpa using hk)⟩

private theorem Values.anchorsHidden_get :
    ∀ {vs : List Value}, Values.AnchorsHidden vs → ∀ k (hk : k < vs.length), vs[k].AnchorsHidden
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => Values.anchorsHidden_get h.2 k (by simpa using hk)

/-- Subtyping keeps the fold anchors hidden: Subtype-Adt keeps the anchor or resets it. -/
theorem Subtype.anchorsHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v.AnchorsHidden → v'.AnchorsHidden := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v.AnchorsHidden → v'.AnchorsHidden)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case literalValue | mutLoan | cyclicMutLoan | deadMutBorrow | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | fnPtr | botBotEmpty | symbolicElim | symbolicSubtype | bot
  | botBotValue | deadMutBorrowValue | deadShrBorrowValue | mutBorrowDeadRight
  | shrBorrowDeadRight =>
    intros
    subst_vars
    trivial
  case cyclicMutBorrow | pinnedMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    assumption
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResBorrow
  | activatedResLoan | box | ifThenElse =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case fakeMutLoanDeadLeft | shrLoanDeadLeft | activatedResBorrowLeft | activatedResLoanLeft =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case activatedResBorrowRight | activatedResLoanRight =>
    intros
    subst_vars
    rename_i h
    exact h
  case virtualMutLoanRight | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case shrLoanRight =>
    intro _ _ v v' _ _ _ _ _ hv hv' _ _ _ _ ih h
    subst hv hv'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih h
    subst hv
    have hall : ∀ i (hi : i < vl.length), vl[i].AnchorsHidden := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ h
      | succ i ihi => exact ih i (by simp at hlen ⊢; omega) (ihi (by omega))
    exact hlast ▸ hall _ (by simp at hlen ⊢; omega)
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih h
    subst hv hv'
    exact Values.anchorsHidden_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsHidden_get h k (by omega))
  case adt =>
    intro _ _ v v' _ _ _ cons' _ _ _ _ vs vs' _ _ _ _ _ hv hv' _ _ _ _ _ _ _ hζ _ hlen _ _ ih h
    subst hv hv' hζ
    obtain ⟨hζ, hvs⟩ := h
    refine ⟨?_, ?_⟩
    · cases cons' with
      | true => rfl
      | false => exact hζ
    exact Values.anchorsHidden_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsHidden_get hvs k (by omega))
  case variants =>
    intro _ _ v v' _ _ _ _ _ vs vs' _ _ _ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.anchorsHidden_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsHidden_get h k (by omega))
  case consVariants =>
    intro _ _ v v' _ _ _ _ vs vs' _ hv hv' _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.anchorsHidden_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsHidden_get h.2 k (by omega))
  case variantsCons =>
    intro _ _ v v' _ _ _ _ vs vs' _ hv hv' _ _ _ hlen _ ih h
    subst hv hv'
    exact ⟨rfl, Values.anchorsHidden_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsHidden_get h k (by omega))⟩
  case variantsAdt =>
    intro _ _ v v' _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ hlen _ _ _ _ _ _ _ ih h
    subst hv hv'
    exact ⟨rfl, Values.anchorsHidden_of_forall_get fun k hk =>
      ih k (by omega) (Values.anchorsHidden_get h k (by omega))⟩

/-- A subtyped-value sequence sets no fold anchor. -/
theorem subtypedValSequence.anchorsDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty} {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f → v.AnchorsDead Γ → v_f.AnchorsDead Γ
  | _, _, [], _, h, ha => h ▸ ha
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩, ha => subtypedValSequence.anchorsDead hrest (hs.anchorsDead ha)

/-- `Value.TransportKeptF` into a set of variants, field by field, from a set of variants or an
    ADT value without hidden lifetimes. -/
private theorem Value.TransportKeptF.to_variants {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {y : Value} {vs outs : List Value} {T : String} {m : Nat}
    {τs : List BC.Ty} {W : List (Option (List BC.Ty))}
    (hm : m < W.length)
    (hy : (∃ T₀ m₀ τs₀ V₀, y = .variants T₀ m₀ τs₀ vs V₀) ∨
      ∃ T₀ m₀ c hdr τs₀ ζ φ, y = .adt T₀ m₀ c hdr τs₀ vs [] ζ φ)
    (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hj' : j < outs.length),
      vs[j].TransportKeptF D Δ Γ Α outs[j]) :
    y.TransportKeptF D Δ Γ Α (.variants T m τs outs W) := by
  obtain ⟨hc, hF⟩ := Values.FFKept.of_get hlen fun j hj hj' => (h j hj hj').2.2.2.2.1
  have hfo : ∀ {Γe : LftCtx} {Αe : BC.LftSet} {inside : Bool}, BC.Ctx.Le Γ Γe →
      (∀ x ∈ Γ.live, x ∈ Γe.live) →
      (∀ β ∈ Α, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ) →
      Values.FoldsOk D Δ Γe Αe inside vs → Values.FoldsOk D Δ Γe Αe inside outs :=
    fun hle hl hΑ hv => Values.FoldsOk.of_get fun j hj =>
      (h j (by omega) hj).1 hle hl hΑ (Values.FoldsOk.get hv j (by omega))
  have hres : ∀ r ∈ Values.resFalseLoans vs, r ∈ Values.resFalseLoans outs :=
    Values.resKept_of_get hlen fun j hj hj' => (h j hj hj').2.1
  have hac : ∀ {Γa : LftCtx}, Values.AnchorsDead Γa vs → Values.AnchorsDead Γa outs ∧
      (Values.AnchorsContained Γa vs → Values.AnchorsContained Γa outs) :=
    fun hd => Values.acKept_of_get hlen (fun j hj hj' => (h j hj hj').2.2.1) hd
  have hch : ∀ e d', (Value.variants T m τs outs W).childAt e = some d' →
      ∃ e₀ d, y.childAt e₀ = some d ∧ d.FoldFieldsKeptV d' := by
    intro e d' hd'
    cases e with
    | field i =>
        change outs[i]? = some d' at hd'
        obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hd'
        refine ⟨.field i, vs[i]'(by omega), ?_, (h i (by omega) hi').2.2.2.1⟩
        rcases hy with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · exact List.getElem?_eq_getElem _
        · exact List.getElem?_eq_getElem _
    | _ => simp [Value.childAt] at hd'
  rcases hy with ⟨T₀, m₀, τs₀, V₀, rfl⟩ | ⟨T₀, m₀, c, hdr, τs₀, ζ, φ, rfl⟩
  · exact ⟨fun _ _ _ hle hl hΑ hv => hfo hle hl hΑ hv, hres, fun hd => hac hd,
      Value.FoldFieldsKeptV.of_children (fun _ _ _ _ _ _ _ _ he _ => by cases he)
        (fun _ ⟨_, _, _, _, _, _, _, _, he, _⟩ => by cases he) hch,
      ⟨by simp only [Value.adtCount]; omega, hF⟩,
      Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
        (fun _ => rfl) (fun _ => rfl)
        (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
        hlen.symm (fun _ hf => absurd hf (InvisibleBorrowsAt.not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
        id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
        (fun _ k hk _ ho => by
          simp only [Value.InOpenBC] at ho
          split at ho
          · simp only [List.getElem?_eq_getElem hk] at ho; exact ho
          · exact ho.elim)
        (fun _ k hk' _ _ ho => by
          simp only [Value.InOpenBC, hm, ↓reduceIte, List.getElem?_eq_getElem hk']; exact ho)
        (fun j hj hj' => (h j hj hj').2.2.2.2.2)⟩
  · have hnil : ∀ z : Option Lifetime, (z.toList.flatMap fun ζ =>
        ([] : List Lifetime).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = [] :=
      fun _ => List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    refine ⟨fun _ _ _ hle hl hΑ hv => hfo hle hl hΑ ?_, hres, fun hd => hac hd.2,
      Value.FoldFieldsKeptV.of_children (fun _ _ _ _ _ _ _ _ he _ => by cases he)
        (fun _ ⟨_, _, _, _, _, _, _, _, he, ha⟩ => by cases he; simp at ha) hch,
      ⟨by simp only [Value.adtCount]; omega, fun hv => hF hv.2⟩,
      Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
        (fun _ => rfl) (fun _ => rfl)
        (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
        hlen.symm (fun _ hf => by simp [InvisibleBorrowsAt.FoldedHiding] at hf)
        id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
        (fun _ k hk _ ho => by
          cases c with
          | true => simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho
          | false =>
              cases ζ with
              | none => simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho.2
              | some _ => simp [Value.InOpenBC] at ho)
        (fun _ k hk' _ _ ho => by
          simp only [Value.InOpenBC, hm, ↓reduceIte, List.getElem?_eq_getElem hk']; exact ho)
        (fun j hj hj' => (h j hj hj').2.2.2.2.2)⟩
    have hfo' := hv.2
    simp only [hnil, BC.LftCtx.extend_nil_nil] at hfo'
    exact hfo'

/-- `Value.TransportKeptF` from a set of variants into an ADT value without hidden lifetimes nor
    fold anchor, field by field, given the folded-field typing at `∅` of the target. -/
private theorem Value.TransportKeptF.variants_to_adt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {T T' : String} {m m' : Nat} {τs τs' : List BC.Ty}
    {V : List (Option (List BC.Ty))} {vs outs : List Value} {c' : Bool}
    {hdr' : Option AdtHeader} {φ' : Bool}
    (hlen : outs.length = vs.length)
    (h : ∀ j (hj : j < vs.length) (hj' : j < outs.length),
      vs[j].TransportKeptF D Δ Γ Α outs[j])
    (hloc : ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl),
      c' = false → hdr' = some (αs, θ₀) → D.HasTypeDecl T' T_d →
      ∀ k (hk : k < outs.length)
        (hk' : k < (T_d.fieldTypesExists m' αs τs' (([] : List Lifetime).map some)).length),
        HasType D Δ (Γ.killOpt none) ∅ outs[k]
          (T_d.fieldTypesExists m' αs τs' (([] : List Lifetime).map some))[k])
    (hbc : c' = false → ∀ k (hk' : k < outs.length),
      outs[k].toBC.lifetimes ⊆ (Value.adt T' m' false hdr' τs' outs [] none φ').toBC.lifetimes) :
    (Value.variants T m τs vs V).TransportKeptF D Δ Γ Α
      (.adt T' m' c' hdr' τs' outs [] none φ') := by
  obtain ⟨hc, hF⟩ := Values.FFKept.of_get hlen fun j hj hj' => (h j hj hj').2.2.2.2.1
  refine ⟨fun _ _ _ hle hl hΑ hv => ⟨Or.inl (.emptyDead rfl), ?_⟩,
    Values.resKept_of_get hlen fun j hj hj' => (h j hj hj').2.1,
    fun hd => ?_,
    Value.FoldFieldsKeptV.of_children
      (fun _ _ _ _ _ _ _ _ he hη => by cases he; exact absurd rfl hη)
      (fun _ ⟨_, _, _, _, _, _, _, _, he, _⟩ => by cases he) ?_,
    ⟨by simp only [Value.adtCount]; omega, fun hv => ⟨hloc, hF hv⟩⟩,
    Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
      (fun _ => rfl) (fun _ => rfl)
      (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
      hlen.symm (fun _ hf => absurd hf (InvisibleBorrowsAt.not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
      id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
      (fun _ k hk _ ho => by
        simp only [Value.InOpenBC] at ho
        split at ho
        · simp only [List.getElem?_eq_getElem hk] at ho; exact ho
        · exact ho.elim)
      (fun a k hk' _ ha ho => by
        cases c' with
        | true => simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']; exact ho
        | false =>
            simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']
            exact ⟨hbc rfl k hk' ha, ho⟩)
      (fun j hj hj' => (h j hj hj').2.2.2.2.2)⟩
  · simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil]
    exact Values.FoldsOk.of_get fun j hj =>
      (h j (by omega) hj).1 hle hl hΑ (Values.FoldsOk.get hv j (by omega))
  · obtain ⟨h1, h2⟩ := Values.acKept_of_get hlen (fun j hj hj' => (h j hj hj').2.2.1) hd
    exact ⟨⟨.emptyDead rfl, h1⟩, h2⟩
  · intro e d' hd'
    cases e with
    | field i =>
        change outs[i]? = some d' at hd'
        obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hd'
        exact ⟨.field i, vs[i]'(by omega), List.getElem?_eq_getElem _,
          (h i (by omega) hi').2.2.2.1⟩
    | _ => simp [Value.childAt] at hd'

set_option maxHeartbeats 2000000 in
theorem transportSubtypeBackwardCoreHKeptF {Δ : TyVarCtx}
    {Γ Γ' Γh : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Ty}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (hto : (v.toBC = τ))
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.TransportKeptF D Δ Γ Α v') ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Ty},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimesH Γ' Γh ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
        v.TransportKeptF D Δ Γ Α v') := by
  /- Materialize in permissive mode first. The actual retargeting caller uses
     strictification to recover a strict source's original WF mode. -/
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  /- Lexicographic measure: pending reservations first (`k`), then work (`n`). -/
  have key : ∀ k a n,
      (∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Ty},
        v.adtCount ≤ a →
        v.loanSet ⊆ Λ →
        (v.toBC = τ) → v.WellFormed D Δ Γ Α true → v.HiddenLive Γ → v.AnchorsDead Γ →
        v.AllValidLifetimesH Γ' Γh →
        BC.Ty.ValidLifetimes Γ' τ' →
        BC.SubtypeTF D Δ.toBC Γ Α τ τ' →
        v.liveTransportWork + bcValueWork τ' < n →
        v.resTrueCount ≤ k →
        ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
          v'.WellFormed D Δ Γ Α true ∧
          v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
          v'.AllValidLifetimesH Γ' Γh ∧
          (∀ (Alpha : Finset Lifetime),
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
          v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v') ∧
      (∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
        {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
        v.adtCount ≤ a →
        Λ₀ ⊆ Λ →
        v.loanSet ⊆ Λ →
        (v.toBC = τ) → v.WellFormed D Δ Γ Α true → v.HiddenLive Γ → v.AnchorsDead Γ →
        v.AllValidLifetimesH Γ' Γh →
        (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
        subtypeSequence D Δ Γ Α τ τs →
        v.liveTransportWork + bcListWork τs + τs.length < n →
        v.resTrueCount ≤ k →
        ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
          (v'.toBC = (latestFuture τ τs)) ∧
          v'.WellFormed D Δ Γ Α true ∧
          v'.liveTransportWork ≤ v.liveTransportWork + bcListWork τs ∧
          v'.AllValidLifetimesH Γ' Γh ∧
          (∀ (Alpha : Finset Lifetime),
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
          v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v') := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ihk a
    refine Nat.strong_induction_on a ?_
    intro a iha n
    induction n with
    | zero =>
        constructor
        · intro Γ Α Λ v τ τ' hA hΛ hto hwf hHL hAD hvalid
            hallτ' hsub hsize hk
          omega
        · intro Γ Α Λ₀ Λ v τ τs hA hΛ₀ hΛ hto hwf hHL hAD
            hvalid hallτs hseq hsize hk
          omega
    | succ n ih =>
        constructor
        · intro Γ Α Λ v τ τ' hA hΛ hto hwf hHL hAD hvalid
            hallτ' hsub hsize hk
          /- The BC types at both ends of the subtyping derivation are well
             formed: `τ` because it is the conversion of the well-formed source
             value, `τ'` because subtyping preserves well-formedness. -/
          have hwfτ : BC.Ty.WellFormedL D Δ.toBC τ := hto ▸ hwf.toBC
          /- Kept across the case analysis on the trans-free derivation: the
             hidden-ML branches of `toBC` need the BC step as a whole, not the
             rule that produced it. -/
          have hsubBC : BC.Subtype D Δ.toBC Γ Α τ τ' := hsub.toSubtype
          have hwfτ' : BC.Ty.WellFormedL D Δ.toBC τ' :=
            (BC.Subtype.wellFormedL_compat hD hsubBC).1.mp hwfτ
          have hwfτ'C : BC.Ty.WellFormed D Δ.toBC τ' :=
            hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
          /- The source type is live wherever the source value is valid. -/
          have hallτ : BC.Ty.ValidLifetimes Γ' τ := toBC_allLiveH (hwf.weak hD) hvalid hto
          /- The source is forgettable wherever its BC type is (Subtype-Bot, the dead-right
             rules, VirtualMutableLoan-Right). -/
          have hforgetOf : ∀ {inside : Bool}, BC.Forgettable D Δ.toBC Γ Α inside τ →
              Forgettable D Δ Γ Α inside v := fun hf =>
            transportForgettableBackward hD hwf (Value.AllValidLifetimesH.toValid hl hvalid)
              hto hf hHL hAD
          have hwfτC : BC.Ty.WellFormed D Δ.toBC τ := hto ▸ (hwf.weak hD).toBCWF
          /- Field-wise transport, shared by the set-of-variants cases: each field
             of `vs` is retargeted to the matching type of `μs`, along a BC
             subtyping step made trans-free. The fields are realized through the
             `Value.adtCount` component of the measure: a field has fewer ADT nodes
             than the node it sits in. -/
          have buildFields : ∀ {Λ₁ : Finset LoanId} (vs : List Value) (μs : List BC.Ty),
              (∀ i (hi : i < vs.length), vs[i].adtCount < a) →
              (Value.tuple vs).loanSet ⊆ Λ₁ → vs.length = μs.length →
              Values.WellFormed D Δ Γ Α vs true → Values.AllValidLifetimesH Γ' Γh vs →
              (∀ η ∈ Values.hidden vs, η ∈ Γ.live) → Values.AnchorsDead Γ vs →
              BC.Tys.ValidLifetimes Γ' μs →
              (∀ i (hi : i < vs.length) (hi' : i < μs.length),
                BC.Subtype D Δ.toBC Γ Α vs[i].toBC μs[i]) →
              Values.resTrueCount vs ≤ k →
              ∃ outs : List Value, ∃ hlenOut : vs.length = outs.length,
                (∀ j (hj : j < vs.length),
                  Subtype D Δ Γ Α
                    ((Λ₁ ∪ (Value.tuple (vs.take j ++ vs.drop (j + 1))).loanSet) ∪
                      (Value.tuple (outs.take j)).loanSet)
                    vs[j] (outs[j]'(hlenOut ▸ hj))) ∧
                outs.map Value.toBC = μs ∧
                Values.AllValidLifetimesH Γ' Γh outs ∧
                (∀ (Alpha : Finset Lifetime), (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  Values.hardCount Alpha outs ≤ Values.hardCount Alpha vs) ∧
                Values.resTrueCount outs ≤ Values.resTrueCount vs ∧
                (∀ j (hj : j < vs.length) (hj' : j < outs.length),
                  vs[j].TransportKeptF D Δ Γ Α outs[j]) := by
            intro Λ₁ vs μs hlt hΛ₁ hlenμ hwfvs hvalidvs hHLvs hADvs hallμs hfieldSub hkvs
            have build : ∀ i, (hi : i ≤ vs.length) →
                ∃ outs : List Value,
                  outs.length = i ∧
                  (∀ j (hj : j < i) (hjOut : j < outs.length),
                    Subtype D Δ Γ Α
                      (Λ₁ ∪ (Value.tuple (outs.take j)).loanSet)
                      (vs[j]'(by omega)) (outs[j]'hjOut)) ∧
                  (∀ j (hj : j < i) (hjOut : j < outs.length),
                    (outs[j]'hjOut).toBC = μs[j]'(by omega)) ∧
                  Values.AllValidLifetimesH Γ' Γh outs ∧
                  (∀ (Alpha : Finset Lifetime),
                    (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                    Values.hardCount Alpha outs ≤ Values.hardCount Alpha (vs.take i)) ∧
                  Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
                  (∀ j (hj : j < i) (hjOut : j < outs.length),
                    (vs[j]'(by omega)).TransportKeptF D Δ Γ Α (outs[j]'hjOut)) := by
              intro i hi
              induction i with
              | zero =>
                  exact ⟨[], rfl, (fun _ hj _ => by omega), (fun _ hj _ => by omega), trivial,
                    (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega)⟩
              | succ i ihi =>
                  have hiElem : i < vs.length := by omega
                  have hiμ : i < μs.length := by omega
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut, hvalidOut, hcleanOut, hrcOut,
                      hkeptsOut⟩ := ihi (by omega)
                  have hΛi : vs[i].loanSet ⊆ Λ₁ ∪ (Value.tuple outs).loanSet := by
                    intro ℓ hℓ
                    exact Finset.mem_union_left _
                      (hΛ₁ (loanSet_get_subset_tuple vs i hiElem hℓ))
                  have hσsub := hfieldSub i hiElem hiμ
                  have hwfi := Values.WellFormed.get hwfvs i hiElem
                  obtain ⟨out, hsubOut, htoOut, -, -, hvalidOne, hcleanOne, hrcOne, hkeptOne⟩ :=
                    (iha _ (hlt i hiElem) _).1 (Nat.le_refl _) hΛi rfl hwfi
                      (fun η hη => hHLvs η (Values.mem_hidden_of_getElem hiElem hη))
                      (Values.anchorsDead_get hADvs i hiElem)
                      (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                      (BC.Tys.ValidLifetimes.get hallμs i hiμ)
                      (hσsub.toTransFreeRec hD (hwfi.weak hD).toBCWF (hwfi.weak hD).toBC_closed
                        ((hσsub.closed_iff hD).mp (hwfi.weak hD).toBC_closed))
                      (Nat.lt_succ_self _)
                      (le_trans (Values.resTrueCount_get_le vs i hiElem) hkvs)
                  have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                    rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
                    rfl
                  refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                    Values.AllValidLifetimesH.append_one hvalidOut hvalidOne, ?_, ?_, ?_⟩
                  · intro j hj hjOut
                    by_cases hji : j < i
                    · convert hsubsOut j hji (by omega) using 1
                      · rw [List.take_append_of_le_length (by omega)]
                      · exact List.getElem_append_left (by omega)
                    · have hjiEq : j = i := by omega
                      subst j
                      have htakeOut : outs.take i = outs :=
                        (List.take_eq_self_iff outs).mpr (by omega)
                      simpa [hlenOut, htakeOut,
                        List.take_append_of_le_length (show i ≤ outs.length by omega)] using
                        hsubOut
                  · intro j hj hjOut
                    by_cases hji : j < i
                    · convert htosOut j hji (by omega) using 1
                      exact congrArg Value.toBC (List.getElem_append_left (by omega))
                    · have hjiEq : j = i := by omega
                      subst j
                      simpa [hlenOut] using htoOut
                  · intro Alpha hdead
                    have h1 := hcleanOut Alpha hdead
                    have h2 := hcleanOne Alpha hdead
                    rw [htakeVs, Values.hardCount_append_one, Values.hardCount_append_one]
                    omega
                  · rw [htakeVs, Values.resTrueCount_append_one, Values.resTrueCount_append_one]
                    omega
                  · intro j hj hjOut
                    by_cases hji : j < i
                    · rw [List.getElem_append_left (by omega)]
                      exact hkeptsOut j hji (by omega)
                    · have hjiEq : j = i := by omega
                      subst j
                      have hlast : (outs ++ [out])[i]'hjOut = out := by
                        simp [hlenOut]
                      rw [hlast]
                      exact hkeptOne
            obtain ⟨outs, hlenOut, hsubsOut, htosOut, hvalidOut, hcleanOut, hrcOut,
                hkeptsOut⟩ := build vs.length (by omega)
            have htakeVs : vs.take vs.length = vs := (List.take_eq_self_iff vs).mpr (by omega)
            rw [htakeVs] at hrcOut hcleanOut
            refine ⟨outs, hlenOut.symm, ?_, ?_, hvalidOut, hcleanOut, hrcOut,
              fun j hj hj' => hkeptsOut j hj hj'⟩
            · intro j hj
              apply Subtype.antiLoanSet (hsub := hsubsOut j hj (by omega))
              intro ℓ hℓ
              simp only [Finset.mem_union] at hℓ ⊢
              rcases hℓ with (hbase | hprefix)
              · rcases hbase with hbase | hother
                · exact Or.inl hbase
                · exact Or.inl (hΛ₁ (tupleLoanSet_mono
                    (fun w hw => by
                      simp only [List.mem_append] at hw
                      rcases hw with hw | hw
                      · exact List.mem_of_mem_take hw
                      · exact List.mem_of_mem_drop hw)
                    hother))
              · exact Or.inr hprefix
            · exact Values.toBC_map_eq (by omega) (fun j hj => htosOut j (by omega) hj)
          /- A set of variants transported to a set of variants of the same actual
             constructor: the fields are retargeted, the other variants follow the BC
             step (`Subtype-Variants`). -/
          have variantsToVariants : ∀ {T : String} {m : Nat} {τs₀ : List BC.Ty}
              {vs : List Value} {V₀ : List (Option (List BC.Ty))} {τs' : List BC.Ty}
              {V' : List (Option (List BC.Ty))} {μs : List BC.Ty},
              v = .variants T m τs₀ vs V₀ → τ' = .variants T τs' V' →
              BC.Variants.lookup V' m = some μs →
              (∀ i, BC.Variants.lookup V₀ i ≠ none → BC.Variants.lookup V' i ≠ none) →
              (∀ i υs υs', BC.Variants.lookup V₀ i = some υs ∧
                BC.Variants.lookup V' i = some υs' → υs.length = υs'.length) →
              (∀ i υs υs', BC.Variants.lookup V₀ i = some υs ∧
                BC.Variants.lookup V' i = some υs' →
                ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
                  BC.Subtype D Δ.toBC Γ Α υs[k] υs'[k]) →
              vs.length = μs.length →
              (∀ k (hk : k < vs.length) (hk' : k < μs.length),
                BC.Subtype D Δ.toBC Γ Α vs[k].toBC μs[k]) →
              ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ' ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' := by
            intro T m τs₀ vs V₀ τs' V' μs hv hτ' hμ hcont hlens hpt hlenμ hfs
            subst hv hτ'
            have hτeq : τ = .variants T τs₀ (V₀.set m (some (vs.map Value.toBC))) := by
              rw [← hto]
              simp only [Value.toBC]
            have hwfSrc := hwf
            obtain ⟨hnone0, ⟨T_d, hd, hn, hVwf, -⟩, hwfvs⟩ := hwf
            obtain ⟨-, ⟨T_d', hd', -, hlenV₀, -, -⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV₀
            obtain ⟨-, ⟨T_d'', hd'', -, hlenV', -, -⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hwfτ'C.toL
            obtain rfl := hd.unique hd''
            have hsh := (BC.Subtype.toCompat hD hsubBC hwfτC).toShape
            rw [hτeq] at hsh
            simp only [BC.Ty.shape, BC.Shape.adt.injEq] at hsh
            obtain ⟨hlenτ, hargs⟩ := BC.Tys.compat_of_shape
              (BC.Ty.WellFormed.variants_inv hVwf).1 (BC.Ty.WellFormed.variants_inv hwfτ'C).1 hsh.2
            have hallμs : BC.Tys.ValidLifetimes Γ' μs :=
              BC.Ty.ValidLifetimes_variants.mp hallτ' μs (BC.Variants.lookup_mem hμ)
            have hτwork := bcListWork_le_sizeOf τs'
            have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
              have := Values.adtCount_get_le vs i hi
              simp only [Value.adtCount] at hA
              omega
            obtain ⟨outs, hlenOut, hsubs, hmapOut, hvalidOut, hcleanOut, hrcOut, hkepts⟩ :=
              buildFields (Λ₁ := Λ) vs μs hlt hΛ hlenμ hwfvs hvalid.1 hHL hAD hallμs hfs
                (by simpa only [Value.resTrueCount] using hk)
            have hlenW : V₀.length = (V'.set m none).length := by rw [List.length_set]; omega
            obtain ⟨hcont', hlens', hpt'⟩ :
                (∀ i, BC.Variants.lookup V₀ i ≠ none →
                  BC.Variants.lookup (V'.set m none) i ≠ none) ∧
                (∀ i υs υs', BC.Variants.lookup V₀ i = some υs ∧
                  BC.Variants.lookup (V'.set m none) i = some υs' → υs.length = υs'.length) ∧
                (∀ i υs υs', BC.Variants.lookup V₀ i = some υs ∧
                  BC.Variants.lookup (V'.set m none) i = some υs' →
                    ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
                      BC.Subtype D Δ.toBC Γ Α υs[k] υs'[k]) := by
              refine ⟨?_, ?_, ?_⟩
              · intro i hi
                have him : i ≠ m := by
                  rintro rfl
                  exact hi hnone0
                rw [BC.Variants.lookup_set_ne him]
                exact hcont i hi
              · intro i υs υs' h
                exact hlens i υs υs' ⟨h.1, (BC.Variants.lookup_set_none_eq_some h.2).2⟩
              · intro i υs υs' h
                exact hpt i υs υs' ⟨h.1, (BC.Variants.lookup_set_none_eq_some h.2).2⟩
            subst hmapOut
            have hfull : (BC.Ty.variants T τs' ((V'.set m none).set m
                (some (T_d.fieldTypes m T_d.emptyLftArgs τs')))).WellFormed D Δ.toBC := by
              rw [List.set_set]
              exact hwfτ'C.variants_set_decl hD hd hn
            have hsubV : Subtype D Δ Γ Α Λ (.variants T m τs₀ vs V₀)
                (.variants T m τs' outs (V'.set m none)) :=
              Subtype.variants_of_wf hd hlenτ hargs hlenW hfull.toL
                (BC.Variants.lookup_set_none_self _ _) hcont' hlens' hpt' hlenOut hsubs
            refine ⟨_, hsubV, ?_, hwfSrc.subtype hD hsubV hHL, ?_, ?_, ?_, ?_,
              Value.TransportKeptF.to_variants (by simp only [List.length_set]; omega)
                (.inl ⟨_, _, _, _, rfl⟩) hlenOut.symm hkepts⟩
            · simp only [Value.toBC]
              rw [BC.Variants.set_set_of_lookup _ hμ]
            · simp only [Value.liveTransportWork, bcValueWork, BC.Ty.variants.sizeOf_spec]
              omega
            · refine ⟨hvalidOut, BC.Ty.ValidLifetimes_variants.mpr fun υs hυs => ?_⟩
              rcases BC.Variants.mem_of_mem_set hυs with h | h
              · exact BC.Ty.ValidLifetimes_variants.mp hallτ' υs h
              · cases h
            · intro Alpha hdead
              simpa only [Value.hardCount] using hcleanOut Alpha hdead
            · simpa only [Value.resTrueCount] using hrcOut
          /- A set of variants transported to its constructor application
             (`Subtype-Variants-Cons`, then `Subtype-Adt`). -/
          have variantsToCons : ∀ {T : String} {m : Nat} {τs₀ : List BC.Ty}
              {vs : List Value} {V₀ : List (Option (List BC.Ty))} {τs' υs' : List BC.Ty},
              v = .variants T m τs₀ vs V₀ → τ' = .cons T m τs' υs' →
              vs.length = υs'.length →
              (∀ k (hk : k < vs.length) (hk' : k < υs'.length),
                BC.Subtype D Δ.toBC Γ Α vs[k].toBC υs'[k]) →
              ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ' ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' := by
            intro T m τs₀ vs V₀ τs' υs' hv hτ' hlenυ hfs
            subst hv hτ'
            have hτeq : τ = .variants T τs₀ (V₀.set m (some (vs.map Value.toBC))) := by
              rw [← hto]
              simp only [Value.toBC]
            have hwfSrc := hwf
            obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, hwfvs⟩ := hwf
            obtain ⟨-, ⟨T_d', hd', -, hlenV₀, -, -⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV₀
            have hargsWF' := (BC.Ty.WellFormed.cons_iff.mp hwfτ'C).1
            have hsh := (BC.Subtype.toCompat hD hsubBC hwfτC).toShape
            rw [hτeq] at hsh
            simp only [BC.Ty.shape, BC.Shape.adt.injEq] at hsh
            obtain ⟨hlenτ, hargs⟩ := BC.Tys.compat_of_shape
              (BC.Ty.WellFormed.variants_inv hVwf).1 hargsWF' hsh.2
            have hallυs : BC.Tys.ValidLifetimes Γ' υs' := BC.Ty.ValidLifetimes_cons.mp hallτ'
            have hτwork := bcListWork_le_sizeOf τs'
            have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
              have := Values.adtCount_get_le vs i hi
              simp only [Value.adtCount] at hA
              omega
            obtain ⟨outs, hlenOut, hsubs, hmapOut, hvalidOut, hcleanOut, hrcOut, hkepts⟩ :=
              buildFields (Λ₁ := Λ) vs υs' hlt hΛ hlenυ hwfvs hvalid.1 hHL hAD hallυs hfs
                (by simpa only [Value.resTrueCount] using hk)
            subst hmapOut
            have hsubV : Subtype D Δ Γ Α Λ (.variants T m τs₀ vs V₀)
                (.adt T m true none τs' outs [] none false) :=
              Subtype.variants_to_cons hd hn hlenV₀.symm hlenτ hargs hlenOut hsubs
            refine ⟨_, hsubV, by simp only [Value.toBC], hwfSrc.subtype hD hsubV hHL, ?_,
              ⟨by simp [BC.LftValid], hvalidOut⟩, ?_, ?_,
              Value.TransportKeptF.variants_to_adt hlenOut.symm hkepts
                (fun _ _ _ h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
            · simp only [Value.liveTransportWork, bcValueWork, BC.Ty.cons.sizeOf_spec,
                Option.map_none, Option.none.sizeOf_spec]
              omega
            · intro Alpha hdead
              simpa only [Value.hardCount] using hcleanOut Alpha hdead
            · simpa only [Value.resTrueCount] using hrcOut
          /- An ADT value without hidden lifetimes (a constructor application, or a
             folded value whose constructor has no existential lifetime) transported to
             a set of variants of its constructor: `Subtype-Adt` unfolds it and
             retargets its fields, then `Subtype-Cons-Variants` and `Subtype-Variants`
             build the set. -/
          have adtToVariants : ∀ {T : String} {m : Nat} {cons : Bool}
              {hdr : Option AdtHeader} {τs₀ : List BC.Ty} {vs : List Value}
              {ζ : Option Lifetime} {φ : Bool}
              {τs' : List BC.Ty} {V' : List (Option (List BC.Ty))} {μs : List BC.Ty},
              v = .adt T m cons hdr τs₀ vs [] ζ φ → τ' = .variants T τs' V' →
              τ.shape = .adt T (τs₀.map BC.Ty.shape) →
              BC.Variants.lookup V' m = some μs →
              vs.length = μs.length →
              (∀ k (hk : k < vs.length) (hk' : k < μs.length),
                BC.Subtype D Δ.toBC Γ Α vs[k].toBC μs[k]) →
              ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ' ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' := by
            intro T m cons hdr τs₀ vs ζ φ τs' V' μs hv hτ' hshτ hμ hlenμ hfs
            subst hv hτ'
            have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := by
              cases hdr with
              | none => exact hvalid.2
              | some p =>
                  obtain ⟨αs, θ₀⟩ := p
                  exact hvalid.2.2.2.2
            have hwfSrc := hwf
            obtain ⟨T_d, hd, hshape, -, -, hn, hcons, hnc, -, -, -, hwfvs, hargsWF⟩ := hwf
            /- Without hidden lifetimes, the value has no fold anchor, and its
               constructor has no existential lifetime. -/
            have hζex : ζ = none ∧ (cons ≠ true → T_d.ctorExists m = []) := by
              cases cons with
              | true => exact ⟨(hcons rfl).2.1, fun h => absurd rfl h⟩
              | false =>
                  obtain ⟨hηlen, -, hζne⟩ := hnc rfl
                  refine ⟨?_, fun _ => (List.eq_nil_of_length_eq_zero hηlen.symm)⟩
                  by_contra hne
                  exact hζne hne rfl
            obtain ⟨rfl, hexm⟩ := hζex
            obtain ⟨-, ⟨T_d'', hd'', -, hlenV', -, -⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hwfτ'C.toL
            obtain rfl := hd.unique hd''
            have hsh := (BC.Subtype.toCompat hD hsubBC hwfτC).toShape
            rw [hshτ] at hsh
            simp only [BC.Ty.shape, BC.Shape.adt.injEq] at hsh
            obtain ⟨hlenτ, hargs⟩ := BC.Tys.compat_of_shape
              hargsWF (BC.Ty.WellFormed.variants_inv hwfτ'C).1 hsh.2
            have hallμs : BC.Tys.ValidLifetimes Γ' μs :=
              BC.Ty.ValidLifetimes_variants.mp hallτ' μs (BC.Variants.lookup_mem hμ)
            have hτwork := bcListWork_le_sizeOf τs'
            have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
              have := Values.adtCount_get_le vs i hi
              simp only [Value.adtCount] at hA
              omega
            obtain ⟨outs, hlenOut, hsubs, hmapOut, hvalidOut, hcleanOut, hrcOut, hkepts⟩ :=
              buildFields (Λ₁ := Λ) vs μs hlt hΛ hlenμ hwfvs hvalidvs
                (fun η hη => hHL η (List.mem_append_right _ hη)) hAD.2 hallμs hfs
                (by simpa only [Value.resTrueCount] using hk)
            subst hmapOut
            have hfull : (BC.Ty.variants T τs' ((V'.set m none).set m
                (some (T_d.fieldTypes m T_d.emptyLftArgs τs')))).WellFormed D Δ.toBC := by
              rw [List.set_set]
              exact hwfτ'C.variants_set_decl hD hd hn
            have hsubV : Subtype D Δ Γ Α Λ (.adt T m cons hdr τs₀ vs [] none φ)
                (.variants T m τs' outs (V'.set m none)) :=
              .transRule (v₁ := .adt T m true none τs' outs [] none false)
                (.adt rfl rfl hshape (by simp) hlenτ hargs (by simp)
                  (fun h => (h rfl).elim) (by simp) (by simp)
                  (fun hne => ⟨T_d, hd, hexm hne⟩) hlenOut hsubs (by simp))
                (Subtype.cons_to_variants hd hn (BC.Variants.lookup_set_none_self _ _) rfl
                  (fun _ _ => .refl) hfull.toL rfl
                  (fun _ _ => .refl rfl))
            refine ⟨_, hsubV, ?_, hwfSrc.subtype hD hsubV hHL, ?_, ?_, ?_, ?_,
              Value.TransportKeptF.to_variants (by
                  simp only [List.length_set]
                  unfold BC.Variants.lookup at hμ
                  cases hget : V'[m]? with
                  | none => simp [hget] at hμ
                  | some _ => exact (List.getElem?_eq_some_iff.mp hget).1)
                (.inr ⟨_, _, _, _, _, _, _, rfl⟩) hlenOut.symm hkepts⟩
            · simp only [Value.toBC]
              rw [BC.Variants.set_set_of_lookup _ hμ]
            · simp only [Value.liveTransportWork, bcValueWork, BC.Ty.variants.sizeOf_spec]
              omega
            · refine ⟨hvalidOut, BC.Ty.ValidLifetimes_variants.mpr fun υs hυs => ?_⟩
              rcases BC.Variants.mem_of_mem_set hυs with h | h
              · exact BC.Ty.ValidLifetimes_variants.mp hallτ' υs h
              · cases h
            · intro Alpha hdead
              simpa only [Value.hardCount] using hcleanOut Alpha hdead
            · simpa only [Value.resTrueCount] using hrcOut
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
              {τ_inner : BC.Ty},
              v = .shrLoan false ℓ α w → (w.toBC = τ_inner) → τ = τ_inner →
              ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ (Alpha : Finset Lifetime),
                  (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' := by
            intro ℓ α w τ_inner hv htoInner hτ
            subst hτ
            subst hv
            have hΛInner : w.loanSet ⊆ insert ℓ Λ := by
              intro k hk
              exact Finset.mem_insert_of_mem (hΛ (by
                rw [Value.loanSet_shrLoan]
                exact Finset.mem_insert_of_mem hk))
            obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept'⟩ :=
              ih.1 (by adt_le) (Λ := insert ℓ Λ) hΛInner htoInner hwf.2
                hHL hAD hvalid.2 hallτ' hsub (by
                  simp only [Value.liveTransportWork] at hsize
                  omega) (by simpa only [Value.resTrueCount] using hk)
            refine ⟨.shrLoan false ℓ α w',
              .shrLoan rfl rfl (BC.LftLe.refl)
                (fun hvis => (hwf.1 hvis).imp And.right
                  (fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩))
                (by simpa using hsubV),
              (by simpa only [Value.toBC] using hto'), ⟨hwf.1, hwf'⟩, ?_,
              ⟨hvalid.1, hvalid'⟩,
              fun Alpha hdead => by
                simpa only [Value.hardCount] using hclean' Alpha hdead,
              by simpa only [Value.resTrueCount] using hrc', by folds_kept_via hkept'⟩
            simp only [Value.liveTransportWork]
            omega
          have symbolicLeft : ∀ {s : SymbolicId} {l : BC.Literal.Ty},
              τ = .symbolic s l → BC.SubtypeTF D Δ.toBC Γ Α (.lit l) τ' →
              ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ' ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.liveTransportWork ≤ v.liveTransportWork + bcValueWork τ' ∧
                v'.AllValidLifetimesH Γ' Γh ∧
                (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
                v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' := by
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
                obtain ⟨out, hs, he, hw, hwork, hlive, hcount, hrc, hkept⟩ :=
                  ih.1 (by adt_le) (v := .lit (some (s, false)) lv) (Λ := Λ)
                    (by simp [Value.loanSet, Value.loans])
                    (by simp only [Value.toBC]) trivial
                    (fun η hη => by simp [Value.hidden] at hη) trivial trivial hallτ' hcont (by
                      simp [Value.liveTransportWork] at hsize ⊢
                      omega) (by simp only [Value.resTrueCount]; omega)
                refine ⟨out, .transRule (.symbolicElim rfl rfl)
                  (by simpa [Value.loanSet, Value.loans] using hs),
                  he, hw, ?_, hlive, ?_, by simpa only [Value.resTrueCount] using hrc,
                  ⟨fun _ _ _ hle hl hΑ _ => hkept.1 hle hl hΑ trivial, by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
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
                refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                simp only [Value.liveTransportWork, bcListWork_append_one]
                omega
            case cyclicMutLoanHidden =>
                intros
                rename_i hv he
                subst hv
                obtain ⟨hs, he', hw', hl'⟩ :=
                  hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                simp only [Value.liveTransportWork, bcListWork_append_one]
                omega
            case resLoanHidden =>
                intros
                rename_i hv he
                subst hv
                exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
            case cyclicResLoanHidden =>
                intros
                rename_i hv he
                subst hv
                exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
            case shrLoanHidden =>
                intros
                rename_i hv he ht
                exact hiddenShrLoan hv he ht
            case tuple =>
                intro vs ts hv ht hlen hfields
                cases ht
            case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | variants
                | deadMutBorrow
                | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
                | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                | cyclicResLoanVisible | cyclicResBorrow | box | bot | ifThenElseTrue
                | ifThenElseFalse =>
                intros
                rename_i he
                cases he
          cases hsub with
          | symbolicLeft hs hc => exact symbolicLeft hs hc
          | symbolicElim hs ht =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst ht
              exact symbolicLeft hs (.refl rfl)
          | literalValue hsource htarget =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  obtain rfl := Literal.singleton_inv (BC.Ty.lit.inj he).symm
                  refine ⟨.lit none ⟨false, actual⟩, .literalValue rfl rfl, ?_,
                    trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType]
                  · simp [Value.liveTransportWork]
              case litHidden =>
                  intro s lv hv he
                  subst hv
                  obtain rfl := Literal.singleton_inv (BC.Ty.lit.inj he).symm
                  refine ⟨.lit (some (s, false)) ⟨false, actual⟩,
                    .symbolicSubtype rfl rfl (.literalValue rfl rfl), ?_,
                    trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType]
                  · simp [Value.liveTransportWork]
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case resLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case tuple =>
                  intro vs ts hv ht hlen hfields
                  cases ht
              case var | mutLoanVisible | mutBorrow | adt | cons | variants | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                  | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot | litVisible
                  | ifThenElseTrue | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
          | symbolicSubtype hsource htarget hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  · simp only [Value.toBC, htype]
                  · simp only [Value.liveTransportWork, hsizeLit]
                    omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case resLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case tuple =>
                  intro vs ts hv ht hlen hfields
                  cases ht
              case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | variants | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                  | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot | ifThenElseTrue
                  | ifThenElseFalse =>
                  intros
                  rename_i he
                  cases he
          | ifThenElse hsource htarget h₀ h₁ =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :=
                    ih.1 (by adt_le) hΛinner htoInner hwf.1 hHL hAD hvalid.1 (by have h := hallτ'; avl_simp at h; exact h.1) h₀ (by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.ifThenElse.sizeOf_spec] at hsize ⊢
                      omega) (by simpa only [Value.resTrueCount] using hk)
                  refine ⟨.ifThenElse _ true inner' _ _, .ifThenElse rfl rfl hs h₁.toSubtype,
                    ?_, (hwf.subtype hD (.ifThenElse rfl rfl hs h₁.toSubtype) hHL), ?_,
                    ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.2)⟩, ?_, by simpa only [Value.resTrueCount] using hrc,
                    by folds_kept_via hkept⟩
                  · simp only [Value.toBC, ↓reduceIte, he']
                  · simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.ifThenElse.sizeOf_spec] at hwork ⊢
                    omega
                  · intro Alpha hdead
                    simpa only [Value.hardCount] using hcount Alpha hdead
              case ifThenElseFalse =>
                  intro s inner τinner τ_i_0 τother hv htoInner he
                  subst hv
                  cases he
                  have hΛinner : inner.loanSet ⊆ Λ := by
                    simpa only [Value.loanSet, Value.loans] using hΛ
                  obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :=
                    ih.1 (by adt_le) hΛinner htoInner hwf.1 hHL hAD hvalid.1 (by have h := hallτ'; avl_simp at h; exact h.2) h₁ (by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.ifThenElse.sizeOf_spec] at hsize ⊢
                      omega) (by simpa only [Value.resTrueCount] using hk)
                  refine ⟨.ifThenElse _ false inner' _ _, .ifThenElse rfl rfl hs h₀.toSubtype,
                    ?_, (hwf.subtype hD (.ifThenElse rfl rfl hs h₀.toSubtype) hHL), ?_,
                    ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.1)⟩, ?_, by simpa only [Value.resTrueCount] using hrc,
                    by folds_kept_via hkept⟩
                  · simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, he']
                  · simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.ifThenElse.sizeOf_spec] at hwork ⊢
                    omega
                  · intro Alpha hdead
                    simpa only [Value.hardCount] using hcount Alpha hdead
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case resLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case tuple =>
                  intro vs ts hv ht hlen hfields
                  cases ht
              case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | variants | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
                  | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot | litVisible =>
                  intros
                  rename_i he
                  cases he
          | refl heq =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst heq
              exact ⟨v, .refl rfl, hto, hwf, by omega, hvalid,
                fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
          | resLoanRight htarget hdead hpc hcf hcont hwpR hwcR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst htarget
              rename_i α β p c f
              obtain ⟨v₁, hs₁, he₁, hw₁, hwork₁, hl₁, hcount₁, hrc₁, hkept₁⟩ :=
                ih.1 (by adt_le) (v := v) (τ' := .mutLoan β f) hΛ hto hwf hHL hAD hvalid
                  (by
                    have h := hallτ'
                    avl_simp at h
                    avl_simp_goal
                    exact ⟨h.2.1, h.2.2.2.2⟩)
                  hcont (by
                    simp only [bcValueWork, BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec,
                      BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                    have := sizeOf_le_coe α
                    have := sizeOf_le_coe β
                    omega) hk
              have hwrap : Subtype D Δ Γ Α (Λ ∪ v.loanSet) v₁ (.activatedResLoan α p c β f v₁) :=
                .activatedResLoanRight rfl hdead hpc hcf (by rw [he₁]; exact .refl)
              have hstep := Subtype.transRule hs₁ hwrap
              have he₁' : v₁.toBC = .mutLoan (BC.LftVar.ofOpt β) f := by
                simpa only [BC.LftVar.monadLift_eq_ofOpt] using he₁
              refine ⟨_, hstep, by simp only [Value.toBC], (hwf.subtype hD hstep hHL), ?_,
                ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1), hl₁,
                  (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)⟩,
                hcount₁, hrc₁,
                ⟨fun _ _ _ hle hl hΑ hv => hkept₁.1 hle hl hΑ hv, hkept₁.2.1, hkept₁.2.2.1,
                  Value.FoldFieldsKeptV.of_wrapSole rfl hkept₁.2.2.2.1,
                  hkept₁.2.2.2.2.1, Value.ViewKept.of_wrapArl he₁' hkept₁.2.2.2.2.2⟩⟩
              simp only [Value.liveTransportWork, he₁', ↓reduceIte, bcValueWork,
                BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec,
                BC.LftVar.monadLift_eq_ofOpt] at hwork₁ ⊢
              have := sizeOf_le_coe α
              have := sizeOf_le_coe β
              omega
          | resBorrowRight htarget hcont hwfR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst htarget
              rename_i α β p f
              obtain ⟨v₁, hs₁, he₁, hw₁, hwork₁, hl₁, hcount₁, hrc₁, hkept₁⟩ :=
                ih.1 (by adt_le) (v := v) (τ' := .mutBorrow β f p) hΛ hto hwf hHL hAD hvalid
                  (by
                    have h := hallτ'
                    avl_simp at h
                    avl_simp_goal
                    exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩)
                  hcont (by
                    simp only [bcValueWork, BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec,
                      BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                    have := sizeOf_le_coe α
                    have := sizeOf_le_coe β
                    omega) hk
              have htyped : BC.Subtype D Δ.toBC Γ Α v₁.toBC (.mutBorrow β f p) := by
                rw [he₁]; exact .refl
              have hfirst : Subtype D Δ Γ Α (Λ ∪ v.loanSet) v₁ (.activatedResBorrow none p β f v₁) :=
                .activatedResBorrowRight rfl htyped
              have houter : BC.Subtype D Δ.toBC Γ Α
                  (.resBorrow none p β f) (.resBorrow α p β f) :=
                .resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)
              have hsecond : Subtype D Δ Γ Α ((Λ ∪ v.loanSet) ∪ v₁.loanSet)
                  (.activatedResBorrow none p β f v₁) (.activatedResBorrow α p β f v₁) :=
                .activatedResBorrow rfl rfl houter (.refl rfl) htyped
              have hstep := Subtype.transRule hs₁ (Subtype.transRule hfirst hsecond)
              have he₁' : v₁.toBC = .mutBorrow (BC.LftVar.ofOpt β) f p := by
                simpa only [BC.LftVar.monadLift_eq_ofOpt] using he₁
              refine ⟨_, hstep, by simp only [Value.toBC], (hwf.subtype hD hstep hHL), ?_,
                ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1), hl₁,
                  (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
                hcount₁, hrc₁,
                ⟨fun _ _ _ hle hl hΑ hv => hkept₁.1 hle hl hΑ hv, hkept₁.2.1, hkept₁.2.2.1,
                  Value.FoldFieldsKeptV.of_wrapSole rfl hkept₁.2.2.2.1,
                  hkept₁.2.2.2.2.1, Value.ViewKept.of_wrapArb he₁' hkept₁.2.2.2.2.2⟩⟩
              simp only [Value.liveTransportWork, he₁', ↓reduceIte, bcValueWork,
                BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec,
                BC.LftVar.monadLift_eq_ofOpt] at hwork₁ ⊢
              have := sizeOf_le_coe α
              have := sizeOf_le_coe β
              omega
          | resLoan hsource htarget hα hβ hp hc hf hwpR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                  obtain ⟨current', hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :=
                    ih.1 (by adt_le) hΛc rfl hwf.2.2.2.1 hHL hAD hvalid.2.2.2.2.1
                      (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1) (hc.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)) (by
                        simp only [Value.liveTransportWork, bcValueWork, ↓reduceIte,
                          BC.Ty.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simp only [Value.resTrueCount] at hk; omega)
                  have hseq := subtypeSequence.append_one hwf.2.2.2.2.2.2.1 hf.toSubtype
                  have hstep : Subtype D Δ Γ Α Λ
                      (.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
                      (.resLoan true ℓ α₀ α' p' current' true β₀ β' f₀ (ts ++ [f'])) :=
                    .resLoan rfl rfl hα hβ hp.toSubtype hs
                      (List.prefix_append _ _) hseq (by simp) (by simp) (by simp) (by simp)
                  refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_, ?_, ?_⟩
                  · simp only [Value.toBC, he', latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one, ↓reduceIte,
                      bcValueWork, BC.Ty.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork ⊢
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
                  · refine ⟨?_, ⟨fun _ _ _ hle hl _ hv hr => hkept.1.apply_inside hle hl (hv hr), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
                    simp only [Value.resTrueCount]
                    omega
              case activatedResLoan =>
                  intro a p₀ c₀ b f₀ inner hv he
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
                  have ht := BC.Subtype.trans hwf.2.2.2
                    (BC.SubtypeM.mutLoan rfl rfl hβ hf.toSubtype)
                  have htTF : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutLoan β' f') :=
                    ht.toTransFreeRec hD (hwf.2.2.1.weak hD).toBCWF (hwf.2.2.1.weak hD).toBC_closed
                      ((ht.closed_iff hD).mp (hwf.2.2.1.weak hD).toBC_closed)
                  obtain ⟨inner', hs₁, he₁, hw₁, hwork₁, hl₁, hcount₁, hrc₁, hkept₁⟩ :=
                    ih.1 (by adt_le) (v := inner) (τ' := .mutLoan β' f') hΛ rfl hwf.2.2.1 hHL hAD
                      hvalid.2.2.1
                      (by
                        have h := hallτ'
                        avl_simp at h
                        avl_simp_goal
                        exact ⟨h.2.1, h.2.2.2.2⟩)
                      htTF (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec,
                          BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        have := sizeOf_le_coe α'
                        have := sizeOf_le_coe β'
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  have hstep : Subtype D Δ Γ Α Λ
                      (.activatedResLoan a p c b f inner)
                      (.activatedResLoan α' p' c' β' f' inner') :=
                    .activatedResLoan rfl rfl hsubBC
                      (BC.LftDead.leDead hwf.1 hα) hs₁ (by rw [he₁]; exact .refl)
                  have he₁' : inner'.toBC = .mutLoan (BC.LftVar.ofOpt β') f' := by
                    simpa only [BC.LftVar.monadLift_eq_ofOpt] using he₁
                  refine ⟨_, hstep, by simp only [Value.toBC], (hwf.subtype hD hstep hHL), ?_,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hl₁,
                      (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2.2)⟩,
                    hcount₁, hrc₁,
                    ⟨fun _ _ _ hle hl hΑ hv => hkept₁.1 hle hl hΑ hv, hkept₁.2.1, hkept₁.2.2.1,
                      Value.FoldFieldsKeptV.of_sole rfl rfl hkept₁.2.2.2.1,
                      hkept₁.2.2.2.2.1, Value.ViewKept.of_arl he₁' hkept₁.2.2.2.2.2⟩⟩
                  simp only [Value.liveTransportWork, he₁', ↓reduceIte, bcValueWork,
                    BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork₁ ⊢
                  have := sizeOf_le_coe α'
                  omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resBorrowReserved | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | resBorrow hsource htarget hα hβ hp hf hwfR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    have htyped : BC.Subtype D Δ.toBC Γ Α
                        (Value.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f).toBC (.mutBorrow β' f' p') :=
                      BC.SubtypeM.trans (.resBorrowActivate (by simp only [Value.toBC]; rfl) rfl (by
                          decide)
                        hdeadSource) (.mutBorrow rfl rfl hβ hf.toSubtype hp.toSubtype)
                    have hstep : Subtype D Δ Γ Α Λ
                        (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
                        (.activatedResBorrow α' p' β' f' (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)) :=
                      .activatedResBorrowRight rfl htyped
                    refine ⟨_, hstep, by simp only [Value.toBC], (hwf.subtype hD hstep hHL), ?_,
                      ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hvalid, (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
                      fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                    simp only [Value.liveTransportWork, Value.toBC, reduceCtorEq, ↓reduceIte,
                      bcValueWork, BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec,
                      BC.LftVar.monadLift_eq_ofOpt]
                    have := sizeOf_le_coe α'
                    have := sizeOf_le_coe a
                    omega
                  · cases α' with
                    | none => exact (hdeadTarget (.emptyDead rfl)).elim
                    | some a' =>
                      have ha'Live : BC.LftLive Γ a' := by
                        by_contra hn
                        exact hdeadTarget (.dead rfl hn)
                      have hseq := subtypeSequence.append_one
                        hwf.2.2.2.2.1
                        (hp.toSubtype.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.2.1))
                      have hstep : Subtype D Δ Γ Α Λ
                          (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
                          (.resBorrow true ℓ α₀ a' p₀ (ts ++ [p']) β₀ β' fpin f') :=
                        .resBorrow rfl rfl hα hβ (List.prefix_append _ _) hseq hf.toSubtype
                          (by simp)
                      refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_,
                        fun Alpha hdead => by
                          have ha' : a' ∉ Alpha :=
                            fun hm => (hdead a' hm).not_live ha'Live
                          simp only [Value.hardCount, if_neg ha']
                          omega,
                        Nat.le_refl _, by folds_kept_trivial⟩
                      · simp only [Value.toBC, latestFuture_append_one,
                          BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
                      · simp only [Value.liveTransportWork, bcListWork_append_one,
                          bcValueWork, BC.Ty.resBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                        have := sizeOf_le_coe β'
                        have := sizeOf_coe_some a'
                        omega
                      · refine ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact BC.LftValid_some.mp h.1), hvalid.2.2.1,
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
                  have hpMB : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ b Α) p p' :=
                    hp.toSubtype
                  have ht := BC.Subtype.trans hwf.2.2
                    (BC.SubtypeM.mutBorrow rfl rfl hβ hf.toSubtype hpMB)
                  have htTF : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutBorrow β' f' p') :=
                    ht.toTransFreeRec hD (hwf.2.1.weak hD).toBCWF (hwf.2.1.weak hD).toBC_closed
                      ((ht.closed_iff hD).mp (hwf.2.1.weak hD).toBC_closed)
                  obtain ⟨inner', hs₁, he₁, hw₁, hwork₁, hl₁, hcount₁, hrc₁, hkept₁⟩ :=
                    ih.1 (by adt_le) (v := inner) (τ' := .mutBorrow β' f' p') hΛ rfl hwf.2.1 hHL hAD
                      hvalid.2.2.1
                      (by
                        have h := hallτ'
                        avl_simp at h
                        avl_simp_goal
                        exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩)
                      htTF (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec,
                          BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        have := sizeOf_le_coe α'
                        have := sizeOf_le_coe β'
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  have hstep : Subtype D Δ Γ Α Λ
                      (.activatedResBorrow a p b f inner)
                      (.activatedResBorrow α' p' β' f' inner') :=
                    .activatedResBorrow rfl rfl hsubBC hs₁ (by rw [he₁]; exact .refl)
                  have he₁' : inner'.toBC = .mutBorrow (BC.LftVar.ofOpt β') f' p' := by
                    simpa only [BC.LftVar.monadLift_eq_ofOpt] using he₁
                  refine ⟨_, hstep, by simp only [Value.toBC], (hwf.subtype hD hstep hHL), ?_,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hl₁, (by have h := hallτ'; avl_simp at h; exact h.2.2.1), (by have h := hallτ'; avl_simp at h; exact h.2.2.2)⟩,
                    hcount₁, hrc₁,
                    ⟨fun _ _ _ hle hl hΑ hv => hkept₁.1 hle hl hΑ hv, hkept₁.2.1, hkept₁.2.2.1,
                      Value.FoldFieldsKeptV.of_sole rfl rfl hkept₁.2.2.2.1,
                      hkept₁.2.2.2.2.1, Value.ViewKept.of_arb he₁' hkept₁.2.2.2.2.2⟩⟩
                  simp only [Value.liveTransportWork, he₁', ↓reduceIte, bcValueWork,
                    BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork₁ ⊢
                  have := sizeOf_le_coe α'
                  omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resLoanReserved | activatedResLoan
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | resLoanLeft hsource hpc hcf hcs hce hforget hcont hwpR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              rename_i α β p c f e
              have hcurrent : BC.Subtype D Δ.toBC Γ ∅ e p ∧
                  BC.Forgettable D Δ.toBC Γ ∅ true e := by
                have hwc : c.WellFormed D Δ.toBC := by
                  have hw := hwf.toBC.toWF hwf.toBC_closed
                  rw [hto] at hw
                  exact (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
                exact hforget.mutBorrow_inv (β := none) hD (BC.Ty.WellFormed.mutBorrow_iff.mpr
                  ⟨hpc.trans hce, hwpR, hcs.wf_fwd hD hwc, trivial⟩)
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                  have hwc : BC.Ty.WellFormedL D Δ.toBC current.toBC :=
                    hwf.2.2.2.1.toBC
                  /- Relax the content to a *valid* erasure `e₀` of itself (GL), then
                     transport `current` there; this consumes the pending reservation,
                     so the outer measure decreases however large `e₀` is. -/
                  have hcc : current.toBC.Closed := (hwf.2.2.2.1.weak hD).toBC_closed
                  obtain ⟨e₀, hce₀, he₀e, hvalid₀⟩ :=
                    _root_.BorrowCheck.BC.Subtype.guidedErase hD (hwf.2.2.2.1.weak hD).toBCWF hcs
                  have hwe₀ : BC.Ty.WellFormedL D Δ.toBC e₀ :=
                    (BC.Subtype.wellFormedL_compat hD hce₀ hcc).1.mp hwc
                  have hce₀c : e₀.Closed := (hce₀.closed_iff hD).mp hcc
                  have he₀p : BC.Subtype D Δ.toBC Γ ∅ e₀ p := BC.Subtype.trans he₀e hcurrent.1
                  have hfe₀ : BC.Forgettable D Δ.toBC Γ ∅ true e₀ :=
                    BC.Subtype.forgettable_leftRecCS he₀e hcurrent.2
                  have hΛc : current.loanSet ⊆ insert ℓ Λ := by
                    intro l hl
                    exact Finset.mem_insert_of_mem (hΛ (by
                      simpa only [Value.loanSet, Value.loans, List.toFinset_cons,
                        List.toFinset_append, Finset.mem_insert, Finset.mem_union]
                        using Or.inr hl))
                  have hkc : current.resTrueCount < k := by
                    simp only [Value.resTrueCount, ↓reduceIte] at hk
                    omega
                  obtain ⟨current', hs, he', hw', -, hl', hcount, hrc, hkept⟩ :=
                    (ihk _ hkc _ (current.liveTransportWork + bcValueWork e₀ + 1)).1 (Nat.le_refl _)
                      (Λ := insert ℓ Λ) hΛc rfl hwf.2.2.2.1 hHL hAD hvalid.2.2.2.2.1
                      (hvalid₀ Γ' (toBC_allLiveH (hwf.2.2.2.1.weak hD) hvalid.2.2.2.2.1 rfl))
                      ((hce₀.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)).toTransFreeRec
                        hD (hwf.2.2.2.1.weak hD).toBCWF hcc hce₀c)
                      (Nat.lt_succ_self _) (Nat.le_refl _)
                  have hfc : Forgettable D Δ Γ ∅ true current' :=
                    (transportForgettableBackward hD hw' (Value.AllValidLifetimesH.toValid hl hl') he'
                      (hfe₀.change_alpha_inside)
                      (fun η hη => hHL η (hs.hidden_subset η hη))
                      (hs.anchorsDead hAD)).change_alpha_inside
                  have hfirst : Subtype D Δ Γ Α Λ
                      (.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
                      (.resLoan false ℓ α₀ none p current' true β₀ b f₀ ts) :=
                    .resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl)
                      hs ⟨[], by simp⟩ hwf.2.2.2.2.2.2.1
                      (fun _ => (.emptyDead rfl)) (fun _ => hfc) (fun _ => he' ▸ he₀p) (by simp)
                  have hl : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                      ts).AllValidLifetimesH Γ' Γh :=
                    ⟨hvalid.1, Or.inl rfl, hvalid.2.2.1, hvalid.2.2.2.1, hl', hvalid.2.2.2.2.2⟩
                  have hkf : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                      ts).resTrueCount < k := by
                    simp only [Value.resTrueCount, ↓reduceIte, Bool.false_eq_true] at hk ⊢
                    omega
                  obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hkept₂⟩ :=
                    (ihk _ hkf _ ((Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
                        ts).liveTransportWork + bcValueWork τ' + 1)).1 (Nat.le_refl _)
                      (v := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
                      (Λ := Λ ∪ _) Finset.subset_union_right (by simp only [Value.toBC])
                      ((hwf.subtype hD hfirst hHL)) (fun η hη => hHL η (hfirst.hidden_subset η hη)) (hfirst.anchorsDead hAD) hl hallτ' hcont (Nat.lt_succ_self _)
                      (Nat.le_refl _)
                  have hstep := Subtype.trans hfirst hs₂
                    (Finset.union_subset Finset.subset_union_left
                      (Finset.Subset.trans hΛ Finset.subset_union_left))
                  refine ⟨out, hstep, he₂, hw₂, ?_, hl₂, ?_, ?_⟩
                  · simp only [Value.liveTransportWork, ↓reduceIte, Bool.false_eq_true,
                      Option.none.sizeOf_spec] at hwork₂ ⊢
                    omega
                  · intro Alpha hdead
                    have hh := hcount₂ Alpha hdead
                    have hc := hcount Alpha hdead
                    simp only [Value.hardCount] at hh ⊢
                    omega
                  · refine ⟨?_, (Value.FoldsKept.of_target (v' := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
                      fun _ _ _ h => by cases h).trans hkept₂.1, fun r hr => hkept₂.2.1 r
                        (List.mem_append_right _ (hkept.2.1 r (by simpa [Value.resFalseLoans] using hr))),
                      Value.ACKept.trans (v₀ := .resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
                        (v₁ := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
                        (fun hd => ⟨(hkept.2.2.1 hd).1,
                          fun hc => ⟨(hkept.2.2.1 hc.1).1, (hkept.2.2.1 hd).2 hc.2⟩⟩) hkept₂.2.2.1,
                      (Value.FoldFieldsKeptV.of_sole rfl rfl hkept.2.2.2.1).trans hkept₂.2.2.2.1,
                      Value.FFKept.trans (v₁ := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
                        hkept.2.2.2.2.1 hkept₂.2.2.2.2.1,
                      (Value.ViewKept.of_resFalse (r := ℓ) (fun _ _ _ _ _ _ he => by cases he) rfl).trans
                        (fun hvl => (hfirst.pinOriginW (fun _ => False) hvl).1)
                        hkept₂.2.2.2.2.2⟩
                    simp only [Value.resTrueCount, ↓reduceIte, Bool.false_eq_true] at hrc₂ ⊢
                    omega
              case activatedResLoan =>
                  intro a p₀ c₀ b f₀ inner hv he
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
                  obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :
                      ∃ middle, Subtype D Δ Γ Α Λ inner middle ∧
                        middle.toBC = .mutLoan b f ∧
                        middle.WellFormed D Δ Γ Α true ∧
                        middle.liveTransportWork < (Value.activatedResLoan a p c b f inner).liveTransportWork ∧
                        middle.AllValidLifetimesH Γ' Γh ∧
                        (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          middle.hardCount Alpha ≤ inner.hardCount Alpha) ∧
                        middle.resTrueCount ≤ inner.resTrueCount ∧
                        inner.TransportKeptF D Δ Γ Α middle := by
                    by_cases hteq : inner.toBC = .mutLoan (BC.LftVar.ofOpt b) f
                    · refine ⟨inner, .refl rfl, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hteq,
                        hwf.2.2.1, ?_, hvalid.2.2.1, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                        by folds_kept_trivial⟩
                      simp only [Value.liveTransportWork, hteq, ↓reduceIte]
                      omega
                    · have htyped : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutLoan b f) :=
                        hwf.2.2.2.toTransFreeRec hD (hwf.2.2.1.weak hD).toBCWF (hwf.2.2.1.weak hD).toBC_closed
                          ((hwf.2.2.2.closed_iff hD).mp (hwf.2.2.1.weak hD).toBC_closed)
                      obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :=
                        ih.1 (by adt_le) (v := inner) (τ' := .mutLoan b f) hΛ rfl hwf.2.2.1 hHL hAD hvalid.2.2.1
                          (by avl_simp_goal; exact ⟨(by have h := hallτ; avl_simp at h; exact h.2.1), (by have h := hallτ; avl_simp at h; exact h.2.2.2.2)⟩) htyped (by
                            simp only [Value.liveTransportWork, hteq, ↓reduceIte] at hsize
                            omega) (by simpa only [Value.resTrueCount] using hk)
                      refine ⟨middle, hs, he', hw', ?_, hl', hcount, hrc, hkept⟩
                      simp only [Value.liveTransportWork, hteq, ↓reduceIte]
                      omega
                  have hce₀ : BC.Subtype D Δ.toBC Γ ∅ c e :=
                    hcs.retarget_alpha (alphaRetarget_filterLe_dead hwf.1)
                  have hcLCv : c.Closed := by
                    have h := (hwf.weak hD).toBC_closed
                    simp only [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn] at h
                    exact h.2.2.1
                  have hforgetα : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow a p c) :=
                    .mutBorrow rfl
                      (by
                        simpa only [BC.LftCtx.kill_eq_of_dead hwf.1] using
                          BC.Subtype.trans hce₀ hcurrent.1)
                      (BC.Subtype.forgettable_leftRecCS hce₀ hcurrent.2).change_alpha_inside
                  have hfirst : Subtype D Δ Γ Α Λ
                      (.activatedResLoan a p c b f inner) middle :=
                    .activatedResLoanLeft rfl hforgetα hwf.1 hs he'
                  have hrc₀ : middle.resTrueCount ≤ k := by
                    simp only [Value.resTrueCount] at hk
                    omega
                  obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hkept₂⟩ :=
                    ih.1 (by adt_le) (Λ := Λ ∪ middle.loanSet) Finset.subset_union_right
                      he' hw' (fun η hη => hHL η (hfirst.hidden_subset η hη)) (hfirst.anchorsDead hAD) hl' hallτ' hcont (by
                        omega) hrc₀
                  have hstep := Subtype.trans hfirst hs₂
                    (Finset.union_subset Finset.subset_union_left
                      (Finset.Subset.trans hΛ Finset.subset_union_left))
                  refine ⟨out, hstep, he₂, hw₂, ?_, hl₂,
                    fun Alpha hdead => Nat.le_trans (hcount₂ Alpha hdead) (hcount Alpha hdead),
                    ?_⟩
                  · omega
                  · refine ⟨?_, Value.TransportKeptF.trans (v₁ := middle)
                      (fun hvl => (hfirst.pinOriginW (fun _ => False) hvl).1)
                      ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr, by ac_kept, by ffk_kept, by fff_kept⟩ hkept₂⟩
                    simp only [Value.resTrueCount]
                    omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resBorrowReserved | activatedResBorrow
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | resBorrowLeft hsource hdead hcont =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                  have hfirst : Subtype D Δ Γ Α Λ
                      (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
                      (.resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f) :=
                    .resBorrow rfl rfl (.refl) (.refl) (List.prefix_refl _)
                      hwf.2.2.2.2.1 (.refl) (fun _ => hdead)
                  have hsmall : (Value.resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f).liveTransportWork <
                      (Value.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f).liveTransportWork := by
                    simp only [Value.liveTransportWork, Bool.false_eq_true, ↓reduceIte]
                    omega
                  obtain ⟨out, hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :=
                    ih.1 (by adt_le) (v := .resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f)
                      hΛ (by simp only [Value.toBC]) ((hwf.subtype hD hfirst hHL))
                      hHL hAD hvalid hallτ' hcont (by omega) (by simp only [Value.resTrueCount]; omega)
                  refine ⟨out, Subtype.trans hfirst hs
                    (Finset.union_subset (Finset.Subset.refl Λ) hΛ),
                    he', hw', by omega, hl', ?_, by simpa only [Value.resTrueCount] using hrc,
                    ⟨fun _ _ _ hle hl hΑ _ => hkept.1 hle hl hΑ trivial, by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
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
                  obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :
                      ∃ middle, Subtype D Δ Γ Α Λ inner middle ∧
                        middle.toBC = .mutBorrow b f p ∧
                        middle.WellFormed D Δ Γ Α true ∧
                        middle.liveTransportWork < (Value.activatedResBorrow a p b f inner).liveTransportWork ∧
                        middle.AllValidLifetimesH Γ' Γh ∧
                        (∀ Alpha : Finset Lifetime, (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          middle.hardCount Alpha ≤ inner.hardCount Alpha) ∧
                        middle.resTrueCount ≤ inner.resTrueCount ∧
                        inner.TransportKeptF D Δ Γ Α middle := by
                    by_cases hteq : inner.toBC = .mutBorrow (BC.LftVar.ofOpt b) f p
                    · refine ⟨inner, .refl rfl, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hteq,
                        hwf.2.1, ?_, hvalid.2.2.1, fun _ _ => Nat.le_refl _, Nat.le_refl _,
                        by folds_kept_trivial⟩
                      simp only [Value.liveTransportWork, hteq, ↓reduceIte]
                      omega
                    · have htyped : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutBorrow b f p) :=
                        hwf.2.2.toTransFreeRec hD (hwf.2.1.weak hD).toBCWF (hwf.2.1.weak hD).toBC_closed
                          ((hwf.2.2.closed_iff hD).mp (hwf.2.1.weak hD).toBC_closed)
                      obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hkept⟩ :=
                        ih.1 (by adt_le) (v := inner) (τ' := .mutBorrow b f p) hΛ rfl hwf.2.1 hHL hAD hvalid.2.2.1
                          (by avl_simp_goal; exact ⟨(by have h := hallτ; avl_simp at h; exact h.2.1), (by have h := hallτ; avl_simp at h; exact h.2.2.2), (by have h := hallτ; avl_simp at h; exact h.2.2.1)⟩) htyped (by
                            simp only [Value.liveTransportWork, hteq, ↓reduceIte] at hsize
                            omega) (by simpa only [Value.resTrueCount] using hk)
                      refine ⟨middle, hs, he', hw', ?_, hl', hcount, hrc, hkept⟩
                      simp only [Value.liveTransportWork, hteq, ↓reduceIte]
                      omega
                  have hfirst : Subtype D Δ Γ Α Λ
                      (.activatedResBorrow a p b f inner) middle :=
                    .activatedResBorrowLeft rfl hdead hs he'
                  have hrc₀ : middle.resTrueCount ≤ k := by
                    simp only [Value.resTrueCount] at hk
                    omega
                  obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hkept₂⟩ :=
                    ih.1 (by adt_le) (Λ := Λ ∪ middle.loanSet) Finset.subset_union_right
                      he' hw' (fun η hη => hHL η (hfirst.hidden_subset η hη)) (hfirst.anchorsDead hAD) hl' hallτ' hcont (by
                        omega) hrc₀
                  have hstep := Subtype.trans hfirst hs₂
                    (Finset.union_subset Finset.subset_union_left
                      (Finset.Subset.trans hΛ Finset.subset_union_left))
                  refine ⟨out, hstep, he₂, hw₂, ?_, hl₂,
                    fun Alpha hdead => Nat.le_trans (hcount₂ Alpha hdead) (hcount Alpha hdead),
                    ?_⟩
                  · omega
                  · refine ⟨?_, Value.TransportKeptF.trans (v₁ := middle)
                      (fun hvl => (hfirst.pinOriginW (fun _ => False) hvl).1)
                      ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr, by ac_kept, by ffk_kept, by fff_kept⟩ hkept₂⟩
                    simp only [Value.resTrueCount]
                    omega
              case mutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideMutLoanStep he (hwf.2.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  obtain ⟨hs, he', hw', hl'⟩ :=
                    hideCyclicMutLoanStep he (hwf.1 rfl) hwf hvalid hwfτ'C hallτ' hsubBC
                  refine ⟨_, hs, he', hw', ?_, hl', fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv he
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case shrLoanHidden =>
                  intros
                  rename_i hv he ht
                  exact hiddenShrLoan hv he ht
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants                  | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
                  | deadShrBorrow | resLoanVisible | resLoanReserved | activatedResLoan
                  | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
                  intros
                  simp only [reduceCtorEq] at *
          | bot hsource htarget hforget hcompat hwbR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              subst htarget
              have hforgetV : Forgettable D Δ Γ Α false v :=
                transportForgettableBackward hD hwf (Value.AllValidLifetimesH.toValid hl hvalid)
                  hto hforget hHL hAD
              have hwfb := BC.Ty.WellFormed.bot_iff.mp hwfτ'C
              exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl)
                hforgetV (by simpa only [CompatType, hto] using BC.Compat.symm hcompat),
                (by simp only [Value.toBC]), ⟨hforgetV,
                  (by simpa only [CompatType, hto] using BC.Compat.symm hcompat), hwf, hwfb⟩,
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.bot.sizeOf_spec]
                  omega, hvalid,
                fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
          | @mutBorrowDeadRight _ _ _ _ α τ_p τ_c htarget hdead hforget hpc hcompat =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              /- Subtype-MutableBorrow-Dead-Right: keep the whole source value as
                 the retained value of a fresh dead mutable borrow. -/
              subst htarget
              have hforgetV : Forgettable D Δ Γ Α false v := hforgetOf hforget
              have hct : CompatType D v (.mutBorrow α τ_p τ_c) := by
                simpa only [CompatType, hto] using hcompat
              have hwfb := BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ'C
              have hall := hallτ'
              avl_simp at hall
              exact ⟨.deadMutBorrow _ _ _ _ _ (some v),
                .mutBorrowDeadRight rfl hdead (.refl rfl) hforgetV hpc hct,
                (by simp only [Value.toBC]),
                ⟨hpc, hdead, hwfb.2.1, hwfb.2.2.1, .refl, .refl, hwfb.2.2.1,
                  hforgetV, hct, hwf⟩,
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe α
                  omega,
                ⟨hall.1, hall.2.1, hall.2.1, hall.2.2, hall.2.2, hvalid⟩,
                fun _ _ => by simp only [Value.hardCount, le_refl],
                Nat.le_refl _, by folds_kept_trivial⟩
          | @shrBorrowDeadRight _ _ _ _ α τ_b htarget hdead hforget hcompat =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              /- Subtype-SharedBorrow-Dead-Right: keep the whole source value as
                 the retained value of a fresh dead shared borrow. -/
              subst htarget
              have hforgetV : Forgettable D Δ Γ Α false v := hforgetOf hforget
              have hct : CompatType D v (.shrBorrow α τ_b) := by
                simpa only [CompatType, hto] using hcompat
              have hwfb := BC.Ty.WellFormed.shrBorrow_iff.mp hwfτ'C
              have hall := hallτ'
              avl_simp at hall
              exact ⟨.deadShrBorrow _ _ _ (some v),
                .shrBorrowDeadRight rfl hdead (.refl rfl) hforgetV hct,
                (by simp only [Value.toBC]),
                ⟨hdead, hwfb.1, .refl, hwfb.1, hforgetV, hct, hwf⟩,
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.shrBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe α
                  omega,
                ⟨hall.1, hall.2, hall.2, hvalid⟩,
                fun _ _ => by simp only [Value.hardCount, le_refl],
                Nat.le_refl _, by folds_kept_trivial⟩
          | mutLoanRightForget hsource htarget hinner hforget =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              subst htarget
              rename_i α τ_inner
              rcases α with _ | α
              · obtain ⟨v', hsubV, hto', hwf', hwork',
                    hvalid', hclean', hrc', hkept'⟩ :=
                  ih.1 (by adt_le) hΛ hto hwf hHL hAD hvalid (by have h := hallτ'; avl_simp at h; exact h.2)
                    hinner (by
                      simp only [bcValueWork,
                        BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                      omega) hk
                exact ⟨.fakeMutLoan none v',
                  .fakeMutLoanRight rfl rfl hsubV,
                  (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none,
                      hto']), hwf',
                  by
                    simp only [Option.none.sizeOf_spec, Value.liveTransportWork, bcValueWork,
                      BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                    omega, ⟨Or.inl rfl, hvalid'⟩,
                  fun Alpha hdead =>
                    hclean' Alpha hdead,
                  by simpa only [Value.resTrueCount] using hrc', by folds_kept_via hkept'⟩
              · by_cases hlv : BC.LftLive Γ α
                · have hforgetV : Forgettable D Δ Γ Α true v :=
                    transportForgettableBackward hD hwf
                      (Value.AllValidLifetimesH.toValid hl hvalid) hto hforget hHL hAD
                  exact ⟨.virtualMutLoan α α v _ [],
                    .virtualMutLoanRight rfl rfl hlv
                      (.refl rfl)
                      hforgetV (hto.symm ▸ hinner.toSubtype) trivial,
                    (by simp only [Value.toBC, latestFuture]; rfl),
                    ⟨hwf, BC.LftLe.refl,
                      (by simpa only [HasType, hto] using hinner.toSubtype), trivial,
                      hforgetV.change_alpha_inside,
                      (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1,
                      by simp⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        bcListWork, List.length_nil,
                        BC.Ty.mutLoan.sizeOf_spec,
                        Option.some.sizeOf_spec, BC.LftVar.free.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
                      omega,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
                        (by have h := hallτ'; avl_simp at h; exact h.1),
                      hvalid, (by have h := hallτ'; avl_simp at h; exact h.2), by simp⟩,
                    fun Alpha hdead => by
                      have hαnot : α ∉ Alpha := fun hα =>
                        (hdead α hα).not_live hlv
                      simp [Value.hardCount, hαnot],
                    Nat.le_of_eq (by simp only [Value.resTrueCount]), by folds_kept_trivial⟩
                · have hdead : BC.LftDead Γ (some α) := .dead rfl hlv
                  have hinner' :=
                    hinner.mono (BC.Ctx.Le.kill_dead_reverse hdead)
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) hΛ hto hwf hHL hAD hvalid (by have h := hallτ'; avl_simp at h; exact h.2)
                      hinner' (by
                        simp only [bcValueWork,
                          BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) hk
                  exact ⟨.fakeMutLoan (some α) v',
                    .fakeMutLoanRight rfl rfl hsubV,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                        hto']), hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.mutLoan.sizeOf_spec, Option.some.sizeOf_spec,
                        BC.LftVar.free.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] at hwork' ⊢
                      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simpa only [Value.resTrueCount] using hrc', by folds_kept_via hkept'⟩
          | mutLoanRight hsource htarget hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              subst htarget
              rename_i α τ_inner
              obtain ⟨v', hsubV, hto', hwf', hwork',
                  hvalid', hclean', hrc', hkept'⟩ :=
                ih.1 (by adt_le) hΛ hto hwf hHL hAD hvalid (by have h := hallτ'; avl_simp at h; exact h.2) hinner
                  (by
                    simp only [bcValueWork,
                      BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                    omega) hk
              exact ⟨.fakeMutLoan α v',
                .fakeMutLoanRight rfl rfl hsubV,
                (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                  have := sizeOf_le_coe α
                  omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                fun Alpha hdead =>
                  hclean' Alpha hdead,
                by simpa only [Value.resTrueCount] using hrc', by folds_kept_via hkept'⟩
          | shrLoanRight hsource htarget hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              subst htarget
              rename_i α τ_inner
              obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
              obtain ⟨v', hsubV, hto', hwf', hwork',
                  hvalid', hclean', hrc', hkept'⟩ :=
                ih.1 (by adt_le) (Finset.Subset.trans hΛ
                    (Finset.subset_insert ℓ Λ)) hto
                  (hwf.mono_alpha (Finset.subset_insert _ _)) hHL hAD hvalid (by have h := hallτ'; avl_simp at h; exact h.2)
                  hinner (by
                    simp only [bcValueWork,
                      BC.Ty.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                    omega) hk
              exact ⟨.shrLoan true ℓ _ v',
                .shrLoanRight rfl rfl hfresh
                  (fun hmem => hfresh (hΛ hmem)) (by simp) hsubV,
                (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp, hwf'⟩,
                by
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                  have := sizeOf_le_coe α
                  omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                fun Alpha hdead =>
                  hclean' Alpha hdead,
                by simpa only [Value.resTrueCount] using hrc',
                ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl (BC.LftSet.cover_ite_insert (vis := true) hΑ)
                  (hv.mono_alpha (Finset.subset_insert _ _) fun η hη => hl η (hHL η hη)), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
          | mutBorrow hsource htarget hα hpromise hcurrent hwpR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              subst htarget
              rename_i α β τ_p τ'_p τ_c τ'_c
              have hwfP : BC.Ty.WellFormedL D Δ.toBC τ_p :=
                (BC.Ty.WellFormedL.mutBorrow_iff.mp hwfτ).2.1
              have hwfC : BC.Ty.WellFormedL D Δ.toBC τ_c :=
                (BC.Ty.WellFormedL.mutBorrow_iff.mp hwfτ).2.2
              have hwfP' : BC.Ty.WellFormedL D Δ.toBC τ'_p :=
                (BC.Ty.WellFormedL.mutBorrow_iff.mp hwfτ').2.1
              have hwfC' : BC.Ty.WellFormedL D Δ.toBC τ'_c :=
                (BC.Ty.WellFormedL.mutBorrow_iff.mp hwfτ').2.2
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
                    materializeReservedBorrowMutable hD hwf hHL hvalid
                      (hwf.2.2.2.1 rfl) hα
                      (hcurrent.toSubtype.retarget_alpha
                        (BC.AlphaRetarget.filterLe_le hwf.2.1))
                      hpromise.toSubtype hallτ'
                  refine ⟨_, hstep, he', hw', ?_, hv', fun Alpha _ => (hcount Alpha).le,
                    by simp only [Value.resTrueCount, Nat.zero_le], by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one,
                    bcValueWork, BC.Ty.mutBorrow.sizeOf_spec, Bool.false_eq_true, ↓reduceIte, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe β
                  omega
              case resLoanHidden =>
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                  have hsubP : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p :=
                    hpromise.toSubtype
                  have hsubC : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c :=
                    (hcurrent.retarget_alpha (alphaRetarget_filterLe_dead hwf.2.1)).toSubtype
                  refine ⟨.cyclicMutBorrow _ _ β _ τ'_p _ τ'_c _,
                    .cyclicMutBorrow rfl rfl hα hsubP hsubC, (by simp only [Value.toBC,
                        BC.LftVar.monadLift_eq_ofOpt]),
                    (hwf.subtype hD (Subtype.cyclicMutBorrow (Λ := Λ) rfl rfl hα hsubP hsubC) hHL), ?_,
                    ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1, hvalid.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.1),
                        hvalid.2.2.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.2),
                      hvalid.2.2.2.2.2.2⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                  have := sizeOf_le_coe β
                  omega
              case pinnedMutBorrow =>
                  intros
                  rename_i hv htype
                  /- A pinned mutable borrow carries its own dead current view, so BC's
                     `Subtype-MutableBorrow` step is mirrored in place by
                     `Subtype-PinnedMutableBorrow`, as for a cyclic mutable borrow. -/
                  injection htype with hαeq hpeq hceq
                  simp only [BC.LftVar.monadLift_inj] at hαeq
                  rw [eq_comm] at hαeq
                  subst hαeq
                  subst hpeq
                  subst hceq
                  subst hv
                  have hsubP : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p :=
                    hpromise.toSubtype
                  have hsubC : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c :=
                    (hcurrent.retarget_alpha
                      (alphaRetarget_filterLe_dead hwf.2.2.2.2.2.2)).toSubtype
                  refine ⟨.pinnedMutBorrow _ _ β _ τ'_p τ'_c _,
                    .pinnedMutBorrow rfl rfl hα hsubP hsubC, (by simp only [Value.toBC,
                        BC.LftVar.monadLift_eq_ofOpt]),
                    (hwf.subtype hD (Subtype.pinnedMutBorrow (Λ := Λ) rfl rfl hα hsubP hsubC) hHL),
                    ?_,
                    ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1,
                      (by have h := hallτ'; avl_simp at h; exact h.2.1),
                      (by have h := hallτ'; avl_simp at h; exact h.2.2),
                      hvalid.2.2.2.2.2⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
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
                  have hcur0 : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ (some β₀) Α)
                      (latestFuture τ_base τs) τ'_c :=
                    (hcurrent.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)).toSubtype
                  have hseq := subtypeSequence.append_one hwf.2.2.2.2.1 hcur0
                  have hstep : Subtype D Δ Γ Α Λ
                      (.cyclicResBorrow ℓ Α_c β₀ γ τ_fpin τ_p τ_base τs)
                      (.cyclicResBorrow ℓ Α_c β₀ β τ_fpin τ'_p τ_base (τs ++ [τ'_c])) :=
                    .cyclicResBorrow rfl rfl hα (List.prefix_append _ _)
                      hpromise.toSubtype hseq
                  refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_,
                    ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1, hvalid.2.2.2.1,
                        (by have h := hallτ'; avl_simp at h; exact h.2.1),
                      hvalid.2.2.2.2.2.1, ?_⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  · simp only [Value.toBC, latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one,
                      bcValueWork, BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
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
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf.2.2.2.1 hHL hAD hvalid.2.2.2.2 (by have h := hallτ'; avl_simp at h; exact h.2.2)
                      (hcurrent.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)) (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  have hcompat : BC.Compat D τ_c τ_p :=
                    htoInner ▸ hwf.2.1
                  have hcompat' : BC.Compat D τ'_c τ'_p :=
                    BC.Compat.trans
                      (BC.Compat.symm (hcurrent.toSubtype.toCompatRec hD hwfC))
                      (BC.Compat.trans hcompat
                        (BC.Compat.symm
                          (hpromise.toSubtype.toCompatRec hD hwfP')))
                  exact ⟨.mutBorrow ℓ α₀ β τ_p_0 τ'_p v',
                    .mutBorrow rfl rfl hα hpromise.toSubtype hsubV,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']),
                    ⟨BC.LftLe.trans hα hwf.1,
                      (by simpa only [CompatType, hto'] using hcompat'),
                      hpromise.toSubtype.trans hwf.2.2.1, hwf', (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ'C).2.1⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                      have := sizeOf_le_coe β
                      omega,
                    ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.2.1, (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid'⟩,
                    fun Alpha hdead => by
                      have h := hclean' Alpha hdead
                      simp only [Value.hardCount]
                      omega,
                    by simpa only [Value.resTrueCount] using hrc',
                    ⟨fun _ _ _ hle hl _ hv => hkept'.1.apply_inside hle hl hv, by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
              case deadMutBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  rename_i α₁ τ_p_0 τ_p τ_c_0 τ_c v?
                  have hcurrent :=
                    hcurrent.retarget_alpha
                      (alphaRetarget_filterLe_dead (Value.WellFormed.deadMutBorrow_iff.mp hwf).2.1)
                  cases v? with
                  | none =>
                      exact ⟨.deadMutBorrow β _ τ'_p _ τ'_c none,
                        .deadMutBorrow rfl rfl hα hpromise.toSubtype hcurrent.toSubtype,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                        hwf.subtype hD (Subtype.deadMutBorrow (Λ := Λ) rfl rfl hα
                          hpromise.toSubtype hcurrent.toSubtype) hHL,
                        by
                          simp only [Value.liveTransportWork, bcValueWork,
                            BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                          have := sizeOf_le_coe β
                          omega,
                        ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid.2.2.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2.2)⟩,
                        fun _ _ => Nat.zero_le _,
                        by simp only [Value.resTrueCount, Nat.zero_le], by folds_kept_trivial⟩
                  | some w =>
                      exact ⟨.deadMutBorrow β _ τ'_p _ τ'_c (some w),
                        .deadMutBorrow rfl rfl hα hpromise.toSubtype hcurrent.toSubtype,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                        hwf.subtype hD (Subtype.deadMutBorrow (Λ := Λ) rfl rfl hα
                          hpromise.toSubtype hcurrent.toSubtype) hHL,
                        by
                          simp only [Value.liveTransportWork, bcValueWork,
                            BC.Ty.mutBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                          have := sizeOf_le_coe β
                          omega,
                        ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2.1), hvalid.2.2.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2.2), hvalid.2.2.2.2.2⟩,
                        fun _ _ => by simp only [Value.hardCount, le_refl],
                        Nat.le_refl _, by folds_kept_trivial⟩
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
              case variants =>
                  intros
                  rename_i hv htype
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | shrBorrow hsource htarget hα hshared =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              have hwfI : BC.Ty.WellFormedL D Δ.toBC τ_inner :=
                BC.Ty.WellFormedL.shrBorrow_iff.mp hwfτ
              have hwfI' : BC.Ty.WellFormedL D Δ.toBC τ'_inner :=
                BC.Ty.WellFormedL.shrBorrow_iff.mp hwfτ'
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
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
                    .shrBorrow rfl rfl hα hshared,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                    ⟨BC.LftLe.trans hα hwf.1,
                      BC.SubtypeM.trans hwf.2.1 hshared,
                      hwf.2.2.1, (BC.Ty.WellFormed.shrBorrow_iff.mp hwfτ'C).1⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.shrBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      have := sizeOf_le_coe β
                      omega,
                    ⟨hvalid.1, hvalid.2.1, (by have h := hallτ'; avl_simp at h; exact h.1), (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
              case deadShrBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_lft
                  rename_i α₁ τ₀ τ_b v?
                  cases v? with
                  | none =>
                      exact ⟨.deadShrBorrow β _ τ'_inner none, .deadShrBorrow rfl rfl hα hshared,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                        hwf.subtype hD (Subtype.deadShrBorrow (Λ := Λ) rfl rfl hα hshared) hHL,
                        by
                          simp only [Value.liveTransportWork, bcValueWork,
                            BC.Ty.shrBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                          have := sizeOf_le_coe β
                          omega,
                        ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2)⟩,
                        fun _ _ => Nat.zero_le _,
                        by simp only [Value.resTrueCount, le_refl], by folds_kept_trivial⟩
                  | some w =>
                      exact ⟨.deadShrBorrow β _ τ'_inner (some w), .deadShrBorrow rfl rfl hα hshared,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
                        hwf.subtype hD (Subtype.deadShrBorrow (Λ := Λ) rfl rfl hα hshared) hHL,
                        by
                          simp only [Value.liveTransportWork, bcValueWork,
                            BC.Ty.shrBorrow.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                          have := sizeOf_le_coe β
                          omega,
                        ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid.2.1,
                          (by have h := hallτ'; avl_simp at h; exact h.2), hvalid.2.2.2⟩,
                        fun _ _ => by simp only [Value.hardCount, le_refl],
                        by simp only [Value.resTrueCount, le_refl], by folds_kept_trivial⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants | deadMutBorrow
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | mutLoan hsource htarget hα hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                  by_cases hβlive : BC.LftValid Γ β
                  · have hseq :=
                      subtypeSequence.append_one hwf.2.2.1 hinner.toSubtype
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
                            exact (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
                      by
                        simp only [Value.liveTransportWork, bcValueWork,
                          bcListWork_append_one,
                          BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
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
                                  (hdead β hβ) (BC.LftValid_some.mp hβlive))
                        simp [Value.hardCount, hβnot],
                      by simp only [Value.resTrueCount, le_refl], by folds_kept_trivial⟩
                  · /- The target lifetime is dead, hence so is the loan's own:
                       hide the loan and rewrap it as a fake mutable loan at
                       `β`, which reproduces the BC image `⌊β mut τ'⌋`. -/
                    have hdeadβ : BC.LftDead Γ β := by
                      cases β with
                      | none => exact (BC.LftDead.emptyDead rfl)
                      | some β => exact .dead rfl (fun h => hβlive (BC.LftValid_some.mpr h))
                    have hdeadCurrent : BC.LftDead Γ current :=
                      BC.LftDead.leDead hdeadβ hα
                    obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                      hideCyclicMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                        (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1
                        (by have h := hallτ'; avl_simp at h; exact h.2) hinner.toSubtype
                    refine ⟨.fakeMutLoan β
                        (.cyclicMutLoan false ℓ Α_c current τ_f (τs ++ [τ'_inner])),
                      .fakeMutLoanRight rfl rfl hsubV,
                      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf', ?_,
                      ⟨(by have h := hallτ'; avl_simp at h; exact h.1),
                          hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                    simp only [Value.liveTransportWork, bcValueWork,
                      bcListWork_append_one,
                      BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                    have := sizeOf_le_coe β
                    omega
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case pinnedMutBorrow =>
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
                        BC.LftDead.leDead (BC.LftDead.emptyDead rfl) hα
                      obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                        hideMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                          (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1
                          (by have h := hallτ'; avl_simp at h; exact h.2) hinner.toSubtype
                      refine ⟨.fakeMutLoan none
                          (.mutLoan false ℓ α₀ current τ_f (τs ++ [τ'_inner])),
                        .fakeMutLoanRight rfl rfl hsubV,
                        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                            BC.LftVar.ofOpt_none, hto']), hwf', ?_,
                        ⟨Or.inl rfl, hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                      simp only [Option.none.sizeOf_spec, Value.liveTransportWork, bcValueWork,
                        bcListWork_append_one,
                        BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                      omega
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · have hseq :=
                          subtypeSequence.append_one hwf.2.2.1 hinner.toSubtype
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
                                exact (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
                          by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork_append_one,
                              BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                            have := sizeOf_coe_some β
                            omega,
                          ⟨hvalid.1, (by have h := hallτ'; avl_simp at h; exact BC.LftValid_some.mp h.1), hvalid.2.2.1, by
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
                          by simp only [Value.resTrueCount, le_refl], by folds_kept_trivial⟩
                      · /- The target lifetime is dead, hence so is `current`:
                           hide the loan and rewrap it as a fake mutable loan at
                           `β`, which reproduces the BC image `⌊β mut τ'⌋`. -/
                        have hdeadCurrent : BC.LftDead Γ (some current) :=
                          BC.LftDead.leDead (.dead rfl hβlive) hα
                        obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                          hideMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                            (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1
                            (by have h := hallτ'; avl_simp at h; exact h.2) hinner.toSubtype
                        refine ⟨.fakeMutLoan (some β)
                            (.mutLoan false ℓ α₀ current τ_f
                              (τs ++ [τ'_inner])),
                          .fakeMutLoanRight rfl rfl hsubV,
                          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                              BC.LftVar.ofOpt_some, hto']), hwf', ?_,
                          ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                        simp only [Value.liveTransportWork, bcValueWork,
                          bcListWork_append_one,
                          BC.Ty.mutLoan.sizeOf_spec,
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
                        .dead rfl (fun hlv =>
                          hα.not_le_none hlv)
                      have hfixedDead :
                          BC.LftDead Γ (some α₀) :=
                        .leDead hcurrentDead hwf.2.1
                      have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
                        hbase.mono
                          (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                      have hfullSeq :
                          subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
                        ⟨hbaseΓ, hwf.2.2.2.1⟩
                      obtain ⟨v_f, hseqV, hto_f, hwf_f,
                          hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f⟩ :=
                        ih.2 (by adt_le) Finset.Subset.rfl hΛ rfl
                          hwf.1 hHL hAD hvalid.2.2.1
                          (by
                            intro t ht
                            rcases List.mem_cons.mp ht with rfl | ht
                            · exact hvalid.2.2.2.1
                            · exact hvalid.2.2.2.2 t ht)
                          hfullSeq (by
                            simp only [Value.liveTransportWork, bcListWork,
                              List.length_cons, bcValueWork] at hsize ⊢
                            omega) (by simpa only [Value.resTrueCount] using hk)
                      have hsubExpose :
                          Subtype D Δ Γ Α Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            v_f :=
                        Subtype.virtualMutLoanDeadLeftRule
                          rfl hcurrentDead hseqV
                      have hΛFinal :
                          v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                        Finset.subset_union_right
                      obtain ⟨v', hsubFinal, hto', hwf',
                          hwork', hvalid', hclean', hrc', hkept'⟩ :=
                        ih.1 (by adt_le) hΛFinal hto_f hwf_f
                          (fun η hη => hHL η (hsubExpose.hidden_subset η hη))
                          (hsubExpose.anchorsDead hAD) hvalid_f (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork,
                              BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize hwork_f ⊢
                            omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk))
                      have hwrap :
                          Subtype D Δ Γ Α (Λ ∪ v_f.loanSet) v_f
                            (.fakeMutLoan none v') :=
                        .fakeMutLoanRight rfl rfl hsubFinal
                      have hsubResult :
                          Subtype D Δ Γ Α Λ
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
                            BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork_f hwork' ⊢
                          omega, ⟨Or.inl rfl, hvalid'⟩,
                        fun Alpha hdead => by
                          have h1 := hclean_f Alpha hdead
                          have h2 := hclean' Alpha hdead
                          simp only [Value.hardCount]
                          omega,
                        by simp only [Value.resTrueCount] at hk ⊢; omega,
                        ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ (hkept_f.1 hle hl hΑ hv), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · have hbase := hwf.2.2.1
                        have hseq :=
                          subtypeSequence.append_one hwf.2.2.2.1
                            hinner.toSubtype
                        exact ⟨.virtualMutLoan α₀ β v_inner
                            τ_f (τs ++ [τ'_inner]),
                          .virtualMutLoan rfl rfl hα
                            ⟨[τ'_inner], rfl⟩
                            (.refl rfl) hseq hbase
                            (hwf.2.2.2.2.1.change_alpha_inside),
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
                                exact (BC.Ty.WellFormed.mutLoan_iff.mp
                                  hwfτ'C).1⟩,
                          by
                            simp only [Value.liveTransportWork, bcValueWork,
                              bcListWork_append_one, List.length_append,
                              List.length_singleton,
                              BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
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
                          by simp only [Value.resTrueCount, le_refl], by folds_kept_trivial⟩
                      · have hβdead : BC.LftDead Γ (some β) :=
                          .dead rfl hβlive
                        have hcurrentDead :
                            BC.LftDead Γ (some current) :=
                          .leDead hβdead hα
                        have hfixedDead :
                            BC.LftDead Γ (some α₀) :=
                          .leDead hcurrentDead hwf.2.1
                        change v_inner.loanSet ⊆ Λ at hΛ
                        have hbase := hwf.2.2.1
                        have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
                          hbase.mono
                            (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                        have hfullSeq :
                            subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
                          ⟨hbaseΓ, hwf.2.2.2.1⟩
                        obtain ⟨v_f, hseqV, hto_f, hwf_f,
                            hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f⟩ :=
                          ih.2 (by adt_le) Finset.Subset.rfl hΛ rfl
                            hwf.1 hHL hAD hvalid.2.2.1
                            (by
                              intro t ht
                              rcases List.mem_cons.mp ht with rfl | ht
                              · exact hvalid.2.2.2.1
                              · exact hvalid.2.2.2.2 t ht)
                            hfullSeq (by
                              simp only [Value.liveTransportWork, bcListWork,
                                List.length_cons, bcValueWork] at hsize ⊢
                              omega) (by simpa only [Value.resTrueCount] using hk)
                        have hsubExpose :
                            Subtype D Δ Γ Α Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs) v_f :=
                          Subtype.virtualMutLoanDeadLeftRule
                            rfl hcurrentDead hseqV
                        have hΛFinal :
                            v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                          Finset.subset_union_right
                        obtain ⟨v', hsubFinal, hto', hwf',
                            hwork', hvalid', hclean', hrc', hkept'⟩ :=
                          ih.1 (by adt_le) hΛFinal hto_f hwf_f
                            (fun η hη => hHL η (hsubExpose.hidden_subset η hη))
                            (hsubExpose.anchorsDead hAD) hvalid_f (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                              simp only [Value.liveTransportWork, bcValueWork,
                                bcListWork,
                                BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize hwork_f ⊢
                              omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk))
                        have hwrap :
                            Subtype D Δ Γ Α (Λ ∪ v_f.loanSet) v_f
                              (.fakeMutLoan (some β) v') :=
                          .fakeMutLoanRight rfl rfl hsubFinal
                        have hsubResult :
                            Subtype D Δ Γ Α Λ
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
                              BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork_f hwork' ⊢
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
                          ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ (hkept_f.1 hle hl hΑ hv), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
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
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) hΛ htoInner hwf hHL hAD hvalid.2
                      (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  exact ⟨.fakeMutLoan β v',
                    .fakeMutLoan rfl rfl hα hsubV,
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                      have := sizeOf_le_coe β
                      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega, by folds_kept_via hkept'⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | variants
                  | deadMutBorrow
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
                  have hseq := subtypeSequence.append_one
                    hwf.2.2.2.2.2.2.1 hinner.toSubtype
                  have hhidden := hwf.2.2.2.2.2.2.2.1 rfl
                  have hstep : Subtype D Δ Γ Α Λ
                      (.resLoan false ℓ α₀ a p current true β₀ b f τs)
                      (.resLoan false ℓ α₀ a p current true β₀ β f
                        (τs ++ [τ'_inner])) :=
                    .resLoan rfl rfl (.refl) hα (.refl)
                      (.refl rfl) ⟨[τ'_inner], rfl⟩ hseq
                      (fun _ => hhidden.1) (fun _ => hhidden.2.2)
                      (fun _ => hhidden.2.1) (by simp)
                  refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  · simp only [Value.toBC, latestFuture_append_one]
                  · simp only [Value.liveTransportWork, bcListWork_append_one,
                      bcValueWork, BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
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
                    have hseq := hwf.2.2.1.snoc hinner.toSubtype
                    have hs : Subtype D Δ Γ Α Λ
                        (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
                        (.cyclicResLoan false ℓ Α_c β₀ b f (τs ++ [τ'_inner]) current) :=
                      .cyclicResLoan rfl rfl (.refl) (List.prefix_append _ _) hseq (fun _ => hd)
                    have hstep : Subtype D Δ Γ Α Λ
                        (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
                        (.fakeMutLoan β (.cyclicResLoan false ℓ Α_c β₀ b f (τs ++ [τ'_inner]) current)) :=
                      .fakeMutLoanRight rfl rfl hs
                    refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_, fun _ _ => Nat.le_refl _,
                      Nat.le_refl _, by folds_kept_trivial⟩
                    · simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, latestFuture_append_one]
                    · simp only [Value.liveTransportWork, bcListWork_append_one, bcValueWork,
                        BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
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
                    | none => exact (hdeadTarget (.emptyDead rfl)).elim
                    | some b' =>
                      have hbLive : BC.LftLive Γ b' := by
                        by_contra hn
                        exact hdeadTarget (.dead rfl hn)
                      have hseq := subtypeSequence.append_one hwf.2.2.1 hinner.toSubtype
                      have hstep : Subtype D Δ Γ Α Λ
                          (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
                          (.cyclicResLoan true ℓ Α_c β₀ b' f (τs ++ [τ'_inner]) current) :=
                        .cyclicResLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp)
                      refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_,
                        fun Alpha hdead => by
                          have hb' : b' ∉ Alpha := fun hb' =>
                            (hdead b' hb').not_live hbLive
                          simp only [Value.hardCount, if_neg hb']
                          omega,
                        by simp only [Value.resTrueCount, le_refl], by folds_kept_trivial⟩
                      · simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                          latestFuture_append_one]
                      · simp only [Value.liveTransportWork, bcListWork_append_one,
                          bcValueWork, BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt]
                        have := sizeOf_coe_some b'
                        omega
                      · rcases hvalid with ⟨hβ₀, hb, hA, hc, hf, hts⟩
                        refine ⟨hβ₀, (by have h := hallτ'; avl_simp at h; exact BC.LftValid_some.mp h.1), hA, hc, hf, ?_⟩
                        intro σ hσ
                        rcases List.mem_append.mp hσ with hσ | hσ
                        · exact hts σ hσ
                        · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp at h; exact h.2)
              case cyclicResLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | shrLoan hsource htarget hα hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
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
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner
                      (hwf.relax_alpha (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact ⟨β, Finset.mem_insert_self _ _,
                            by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hα⟩
                        · exact ⟨γ, Finset.mem_insert_of_mem hγ,
                            BC.LftLe.refl⟩) hHL)
                      hHL hAD hvalid.2 (by have h := hallτ'; avl_simp at h; exact h.2) hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Ty.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  exact ⟨.shrLoan true ℓ β v',
                    .shrLoan rfl rfl hα (fun h => by simp at h)
                      (by simpa using hsubV),
                    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp,
                        hwf'⟩,
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.shrLoan.sizeOf_spec, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
                      have := sizeOf_le_coe β
                      omega, ⟨(by have h := hallτ'; avl_simp at h; exact h.1), hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl (BC.LftSet.cover_ite_insert (vis := true) hΑ)
                      (Value.FoldsOk.change_alpha (v := v_inner) (Α := insert α _) hv (fun b hb => by
                          rcases Finset.mem_insert.mp hb with rfl | hb
                          · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, hle.lftLe
                              (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hα)⟩)
                          · exact Or.inr (Or.inr ⟨b, Finset.mem_insert_of_mem hb, BC.LftLe.reflOld rfl⟩))
                        fun η hη => hl η (hHL η hη)), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants | deadMutBorrow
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | box hsource htarget hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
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
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) hΛ htoInner hwf
                      hHL hAD hvalid (by avl_simp at hallτ'; exact hallτ')
                      hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          BC.Ty.box.sizeOf_spec] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  exact ⟨.box v', .box rfl rfl hsubV,
                    (by simp only [Value.toBC, hto']), hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.box.sizeOf_spec] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    ⟨fun _ _ _ hle hl _ hv => hkept'.1.apply_inside hle hl hv, by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow
                  | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | fnPtr hsource htarget hsubFn =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case fnPtr =>
                  intro f τs τ_fn τ_fn_0 hv he
                  subst hv
                  subst he
                  have hsubV : Subtype D Δ Γ Α Λ (.fnPtr f τs (.fnPtr _ _ _ _) τ_fn_0)
                      (.fnPtr f τs (.fnPtr _ _ _ _) τ_fn_0) :=
                    .fnPtr rfl rfl rfl hsubFn
                  exact ⟨_, hsubV, by simp only [Value.toBC], Value.WellFormed.subtype hD hwf hsubV hHL,
                    by
                      simp only [Value.liveTransportWork]
                      omega, ⟨hvalid.1, hallτ', hvalid.2.2⟩,
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | box | mutLoanVisible | mutBorrow | adt
                  | cons | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow
                  | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | tuple hsource htarget hlen hcomponents =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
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
                          Subtype D Δ Γ Α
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
                          (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.liveTransportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, fun _ hj _ => by omega⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < τs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut, hrcOut, hkeptsOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne, hrcOne, hkeptOne⟩ :=
                          ih.1 (by adt_le) hΛi (htos i hiElem)
                            (Values.WellFormed.get hwf i hiElem)
                            (fun η hη => hHL η (Values.mem_hidden_of_getElem hiElem hη))
                            (Values.anchorsDead_get hAD i hiElem)
                            (Values.AllValidLifetimesH.get hvalid i hiElem)
                            (BC.Tys.ValidLifetimes.get hallτ' i hiTarget)
                            (hcomponents i (by omega)) (by
                              have hvWork :=
                                Values.liveTransportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Ty.getElem_size_lt τs' i hiTarget
                              simp only [Value.liveTransportWork,
                                bcValueWork] at hsize ⊢
                              omega)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut
                            hvalidOne,
                          ?_, ?_, ?_⟩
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
                          · have h := hkeptsOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rwa [List.getElem_append_left (by omega)]
                          · have hjiEq : j = i := by omega
                            subst j
                            simp only [List.get_eq_getElem]
                            have hlast : (outs ++ [out])[i]'hjOut = out := by
                              simp [hlenOut]
                            rw [hlast]
                            exact hkeptOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut, hrcOut, hkeptsOut⟩ := build vs.length (by omega)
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
                      exact congrArg BC.Ty.tuple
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
                    ⟨fun _ _ _ hle hl hΑ hv => Values.FoldsOk.of_get fun j hj => by
                      simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ
                        (Values.FoldsOk.get (show Values.FoldsOk D Δ _ _ _ vs from hv) j (by omega)),
                      fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
                        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
                      fun hd => Values.acKept_of_get (by simp [hlenOut]) (fun j _ hj' {_} hdj => by
                        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                          (by simpa only [List.get_eq_getElem] using hdj)) hd,
                      Value.FoldFieldsKeptV.of_fields_plain rfl rfl
                        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
                        (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.1),
                      Values.FFKept.of_get (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.1),
                      Value.ViewKept.of_tuple hlenOut.symm (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.2)⟩⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons
                  | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box
                      | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | mutLoanDeadLeft hsource htarget hdead hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                      hallτ' hinner.toSubtype
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcValueWork,
                    bcListWork_append_one]
                  omega
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case pinnedMutBorrow =>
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
                      hinner.toSubtype
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                  have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
                    hbase.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hfullSeq :
                      subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
                    ⟨hbaseΓ, hwf.2.2.2.1⟩
                  obtain ⟨v_f, hseqV, hto_f, hwf_f,
                      hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f⟩ :=
                    ih.2 (by adt_le) Finset.Subset.rfl hΛ rfl hwf.1
                      hHL hAD hvalid.2.2.1
                      (by
                        intro t ht
                        rcases List.mem_cons.mp ht with rfl | ht
                        · exact hvalid.2.2.2.1
                        · exact hvalid.2.2.2.2 t ht)
                      hfullSeq (by
                        simp only [Value.liveTransportWork, bcListWork,
                          List.length_cons, bcValueWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  have hsubExpose :
                      Subtype D Δ Γ Α Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v_f :=
                    Subtype.virtualMutLoanDeadLeftRule
                      rfl hdead hseqV
                  have hΛFinal :
                      v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                    Finset.subset_union_right
                  obtain ⟨v', hsubFinal, hto', hwf',
                      hwork', hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) hΛFinal hto_f hwf_f
                      (fun η hη => hHL η (hsubExpose.hidden_subset η hη))
                      (hsubExpose.anchorsDead hAD) hvalid_f hallτ' hinner (by
                        simp only [Value.liveTransportWork, bcValueWork,
                          bcListWork] at hsize hwork_f ⊢
                        omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk))
                  have hsubResult :
                      Subtype D Δ Γ Α Λ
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
                    ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ (hkept_f.1 hle hl hΑ hv), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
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
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) hΛ htoInner hwf hHL hAD hvalid.2
                      hallτ' hinner (by
                        simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
                    hto', hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega, by folds_kept_via hkept'⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | variants
                  | deadMutBorrow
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case resLoanVisible =>
                  intro ℓ a₀ a p current b₀ b f ts hv htype
                  subst hv
                  injection htype with hb hf
                  simp only [BC.LftVar.monadLift_inj] at hb
                  rw [eq_comm] at hb
                  subst hb
                  subst hf
                  have hseq := hwf.2.2.2.2.2.2.1.snoc hinner.toSubtype
                  have hh := hwf.2.2.2.2.2.2.2.1 rfl
                  have hs : Subtype D Δ Γ Α Λ
                      (.resLoan false ℓ a₀ a p current true b₀ b f ts)
                      (.resLoan false ℓ a₀ a p current false b₀ b f (ts ++ [τ'])) :=
                    .resLoan rfl rfl (.refl) (.refl) (.refl)
                      (.refl rfl)
                      (List.prefix_append _ _) hseq (fun _ => hh.1) (fun _ => hh.2.2)
                      (fun _ => hh.2.1) (fun _ => hdead)
                  refine ⟨_, hs, ?_, (hwf.subtype hD hs hHL), ?_, ?_, fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by folds_kept_trivial⟩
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
                  have hseq := hwf.2.2.1.snoc hinner.toSubtype
                  have hs : Subtype D Δ Γ Α Λ
                      (.cyclicResLoan true ℓ Α_c b₀ b f ts current)
                      (.cyclicResLoan false ℓ Α_c b₀ b f (ts ++ [τ']) current) :=
                    .cyclicResLoan rfl rfl (.refl) (List.prefix_append _ _) hseq (fun _ => hdead)
                  refine ⟨_, hs, ?_, (hwf.subtype hD hs hHL), ?_, ?_, fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by folds_kept_trivial⟩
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
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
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
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner
                      (hwf.change_alpha (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
                        · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩) hHL)
                      hHL hAD hvalid.2 hallτ' hinner (by
                        simp only [Value.liveTransportWork, bcValueWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
                    hto', hwf',
                    by
                      simp only [Value.liveTransportWork, bcValueWork] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ
                      (Value.FoldsOk.change_alpha (v := v_inner) (Α := insert α _) hv (fun b hb => by
                          rcases Finset.mem_insert.mp hb with rfl | hb
                          · exact Or.inr (Or.inl (hle.lftDead
                              (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)))
                          · exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩))
                        fun η hη => hl η (hHL η hη)), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
                  | variants | deadMutBorrow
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | shrLoanSubsumed hsource htarget hmem hle hinner =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean', hrc', hkept'⟩ :=
                    ih.1 (by adt_le) (Λ := insert ℓ Λ) hΛInner
                      htoInner
                      (hwf.relax_alpha (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact ⟨β, hmem, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hle⟩
                        · exact ⟨γ, hγ, BC.LftLe.refl⟩) hHL)
                      hHL hAD hvalid.2 hallτ' hinner (by
                        simp only [Value.liveTransportWork] at hsize ⊢
                        omega) (by simpa only [Value.resTrueCount] using hk)
                  refine ⟨.shrLoan false ℓ α₁ v',
                    .shrLoan rfl rfl (BC.LftLe.refl)
                      (fun _ => Or.inr ⟨β, hmem, hle⟩) (by simpa using hsubV),
                    (by simpa only [Value.toBC] using hto'),
                    ⟨fun _ => hiddenJustify rfl (Or.inr ⟨β, hmem, hle⟩), hwf'⟩, ?_,
                    ⟨liveOptH_mono hl hvalid.1, hvalid'⟩,
                    fun Alpha hdead => by
                      simpa only [Value.hardCount] using hclean' Alpha hdead,
                    by simp only [Value.resTrueCount] at hk ⊢; omega,
                    ⟨fun _ _ _ hle' hl hΑ hv => hkept'.1 hle' hl hΑ
                      (Value.FoldsOk.change_alpha (v := v_inner) (Α := insert α₁ _) hv (fun b hb => by
                          rcases Finset.mem_insert.mp hb with rfl | hb
                          · have hb' := hle'.lftLe hle
                            rcases hΑ β hmem with hin | hd | ⟨γ, hγ, hγle⟩
                            · exact Or.inl hin
                            · exact Or.inr (Or.inl (BC.LftDead.leDead hd hb'))
                            · exact Or.inr (Or.inr ⟨γ, hγ, BC.LftLe.trans hb' hγle⟩)
                          · exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩))
                        fun η hη => hl η (hHL η hη)), by res_kept, by ac_kept, by ffk_kept, by fff_kept⟩⟩
                  simp only [Value.liveTransportWork] at hwork' ⊢
                  omega
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | variants | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | adt hsource htarget hdB hlenα hlft hlenτ hargs hcall hwTR hwSR =>
              clear variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i _ nn αs τs vs ηs ζ φ hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
                  simp only [Option.map_some, Option.getD_some] at hτ
                  injection hτ with hT hβ hτs
                  subst hT; subst hτs
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst βs
                  have hbcsub :
                      BC.Subtype D Δ.toBC Γ Α (.adt T (lfts.map BC.LftVar.ofOpt) τs')
                        (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
                    .adtOld rfl rfl hdB hlenα hlft hlenτ (fun j hj => by
                      unfold BC.TypeDecl.adtMode
                      split
                      · exact hcall j hj ‹_›
                      · exact (hargs j hj).toSubtypeV)
                  have hwfSource := hwf
                  obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, -, hnc, hlenvf, -, hhas,
                    hwfvs₁, hwfvs₂⟩ := hwf
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                    at hlenvf hhas
                  obtain ⟨hηnd, hηlen'⟩ := And.intro (hnc rfl).2 (hnc rfl).1
                  obtain ⟨hηlen, -⟩ := hnc rfl
                  obtain rfl := hd.unique hdB
                  obtain ⟨hlenl, hθshape, hθwf, hθsub⟩ := hlenβ lfts θ₀ rfl
                  have hlenβ' : βs'.length = T_d.lifetimes.length := by
                    omega
                  have hcC : ∀ t ∈ τs', t.Closed := fun t ht =>
                    BC.Ty.WellFormed.closed _ (hwfvs₂ t ht)
                  have hcT : ∀ t ∈ τs'', t.Closed := fun t ht =>
                    BC.Ty.WellFormed.closed _ ((BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1 t ht)
                  have hcompArgs : ∀ j (hj : j < τs'.length),
                      BC.Compat D τs'[j] τs''[j] := by
                    intro j hj
                    exact BC.Compat.ofShapeRec
                      ((BC.Ty.WellFormedL.adt_iff.mp hwfτ).2 _ (List.getElem_mem hj))
                      ((BC.Ty.WellFormedL.adt_iff.mp hwfτ').2 _ (List.getElem_mem (by omega)))
                      (hcC _ (List.getElem_mem hj)) (hcT _ (List.getElem_mem (by omega)))
                      (hargs j hj).toSubtypeV.toShape
                  have hokf : BC.SubstWfOk D T_d Δ.toBC τs' τs'' :=
                    ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                      (BC.Ty.WellFormedL.adt_iff.mp hwfτ).2,
                      (BC.Ty.WellFormedL.adt_iff.mp hwfτ').2,
                      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                        simp only [List.length_map] at h₀ h₁
                        simp only [List.getElem_map]
                        exact (hargs i h₀).toSubtypeV.toShape), hcC, hcT⟩
                  have hfsub : ∀ (m : Nat) k
                      (hk : k < (T_d.fieldTypesExists m lfts τs' (ηs.map some)).length),
                      BC.Subtype D Δ.toBC Γ Α
                        (T_d.fieldTypesExists m lfts τs' (ηs.map some))[k]
                        ((T_d.fieldTypesExists m βs' τs'' (ηs.map some))[k]'(by
                          simpa only [BC.TypeDecl.length_fieldTypesExists] using hk)) :=
                    fun m => BC.TypeDecl.fieldTypesExists_subtype (hD.consistent hd)
                      (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hokf
                      hlenα hlft hlenτ (fun j hj => by
                        unfold BC.TypeDecl.adtMode
                        split
                        · exact hcall j hj ‹_›
                        · exact (hargs j hj).toSubtypeV) hwfvs₂
                      (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1
                  have hlenf : ∀ m : Nat,
                      (T_d.fieldTypesExists m lfts τs' (ηs.map some)).length =
                        (T_d.fieldTypesExists m βs' τs'' (ηs.map some)).length := by
                    intro m; simp [BC.TypeDecl.length_fieldTypesExists]
                  have hhasType : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypesExists nn βs' τs'' (ηs.map some)).length),
                        HasType D Δ (Γ.killOpt ζ) Α vs[k]
                          (T_d.fieldTypesExists nn βs' τs'' (ηs.map some))[k] := by
                    intro k hk hk'
                    have hsubμ := hhas trivial k hk (by
                      rw [hlenf nn]; exact hk')
                    exact BC.Subtype.trans hsubμ
                      ((hfsub nn k (by rw [hlenf nn]; exact hk')).mono
                        (BC.Ctx.Le.kill_self Γ ζ))
                  have hcompatType : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypesExists nn βs' τs'' (ηs.map some)).length),
                        CompatType D vs[k]
                          (T_d.fieldTypesExists nn βs' τs'' (ηs.map some))[k] := by
                    intro k hk hk'
                    have hsubμ := hhasType k hk hk'
                    exact BC.Subtype.toCompatRec hD hsubμ
                      (Values.WellFormed.get hwfvs₁ k hk).toBC
                  obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ :=
                    BC.Ty.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hd.unique hd'
                  by_cases hηζ : ηs = [] ∧ ζ = none
                  · obtain ⟨rfl, rfl⟩ := hηζ
                    have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
                      have := Values.adtCount_get_le vs i hi
                      simp only [Value.adtCount] at hA
                      omega
                    have hallA := hallτ'
                    rw [BC.Ty.ValidLifetimes_adt] at hallA
                    have hallF : BC.Tys.ValidLifetimes Γ' (T_d.fieldTypes nn βs' τs'') :=
                      tysValidLifetimes_of_mem fun t ht =>
                        BC.TypeDecl.fieldTypes_allLive (liveLfts_of_validOrBound hallA.1)
                          (tysValidLifetimes_of_mem hallA.2) nn ht
                    have eF : T_d.fieldTypesExists nn βs' τs'' [] = T_d.fieldTypes nn βs' τs'' :=
                      BC.TypeDecl.fieldTypesExists_replicate_none T_d nn βs' τs'' 0
                    have hlenF : vs.length = (T_d.fieldTypes nn βs' τs'').length := by
                      rw [← eF]
                      have hlf := hlenf nn
                      simp only [List.map_nil] at hlf hlenvf
                      rw [← hlf]
                      exact hlenvf
                    have hhasF : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypes nn βs' τs'').length),
                        BC.Subtype D Δ.toBC Γ Α vs[k].toBC (T_d.fieldTypes nn βs' τs'')[k] := by
                      intro k hk hk'
                      have h := hhasType k hk (by simpa only [List.map_nil, eF] using hk')
                      simpa only [HasType, BC.LftCtx.killOpt, List.map_nil, eF] using h
                    obtain ⟨outs, hlenOut, hsubs, hmapOut, hvalidOut, hcleanOut, hrcOut, hkepts⟩ :=
                      buildFields (Λ₁ := Λ) vs (T_d.fieldTypes nn βs' τs'') hlt hΛ hlenF hwfvs₁
                        hvalid.2.2.2.2 (fun η hη => hHL η (List.mem_append_right _ hη))
                        hAD.2 hallF hhasF (by simpa only [Value.resTrueCount] using hk)
                    have htos' : ∀ k (hk : k < outs.length),
                        outs[k].toBC = (T_d.fieldTypes nn βs' τs'')[k]'(by omega) := fun k hk => by
                      simp only [← hmapOut, List.getElem_map]
                    have hsubV : Subtype D Δ Γ Α Λ
                        (.adt T nn false (some (lfts, θ₀)) τs' vs [] none φ)
                        (.adt T nn false (some (βs', θ₀)) τs'' outs [] none φ) :=
                      .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                        (fun xs θ ys θ' hx hy => by
                          simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
                          obtain ⟨rfl, rfl⟩ := hx
                          obtain ⟨rfl, rfl⟩ := hy
                          rw [coeLfts_eq_map, coeLfts_eq_map]
                          exact ⟨rfl, hbcsub⟩)
                        (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => (h rfl).elim)
                        hlenOut hsubs
                        (fun _ => ⟨T_d, βs', θ₀, rfl, fun h => absurd h (by decide), hd, hlenβ',
                          hnnlt, hηlen, fun τf hτf k hk hk' => by
                            subst hτf
                            rw [show (List.map some ([] : List Lifetime)) = List.replicate 0 none from rfl,
                              BC.TypeDecl.substParamsExists_replicate_none]
                            simp only [BC.TypeDecl.subst_field_getElem, BC.LftCtx.killOpt]
                            rw [htos' k hk]
                            exact .refl⟩)
                    refine ⟨.adt T nn false (some (βs', θ₀)) τs'' outs [] none φ, hsubV,
                      (by simp only [Value.toBC, coeLfts_eq_map]),
                      (hwfSource.subtype hD hsubV hHL), ?_, ?_, ?_,
                      by simpa only [Value.resTrueCount] using hrcOut, ?_⟩
                    · have h₁ := bcListWork_le_tuple τs''
                      simp only [bcValueWork, BC.Ty.tuple.sizeOf_spec] at h₁
                      have h₂ := sizeOf_le_map_ofOpt βs'
                      simp only [Value.liveTransportWork, bcValueWork,
                        BC.Ty.adt.sizeOf_spec, Option.map_some, Option.some.sizeOf_spec]
                      omega
                    · refine ⟨liveLfts_of_validOrBound hallA.1, ?_, hvalid.2.2.1, hvalid.2.2.2.1,
                        hvalidOut⟩
                      intro τ hτ
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                      exact hallA.2 _ (List.getElem_mem hj)
                    · intro Alpha hdead
                      simpa only [Value.hardCount] using hcleanOut Alpha hdead
                    · refine ⟨?_, fun r hr => Values.resKept_of_get hlenOut.symm (fun j hj hj' =>
                          (hkepts j hj hj').2.1) r hr,
                        fun hd => by
                          simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
                          have hk := Values.acKept_of_get hlenOut.symm
                            (fun j hj hj' => (hkepts j hj hj').2.2.1) hd.2
                          exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
                        Value.FoldFieldsKeptV.of_fields_plain rfl rfl
                          (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
                          (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
                          hlenOut.symm (fun j hj hj' => (hkepts j hj hj').2.2.2.1),
                        Value.FFKept.adt hlenOut.symm (fun j hj hj' => (hkepts j hj hj').2.2.2.2.1)
                          (fun αs θ₁ T_d' _ hhd hT k hk hk' => by
                            simp only [Option.some.injEq, Prod.mk.injEq] at hhd
                            obtain ⟨rfl, rfl⟩ := hhd
                            obtain rfl := hd.unique hT
                            simp only [HasType, List.map_nil, eF, BC.LftCtx.killOpt]
                            rw [htos' k hk]
                            exact .refl),
                        Value.ViewKept.of_to_adtFalse_empty (fun _ => rfl)
                          (fun _ hf => by simp [InvisibleBorrowsAt.FoldedHiding] at hf)
                          (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr)
                          (fun _ k hk _ ho => by
                            simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho
                            exact ho.2)
                          hlenOut (fun j hj hj' => (hkepts j hj hj').2.2.2.2.2)
                          (fun k hk' a ha => by
                            rw [htos' k hk'] at ha
                            simpa only [Value.toBC, coeLfts_eq_map] using
                              BC.TypeDecl.fieldTypes_lifetimes_sub_adt (T := T)
                                (List.getElem_mem _) ha)⟩
                      intro _ _ _ hle hl hΑ hv
                      refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
                      have hfo := Values.FoldsOk.get hv.2 j (by omega)
                      simp only [Option.toList_none, List.flatMap_nil,
                        BC.LftCtx.extend_nil_nil] at hfo ⊢
                      exact (hkepts j (by omega) hj).1 hle hl hΑ hfo
                  -- Subtype-Adt keeps the pinned initial header `θ₀` (with `ηs ≠ [] ∨ ζ ≠ none`)
                  refine ⟨.adt T nn false (some (βs', θ₀)) τs'' vs ηs ζ φ,
                    .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                      (fun xs θ ys θ' hx hy => by
                        simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
                        obtain ⟨rfl, rfl⟩ := hx
                        obtain ⟨rfl, rfl⟩ := hy
                        rw [coeLfts_eq_map, coeLfts_eq_map]
                        exact ⟨rfl, hbcsub⟩)
                      (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => (h rfl).elim)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => by
                        exact ⟨T_d, βs', θ₀, rfl, fun h => absurd h (by decide), hd, hlenβ', hnnlt, hηlen,
                          fun τf hτf k hk hk' => by
                          subst hτf
                          simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types,
                            List.getElem_map, HasType] using
                            hhasType k (by simpa using hk) (by
                              simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
                                List.length_map] using hk')⟩),
                    (by simp only [Value.toBC, coeLfts_eq_map]), ?_, ?_, ?_, ?_⟩
                  · refine ⟨T_d, hd, by simp,
                      (by
                        intro xs θ hx
                        simp only [Option.some.injEq, Prod.mk.injEq] at hx
                        obtain ⟨rfl, rfl⟩ := hx
                        exact ⟨hlenβ', hθshape, hθwf,
                          BC.SharedSubtype.trans hD hθwf hθsub hbcsub.toShared⟩), by omega,
                      hnnlt, by simp, fun _ => ⟨hηlen, hηnd⟩, ?_, ?_, ?_, hwfvs₁,
                      (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1⟩
                    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                      rw [hlenvf, hlenf nn]
                    · intro k hk hk'
                      exact hcompatType k hk hk'
                    · intro _ k hk hk'
                      exact hhasType k hk hk'
                  · /- The folded ADT retains its actual field values, so only
                       its lifetime and type-argument metadata changes. Those
                       lists are subterms of the target type, whose
                       `bcValueWork` charge bounds the growth. The trans-free
                       premise avoids charging an arbitrary intermediate type. -/
                    have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork, BC.Ty.tuple.sizeOf_spec] at h₁
                    have h₂ := sizeOf_le_map_ofOpt βs'
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.adt.sizeOf_spec, Option.map_some, Option.some.sizeOf_spec]
                    omega
                  · simp only [Value.AllValidLifetimesH] at hvalid ⊢
                    rw [BC.Ty.ValidLifetimes_adt] at hallτ'
                    refine ⟨liveLfts_of_validOrBound hallτ'.1, ?_, hvalid.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact hallτ'.2 _ (List.getElem_mem hj)
                  · /- R10.3: the variance premises of Subtype-Adt do not read the index, so the
                       kept fields, typed at `∅` against the old field types, are typed at `∅`
                       against the new ones. -/
                    have hfsub0 : ∀ (m : Nat) k
                        (hk : k < (T_d.fieldTypesExists m lfts τs' (ηs.map some)).length),
                        BC.Subtype D Δ.toBC Γ ∅
                          (T_d.fieldTypesExists m lfts τs' (ηs.map some))[k]
                          ((T_d.fieldTypesExists m βs' τs'' (ηs.map some))[k]'(by
                            simpa only [BC.TypeDecl.length_fieldTypesExists] using hk)) :=
                      fun m => BC.TypeDecl.fieldTypesExists_subtype (hD.consistent hd)
                        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hokf
                        hlenα hlft hlenτ (fun j hj => by
                          unfold BC.TypeDecl.adtMode
                          split
                          · exact hcall j hj ‹_›
                          · exact (hargs j hj).toSubtypeV) hwfvs₂
                        (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1
                    have hffk : Value.FFKept D Δ Γ (.adt T nn false (some (lfts, θ₀)) τs' vs ηs ζ φ)
                        (.adt T nn false (some (βs', θ₀)) τs'' vs ηs ζ φ) := by
                      refine ⟨Nat.le_refl _, fun hF => ⟨fun αs θ₁ T_d' _ hhd hT k hk hk' => ?_, hF.2⟩⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hhd
                      obtain ⟨rfl, rfl⟩ := hhd
                      obtain rfl := hd.unique hT
                      exact BC.Subtype.trans (hF.1 lfts θ₀ T_d rfl rfl hd k hk (by rw [hlenf nn]; exact hk'))
                        ((hfsub0 nn k (by rw [hlenf nn]; exact hk')).mono (BC.Ctx.Le.kill_self Γ ζ))
                    exact ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ _ h => h, fun _ h => h,
                      fun hd => ⟨hd, id⟩, Value.FoldFieldsKeptV.of_adt_header, hffk,
                      Value.ViewKept.of_adtFalse_closed hηζ⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons
                  | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box
                      | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | adtStructAdt harity hsource htarget hdB hone hexS hlenβ hlenβ' hlenτ hcompArgs hwfArgs hfields
              hwSR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case adt =>
                  intros
                  rename_i Tv nn αs τs vs ηs ζ φ hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
                  simp only [Option.map_some, Option.getD_some] at hτ
                  injection hτ with hT hβ hτs
                  subst Tv; subst τs
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst βs
                  classical
                  have hwfSource := hwf
                  obtain ⟨Td, hd, hshape, hlenα, hlenτs, hnnlt, -, hnc, hlenvf, -, hhas,
                    hwfvs, -⟩ := hwf
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                    at hlenvf hhas
                  obtain rfl := hd.unique hdB
                  have hn0 : nn = 0 := by omega
                  subst nn
                  obtain ⟨hηlen, -⟩ := hnc rfl
                  obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa [hexS] using hηlen)
                  /- With `η⃗ = []` the value has no fold anchor. -/
                  obtain rfl : ζ = none := by
                    cases ζ with
                    | none => rfl
                    | some β => exact absurd rfl ((hnc rfl).2.2 (by simp))
                  have e0 : ∀ αs τs, Td.fieldTypesExists 0 αs τs [] = Td.fieldTypes 0 αs τs :=
                    fun αs τs => BC.TypeDecl.fieldTypesExists_replicate_none Td 0 αs τs 0
                  simp only [List.map_nil, e0] at hlenvf hhas
                  have hlenβ'' : βs'.length = Td.lifetimes.length := by omega
                  have hlenT : vs.length = (Td.fieldTypes 0 βs' τs'').length := by
                    rw [hlenvf]
                    simp [BC.TypeDecl.fieldTypes]
                  have hfieldSub : ∀ k (hk : k < vs.length),
                      BC.Subtype D Δ.toBC Γ Α vs[k].toBC
                        ((Td.fieldTypes 0 βs' τs'')[k]'(by omega)) := by
                    intro k hk
                    exact BC.Subtype.trans (hhas trivial k hk (by omega))
                      (hfields k (by simpa [BC.TypeDecl.fieldTypes] using
                        (show k < (Td.fieldTypes 0 βs' τs'').length by omega))).toSubtype
                  obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ :=
                    BC.Ty.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hd.unique hd'
                  have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := hvalid.2.2.2.2
                  have hallA := hallτ'
                  rw [BC.Ty.ValidLifetimes_adt] at hallA
                  have hallF : ∀ k (hk : k < (Td.fieldTypes 0 βs' τs'').length),
                      BC.Ty.ValidLifetimes Γ' (Td.fieldTypes 0 βs' τs'')[k] := fun k hk =>
                    BC.TypeDecl.fieldTypes_allLive (liveLfts_of_validOrBound hallA.1)
                      (tysValidLifetimes_of_mem hallA.2) 0 (List.getElem_mem hk)
                  /- C1 (`reports/bc3-wC-m485.md`): the re-headed fold does not keep its fields,
                     which are typed only at the round trip's index `Α`; each field is realized
                     exactly against its new field type, through the `Value.adtCount` component
                     of the measure, so the new fold's fields are typed at `∅` by reflexivity. -/
                  have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
                    have := Values.adtCount_get_le vs i hi
                    simp only [Value.adtCount] at hA
                    omega
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).toBC = (Td.fieldTypes 0 βs' τs'')[j]'(by omega)) ∧
                        Values.AllValidLifetimesH Γ' Γh outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) ∧
                        Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, fun _ hj _ => by omega⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiT : i < (Td.fieldTypes 0 βs' τs'').length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut, hvalidOut,
                            hcleanOut, hrcOut, hkeptsOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hσsub := hfieldSub i hiElem
                        obtain ⟨out, hsubOut, htoOut, -,
                            -, hvalidOne, hcleanOne, hrcOne, hkeptOne⟩ :=
                          (iha _ (hlt i hiElem) _).1 (Nat.le_refl _) hΛi rfl
                            (Values.WellFormed.get hwfvs i hiElem)
                            (fun η hη => hHL η (by
                              simp only [Value.hidden, List.mem_append]
                              first
                              | exact Values.mem_hidden_of_getElem hiElem hη
                              | exact Or.inr (Values.mem_hidden_of_getElem hiElem hη)))
                            (Values.anchorsDead_get hAD.2 i hiElem)
                            (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                            (hallF i hiT)
                            (hσsub.toTransFreeRec hD ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBCWF
                              ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBC_closed
                              ((hσsub.closed_iff hD).mp
                                ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBC_closed))
                            (Nat.lt_succ_self _)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut hvalidOne,
                          ?_, ?_, ?_⟩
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
                          · have h := hkeptsOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rwa [List.getElem_append_left (by omega)]
                          · have hjiEq : j = i := by omega
                            subst j
                            simp only [List.get_eq_getElem]
                            have hlast : (outs ++ [out])[i]'hjOut = out := by
                              simp [hlenOut]
                            rw [hlast]
                            exact hkeptOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut, hvalidOut,
                      hcleanOut, hrcOut, hkeptsOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  rw [htakeVs] at hrcOut
                  have htos' : ∀ k (hk : k < outs.length),
                      outs[k].toBC = (Td.fieldTypes 0 βs' τs'')[k]'(by omega) := fun k hk => by
                    simpa only [List.get_eq_getElem] using htosOut k (by omega) hk
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ Α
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
                  have hsubV : Subtype D Δ Γ Α Λ
                      (.adt T 0 false (some (lfts, θ₀)) τs' vs [] none φ)
                      (.adt T 0 false (some (βs', θ₀)) τs'' outs [] none φ) :=
                    .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                      (fun xs θ ys θ' hx hy => by
                        simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
                        obtain ⟨rfl, rfl⟩ := hx
                        obtain ⟨rfl, rfl⟩ := hy
                        rw [coeLfts_eq_map, coeLfts_eq_map]
                        exact ⟨rfl, hsubBC⟩)
                      (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => (h rfl).elim)
                      (by omega) (fun k hk => hsubs k hk)
                      (fun _ => ⟨Td, βs', θ₀, rfl, fun h => absurd h (by decide), hd, hlenβ'', hnnlt,
                        by simp [hexS],
                        fun τf hτf k hk hk' => by
                          subst hτf
                          rw [show (List.map some ([] : List Lifetime)) = List.replicate 0 none from rfl,
                            BC.TypeDecl.substParamsExists_replicate_none]
                          simp only [BC.TypeDecl.subst_field_getElem, BC.LftCtx.killOpt]
                          rw [htos' k hk]
                          exact .refl⟩)
                  refine ⟨.adt T 0 false (some (βs', θ₀)) τs'' outs [] none φ, hsubV,
                    (by simp only [Value.toBC, coeLfts_eq_map]),
                    (hwfSource.subtype hD hsubV hHL), ?_, ?_, ?_,
                    by simpa only [Value.resTrueCount] using hrcOut, ?_⟩
                  · have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork, BC.Ty.tuple.sizeOf_spec] at h₁
                    have h₂ := sizeOf_le_map_ofOpt βs'
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.adt.sizeOf_spec, Option.map_some, Option.some.sizeOf_spec]
                    omega
                  · refine ⟨liveLfts_of_validOrBound hallA.1, ?_, hvalid.2.2.1, hvalid.2.2.2.1,
                      hvalidOut⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact hallA.2 _ (List.getElem_mem hj)
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
                  · refine ⟨?_, fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
                        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
                      fun hd => by
                        simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
                        have hk := Values.acKept_of_get (outs := outs) (by simp [hlenOut])
                          (fun j _ hj' {_} hdj => by
                            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                              (by simpa only [List.get_eq_getElem] using hdj)) hd.2
                        exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
                      Value.FoldFieldsKeptV.of_fields_plain rfl rfl
                        (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
                        (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
                        (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.1),
                      Value.FFKept.adt (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.1)
                        (fun αs θ₁ T_d' _ hhd hT k hk hk' => by
                          simp only [Option.some.injEq, Prod.mk.injEq] at hhd
                          obtain ⟨rfl, rfl⟩ := hhd
                          obtain rfl := hd.unique hT
                          simp only [HasType, List.map_nil, e0, BC.LftCtx.killOpt]
                          rw [htos' k hk]
                          exact .refl),
                      Value.ViewKept.of_to_adtFalse_empty (fun _ => rfl)
                        (fun _ hf => by simp [InvisibleBorrowsAt.FoldedHiding] at hf)
                        (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr)
                        (fun _ k hk _ ho => by
                          simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho
                          exact ho.2)
                        hlenOut.symm (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.2)
                        (fun k hk' a ha => by
                          rw [htos' k hk'] at ha
                          simpa only [Value.toBC, coeLfts_eq_map] using
                            BC.TypeDecl.fieldTypes_lifetimes_sub_adt (T := T)
                              (List.getElem_mem _) ha)⟩
                    intro _ _ _ hle hl hΑ hv
                    refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
                    have hfo := Values.FoldsOk.get hv.2 j (by omega)
                    simp only [Option.toList_none, List.flatMap_nil,
                      BC.LftCtx.extend_nil_nil] at hfo ⊢
                    simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ hfo
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'C
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid', fun _ _ => Nat.le_refl _,
                    Nat.le_refl _, by folds_kept_trivial⟩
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
                    Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | variants | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | consAdt harity hsource htarget hdB hlenβ' hlenτ hargs hwfArgs hnidx hex hfieldTypes hlenυ
              hfields =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i _ _ αs τs vs ηs ζ φ _ hv hlenv htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT; subst hn; subst hτs; subst hμ
                  subst hv
                  classical
                  have hwfSource := hwf
                  obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, hcons, -, -, -, -,
                    hwfvs₁, -⟩ := hwf
                  have hnone := hshape.mp rfl
                  subst αs
                  obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
                  obtain rfl := hd.unique hdB
                  have hlenβ'' : βs'.length = T_d.lifetimes.length := hlenβ'
                  have e : T_d.fieldTypesExists n βs' τs'' [] = T_d.fieldTypes n βs' τs'' :=
                    BC.TypeDecl.fieldTypesExists_replicate_none T_d n βs' τs'' 0
                  have hlenT : vs.length = (T_d.fieldTypes n βs' τs'').length := by
                    have : (T_d.fieldTypes n βs' τs'').length = (T_d.ctor n).fields.length := by
                      simp [BC.TypeDecl.fieldTypes, BC.Constructor.types]
                    omega
                  have hfieldSub : ∀ k (hk : k < vs.length),
                      BC.Subtype D Δ.toBC Γ Α vs[k].toBC
                        ((T_d.fieldTypes n βs' τs'')[k]'(by omega)) := by
                    intro k hk
                    have h := (hfields k (by omega)).toSubtype
                    rw [← htos k hk] at h
                    simpa only [BC.TypeDecl.subst_field_getElem] using h
                  obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ :=
                    BC.Ty.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hd.unique hd'
                  have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := hvalid.2
                  have hallA := hallτ'
                  rw [BC.Ty.ValidLifetimes_adt] at hallA
                  have hallF : ∀ k (hk : k < (T_d.fieldTypes n βs' τs'').length),
                      BC.Ty.ValidLifetimes Γ' (T_d.fieldTypes n βs' τs'')[k] := fun k hk =>
                    BC.TypeDecl.fieldTypes_allLive (liveLfts_of_validOrBound hallA.1)
                      (tysValidLifetimes_of_mem hallA.2) n (List.getElem_mem hk)
                  /- C1 (`reports/bc3-wC-m485.md`): the new fold does not keep the constructed
                     value's fields, which are typed only at `Α` against the field types; each
                     field is realized exactly, through the `Value.adtCount` component of the
                     measure, so the fold's fields are typed at `∅` by reflexivity. -/
                  have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
                    have := Values.adtCount_get_le vs i hi
                    simp only [Value.adtCount] at hA
                    omega
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (outs.get ⟨j, hjOut⟩).toBC = (T_d.fieldTypes n βs' τs'')[j]'(by omega)) ∧
                        Values.AllValidLifetimesH Γ' Γh outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) ∧
                        Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, fun _ hj _ => by omega⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiT : i < (T_d.fieldTypes n βs' τs'').length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut, hvalidOut,
                            hcleanOut, hrcOut, hkeptsOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hσsub := hfieldSub i hiElem
                        obtain ⟨out, hsubOut, htoOut, -,
                            -, hvalidOne, hcleanOne, hrcOne, hkeptOne⟩ :=
                          (iha _ (hlt i hiElem) _).1 (Nat.le_refl _) hΛi rfl
                            (Values.WellFormed.get hwfvs₁ i hiElem)
                            (fun η hη => hHL η (by
                              simp only [Value.hidden, List.mem_append]
                              first
                              | exact Values.mem_hidden_of_getElem hiElem hη
                              | exact Or.inr (Values.mem_hidden_of_getElem hiElem hη)))
                            (Values.anchorsDead_get hAD.2 i hiElem)
                            (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                            (hallF i hiT)
                            (hσsub.toTransFreeRec hD ((Values.WellFormed.get hwfvs₁ i hiElem).weak hD).toBCWF
                              ((Values.WellFormed.get hwfvs₁ i hiElem).weak hD).toBC_closed
                              ((hσsub.closed_iff hD).mp
                                ((Values.WellFormed.get hwfvs₁ i hiElem).weak hD).toBC_closed))
                            (Nat.lt_succ_self _)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut hvalidOne,
                          ?_, ?_, ?_⟩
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
                          · have h := hkeptsOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rwa [List.getElem_append_left (by omega)]
                          · have hjiEq : j = i := by omega
                            subst j
                            simp only [List.get_eq_getElem]
                            have hlast : (outs ++ [out])[i]'hjOut = out := by
                              simp [hlenOut]
                            rw [hlast]
                            exact hkeptOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut, hvalidOut,
                      hcleanOut, hrcOut, hkeptsOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  rw [htakeVs] at hrcOut
                  have htos' : ∀ k (hk : k < outs.length),
                      outs[k].toBC = (T_d.fieldTypes n βs' τs'')[k]'(by omega) := fun k hk => by
                    simpa only [List.get_eq_getElem] using htosOut k (by omega) hk
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ Α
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
                  have hsubV : Subtype D Δ Γ Α Λ
                      (.adt T n true none τs' vs [] none false)
                      (.adt T n false (some (βs', .adt T (βs'.map BC.LftVar.ofOpt) τs'')) τs''
                        outs [] none false) :=
                    .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp)
                      (fun h => (h rfl).elim) (by simp) (by simp)
                      (fun _ => ⟨T_d, hd, hex⟩)
                      (by omega) (fun k hk => hsubs k hk)
                      (fun _ => ⟨T_d, βs', _, rfl, fun _ => rfl, hd, hlenβ'', hnnlt, by simp [hex],
                        fun τf hτf k hk hk' => by
                          subst hτf
                          rw [show (List.map some ([] : List Lifetime)) = List.replicate 0 none from rfl,
                            BC.TypeDecl.substParamsExists_replicate_none]
                          simp only [BC.TypeDecl.subst_field_getElem, BC.LftCtx.killOpt]
                          rw [htos' k hk]
                          exact .refl⟩)
                  refine ⟨.adt T n false (some (βs', .adt T (βs'.map BC.LftVar.ofOpt) τs'')) τs''
                      outs [] none false, hsubV,
                    (by simp only [Value.toBC, coeLfts_eq_map]),
                    (hwfSource.subtype hD hsubV hHL), ?_, ?_, ?_,
                    by simpa only [Value.resTrueCount] using hrcOut, ?_⟩
                  · have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork, BC.Ty.tuple.sizeOf_spec] at h₁
                    have h₂ := sizeOf_le_map_ofOpt βs'
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.adt.sizeOf_spec, Option.map_some, Option.map_none,
                      Option.some.sizeOf_spec, Option.none.sizeOf_spec]
                    omega
                  · have hθ := hallτ'
                    refine ⟨liveLfts_of_validOrBound hallA.1, ?_,
                      (by simpa only [coeLfts_eq_map] using hθ), hvalid.1, hvalidOut⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact hallA.2 _ (List.getElem_mem hj)
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
                  · refine ⟨?_, fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
                        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
                      fun hd => by
                        simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
                        have hk := Values.acKept_of_get (outs := outs) (by simp [hlenOut])
                          (fun j _ hj' {_} hdj => by
                            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                              (by simpa only [List.get_eq_getElem] using hdj)) hd.2
                        exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
                      Value.FoldFieldsKeptV.of_fields_plain rfl rfl
                        (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
                        (fun _ _ _ _ _ _ _ _ h => by cases h)
                        (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.1),
                      Value.FFKept.adt (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.1)
                        (fun αs θ₁ T_d' _ hhd hT k hk hk' => by
                          simp only [Option.some.injEq, Prod.mk.injEq] at hhd
                          obtain ⟨rfl, rfl⟩ := hhd
                          obtain rfl := hd.unique hT
                          simp only [HasType, List.map_nil, e, BC.LftCtx.killOpt]
                          rw [htos' k hk]
                          exact .refl),
                      Value.ViewKept.of_to_adtFalse_empty (fun _ => rfl)
                        (fun _ hf => by simp [InvisibleBorrowsAt.FoldedHiding] at hf)
                        (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr)
                        (fun _ k hk _ ho => by
                          simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho
                          exact ho)
                        hlenOut.symm (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.2)
                        (fun k hk' a ha => by
                          rw [htos' k hk'] at ha
                          simpa only [Value.toBC, coeLfts_eq_map] using
                            BC.TypeDecl.fieldTypes_lifetimes_sub_adt (T := T)
                              (List.getElem_mem _) ha)⟩
                    intro _ _ _ hle hl hΑ hv
                    refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
                    have hfo := Values.FoldsOk.get hv.2 j (by omega)
                    simp only [Option.toList_none, List.flatMap_nil,
                      BC.LftCtx.extend_nil_nil] at hfo ⊢
                    simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ hfo
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box
                      | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | cons hsource htarget hlenτ hargs hlenυ hfields hwTR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i _ _ αs τs vs ηs ζ φ _ hv hlenTo htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT; subst hn; subst hτs; subst hμ
                  subst hv
                  classical
                  obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, hcons, -, -, -, -,
                    hwfvs₁, -⟩ := hwf
                  have hnone := hshape.mp rfl
                  subst αs
                  obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
                  have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := hvalid.2
                  have hallμs' : BC.Tys.ValidLifetimes Γ' μs' := by
                    avl_simp at hallτ'; exact hallτ'
                  /- The fields are realized through the `Value.adtCount` component of the
                     measure: a field has fewer ADT nodes than the node. -/
                  have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
                    have := Values.adtCount_get_le vs i hi
                    simp only [Value.adtCount] at hA
                    omega
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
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
                          (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.liveTransportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, fun _ hj _ => by omega⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < μs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut, hrcOut, hkeptsOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne, hrcOne, hkeptOne⟩ :=
                          (iha _ (hlt i hiElem) _).1 (Nat.le_refl _) hΛi (htos i hiElem)
                            (Values.WellFormed.get hwfvs₁ i hiElem)
                            (fun η hη => hHL η (by
                              simp only [Value.hidden, List.mem_append]
                              first
                              | exact Values.mem_hidden_of_getElem hiElem hη
                              | exact Or.inr (Values.mem_hidden_of_getElem hiElem hη)))
                            (Values.anchorsDead_get hAD.2 i hiElem)
                            (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                            (BC.Tys.ValidLifetimes.get hallμs' i hiTarget)
                            (hfields i (by omega)) (Nat.lt_succ_self _)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut
                            hvalidOne,
                          ?_, ?_, ?_⟩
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
                          · have h := hkeptsOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rwa [List.getElem_append_left (by omega)]
                          · have hjiEq : j = i := by omega
                            subst j
                            simp only [List.get_eq_getElem]
                            have hlast : (outs ++ [out])[i]'hjOut = out := by
                              simp [hlenOut]
                            rw [hlast]
                            exact hkeptOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut, hrcOut, hkeptsOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : μs'.take vs.length = μs' :=
                    (List.take_eq_self_iff μs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  rw [htakeVs] at hrcOut
                  have hbcWork := bcListWork_le_sizeOf μs'
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ Α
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
                        (List.replicate T_d.lifetimes.length none) τs'').length),
                      CompatType D outs[k] (T_d.fieldTypes n
                        (List.replicate T_d.lifetimes.length none) τs'')[k] := by
                    intro k hk hk'
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ :=
                      BC.Ty.WellFormedL.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    have hto' : outs[k].toBC = μs'[k]'(by omega) :=
                      htosOut k (by omega) (by omega)
                    simpa only [CompatType, hto'] using (hcμ k hk' (by omega)).symm
                  refine ⟨.adt T n true none τs'' outs [] none false,
                    .adt rfl rfl (by simp) (by simp) hlenτ hargs
                      (by simp) (fun h => (h rfl).elim) (by simp) (by simp) (fun h => (h rfl).elim)
                      (by omega) (fun k hk => hsubs k hk)
                      (by simp),
                    (by
                      simp only [Value.toBC]
                      exact congrArg (BC.Ty.cons T n τs'')
                        (Values.toBC_map_eq (by omega)
                          (fun k hk => htosOut k (by omega) (by omega)))),
                    ?_, ?_, ?_, ?_, ?_⟩
                  · obtain ⟨_, ⟨_, hd', _, _, hlenμ, _⟩, _⟩ :=
                      BC.Ty.WellFormedL.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    refine ⟨T_d, hd, by simp, by simp, by omega, hnnlt, fun _ => ⟨rfl, rfl, rfl⟩,
                      by simp, ?_, ?_, by simp, hwfOut, (BC.Ty.WellFormed.cons_iff.mp hwfτ'C).1⟩
                    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
                      omega
                    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
                      exact hcompatOut
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.cons.sizeOf_spec]
                    omega
                  · exact ⟨by simp [BC.LftValid], hvalidOut⟩
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
                  · refine ⟨by simpa only [Value.resTrueCount] using hrcOut, ?_,
                      fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
                        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
                      fun hd => by
                        simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
                        have hk := Values.acKept_of_get (outs := outs) (by simp [hlenOut])
                          (fun j _ hj' {_} hdj => by
                            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                              (by simpa only [List.get_eq_getElem] using hdj)) hd.2
                        exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
                      Value.FoldFieldsKeptV.of_fields_plain rfl rfl
                        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
                        (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.1),
                      Value.FFKept.adt (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.1)
                        (fun _ _ _ h => absurd h (by decide)),
                      Value.ViewKept.of_adtTrue hlenOut.symm (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.2)⟩
                    intro _ _ _ hle hl hΑ hv
                    refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
                    have hfo := Values.FoldsOk.get hv.2 j (by omega)
                    simp only [Option.toList_none, List.flatMap_nil, List.map_nil,
                      BC.LftCtx.extend_nil_nil] at hfo ⊢
                    simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ hfo
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box
                      | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | variants hsource htarget hcore hcont hlens hpt =>
              rename_i T τs τs' V V'
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he,
                      fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  simp at htype
              case variants =>
                  intro T₀ m τs₀ vs V₀ hv hτ
                  injection hτ with hT hτs hV
                  subst hT hτs hV
                  have hwf₀ := hwf
                  rw [hv] at hwf₀
                  obtain ⟨hnone0, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hwf₀
                  obtain ⟨-, ⟨T_d', hd', -, hlenV₀, -, -⟩, -⟩ :=
                    BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
                  obtain rfl := hd.unique hd'
                  rw [List.length_set] at hlenV₀
                  have hlkV : BC.Variants.lookup (V₀.set m (some (vs.map Value.toBC))) m =
                      some (vs.map Value.toBC) :=
                    BC.Variants.lookup_set_self (by omega)
                  obtain ⟨μs, hμ⟩ := Option.ne_none_iff_exists'.mp
                    (hcont m (by rw [hlkV]; exact Option.some_ne_none _))
                  have hlenμ : vs.length = μs.length := by
                    simpa only [List.length_map] using hlens m _ _ ⟨hlkV, hμ⟩
                  refine variantsToVariants hv rfl hμ ?_ ?_ ?_ hlenμ ?_
                  · intro i hi
                    have him : i ≠ m := by
                      rintro rfl
                      exact hi hnone0
                    exact hcont i (by rwa [BC.Variants.lookup_set_ne him])
                  · intro i υs υs' h
                    have him : i ≠ m := by
                      rintro rfl
                      rw [hnone0] at h
                      cases h.1
                    exact hlens i υs υs' ⟨by rw [BC.Variants.lookup_set_ne him]; exact h.1, h.2⟩
                  · intro i υs υs' h k hk hk'
                    have him : i ≠ m := by
                      rintro rfl
                      rw [hnone0] at h
                      cases h.1
                    exact (hpt i υs υs'
                      ⟨by rw [BC.Variants.lookup_set_ne him]; exact h.1, h.2⟩ k hk hk').toSubtype
                  · intro k hk hk'
                    have h := (hpt m _ _ ⟨hlkV, hμ⟩ k (by simpa using hk) hk').toSubtype
                    rw [List.getElem_map] at h
                    exact h
              case shrLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | cons | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible
                  | shrBorrow | deadShrBorrow | box | bot =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | consVariants hsource htarget hcore hlk hlenυ hfields =>
              rename_i T n τs τs' υs υs' V'
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he,
                      fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i T₀ n₀ αs τs₀ vs ηs ζ φ flds hv hlenTo htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT hn hτs hμ
                  have hwf₀ := hwf
                  rw [hv] at hwf₀
                  obtain ⟨_, _, _, _, _, _, hcons, -⟩ := hwf₀
                  obtain ⟨rfl, -, -⟩ := hcons rfl
                  refine adtToVariants hv rfl (by simp only [BC.Ty.shape]) hlk (by omega) ?_
                  intro k hk hk'
                  rw [htos k hk]
                  exact (hfields k (by omega)).toSubtype
              case shrLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | variants | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible
                  | shrBorrow | deadShrBorrow | box | bot =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | variantsAdt hsource htarget hcore hdB hex hlens hpt =>
              rename_i T T_d αs' τs τs' V
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he,
                      fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  simp at htype
              case variants =>
                  clear variantsToVariants variantsToCons adtToVariants
                  intro T₀ m τs₀ vs V₀ hv hτ
                  injection hτ with hT hτs hV
                  subst hT hτs hV
                  subst hv
                  have hwfSrc := hwf
                  obtain ⟨-, ⟨T_d₀, hd, hn, hVwf, -⟩, hwfvs⟩ := hwf
                  obtain rfl := hdB.unique hd
                  obtain ⟨-, ⟨T_d₁, hd₁, -, hlenV₀, -, -⟩, -⟩ :=
                    BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
                  obtain rfl := hdB.unique hd₁
                  rw [List.length_set] at hlenV₀
                  have hlkV : BC.Variants.lookup (V₀.set m (some (vs.map Value.toBC))) m =
                      some (vs.map Value.toBC) :=
                    BC.Variants.lookup_set_self (by omega)
                  have hexm : T_d.ctorExists m = [] := hex m _ hlkV
                  have hlenF : vs.length = (T_d.fieldTypes m αs' τs').length := by
                    simpa only [List.length_map] using hlens m _ hlkV
                  have hhas : ∀ k (hk : k < vs.length)
                      (hk' : k < (T_d.fieldTypes m αs' τs').length),
                      BC.Subtype D Δ.toBC Γ Α vs[k].toBC (T_d.fieldTypes m αs' τs')[k] := by
                    intro k hk hk'
                    have h := (hpt m _ hlkV k (by simpa using hk) hk').toSubtype
                    rw [List.getElem_map] at h
                    exact h
                  have hsh := (BC.Subtype.toCompat hD hsubBC hwfτC).toShape
                  simp only [BC.Ty.shape, BC.Shape.adt.injEq] at hsh
                  obtain ⟨⟨T_d₂, hd₂, hlenα, -⟩, hargsWF', -⟩ :=
                    BC.Ty.WellFormed.adt_iff.mp hwfτ'C
                  obtain rfl := hdB.unique hd₂
                  obtain ⟨hlenτ, hargs⟩ := BC.Tys.compat_of_shape
                    (BC.Ty.WellFormed.variants_inv hVwf).1 hargsWF' hsh.2
                  have hlenα' : αs'.length = T_d.lifetimes.length := by
                    simpa using hlenα.symm
                  have hallA := hallτ'
                  rw [BC.Ty.ValidLifetimes_adt] at hallA
                  have hallF : BC.Tys.ValidLifetimes Γ' (T_d.fieldTypes m αs' τs') :=
                    tysValidLifetimes_of_mem fun t ht =>
                      BC.TypeDecl.fieldTypes_allLive (liveLfts_of_validOrBound hallA.1)
                        (tysValidLifetimes_of_mem hallA.2) m ht
                  /- C1 (`reports/bc3-wC-m485.md`): the new fold does not keep the fields of
                     the set of variants, which are typed only at `Α` against the field
                     types; each field is realized exactly, through the `Value.adtCount`
                     component of the measure, so the fold's fields are typed at `∅` by
                     reflexivity. -/
                  have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
                    have := Values.adtCount_get_le vs i hi
                    simp only [Value.adtCount] at hA
                    omega
                  obtain ⟨outs, hlenOut, hsubs, hmapOut, hvalidOut, hcleanOut, hrcOut,
                      hkepts⟩ :=
                    buildFields (Λ₁ := Λ) vs _ hlt hΛ hlenF hwfvs hvalid.1 hHL hAD hallF hhas
                      (by simpa only [Value.resTrueCount] using hk)
                  have htos' : ∀ k (hk : k < outs.length),
                      outs[k].toBC = (T_d.fieldTypes m αs' τs')[k]'(by omega) := fun k hk => by
                    simp only [← hmapOut, List.getElem_map]
                  have e : T_d.fieldTypesExists m αs' τs' [] = T_d.fieldTypes m αs' τs' :=
                    BC.TypeDecl.fieldTypesExists_replicate_none T_d m αs' τs' 0
                  have hsubV : Subtype D Δ Γ Α Λ (.variants T m τs vs V₀)
                      (.adt T m false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs'
                        outs [] none false) :=
                    .variantsAdt rfl rfl hlenτ hargs hlenOut hsubs hdB hlenα' hn hexm rfl
                      (fun k hk hk' => by
                        simp only [BC.TypeDecl.subst_field_getElem]
                        rw [htos' k hk]
                        exact .refl)
                  refine ⟨_, hsubV, (by simp only [Value.toBC, coeLfts_eq_map]),
                    hwfSrc.subtype hD hsubV hHL, ?_, ?_, ?_, ?_,
                    Value.TransportKeptF.variants_to_adt hlenOut.symm hkepts ?_
                      (fun _ k hk' a ha => by
                        rw [htos' k hk'] at ha
                        simpa only [Value.toBC, coeLfts_eq_map] using
                          BC.TypeDecl.fieldTypes_lifetimes_sub_adt (T := T)
                            (List.getElem_mem _) ha)⟩
                  · have h₁ := bcListWork_le_sizeOf τs'
                    have h₂ := sizeOf_le_map_ofOpt αs'
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.adt.sizeOf_spec, Option.map_some, Option.some.sizeOf_spec]
                    omega
                  · exact ⟨liveLfts_of_validOrBound hallA.1, fun τ hτ => hallA.2 τ hτ, hallτ',
                      by simp [BC.LftValid], hvalidOut⟩
                  · intro Alpha hdead
                    simpa only [Value.hardCount] using hcleanOut Alpha hdead
                  · simpa only [Value.resTrueCount] using hrcOut
                  · intro αs θ₁ T_d' _ hhd hT k hk hk'
                    simp only [Option.some.injEq, Prod.mk.injEq] at hhd
                    obtain ⟨rfl, rfl⟩ := hhd
                    obtain rfl := hdB.unique hT
                    simp only [HasType, List.map_nil, e, BC.LftCtx.killOpt]
                    rw [htos' k hk]
                    exact .refl
              case shrLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | cons | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible
                  | shrBorrow | deadShrBorrow | box | bot =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | adtVariants hsource htarget hcore hdB hone hex hlk hlen hfields =>
              rename_i T T_d αs τs τs' υs' V'
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he,
                      fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i T₀ nn αs? τs₀ vs ηs ζ φ hv hτ
                  have hwf₀ := hwf
                  rw [hv] at hwf₀
                  have hsome : ∃ p, αs? = some p := by
                    cases αs? with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf₀
                        simp at hshape
                    | some p => exact ⟨p, rfl⟩
                  obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
                  simp only [Option.map_some, Option.getD_some] at hτ
                  injection hτ with hT hβ hτs'
                  subst hT; subst hτs'
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst αs
                  obtain ⟨T_d₀, hd, -, -, -, hnnlt, -, hnc, hlenvf, -, hhasvs, -, -⟩ := hwf₀
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                    at hlenvf hhasvs
                  obtain rfl := hdB.unique hd
                  obtain rfl : nn = 0 := by rw [hone] at hnnlt; omega
                  obtain ⟨hηlen, -, hζne⟩ := hnc rfl
                  obtain rfl : ηs = [] :=
                    List.eq_nil_of_length_eq_zero (by simpa [hex] using hηlen)
                  obtain rfl : ζ = none := by
                    by_contra hne
                    exact hζne hne rfl
                  have e0 : T_d.fieldTypesExists 0 lfts τs [] = T_d.fieldTypes 0 lfts τs :=
                    BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 lfts τs 0
                  simp only [List.map_nil, e0] at hlenvf hhasvs
                  refine adtToVariants hv rfl (by simp only [BC.Ty.shape]) hlk (by omega) ?_
                  intro i hi hi'
                  exact BC.Subtype.trans (hhasvs trivial i hi (by omega))
                    (hfields i (by omega)).toSubtype
              case shrLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons
                  | variants | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible
                  | shrBorrow | deadShrBorrow | box | bot =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | variantsStruct hsource htarget hcore hdB hone hex hlens hpt =>
              rename_i T T_d τs τs' υs' V
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he,
                      fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  simp at htype
              case variants =>
                  intro T₀ m τs₀ vs V₀ hv hτ
                  injection hτ with hT hτs hV
                  subst hT hτs hV
                  have hwf₀ := hwf
                  rw [hv] at hwf₀
                  obtain ⟨-, ⟨T_d₀, hd, hn, hVwf, -⟩, -⟩ := hwf₀
                  obtain rfl := hdB.unique hd
                  obtain ⟨-, ⟨T_d₁, hd₁, -, hlenV₀, -, -⟩, -⟩ :=
                    BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
                  obtain rfl := hdB.unique hd₁
                  rw [List.length_set] at hlenV₀
                  obtain rfl : m = 0 := by rw [hone] at hn; omega
                  have hlkV : BC.Variants.lookup (V₀.set 0 (some (vs.map Value.toBC))) 0 =
                      some (vs.map Value.toBC) :=
                    BC.Variants.lookup_set_self (by omega)
                  refine variantsToCons hv rfl
                    (by simpa only [List.length_map] using hlens _ hlkV) ?_
                  intro k hk hk'
                  have h := (hpt _ hlkV k (by simpa using hk) hk').toSubtype
                  rw [List.getElem_map] at h
                  exact h
              case shrLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | cons | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible
                  | shrBorrow | deadShrBorrow | box | bot =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | variantsCons hsource htarget hcore hothers hlens hpt =>
              rename_i T n τs τs' υs' V
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case fnPtr =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intro _ _ _ _ hv he
                  subst hv
                  exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he,
                      fnPtrForeignHead])).elim
              case litVisible | ifThenElseTrue | ifThenElseFalse =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i he
                  cases he
              case resBorrowMutable =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  simp only [reduceCtorEq] at *
              case resLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  subst_vars
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
              case mutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
                  simp only [Value.liveTransportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  simp at htype
              case variants =>
                  intro T₀ m τs₀ vs V₀ hv hτ
                  injection hτ with hT hτs hV
                  subst hT hτs hV
                  have hwf₀ := hwf
                  rw [hv] at hwf₀
                  obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hwf₀
                  obtain ⟨-, ⟨T_d', hd', -, hlenV₀, -, -⟩, -⟩ :=
                    BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
                  obtain rfl := hd.unique hd'
                  rw [List.length_set] at hlenV₀
                  have hlkV : BC.Variants.lookup (V₀.set m (some (vs.map Value.toBC))) m =
                      some (vs.map Value.toBC) :=
                    BC.Variants.lookup_set_self (by omega)
                  have hmn : m = n := by
                    by_contra hne
                    rw [hothers m hne] at hlkV
                    cases hlkV
                  subst hmn
                  refine variantsToCons hv rfl
                    (by simpa only [List.length_map] using hlens _ hlkV) ?_
                  intro k hk hk'
                  have h := (hpt _ hlkV k (by simpa using hk) hk').toSubtype
                  rw [List.getElem_map] at h
                  exact h
              case shrLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt
                  | cons | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible
                  | shrBorrow | deadShrBorrow | box | bot =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  simp only [reduceCtorEq] at *
              case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
                  | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i htype
                  cases htype
              case cyclicResLoanHidden =>
                  clear buildFields variantsToVariants variantsToCons adtToVariants
                  intros
                  rename_i hv htype
                  subst hv
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
          | adtStruct harity hsource htarget hdB hlenαB hlen1 hex hlenτsτs'' hhdr hftypes hlenυ hfields hwSR
              hwTR =>
              clear buildFields variantsToVariants variantsToCons adtToVariants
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
                  exact hideReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
                    fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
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
              case pinnedMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i _ nn αs τs vs ηs ζ φ hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
                  simp only [Option.map_some, Option.getD_some] at hτ
                  injection hτ with hT hβ hτs'
                  subst hT; subst hτs'
                  rw [coeLfts_eq_map, BC.LftVar.map_ofOpt_inj] at hβ
                  subst βs
                  classical
                  obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, -, hnc, hlenvf, -, hhasvs,
                    hwfvs, -⟩ := hwf
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                    at hlenvf hhasvs
                  obtain rfl := hd.unique hdB
                  obtain rfl : nn = 0 := by rw [hlen1] at hnnlt; omega
                  obtain ⟨hηlen, -⟩ := hnc rfl
                  obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa [hex] using hηlen)
                  have e0 : T_d.fieldTypesExists 0 lfts τs' [] = T_d.fieldTypes 0 lfts τs' :=
                    BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 lfts τs' 0
                  simp only [List.map_nil, e0] at hlenvf hhasvs
                  /- `W`: with `η⃗ = []` the value has no fold anchor, so the fields typed in
                     `kill(Γ, ζ)` are typed in `Γ`. -/
                  have hhasΓ : ∀ k (hk : k < vs.length)
                      (hk' : k < (T_d.fieldTypes 0 lfts τs').length),
                      HasType D Δ Γ Α vs[k] (T_d.fieldTypes 0 lfts τs')[k] := by
                    intro k hk hk'
                    have h := hhasvs trivial k hk hk'
                    cases ζ with
                    | none => exact h
                    | some β => exact absurd rfl ((hnc rfl).2.2 (by simp))
                  have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs :=
                    hvalid.2.2.2.2
                  have hallυs : BC.Tys.ValidLifetimes Γ' υs := by
                    avl_simp at hallτ'; exact hallτ'
                  have hlt : ∀ i (hi : i < vs.length), vs[i].adtCount < a := fun i hi => by
                    have := Values.adtCount_get_le vs i hi
                    simp only [Value.adtCount] at hA
                    omega
                  have hfieldSub : ∀ i (hi : i < vs.length),
                      BC.Subtype D Δ.toBC Γ Α vs[i].toBC (υs[i]'(by
                          rw [← hlenυ, ← hlenvf]; exact hi)) := by
                    intro i hi
                    have hiField :
                        i < (T_d.fieldTypes 0 lfts τs').length := by
                      rw [← hlenvf]; exact hi
                    exact BC.Subtype.trans (hhasΓ i hi hiField)
                      (hfields i hiField).toSubtype
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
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
                          (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.liveTransportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _), Nat.zero_le _, fun _ hj _ => by omega⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiυ : i < υs.length := by
                          rw [← hlenυ, ← hlenvf]; exact hiElem
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut, hrcOut, hkeptsOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hσsub := hfieldSub i hiElem
                        have hσwf : BC.Ty.WellFormedL D Δ.toBC vs[i].toBC :=
                          (Values.WellFormed.get hwfvs i hiElem).toBC
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne, hrcOne, hkeptOne⟩ :=
                          (iha _ (hlt i hiElem) _).1 (Nat.le_refl _) hΛi rfl
                            (Values.WellFormed.get hwfvs i hiElem)
                            (fun η hη => hHL η (by
                              simp only [Value.hidden, List.mem_append]
                              first
                              | exact Values.mem_hidden_of_getElem hiElem hη
                              | exact Or.inr (Values.mem_hidden_of_getElem hiElem hη)))
                            (Values.anchorsDead_get hAD.2 i hiElem)
                            (Values.AllValidLifetimesH.get hvalidvs i hiElem)
                            (BC.Tys.ValidLifetimes.get hallυs i hiυ)
                            (hσsub.toTransFreeRec hD ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBCWF
                              ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBC_closed
                              ((hσsub.closed_iff hD).mp
                                ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBC_closed))
                            (Nat.lt_succ_self _)
                            (le_trans (Values.resTrueCount_get_le vs i hiElem)
                              (by simpa only [Value.resTrueCount] using hk))
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimesH.append_one hvalidOut
                            hvalidOne,
                          ?_, ?_, ?_⟩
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
                          · have h := hkeptsOut j hji (by omega)
                            simp only [List.get_eq_getElem] at h ⊢
                            rwa [List.getElem_append_left (by omega)]
                          · have hjiEq : j = i := by omega
                            subst j
                            simp only [List.get_eq_getElem]
                            have hlast : (outs ++ [out])[i]'hjOut = out := by
                              simp [hlenOut]
                            rw [hlast]
                            exact hkeptOne
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut, hrcOut, hkeptsOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : υs.take vs.length = υs :=
                    (List.take_eq_self_iff υs).mpr (by
                      rw [← hlenυ, ← hlenvf])
                  rw [htakeVs, htakeTargets] at hworkOut
                  rw [htakeVs] at hrcOut
                  have hbcWork := bcListWork_le_sizeOf υs
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ Α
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
                      (hk' : k < (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'').length),
                      CompatType D outs[k]
                        (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'')[k] := by
                    intro k hk hk'
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ :=
                      BC.Ty.WellFormedL.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    have hto' : outs[k].toBC =
                        υs[k]'(by rw [← hlenυ, ← hlenvf]; omega) :=
                      htosOut k (by omega) (by omega)
                    simpa only [CompatType, hto'] using (hcμ k hk' (by omega)).symm
                  refine ⟨.adt T 0 true none τs'' outs [] none false,
                    .adt rfl rfl (by simp) (by simp) hlenτsτs'' hhdr
                      (by simp) (fun h => (h rfl).elim) (by simp) (by simp)
                      (fun _ => ⟨T_d, hd, hex⟩)
                      (by omega) (fun k hk => hsubs k hk)
                      (by simp),
                    (by
                      simp only [Value.toBC]
                      exact congrArg (BC.Ty.cons T 0 τs'')
                        (Values.toBC_map_eq (by omega)
                          (fun k hk => htosOut k (by omega) (by omega)))),
                    ?_, ?_, ?_, ?_, ?_⟩
                  · refine ⟨T_d, hd, by simp, by simp, by omega, by omega,
                      fun _ => ⟨rfl, rfl, rfl⟩, by simp, ?_, ?_, by simp, hwfOut,
                      (BC.Ty.WellFormed.cons_iff.mp hwfτ'C).1⟩
                    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
                      rw [hlenOut, hlenvf]
                      simp [BC.TypeDecl.fieldTypes]
                    · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
                      exact hcompatOut
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.liveTransportWork, bcValueWork,
                      BC.Ty.cons.sizeOf_spec, Option.map_some, Option.map_none,
                      Option.none.sizeOf_spec, Option.some.sizeOf_spec]
                    omega
                  · exact ⟨by simp [BC.LftValid], hvalidOut⟩
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
                  · refine ⟨by simpa only [Value.resTrueCount] using hrcOut, ?_,
                      fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
                        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
                      fun hd => by
                        simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
                        have hk := Values.acKept_of_get (outs := outs) (by simp [hlenOut])
                          (fun j _ hj' {_} hdj => by
                            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                              (by simpa only [List.get_eq_getElem] using hdj)) hd.2
                        exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
                      Value.FoldFieldsKeptV.of_fields_plain rfl rfl
                        (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
                        (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.1),
                      Value.FFKept.adt (by simp [hlenOut]) (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.1)
                        (fun _ _ _ h => absurd h (by decide)),
                      Value.ViewKept.of_adtFalse_to_adtTrue hlenOut.symm (fun j _ hj' => by
                          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2.2.2)⟩
                    intro _ _ _ hle hl hΑ hv
                    refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
                    have hfo := Values.FoldsOk.get hv.2 j (by omega)
                    have hnil : ∀ z : Option Lifetime, (z.toList.flatMap fun ζ =>
                        ([] : List Lifetime).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) =
                        [] := fun _ => List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
                    simp only [Option.toList_none, List.flatMap_nil, hnil,
                      BC.LftCtx.extend_nil_nil] at hfo ⊢
                    simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ hfo
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons
                  | variants | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box
                      | bot =>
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
                  exact hideCyclicReservedLoanStep hD hwf hHL hvalid hallτ' hsubBC
        · intro Γ Α Λ₀ Λ v τ τs hA hΛ₀ hΛ hto hwf hHL hAD
            hvalid hallτs hseq hsize hk
          cases τs with
          | nil =>
              exact ⟨v, rfl, hto, hwf, by simp [bcListWork], hvalid,
                fun _ _ => Nat.le_refl _, Nat.le_refl _, by folds_kept_trivial⟩
          | cons τ' τs =>
              have hwfτ : BC.Ty.WellFormedL D Δ.toBC τ :=
                hto ▸ hwf.toBC
              obtain ⟨v₁, hsub₁, hto₁, hwf₁, hwork₁,
                  hvalid₁, hclean₁, hrc₁, hkept₁⟩ :=
                ih.1 (by adt_le) hΛ hto hwf hHL hAD hvalid
                  (hallτs τ' (by simp)) (hseq.1.toTransFreeRec hD (hto ▸ (hwf.weak hD).toBCWF)
                    (hto ▸ (hwf.weak hD).toBC_closed)
                    ((hseq.1.closed_iff hD).mp (hto ▸ (hwf.weak hD).toBC_closed))) (by
                    simp only [bcListWork, List.length_cons] at hsize
                    omega) hk
              have hsub₁Base : Subtype D Δ Γ Α Λ₀ v v₁ :=
                hsub₁.antiLoanSet hΛ₀
              have hΛ₀Next :
                  Λ₀ ∪ v.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.union_subset
                  (Finset.Subset.trans hΛ₀ Finset.subset_union_left)
                  (Finset.Subset.trans hΛ Finset.subset_union_left)
              have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.subset_union_right
              obtain ⟨v_f, hrest, hto_f, hwf_f, hwork_f,
                  hvalid_f, hclean_f, hrc_f, hkept_f⟩ :=
                ih.2 (by adt_le) hΛ₀Next hΛNext hto₁ hwf₁
                  (fun η hη => hHL η (hsub₁.hidden_subset η hη)) (hsub₁.anchorsDead hAD) hvalid₁ (fun t ht => hallτs t (by simp [ht])) hseq.2
                  (by
                    simp only [bcListWork, List.length_cons] at hsize
                    omega) (le_trans hrc₁ hk)
              exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁,
                  ⟨Γh, Value.AllValidLifetimesH.toValid hl hvalid₁⟩, hrest⟩,
                hto_f, hwf_f,
                by simp only [bcListWork] at hwork_f ⊢; omega, hvalid_f,
                fun Alpha hdead =>
                  Nat.le_trans (hclean_f Alpha hdead)
                    (hclean₁ Alpha hdead),
                Nat.le_trans hrc_f hrc₁, hkept₁.trans (fun hvl => (hsub₁.pinOriginW (fun _ => False) hvl).1) hkept_f⟩
  have hwfτ : BC.Ty.WellFormedL D Δ.toBC τ := hto ▸ hwf.toBC
  constructor
  · obtain ⟨v', hsub', hto', hwf', _, hvalid',
      hclean', -, hkept⟩ :=
    (key v.resTrueCount v.adtCount (v.liveTransportWork + bcValueWork τ' + 1)).1
      (Λ := Λ) (Nat.le_refl _) hΛ hto hwf hHL hAD hvalid hallτ'
      (hsub.toTransFreeRec hD (hto ▸ (hwf.weak hD).toBCWF) (hto ▸ (hwf.weak hD).toBC_closed)
        ((hsub.closed_iff hD).mp (hto ▸ (hwf.weak hD).toBC_closed))) (by omega) (Nat.le_refl _)
    exact ⟨v', hsub', hto', hwf', hvalid', hclean', hkept⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨v', hseq', hto', hwf', _, hvalid',
        hclean', -, hkept⟩ :=
      (key v.resTrueCount v.adtCount (v.liveTransportWork + bcListWork τs + τs.length + 1)).2
        (Nat.le_refl _) hΛ₀ hΛ hto hwf hHL hAD hvalid hallτs hseq (by omega) (Nat.le_refl _)
    exact ⟨v', hseq', hto', hwf', hvalid', hclean', hkept⟩

/-- `transportSubtypeBackwardCoreHKeptF` without the fold fields. -/
theorem transportSubtypeBackwardCoreHKept {Δ : TyVarCtx}
    {Γ Γ' Γh : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Ty}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (hto : (v.toBC = τ))
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.TransportKept D Δ Γ Α v') ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Ty},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimesH Γ' Γh ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
        v.TransportKept D Δ Γ Α v') := by
  obtain ⟨h₁, h₂⟩ := transportSubtypeBackwardCoreHKeptF hD hΛ hwf hvalid hl hto hallτ' hsub hHL hAD
  refine ⟨?_, fun hΛ₀ hallτs hseq => ?_⟩
  · obtain ⟨v', hs, he, hw, hv, hc, hk⟩ := h₁
    exact ⟨v', hs, he, hw, hv, hc, hk.toTransportKept⟩
  · obtain ⟨v', hs, he, hw, hv, hc, hk⟩ := h₂ hΛ₀ hallτs hseq
    exact ⟨v', hs, he, hw, hv, hc, hk.toTransportKept⟩

/-- `transportSubtypeBackwardCoreHKept` without the folds-kept guarantee. -/
theorem transportSubtypeBackwardCoreH {Δ : TyVarCtx}
    {Γ Γ' Γh : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Ty}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (hto : (v.toBC = τ))
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Ty},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimesH Γ' Γh ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha)) := by
  have hcore := transportSubtypeBackwardCoreHKeptF hD hΛ hwf hvalid hl hto hallτ' hsub hHL hAD
  refine ⟨?_, ?_⟩
  · obtain ⟨v', hs, he, hw, hv, hc, -⟩ := hcore.1
    exact ⟨v', hs, he, hw, hv, hc⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨v', hs, he, hw, hv, hc, -⟩ := hcore.2 hΛ₀ hallτs hseq
    exact ⟨v', hs, he, hw, hv, hc⟩

/-- `transportSubtypeBackwardCoreH` with a single validity context. -/
theorem transportSubtypeBackwardCore {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Ty}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimes Γ')
    (hto : (v.toBC = τ))
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Ty},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimes Γ' ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha)) := by
  have hcore := transportSubtypeBackwardCoreH (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto hallτ' hsub hHL hAD
  refine ⟨?_, ?_⟩
  · obtain ⟨v', hs, he, hw, hv, hc⟩ := hcore.1
    exact ⟨v', hs, he, hw, hv.valid, hc⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨v', hs, he, hw, hv, hc⟩ := hcore.2 hΛ₀ hallτs hseq
    exact ⟨v', hs, he, hw, hv.valid, hc⟩

/-- The no-hard specialization of exact materialization.
    Validity may instead be required in an independent original or frozen-only
    context Γ'. The result retains its physical subtyping sequence, permissive
    WF at the supplied observer index, every checking-context hard-count
    bound, the source's folded values (`Value.FoldsKept`) and its contained fold anchors
    (`Value.ACKept`).
    `transportSubtypeBackwardCore` handles hard pending endpoints too. -/
theorem transportNoHardSubtypeSequenceBackwardKept {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hnh : v.NoHardPendingIn Γ)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.FoldsKept D Δ Γ Α v' ∧ v.ACKept v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hallτs hseq
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv.valid, ?_, hkept.1, hkept.2.2.1⟩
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

/-- `transportNoHardSubtypeSequenceBackwardKept` with the unreserved loans kept
    (`Value.ResKept`): the transport never reserves again an unreserved reserved loan; and with the
    fold fields kept verbatim (`Value.FoldFieldsKeptV`). -/
theorem transportNoHardSubtypeSequenceBackwardResFfk {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hnh : v.NoHardPendingIn Γ)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hallτs hseq
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv.valid, ?_, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1⟩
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

/-- `transportNoHardSubtypeSequenceBackwardResFfk` without the fold fields. -/
theorem transportNoHardSubtypeSequenceBackwardRes {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hnh : v.NoHardPendingIn Γ)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hres, hac, -⟩ := transportNoHardSubtypeSequenceBackwardResFfk hD
    hΛ₀ hΛ hwf hnh hto hvalid hallτs hseq hHL hAD
  exact ⟨v', hs, he, hw, hv, hc, hres, hac⟩

/-- `transportNoHardSubtypeSequenceBackwardKept` without the folds-kept guarantee. -/
theorem transportNoHardSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hnh : v.NoHardPendingIn Γ)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  obtain ⟨v', hs, he, hw, hv, hc, -⟩ := transportNoHardSubtypeSequenceBackwardKept hD hΛ₀ hΛ hwf
    hnh hto hvalid hallτs hseq hHL hAD
  exact ⟨v', hs, he, hw, hv, hc⟩

/-- Same-context retargeting is an instance of no-hard materialization: source
    validity supplies all mandatory runtime endpoint liveness. The original
    exact sequence, validity, WF and hard-count guarantees are unchanged. -/
theorem transportLiveSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  exact transportNoHardSubtypeSequenceBackward hD hΛ₀ hΛ hwf hvalid.noHardPendingIn
    hto hvalid hallτs hseq hHL hAD

/-- `transportLiveSubtypeSequenceBackward` with the unreserved loans (`Value.ResKept`), the
    contained fold anchors (`Value.ACKept`) and the fold fields (`Value.FoldFieldsKeptV`) kept. -/
theorem transportLiveSubtypeSequenceBackwardRes {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' :=
  transportNoHardSubtypeSequenceBackwardResFfk hD hΛ₀ hΛ hwf hvalid.noHardPendingIn
    hto hvalid hallτs hseq hHL hAD

/-- `transportLiveSubtypeSequenceBackwardRes` additionally preserving `Value.ViewKept`. -/
theorem transportLiveSubtypeSequenceBackwardResVk {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' ∧ v.ViewKept Γ v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ) hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hallτs hseq
  exact ⟨v', hs, he, hw, hv.valid, hc, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1, hkept.2.2.2.2.2⟩
end BorrowCheck.LLBCA

end
