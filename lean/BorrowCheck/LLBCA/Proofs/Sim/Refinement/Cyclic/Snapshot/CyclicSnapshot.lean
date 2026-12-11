module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotRealize
public import BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent
public import BorrowCheck.BC.Proofs.SnapErase

@[expose] public section

namespace BorrowCheck.LLBCA

theorem latestFuture_repeat_eq (τ : BC.Ty) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A latest view through a replicated suffix: the base when the suffix is empty,
    the replicated view otherwise. -/
theorem latestFuture_replicate_le {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b τ_f r : BC.Ty} {τs : List BC.Ty}
    (h₀ : BC.Subtype D Δ Γ ∅ b τ_f) (h₁ : BC.Subtype D Δ Γ ∅ r (latestFuture τ_f τs)) :
    BC.Subtype D Δ Γ ∅ (latestFuture b (List.replicate τs.length r))
      (latestFuture τ_f τs) := by
  cases τs with
  | nil => simpa only [List.length_nil, List.replicate_zero, latestFuture] using h₀
  | cons τ τs =>
      simpa only [List.length_cons, List.replicate_succ, latestFuture,
        latestFuture_repeat_eq] using h₁

/-- Proof-only data of one snapshot pass. `base ℓ` is the source payload image of
    the cyclic mutable borrow `ℓ`; `lview ℓ` is the rollback view replicated in the
    suffix of the cyclic mutable loan `ℓ`; `bview ℓ` is the rollback view replicated
    in the suffix of the (cyclic) reserved borrow `ℓ` in hidden mode. The views are
    erasures (`BC.SnapErasure`) of the base, resp. promise, at the sequence's own
    index that lie below its latest future at `∅` (`Value.SnapshotBounds`). At a
    hidden-mode exposure of an abstract ADT, `realize` realizes in every snapshotted
    field an erasure of its image towards the declared field type
    (`Value.exists_realize_oracle`). -/
structure SnapTable where
  base : LoanId → BC.Ty
  bview : LoanId → BC.Ty
  lview : LoanId → BC.Ty
  /-- The lifetime context the snapshot indexes are computed in. -/
  ctx : BC.LftCtx
  /-- An erasure oracle (`BC.SnapErasure.exists_oracle`): `erase F x y` erases `x`
      at `F` towards `y`. It synchronizes the activated annotations. -/
  erase : BC.LftSet → BC.Ty → BC.Ty → BC.Ty
  /-- The declaration context the realizations are computed in. -/
  decls : BC.DeclCtx
  /-- A realization oracle: `realize A T n αs τs k s` realizes, in the snapshot `s` of
      the `k`-th field of the abstract ADT `T n αs τs` exposed at index `A`, an erasure
      of its image towards the declared field type. -/
  realize : BC.LftSet → String → Nat → List (Option Lifetime) → List BC.Ty → Nat →
    Value → Value
  /-- Every realization is a `Value.Realized` step. -/
  realizeRel : ∀ A T n αs τs k s, Value.Realized decls ctx s (realize A T n αs τs k s)

/-- The `k`-th field of an ADT after the pass: realized at a hidden-mode exposure of an
    abstract ADT, unchanged otherwise. -/
def SnapTable.realizeAt (bases : SnapTable) (hidden : Bool) (A : BC.LftSet) (T : String)
    (n : Nat) (cons : Bool) (αs : Option AdtHeader) (τs : List BC.Ty)
    (k : Nat) (s : Value) : Value :=
  match cons, hidden, αs with
  | false, true, some (αs, _) => bases.realize A T n αs τs k s
  | _, _, _ => s

/-- The fields of an ADT after the pass. -/
def SnapTable.realizeFields (bases : SnapTable) (hidden : Bool) (A : BC.LftSet) (T : String)
    (n : Nat) (cons : Bool) (αs : Option AdtHeader) (τs : List BC.Ty)
    (ss : List Value) : List Value :=
  ss.mapIdx (bases.realizeAt hidden A T n cons αs τs)

instance : CoeFun SnapTable (fun _ => LoanId → BC.Ty) := ⟨SnapTable.base⟩

mutual
/-- A finite physical pass, not an operational step by itself. The table is
    intended to contain source retained-payload images. Only cyclic payloads
    enable constructor exposure, synchronization of current shared views, and
    materialization of activated annotations and of the rollback views of
    cyclic-loan and reserved-borrow suffixes; in hidden mode a set of variants is
    exposed to its actual constructor, dropping its other variants. The pass threads the local index
    `A` of `Value.WellFormed` (computed in `bases.ctx`), at which the activated
    annotations are erased (`bases.erase`) and the fields of an exposed abstract ADT
    are realized (`bases.realize`). A folded ADT with hidden lifetimes stays folded (its
    constructor has existentials, which a constructor application cannot carry); the pass
    still runs on its fields. -/
noncomputable def Value.cyclicSnapshot (bases : SnapTable) (hidden : Bool)
    (A : BC.LftSet) : Value → Value
  | .lit q lv => .lit q lv
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (v.cyclicSnapshot bases hidden A) τ_i_0 τ
  | .var x v => .var x (v.cyclicSnapshot bases hidden A)
  | .tuple vs => .tuple (Values.cyclicSnapshot bases hidden A vs)
  | .box v => .box (v.cyclicSnapshot bases hidden A)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α τ_p_0 τ_p
        (v.cyclicSnapshot bases hidden (BC.LftSet.filterLe bases.ctx (some α₀) A))
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (Value.cyclicSnapshotOpt bases hidden A v)
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c (v.cyclicSnapshot bases true Α_c)
  | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c
        (v.cyclicSnapshot bases true (BC.LftSet.filterLe bases.ctx (some α₀) A))
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.cyclicSnapshot bases hidden A) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (v.cyclicSnapshot bases hidden A)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ α
        (v.cyclicSnapshot bases hidden (if vis then insert α A else A))
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α (if hidden then τ₀ else τ)
  | .deadShrBorrow α τ₀ τ v =>
      .deadShrBorrow α τ₀ τ (Value.cyclicSnapshotOpt bases hidden A v)
  | .bot v τ => .bot (Value.cyclicSnapshotOpt bases hidden A v) τ
  | .adt T n cons αs τs vs ηs ζ φ =>
      .adt T n (cons || (hidden && (ηs.isEmpty || αs.isNone)))
        (if !cons && (hidden && (ηs.isEmpty || αs.isNone)) then none else αs) τs
        (bases.realizeFields (hidden && (ηs.isEmpty || αs.isNone)) A T n cons αs τs
          (Values.cyclicSnapshot bases hidden A vs))
        ηs (if !cons && (hidden && (ηs.isEmpty || αs.isNone)) then none else ζ)
        (if !cons && (hidden && (ηs.isEmpty || αs.isNone)) then false else φ)
  | .variants T n τs vs V =>
      if hidden then .adt T n true none τs (Values.cyclicSnapshot bases hidden A vs) [] none false
      else .variants T n τs (Values.cyclicSnapshot bases hidden A vs) V
  | .cyclicMutLoan vis ℓ Α_c α _ τs =>
      .cyclicMutLoan vis ℓ Α_c α (bases ℓ) (List.replicate τs.length (bases.lview ℓ))
  | .resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      .resLoan res ℓ α₀ α p
        (c.cyclicSnapshot bases hidden (BC.LftSet.filterLe bases.ctx (some α₀) A))
        vis β₀ β f ts
  | .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      .resBorrow res_b ℓ α₀ α p
        (if hidden then List.replicate ts.length (bases.bview ℓ) else ts) β₀ β f₀ f
  | .activatedResLoan α p c β f v =>
      let w := v.cyclicSnapshot bases hidden A
      .activatedResLoan α p c β (if hidden && β.isNone then bases.erase A w.toBC f else f) w
  | .activatedResBorrow α p β f v =>
      let w := v.cyclicSnapshot bases hidden A
      .activatedResBorrow α
        (if hidden && β.isSome then
          (w.toBC.borrowCurrent.map
            (fun c => bases.erase (w.toBC.currentIdx bases.ctx A) c p)).getD p
        else p)
        β f w
  | .cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      .cyclicResLoan vis ℓ Α_c β₀ β f ts (c.cyclicSnapshot bases true Α_c)
  | .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      .cyclicResBorrow ℓ Α_c β₀ β f₀ f p
        (if hidden then List.replicate ts.length (bases.bview ℓ) else ts)
termination_by v => sizeOf v

noncomputable def Values.cyclicSnapshot (bases : SnapTable) (hidden : Bool)
    (A : BC.LftSet) : List Value → List Value
  | [] => []
  | v :: vs => v.cyclicSnapshot bases hidden A :: Values.cyclicSnapshot bases hidden A vs
termination_by vs => sizeOf vs

noncomputable def Value.cyclicSnapshotOpt (bases : SnapTable) (hidden : Bool)
    (A : BC.LftSet) : Option Value → Option Value
  | none => none
  | some v => some (v.cyclicSnapshot bases hidden A)
termination_by v => sizeOf v
end

/-- Source-derived cyclic-base bounds, rollback views and readiness of live
    activated borrows, for a value well formed at `Α`. The views are erasures at
    the index `Value.alphaAt` assigns to their sequence. No target typing, target
    invariant, or assumed refinement step occurs here. -/
structure Value.SnapshotBounds (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (bases : SnapTable) (v : Value) : Prop where
  cml : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f
  /-- The value has valid lifetimes. -/
  live : v.AllValidLifetimes Γ
  /-- The base of a cyclic mutable loan has valid lifetimes: it is the image of
      the payload of the loan's partner borrow in the environment. -/
  cmlLive : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    (bases ℓ).ValidLifetimes Γ
  cmlView : ∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
    Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    BC.SnapErasure D Γ (Value.alphaAt Γ Α v P) (bases ℓ) (bases.lview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.lview ℓ) (latestFuture τ_f τs)
  rb : ∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Ty}
    {ts : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Ty},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P)) p
        (bases.bview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  crb : ∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P)) p
        (bases.bview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  ready : ∀ {P : PathElems} {α : Option Lifetime} {β : Lifetime}
    {p f : BC.Ty} {c : Value},
    Read v P (.activatedResBorrow α p (some β) f c) → BC.LftLive Γ β
  ctx : bases.ctx = Γ
  /-- The hidden lifetimes of the value are live in `Γ`. -/
  hiddenLive : v.HiddenLive Γ
  erase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y)
  eraseLe : ∀ F x y, BC.Subtype D Δ.toBC Γ F x y → x.WellFormed D Δ.toBC →
    BC.Subtype D Δ.toBC Γ ∅ (bases.erase F x y) y
  decls : bases.decls = D
  realizeLe : ∀ {A : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {k : Nat} {s : Value}
    {φ : BC.Ty}, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
    s.WellFormed D Δ Γ A true → s.Exposed → s.HiddenLive Γ →
    BC.Subtype D Δ.toBC Γ A s.toBC φ →
    s.toBC.LCv [] → φ.LCv [] →
    BC.Subtype D Δ.toBC Γ ∅ (bases.realize A T n αs τs k s).toBC φ ∧
      (bases.realize A T n αs τs k s).WellFormed D Δ Γ A true

instance : CoeFun (Value.SnapshotBounds D Δ Γ Α bases v)
    (fun _ => ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f) :=
  ⟨Value.SnapshotBounds.cml⟩

theorem Value.SnapshotBounds.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v c : Value} {P : PathElems}
    (h : v.SnapshotBounds D Δ Γ Α bases) (hr : Read v P c) :
    c.SnapshotBounds D Δ Γ (Value.alphaAt Γ Α v P) bases where
  cml Q vis ℓ Α_c α τ_f τs hc := h _ _ _ _ _ _ _ (hr.append hc)
  live := h.live.read hr
  cmlLive Q vis ℓ Α_c α τ_f τs hc := h.cmlLive _ _ _ _ _ _ _ (hr.append hc)
  cmlView hc := by
    have hv := h.cmlView (hr.append hc)
    rwa [Value.alphaAt_append hr] at hv
  rb hc := by
    have hv := h.rb (hr.append hc)
    rwa [Value.alphaAt_append hr] at hv
  crb hc := by
    have hv := h.crb (hr.append hc)
    rwa [Value.alphaAt_append hr] at hv
  ready hc := h.ready (hr.append hc)
  ctx := h.ctx
  hiddenLive η hη := h.hiddenLive η (hr.hidden_subset η hη)
  erase := h.erase
  eraseLe := h.eraseLe
  decls := h.decls
  realizeLe := h.realizeLe

theorem Value.alphaAt_fieldTuple {Γ : BC.LftCtx} {Α : BC.LftSet} {vs : List Value}
    {i : Nat} (hi : i < vs.length) :
    Value.alphaAt Γ Α (.tuple vs) [.field i] = Α := by
  simp only [Value.alphaAt, List.getElem?_eq_getElem hi]

theorem Value.alphaAt_fieldAdt {Γ : BC.LftCtx} {Α : BC.LftSet} {T : String} {n : Nat}
    {cons : Bool} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat} (hi : i < vs.length) :
    Value.alphaAt Γ Α (.adt T n cons αs τs vs ηs ζ φ) [.field i] = Α := by
  simp only [Value.alphaAt, List.getElem?_eq_getElem hi]

theorem Value.alphaAt_fieldVariants {Γ : BC.LftCtx} {Α : BC.LftSet} {T : String}
    {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} {i : Nat}
    (hi : i < vs.length) :
    Value.alphaAt Γ Α (.variants T n τs vs V) [.field i] = Α := by
  simp only [Value.alphaAt, List.getElem?_eq_getElem hi]

/-- `Value.SnapshotBounds.subread` at a named index. -/
theorem Value.SnapshotBounds.subread_at
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {bases : SnapTable} {v c : Value} {P : PathElems}
    (h : v.SnapshotBounds D Δ Γ Α bases) (hr : Read v P c)
    (heq : Value.alphaAt Γ Α v P = Α') :
    c.SnapshotBounds D Δ Γ Α' bases :=
  heq ▸ h.subread hr

theorem Values.cyclicSnapshot_length (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (vs : List Value) :
    (Values.cyclicSnapshot bases hidden A vs).length = vs.length := by
  induction vs with
  | nil => simp only [Values.cyclicSnapshot]
  | cons v vs ih => simpa only [Values.cyclicSnapshot, List.length_cons] using congrArg Nat.succ ih

theorem Values.cyclicSnapshot_get
    (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (vs : List Value) (i : Nat) (hi : i < vs.length) :
    (Values.cyclicSnapshot bases hidden A vs)[i]'(by
      simpa only [Values.cyclicSnapshot_length] using hi) =
      vs[i].cyclicSnapshot bases hidden A := by
  induction vs generalizing i with
  | nil => cases hi
  | cons v vs ih =>
      cases i with
      | zero => simp only [Values.cyclicSnapshot, List.getElem_cons_zero]
      | succ i =>
          simpa only [Values.cyclicSnapshot, List.getElem_cons_succ] using
            ih i (Nat.lt_of_succ_lt_succ hi)

theorem Values.cyclicSnapshot_lookup
    {bases : SnapTable} {hidden : Bool} {A : BC.LftSet}
    {vs : List Value} {i : Nat} {v : Value}
    (h : vs[i]? = some v) :
    (Values.cyclicSnapshot bases hidden A vs)[i]? = some (v.cyclicSnapshot bases hidden A) := by
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp h
  have hi' : i < (Values.cyclicSnapshot bases hidden A vs).length := by
    simpa only [Values.cyclicSnapshot_length] using hi
  rw [List.getElem?_eq_getElem hi', Values.cyclicSnapshot_get bases hidden A vs i hi, heq]

theorem SnapTable.realizeFields_length (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (T : String) (n : Nat) (cons : Bool) (αs : Option AdtHeader)
    (τs : List BC.Ty) (ss : List Value) :
    (bases.realizeFields hidden A T n cons αs τs ss).length = ss.length := by
  simp only [SnapTable.realizeFields, List.length_mapIdx]

theorem SnapTable.realizeFields_getElem? (bases : SnapTable) (hidden : Bool)
    (A : BC.LftSet) (T : String) (n : Nat) (cons : Bool)
    (αs : Option AdtHeader) (τs : List BC.Ty) (ss : List Value) (i : Nat) :
    (bases.realizeFields hidden A T n cons αs τs ss)[i]? =
      ss[i]?.map (bases.realizeAt hidden A T n cons αs τs i) := by
  simp only [SnapTable.realizeFields, List.getElem?_mapIdx]

theorem SnapTable.realizeFields_getElem (bases : SnapTable) (hidden : Bool)
    (A : BC.LftSet) (T : String) (n : Nat) (cons : Bool)
    (αs : Option AdtHeader) (τs : List BC.Ty) (ss : List Value) (i : Nat)
    (hi : i < (bases.realizeFields hidden A T n cons αs τs ss).length) :
    (bases.realizeFields hidden A T n cons αs τs ss)[i] =
      bases.realizeAt hidden A T n cons αs τs i
        (ss[i]'(by simpa only [SnapTable.realizeFields_length] using hi)) := by
  simp only [SnapTable.realizeFields, List.getElem_mapIdx]

/-- Outside a hidden-mode exposure of an abstract ADT the fields are unchanged. -/
theorem SnapTable.realizeFields_of_not (bases : SnapTable) {hidden : Bool}
    {A : BC.LftSet} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} (ss : List Value)
    (h : cons = true ∨ hidden = false ∨ αs = none) :
    bases.realizeFields hidden A T n cons αs τs ss = ss := by
  have hat : bases.realizeAt hidden A T n cons αs τs = fun _ s => s := by
    funext k s
    rcases h with rfl | rfl | rfl
    · simp only [SnapTable.realizeAt]
    · cases cons with
      | false =>
          cases αs with
          | none => simp only [SnapTable.realizeAt]
          | some αs => simp only [SnapTable.realizeAt]
      | true => simp only [SnapTable.realizeAt]
    · cases cons with
      | false =>
          cases hidden with
          | false => simp only [SnapTable.realizeAt]
          | true => simp only [SnapTable.realizeAt]
      | true => simp only [SnapTable.realizeAt]
  simp only [SnapTable.realizeFields, hat]
  apply List.ext_getElem
  · simp only [List.length_mapIdx]
  · intro i h₁ h₂
    simp only [List.getElem_mapIdx]

/-- The pass keeps a folded ADT with hidden lifetimes folded and runs on its fields. -/
theorem Value.cyclicSnapshot_adt_kept (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (hne : ηs ≠ []) :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).cyclicSnapshot bases hidden A =
      .adt T n false (some (αs, θ₀)) τs (Values.cyclicSnapshot bases hidden A vs) ηs ζ φ := by
  have hE : ηs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  rw [Value.cyclicSnapshot]
  simp only [hE, Option.isNone_some, Bool.or_false, Bool.and_false, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [SnapTable.realizeFields_of_not _ _ (Or.inr (Or.inl rfl))]

/-- A kept folded ADT has the same image as its snapshot. -/
theorem Value.cyclicSnapshot_adt_kept_toBC (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (hne : ηs ≠ []) :
    ((Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).cyclicSnapshot bases hidden A).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := by
  rw [Value.cyclicSnapshot_adt_kept bases hidden A hne]
  simp only [Value.toBC]

/-- A well-formed folded ADT that is not a plain fold (`η⃗ ≠ [] ∨ ζ^? ≠ ∅`) has hidden
    lifetimes (`W`: `ζ^? ≠ ∅ ⇒ η⃗ ≠ []`) and named lifetime arguments. -/
theorem Value.WellFormed.adt_kept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hv : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α allow)
    (hsimple : ¬(ηs = [] ∧ ζ = none)) :
    cons = false ∧ ηs ≠ [] ∧ ∃ xs, αs = some xs := by
  obtain ⟨T_d, -, hshape, -, -, -, hcons, hnc, -⟩ := hv
  cases cons with
  | true => exact absurd ⟨(hcons rfl).1, (hcons rfl).2.1⟩ hsimple
  | false =>
      obtain ⟨-, -, hζ⟩ := hnc rfl
      have hne : ηs ≠ [] := fun he => hsimple ⟨he, by
        by_contra hz
        exact hζ hz he⟩
      exact ⟨rfl, hne, Option.ne_none_iff_exists'.mp (fun h => absurd (hshape.mpr h) (by simp))⟩

theorem SnapTable.realizeAt_realized (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (T : String) (n : Nat) (cons : Bool) (αs : Option AdtHeader)
    (τs : List BC.Ty) (k : Nat) (s : Value) :
    Value.Realized bases.decls bases.ctx s (bases.realizeAt hidden A T n cons αs τs k s) := by
  cases cons with
  | true => exact .refl (by simp only [SnapTable.realizeAt])
  | false =>
      cases hidden with
      | false => exact .refl (by simp only [SnapTable.realizeAt])
      | true =>
          cases αs with
          | none => exact .refl (by simp only [SnapTable.realizeAt])
          | some αs =>
              simp only [SnapTable.realizeAt]
              exact bases.realizeRel _ _ _ _ _ _ _

/-- The snapshot mode of the children of a value. -/
def Value.snapshotChildMode : Value → Bool → Bool
  | .cyclicMutBorrow .., _ | .pinnedMutBorrow .., _ | .cyclicResLoan .., _ => true
  | _, hidden => hidden

/-- The snapshot mode at the end of a path. -/
def Value.snapshotPathMode (v : Value) : PathElems → Bool → Bool :=
  fun P hidden =>
    P.rec (motive := fun _ => Value → Bool → Bool)
      (fun _ mode => mode)
      (fun e _ next source mode =>
        match source.childAt e with
        | none => mode
        | some child => next child (source.snapshotChildMode mode))
      v hidden

/-- Every child of the pass is a realization of the pass of the child, at its local
    index and mode. -/
theorem Value.cyclicSnapshot_childAt {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (bases : SnapTable) (hidden : Bool) (A : BC.LftSet) :
    ∃ d, (v.cyclicSnapshot bases hidden A).childAt e = some d ∧
      Value.Realized bases.decls bases.ctx
        (c.cyclicSnapshot bases (v.snapshotChildMode hidden)
          (Value.alphaAt bases.ctx A v [e])) d := by
  cases v with
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, by simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt], .refl rfl⟩
      | var | deref | bot | cycle | loan | field => cases hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | var =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, by simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt], .refl rfl⟩
      | deref | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | box | mutBorrow | pinnedMutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, by simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt], .refl rfl⟩
      | var | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, by simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt], .refl rfl⟩
      | var | deref | bot | loan | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, by simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt], .refl rfl⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α p₀ p q₀ q inner | deadShrBorrow α t₀ t inner | bot inner t =>
      cases e with
      | bot =>
          cases inner with
          | none => simp [Value.childAt] at hc
          | some w =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst c
              exact ⟨_, by simp only [Value.cyclicSnapshot, Value.childAt,
                Value.cyclicSnapshotOpt, Value.snapshotChildMode, Value.alphaAt], .refl rfl⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          refine ⟨_, ?_, .refl rfl⟩
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt, hc]
          exact Values.cyclicSnapshot_lookup hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          refine ⟨_, ?_,
            bases.realizeAt_realized (hidden && (ηs.isEmpty || αs.isNone)) A T n cons αs τs i _⟩
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
            Value.alphaAt, hc, SnapTable.realizeFields_getElem?,
            Values.cyclicSnapshot_lookup hc, Option.map_some]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          refine ⟨_, ?_, .refl rfl⟩
          cases hidden with
          | false =>
              simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
                Value.alphaAt, hc, Values.cyclicSnapshot_lookup hc, Bool.false_eq_true,
                ↓reduceIte]
          | true =>
              simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode,
                Value.alphaAt, hc, Values.cyclicSnapshot_lookup hc, ↓reduceIte]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- Physical reads survive the pass. Entering a retained cyclic payload may
    enable the hidden mode; the path is unchanged, and the endpoint is a chain of
    realizations of the pass of the source endpoint at its own local index: one per
    exposed abstract ADT the path crosses in hidden mode. -/
theorem Read.cyclicSnapshot
    {v r : Value} {P : PathElems} (h : Read v P r)
    (bases : SnapTable) (hidden : Bool) (A : BC.LftSet) :
    ∃ r', Read (v.cyclicSnapshot bases hidden A) P r' ∧
      Value.RealizedStar bases.decls bases.ctx
        (r.cyclicSnapshot bases (v.snapshotPathMode P hidden)
          (Value.alphaAt bases.ctx A v P)) r' := by
  induction P generalizing v hidden A with
  | nil =>
      have he := h.det (.base rfl rfl)
      subst r
      exact ⟨_, .base rfl rfl, .refl⟩
  | cons e P ih =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      obtain ⟨d, hd, hrel⟩ := Value.cyclicSnapshot_childAt hc bases hidden A
      obtain ⟨r', hr', hstar⟩ := ih hi (v.snapshotChildMode hidden)
        (Value.alphaAt bases.ctx A v [e])
      obtain ⟨r'', hr'', hrel'⟩ := hrel.read hr'
      refine ⟨r'', Read.cons_iff.mpr ⟨d, hd, hr''⟩, ?_⟩
      have hmode : v.snapshotPathMode (e :: P) hidden =
          c.snapshotPathMode P (v.snapshotChildMode hidden) := by
        simp only [Value.snapshotPathMode, hc]
      rw [hmode]
      have hidx : Value.alphaAt bases.ctx A v (e :: P) =
          Value.alphaAt bases.ctx (Value.alphaAt bases.ctx A v [e]) c P :=
        Value.alphaAt_append (P := [e]) (Q := P) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      rw [hidx]
      exact hstar.tail hrel'

end BorrowCheck.LLBCA

end
