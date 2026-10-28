module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvWrite
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedFutureView

@[expose] public section

/-! # The pair conjuncts of the reorganization invariant along moves

`Env.HeadReadsBack` relates the reads of the result of a relabelling write to the reads of its
source *at the same path*. The steps that move a value (a cyclic cut wraps the reserved loan's
current value into a cyclic reserved loan; activation and resolution move a value from a loan to
a borrow) read the moved pairs at other paths, through other anchor steps, and create new pairs.
`Env.HeadReadsBackExcept` relaxes the same-path requirement — a read of the result comes from a
read of the source at *some* path, whose anchor index it keeps — and exempts the reads of a
designated set of values `E` (the pairs the step creates), which the step discharges itself
(`Env.TransportHiddenFreeExcept`, `Env.CyclicSetsCoveredAtExcept`). -/

namespace BorrowCheck.LLBCA

theorem LftSetKept.trans {Γ : LftCtx} {A B C : BC.LftSet} (h₁ : LftSetKept Γ A B)
    (h₂ : LftSetKept Γ B C) : LftSetKept Γ A C := by
  intro γ hγ
  rcases h₁ γ hγ with hB | hd
  case inl => exact h₂ γ hB
  case inr => exact Or.inr hd

/-- An anchor set of dead lifetimes is kept in every anchor set. -/
theorem LftSetKept.of_dead {Γ : LftCtx} {A : BC.LftSet} (h : ∀ γ ∈ A, BC.LftDead Γ γ)
    (A' : BC.LftSet) : LftSetKept Γ A A' :=
  fun γ hγ => Or.inr (h γ hγ)

/-- Every child of `w'` comes from the child of `w` at the same step, with the same ADT hidden
    lifetimes and at most its BC lifetimes. -/
def Value.HeadChildrenBack (w' w : Value) : Prop :=
  ∀ e c', w'.childAt e = some c' →
    ∃ c, w.childAt e = some c ∧ c'.hiddenAdt = c.hiddenAdt ∧ c'.toBC.lifetimes ⊆ c.toBC.lifetimes

theorem Value.HeadChildrenBack.refl (w : Value) : w.HeadChildrenBack w :=
  fun _ c' h => ⟨c', h, rfl, subset_refl _⟩

/-- **Value-level read-back up to moves and exceptions**: every read of `v'` (indexed from
    `A'`) with head fields that is not exempted by `E` comes from a read of `v` (indexed from
    `A`) at some path, with the same head fields, an anchor index the new one keeps, and
    children read back. -/
def Value.HeadReadsBackExcept (Γ : LftCtx) (E : Value → Prop) (A' : BC.LftSet) (v' : Value)
    (A : BC.LftSet) (v : Value) : Prop :=
  ∀ (S : PathElems) (w' : Value), Read v' S w' → w'.hiddenInvHead ≠ none → ¬ E w' →
    ∃ S₀ w, Read v S₀ w ∧ w.hiddenInvHead = w'.hiddenInvHead ∧
      LftSetKept Γ (Value.alphaAt Γ A v S₀) (Value.alphaAt Γ A' v' S) ∧ w'.HeadChildrenBack w

/-- **Environment-level read-back up to moves and exceptions** (`Value.HeadReadsBackExcept`
    for environments). -/
def Env.HeadReadsBackExcept (Γ : LftCtx) (E : Value → Prop) (Ω' Ω : Env) : Prop :=
  ∀ (q : Path) (w' : Value), EnvRead Ω' q w' → w'.hiddenInvHead ≠ none → ¬ E w' →
    ∃ q₀ w, EnvRead Ω q₀ w ∧ w.hiddenInvHead = w'.hiddenInvHead ∧
      LftSetKept Γ (Ω.alphaAt Γ q₀) (Ω'.alphaAt Γ q) ∧ w'.HeadChildrenBack w

private theorem Read.nil_eq {v w : Value} (h : Read v [] w) : w = v :=
  h.det (.base rfl rfl)

/-- A value without non-exempted head and without children reads back trivially. -/
theorem Value.HeadReadsBackExcept.leaf {Γ : LftCtx} {E : Value → Prop} {A' A : BC.LftSet}
    {v' v : Value} (hhead : v'.hiddenInvHead = none ∨ E v')
    (hch : ∀ e c, v'.childAt e = some c → False) :
    Value.HeadReadsBackExcept Γ E A' v' A v := by
  intro S w' hr hne hnE
  cases S with
  | nil =>
      have h := Read.nil_eq hr
      subst h
      rcases hhead with h | h
      case inl => exact (hne h).elim
      case inr => exact (hnE h).elim
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      exact (hch e c hc).elim

/-- **A new wrapper** without non-exempted head and with a single child `c'` at `e` reads back
    as that child does. -/
theorem Value.HeadReadsBackExcept.wrapNew {Γ : LftCtx} {E : Value → Prop} {A' A : BC.LftSet}
    {v' c' v : Value} {e : PathElem} (hhead : v'.hiddenInvHead = none ∨ E v')
    (hc' : v'.childAt e = some c')
    (hch : ∀ e₁ c₁, v'.childAt e₁ = some c₁ → e₁ = e)
    (h : Value.HeadReadsBackExcept Γ E (Value.alphaAt Γ A' v' [e]) c' A v) :
    Value.HeadReadsBackExcept Γ E A' v' A v := by
  intro S w' hr hne hnE
  cases S with
  | nil =>
      have h := Read.nil_eq hr
      subst h
      rcases hhead with h | h
      case inl => exact (hne h).elim
      case inr => exact (hnE h).elim
  | cons e₁ S =>
      obtain ⟨c₁, hc₁, hr'⟩ := Read.cons_iff.mp hr
      have he := hch e₁ c₁ hc₁
      subst he
      have hcc : c₁ = c' := Option.some.inj (hc₁.symm.trans hc')
      subst hcc
      obtain ⟨S₀, w, hw, hhd, hk, hcb⟩ := h _ _ hr' hne hnE
      refine ⟨S₀, w, hw, hhd, ?_, hcb⟩
      have hre : Read v' [e₁] c₁ := Read.cons_iff.mpr ⟨c₁, hc₁, .base rfl rfl⟩
      rw [show (e₁ :: S) = [e₁] ++ S from rfl, Value.alphaAt_append hre]
      exact hk

/-- **An old wrapper**: reads of its child at `e` are reads of the wrapper below `e`. -/
theorem Value.HeadReadsBackExcept.wrapOld {Γ : LftCtx} {E : Value → Prop} {A' A : BC.LftSet}
    {v' v c : Value} {e : PathElem} (hc : v.childAt e = some c)
    (h : Value.HeadReadsBackExcept Γ E A' v' (Value.alphaAt Γ A v [e]) c) :
    Value.HeadReadsBackExcept Γ E A' v' A v := by
  intro S w' hr hne hnE
  obtain ⟨S₀, w, hw, hhd, hk, hcb⟩ := h _ _ hr hne hnE
  refine ⟨e :: S₀, w, Read.cons_iff.mpr ⟨c, hc, hw⟩, hhd, ?_, hcb⟩
  have hre : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  rw [show (e :: S₀) = [e] ++ S₀ from rfl, Value.alphaAt_append hre]
  exact hk

/-- **Across a write**: when the source anchor index is kept by the result's, a write whose
    replacement reads back to the replaced value (with its ADT hidden lifetimes and at most its
    BC lifetimes) reads back. -/
theorem Value.HeadReadsBackExcept.write {Γ : LftCtx} {E : Value → Prop} {A' A : BC.LftSet}
    {v v' n o : Value} {P : PathElems} (hwrite : Write v P n v') (hold : Read v P o)
    (hk : LftSetKept Γ A A')
    (hn : Value.HeadReadsBackExcept Γ E (Value.alphaAt Γ A' v' P) n (Value.alphaAt Γ A v P) o)
    (hadt : n.hiddenAdt = o.hiddenAdt) (hbc : n.toBC.lifetimes ⊆ o.toBC.lifetimes) :
    Value.HeadReadsBackExcept Γ E A' v' A v := by
  intro R w' hr hne hnE
  rcases hwrite.read_cases hr with ⟨hdisj, hsrc⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hPR, hS, old, hrold, hwold⟩
  case inl =>
    refine ⟨R, w', hsrc, rfl, ?_, Value.HeadChildrenBack.refl _⟩
    rw [Value.alphaAt_write hwrite hdisj.1]
    exact hsrc.alphaAt_kept hk
  case inr.inl =>
    obtain ⟨S₀, w, hw, hhd, hk', hcb⟩ := hn _ _ hnew hne hnE
    refine ⟨P ++ S₀, w, hold.append hw, hhd, ?_, hcb⟩
    rw [Value.alphaAt_append hold, Value.alphaAt_append hwrite.readback]
    exact hk'
  case inr.inr =>
    subst hPR
    refine ⟨R, old, hrold, hwold.hiddenInvHead_eq hS, ?_, ?_⟩
    case refine_1 =>
      rw [Value.alphaAt_write_prefix hwrite (List.prefix_append _ _)]
      exact hrold.alphaAt_kept hk
    case refine_2 =>
      intro e c' hc'
      cases S with
      | nil => exact (hS rfl).elim
      | cons e₀ S' =>
          obtain ⟨c, c'', hwc, hwc', hwcc⟩ := hwold.cons_child
          have hro : Read old (e₀ :: S') o := by
            obtain ⟨u, hu, hro⟩ := Read.split hold
            have hu' := hu.det hrold
            subst hu'
            exact hro
          by_cases he : e = e₀
          case pos =>
            subst he
            have hcc : c'' = c' := Option.some.inj (hwc'.symm.trans hc')
            subst hcc
            obtain ⟨c₁, hc₁, hro'⟩ := Read.cons_iff.mp hro
            have hcc₁ : c₁ = c := Option.some.inj (hc₁.symm.trans hwc)
            subst hcc₁
            refine ⟨c₁, hwc, hwcc.hiddenAdt_congr hro' hadt, ?_⟩
            simpa only [Finset.union_empty] using hwcc.toBC_lifetimes_subset_union (X := ∅) hro'
              (by simpa only [Finset.union_empty] using hbc)
          case neg =>
            obtain ⟨i, j, -, -, hv⟩ := Value.childAt_ne_fields hc' hwc' he
            rcases hv with ⟨vs, hvs⟩ | ⟨T, n', cons, αs?, τs, vs, ηs, hvs⟩
            case inl =>
              subst hvs
              exact (hne rfl).elim
            case inr =>
              subst hvs
              exact (hne rfl).elim

private theorem path_append_nil'' (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨pos, projs⟩ := π
  show Path.mk pos (projs ++ []) = Path.mk pos projs
  rw [List.append_nil]

/-- **Environment read-back across a write** whose replacement reads back to the replaced
    value (indexed from the anchor index of the written place) and has its ADT hidden lifetimes
    and at most its BC lifetimes. -/
theorem EnvWrite.headReadsBackExcept {Γ : LftCtx} {E : Value → Prop} {Ω Ω' : Env} {π : Path}
    {old new : Value} (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hV : Value.HeadReadsBackExcept Γ E (Ω.alphaAt Γ π) new (Ω.alphaAt Γ π) old)
    (hadt : new.hiddenAdt = old.hiddenAdt) (hbc : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    Env.HeadReadsBackExcept Γ E Ω' Ω := by
  have hself : Ω'.alphaAt Γ π = Ω.alphaAt Γ π := by
    cases hw with
    | @base root target hlook hwv hΩ =>
        subst hΩ
        simp only [Env.alphaAt, Env.lookup_update_self hlook, hlook]
        exact Value.alphaAt_write_prefix hwv (List.prefix_refl _)
  intro q w' hq hne hnE
  rcases hw.read_cases hq with ⟨hd, hold⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hS', hS, w, hwq, hwrite⟩
  case inl =>
    refine ⟨q, w', hold, rfl, ?_, Value.HeadChildrenBack.refl _⟩
    rw [Env.alphaAt_write_disjoint hw hd]
    exact LftSetKept.refl _ _
  case inr.inl =>
    obtain ⟨S₀, w, hw', hhd, hk, hcb⟩ := hV _ _ hnew hne hnE
    refine ⟨π ++ S₀, w, hr.append hw', hhd, ?_, hcb⟩
    rw [Env.alphaAt_append hr, Env.alphaAt_append hw.read_written, hself]
    exact hk
  case inr.inr =>
    subst hS'
    obtain ⟨u, hu, hro⟩ := EnvRead.split (π₀ := q.projs) (π₁ := S) (pos := q.pos) hr
    have huw := hu.det hwq
    subst huw
    have heq : Ω'.alphaAt Γ q = Ω.alphaAt Γ q := by
      cases hw with
      | @base root target hlook hwv hΩ =>
          subst hΩ
          have hpos : (q ++ S).pos = q.pos := rfl
          have hprojs : (q ++ S).projs = q.projs ++ S := rfl
          rw [hpos] at hlook ⊢
          simp only [Env.alphaAt, Env.lookup_update_self hlook, hlook]
          rw [hprojs] at hwv
          exact Value.alphaAt_write_prefix hwv (List.prefix_append _ _)
    refine ⟨q, u, hwq, hwrite.hiddenInvHead_eq hS, by rw [heq]; exact LftSetKept.refl _ _, ?_⟩
    intro e c' hc'
    cases S with
    | nil => exact (hS rfl).elim
    | cons e₀ S' =>
        obtain ⟨c, c'', hwc, hwc', hwcc⟩ := hwrite.cons_child
        by_cases he : e = e₀
        case pos =>
          subst he
          have hcc : c'' = c' := Option.some.inj (hwc'.symm.trans hc')
          subst hcc
          obtain ⟨c₁, hc₁, hro'⟩ := Read.cons_iff.mp hro
          have hcc₁ : c₁ = c := Option.some.inj (hc₁.symm.trans hwc)
          subst hcc₁
          refine ⟨c₁, hwc, hwcc.hiddenAdt_congr hro' hadt, ?_⟩
          simpa only [Finset.union_empty] using hwcc.toBC_lifetimes_subset_union (X := ∅) hro'
            (by simpa only [Finset.union_empty] using hbc)
        case neg =>
          obtain ⟨i, j, -, -, hv⟩ := Value.childAt_ne_fields hc' hwc' he
          rcases hv with ⟨vs, hvs⟩ | ⟨T, n, cons, αs?, τs, vs, ηs, hvs⟩
          case inl =>
            subst hvs
            exact (hne rfl).elim
          case inr =>
            subst hvs
            exact (hne rfl).elim

/-- The clauses of `Env.TransportHiddenFree` at the pairs with an endpoint exempted by `E`. -/
def Env.TransportHiddenFreeExcept (E : Value → Prop) (Ω : Env) : Prop :=
  (∀ ⦃π_b π_l : Path⦄ {ℓ : LoanId} {α₀ α₀' α_l : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead Ω π_l (.mutLoan vis ℓ α₀' α_l τ_f τs) →
    E (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) ∨ E (.mutLoan vis ℓ α₀' α_l τ_f τs) →
    ∀ σ ∈ v_c.toBC :: τ_f :: τs, Disjoint σ.lifetimes v_c.hiddenAdt) ∧
  (∀ ⦃π : Path⦄ {α₀ α : Lifetime} {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) → E (.virtualMutLoan α₀ α v τ_f τs) →
    ∀ σ ∈ v.toBC :: τ_f :: τs, Disjoint σ.lifetimes v.hiddenAdt) ∧
  (∀ ⦃π_b π_l : Path⦄ {ℓ : LoanId} {Α_c Α_c' : BC.LftSet} {β α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c' α τ_f τs) →
    E (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∨ E (.cyclicMutLoan vis ℓ Α_c' α τ_f τs) →
    ∀ σ ∈ v_c.toBC :: τ_f :: τs, Disjoint σ.lifetimes v_c.hiddenAdt) ∧
  (∀ ⦃π_l π_b : Path⦄ {res res_b vis : Bool} {ℓ : LoanId} {α₀ α₀' β₀ β₀' α_b : Lifetime}
      {α β β_b : Option Lifetime} {τ_p τ_f p f_0 f : BC.Value} {τs ts : List BC.Value}
      {current : Value},
    EnvRead Ω π_l (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs) →
    EnvRead Ω π_b (.resBorrow res_b ℓ α₀' α_b p ts β₀' β_b f_0 f) →
    E (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs) ∨
      E (.resBorrow res_b ℓ α₀' α_b p ts β₀' β_b f_0 f) →
    ∀ σ ∈ current.toBC :: p :: ts, Disjoint σ.lifetimes current.hiddenAdt) ∧
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_c Α_c' : BC.LftSet} {β₀ β₀' β : Lifetime}
      {β_b : Option Lifetime} {τ_f f_0 f p : BC.Value} {τs ts : List BC.Value}
      {current : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c' β₀' β_b f_0 f p ts) →
    E (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current) ∨
      E (.cyclicResBorrow ℓ Α_c' β₀' β_b f_0 f p ts) →
    ∀ σ ∈ current.toBC :: p :: ts, Disjoint σ.lifetimes current.hiddenAdt) ∧
  (∀ ⦃π : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {current : Value},
    EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current) →
    E (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current) →
    ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes current.hiddenAdt) ∧
  (∀ ⦃π : Path⦄ {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value} {current : Value},
    EnvRead Ω π (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs) →
    E (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs) →
    ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes current.hiddenAdt)

/-- The clauses of `Env.CyclicSetsCoveredAt` at the pairs with an endpoint exempted by `E`. -/
def Env.CyclicSetsCoveredAtExcept (Γ : LftCtx) (E : Value → Prop) (Ω : Env) : Prop :=
  (∀ ⦃π_b π_l : Path⦄ {ℓ : LoanId} {Α_c : BC.LftSet} {β α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    E (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∨ E (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    CyclicSetCoveredBy Γ Α_c (Ω.alphaAt Γ π_l)) ∧
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value}
      {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
    E (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) ∨
      E (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
    CyclicSetCoveredBy Γ Α_c (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b)))

/-- **Transport hidden-freeness reads back up to moves and exceptions.** -/
theorem Env.TransportHiddenFree.of_headReadsBackExcept {Γ : LftCtx} {E : Value → Prop}
    {Ω Ω' : Env} (h : Ω.TransportHiddenFree) (hb : Env.HeadReadsBackExcept Γ E Ω' Ω)
    (hE : Env.TransportHiddenFreeExcept E Ω') : Ω'.TransportHiddenFree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro π_b π_l ℓ α₀ α₀' α_l α τ_p_0 τ_p τ_f τs v_c vis hbr hlr σ hσ
    by_cases hEb : E (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)
    case pos => exact hE.1 hbr hlr (Or.inl hEb) σ hσ
    by_cases hEl : E (.mutLoan vis ℓ α₀' α_l τ_f τs)
    case pos => exact hE.1 hbr hlr (Or.inr hEl) σ hσ
    obtain ⟨_, wb, hwb, hheadb, -, hchb⟩ := hb _ _ hbr (by simp [Value.hiddenInvHead]) hEb
    obtain ⟨_, wl, hwl, hheadl, -, -⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨α₀₁, α₁, σ₁, σ₂, c, rfl⟩ := Value.hiddenInvHead_eq_mutBorrow hheadb
    obtain ⟨vis₁, α₀₂, α₂, rfl⟩ := Value.hiddenInvHead_eq_mutLoan hheadl
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchb .deref v_c rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.1 hwb hwl
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_2 =>
    intro π α₀ α v τ_f τs hvr σ hσ
    by_cases hEv : E (.virtualMutLoan α₀ α v τ_f τs)
    case pos => exact hE.2.1 hvr hEv σ hσ
    obtain ⟨_, wv, hwv, hheadv, -, hchv⟩ := hb _ _ hvr (by simp [Value.hiddenInvHead]) hEv
    obtain ⟨α₀₁, α₁, c, rfl⟩ := Value.hiddenInvHead_eq_virtualMutLoan hheadv
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchv .loan v rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.1 hwv
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_3 =>
    intro π_b π_l ℓ Α_c Α_c' β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hbr hlr σ hσ
    by_cases hEb : E (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
    case pos => exact hE.2.2.1 hbr hlr (Or.inl hEb) σ hσ
    by_cases hEl : E (.cyclicMutLoan vis ℓ Α_c' α τ_f τs)
    case pos => exact hE.2.2.1 hbr hlr (Or.inr hEl) σ hσ
    obtain ⟨_, wb, hwb, hheadb, -, hchb⟩ := hb _ _ hbr (by simp [Value.hiddenInvHead]) hEb
    obtain ⟨_, wl, hwl, hheadl, -, -⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hheadb
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hheadl
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchb .cycle v_c rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.2.1 hwb hwl
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_4 =>
    intro π_l π_b res res_b vis ℓ α₀ α₀' β₀ β₀' α_b α β β_b τ_p τ_f p f_0 f τs ts current
      hlr hbr σ hσ
    by_cases hEl : E (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs)
    case pos => exact hE.2.2.2.1 hlr hbr (Or.inl hEl) σ hσ
    by_cases hEb : E (.resBorrow res_b ℓ α₀' α_b p ts β₀' β_b f_0 f)
    case pos => exact hE.2.2.2.1 hlr hbr (Or.inr hEb) σ hσ
    obtain ⟨_, wl, hwl, hheadl, -, hchl⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨_, wb, hwb, hheadb, -, -⟩ := hb _ _ hbr (by simp [Value.hiddenInvHead]) hEb
    obtain ⟨res₁, α₀₁, α₁, σ₁, c, vis₁, β₀₁, β₁, rfl⟩ := Value.hiddenInvHead_eq_resLoan hheadl
    obtain ⟨res₂, α₀₂, α₂, β₀₂, β₂, f₀₂, f₂, rfl⟩ := Value.hiddenInvHead_eq_resBorrow hheadb
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.2.2.1 hwl hwb
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_5 =>
    intro π_l π_b vis ℓ Α_c Α_c' β₀ β₀' β β_b τ_f f_0 f p τs ts current hlr hbr σ hσ
    by_cases hEl : E (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current)
    case pos => exact hE.2.2.2.2.1 hlr hbr (Or.inl hEl) σ hσ
    by_cases hEb : E (.cyclicResBorrow ℓ Α_c' β₀' β_b f_0 f p ts)
    case pos => exact hE.2.2.2.2.1 hlr hbr (Or.inr hEb) σ hσ
    obtain ⟨_, wl, hwl, hheadl, -, hchl⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨_, wb, hwb, hheadb, -, -⟩ := hb _ _ hbr (by simp [Value.hiddenInvHead]) hEb
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hheadl
    obtain ⟨β₂, f₀₂, f₂, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hheadb
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hfree := h.2.2.2.2.1 hwl hwb
    rw [hadt]
    rcases List.mem_cons.mp hσ with rfl | hσ
    case inl => exact (hfree _ List.mem_cons_self).mono_left hbc
    case inr => exact hfree σ (List.mem_cons_of_mem _ hσ)
  case refine_6 =>
    intro π vis ℓ Α_c β₀ β τ_f τs current hlr σ hσ
    by_cases hEl : E (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current)
    case pos => exact hE.2.2.2.2.2.1 hlr hEl σ hσ
    obtain ⟨_, wl, hwl, hheadl, -, hchl⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hheadl
    obtain ⟨c₀, hc₀, hadt, -⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    rw [hadt]
    exact h.2.2.2.2.2.1 hwl σ hσ
  case refine_7 =>
    intro π res vis ℓ α₀ β₀ α β τ_p τ_f τs current hlr σ hσ
    by_cases hEl : E (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs)
    case pos => exact hE.2.2.2.2.2.2 hlr hEl σ hσ
    obtain ⟨_, wl, hwl, hheadl, -, hchl⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨res₁, α₀₁, α₁, σ₁, c, vis₁, β₀₁, β₁, rfl⟩ := Value.hiddenInvHead_eq_resLoan hheadl
    obtain ⟨c₀, hc₀, hadt, -⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    rw [hadt]
    exact h.2.2.2.2.2.2 hwl σ hσ

/-- **Cyclic-set coverage reads back up to moves and exceptions.** -/
theorem Env.CyclicSetsCoveredAt.of_headReadsBackExcept {Γ : LftCtx} {E : Value → Prop}
    {Ω Ω' : Env} (h : Env.CyclicSetsCoveredAt Γ Ω) (hb : Env.HeadReadsBackExcept Γ E Ω' Ω)
    (hE : Env.CyclicSetsCoveredAtExcept Γ E Ω') : Env.CyclicSetsCoveredAt Γ Ω' := by
  constructor
  case left =>
    intro π_b π_l ℓ Α_c β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hbr hlr
    by_cases hEb : E (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
    case pos => exact hE.1 hbr hlr (Or.inl hEb)
    by_cases hEl : E (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
    case pos => exact hE.1 hbr hlr (Or.inr hEl)
    obtain ⟨_, wb, hwb, hheadb, -, -⟩ := hb _ _ hbr (by simp [Value.hiddenInvHead]) hEb
    obtain ⟨_, wl, hwl, hheadl, hkl, -⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hheadb
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hheadl
    exact (h.1 hwb hwl).of_kept hkl
  case right =>
    intro π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c hlr hbr
    by_cases hEl : E (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
    case pos => exact hE.2 hlr hbr (Or.inl hEl)
    by_cases hEb : E (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs')
    case pos => exact hE.2 hlr hbr (Or.inr hEb)
    obtain ⟨_, wl, hwl, hheadl, -, -⟩ := hb _ _ hlr (by simp [Value.hiddenInvHead]) hEl
    obtain ⟨_, wb, hwb, hheadb, hkb, -⟩ := hb _ _ hbr (by simp [Value.hiddenInvHead]) hEb
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hheadl
    obtain ⟨β₂, f₀, f, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hheadb
    exact (h.2 hwl hwb).of_kept (hkb.filterLe _)

private theorem Value.childAt_eq_loan_of {v c : Value} {e : PathElem}
    (hv : ∀ e', e' ≠ .loan → v.childAt e' = none) (h : v.childAt e = some c) : e = .loan := by
  by_contra hne
  rw [hv e hne] at h
  cases h

private theorem Value.cyclicResLoan_childAt_ne_loan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v : Value} :
    ∀ e', e' ≠ .loan → (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).childAt e' = none := by
  intro e' he'
  cases e' with
  | loan => exact (he' rfl).elim
  | deref | bot | var | cycle | field | ifThenElse => rfl

private theorem Value.fakeMutLoan_childAt_ne_loan {α : Option Lifetime} {v : Value} :
    ∀ e', e' ≠ .loan → (Value.fakeMutLoan α v).childAt e' = none := by
  intro e' he'
  cases e' with
  | loan => exact (he' rfl).elim
  | deref | bot | var | cycle | field | ifThenElse => rfl

private theorem Value.activatedResLoan_childAt_ne_loan {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {v : Value} {ηs : List Lifetime} :
    ∀ e', e' ≠ .loan → (Value.activatedResLoan α τ_p τ_c β τ_f v ηs).childAt e' = none := by
  intro e' he'
  cases e' with
  | loan => exact (he' rfl).elim
  | deref | bot | var | cycle | field | ifThenElse => rfl

private theorem Value.activatedResBorrow_childAt_ne_loan {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {v : Value} :
    ∀ e', e' ≠ .loan → (Value.activatedResBorrow α τ_p β τ_f v).childAt e' = none := by
  intro e' he'
  cases e' with
  | loan => exact (he' rfl).elim
  | deref | bot | var | cycle | field | ifThenElse => rfl

private theorem Value.cyclicResBorrow_childAt_none {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Option Lifetime} {f_0 f p : BC.Value} {ts : List BC.Value}
    (e : PathElem) (c : Value)
    (h : (Value.cyclicResBorrow ℓ Α_c β₀ β f_0 f p ts).childAt e = some c) : False := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h

/-- **Read-back across a cyclic cut** (ReorgEnd-ReservedBorrow-Cyclic): the reserved loan at
    `π_l` becomes a cyclic reserved loan (under its activation wrappers) whose current value is
    the old one with the inner reserved borrow at `P` replaced by a cyclic reserved borrow. Every
    other pair is read back from the source, through the cyclic loan, whose stored set `∅` keeps
    the source anchor `filter_{Γ,α₀}(…)` since `α₀` is dead. The two created endpoints are
    exempted. -/
theorem Env.cyclicCut_headReadsBackExcept {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path}
    {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current cut : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hinner : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead Γ (some α₀))
    (hwrite : Write current P
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) cut)
    (hto : cut.toBC = current.toBC) (hadtCut : cut.hiddenAdt = current.hiddenAdt)
    (houterWrite : EnvWrite Ω π_l
      (if res then
        .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
          (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω') :
    Env.HeadReadsBackExcept Γ
      (fun w => w = .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut ∨
        w = .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) Ω' Ω := by
  have hkept : LftSetKept Γ (BC.LftSet.filterLe Γ (some α₀) (Ω.alphaAt Γ π_l)) ∅ :=
    LftSetKept.of_dead (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h) ∅
  have hcrb : ∀ {B B' : BC.LftSet} {v : Value},
      Value.HeadReadsBackExcept Γ
        (fun w => w = .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut ∨
          w = .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) B'
        (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) B v := by
    intro B B' v
    exact Value.HeadReadsBackExcept.leaf (Or.inr (Or.inr rfl)) Value.cyclicResBorrow_childAt_none
  have hcut : Value.HeadReadsBackExcept Γ
      (fun w => w = .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut ∨
        w = .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) ∅ cut
      (BC.LftSet.filterLe Γ (some α₀) (Ω.alphaAt Γ π_l)) current := by
    refine Value.HeadReadsBackExcept.write hwrite hinner hkept ?_ ?_ ?_
    case refine_1 =>
      cases res_b with
      | false => exact hcrb
      | true =>
          exact Value.HeadReadsBackExcept.wrapNew (Or.inl rfl) rfl
            (fun _ _ h => Value.childAt_eq_loan_of Value.activatedResBorrow_childAt_ne_loan h) hcrb
    case refine_2 =>
      cases res_b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt]
      | true => simp only [↓reduceIte, Value.hiddenAdt]
    case refine_3 =>
      cases res_b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, subset_refl]
      | true =>
          simp only [↓reduceIte, Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
            subset_refl]
  have hcrl : ∀ {B : BC.LftSet}, Value.HeadReadsBackExcept Γ
      (fun w => w = .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut ∨
        w = .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) B
      (.cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut)
      (BC.LftSet.filterLe Γ (some α₀) (Ω.alphaAt Γ π_l)) current := by
    intro B
    exact Value.HeadReadsBackExcept.wrapNew (Or.inr (Or.inl rfl)) rfl
      (fun _ _ h => Value.childAt_eq_loan_of Value.cyclicResLoan_childAt_ne_loan h)
      (by simpa only [Value.alphaAt] using hcut)
  have hact : ∀ {B : BC.LftSet}, Value.HeadReadsBackExcept Γ
      (fun w => w = .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut ∨
        w = .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) B
      (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
      (BC.LftSet.filterLe Γ (some α₀) (Ω.alphaAt Γ π_l)) current := by
    intro B
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    case isTrue =>
      exact Value.HeadReadsBackExcept.wrapNew (Or.inl rfl) rfl
        (fun _ _ h => Value.childAt_eq_loan_of Value.fakeMutLoan_childAt_ne_loan h) hcrl
    case isFalse => exact hcrl
  refine houterWrite.headReadsBackExcept hloan ?_ ?_ ?_
  case refine_1 =>
    refine Value.HeadReadsBackExcept.wrapOld (e := .loan) rfl ?_
    simp only [Value.alphaAt]
    cases res with
    | false => exact hact
    | true =>
        exact Value.HeadReadsBackExcept.wrapNew (Or.inl rfl) rfl
          (fun _ _ h => Value.childAt_eq_loan_of Value.activatedResLoan_childAt_ne_loan h) hact
  case refine_2 =>
    have hA : (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).hiddenAdt =
        cut.hiddenAdt := by
      unfold Value.activationCyclicResLoan Value.reservedFutureView
      split
      case isTrue => simp only [Value.hiddenAdt]
      case isFalse => simp only [Value.hiddenAdt]
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt]
        rw [hA, hadtCut]
    | true =>
        simp only [↓reduceIte, Value.hiddenAdt]
        rw [hA, hadtCut]
  case refine_3 =>
    have hImage : (if res then
        Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
          (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).toBC =
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
      cases res with
      | false =>
          cases vis with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
              Value.activationCyclicResLoan_toBC]
          | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
              Value.activationCyclicResLoan_toBC]
      | true => simp only [↓reduceIte, Value.toBC, hto]
    rw [hImage]

/-- **Coverage and transport hidden-freeness across a cyclic cut.** The created cyclic reserved
    pair has the stored set `∅` (covered trivially); its borrow-side transport clause is the
    reserved pair's (`cut` has the BC view and the ADT hidden lifetimes of `current`, the promised
    views are kept) and its loan-side clause is the reserved loan's (clause 7). Every other pair
    is read back (`Env.cyclicCut_headReadsBackExcept`); the source has no other endpoint of `ℓ`
    (loan and borrow unicity). -/
theorem Env.cyclicCut_coveredAndTransportFree {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path}
    {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current cut : Value}
    (hcov : Env.CyclicSetsCoveredAt Γ Ω) (hfree : Ω.TransportHiddenFree)
    (hlu : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    (hbu : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ →
        π' = π)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hinner : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead Γ (some α₀))
    (hwrite : Write current P
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) cut)
    (hto : cut.toBC = current.toBC) (hadtCut : cut.hiddenAdt = current.hiddenAdt)
    (houterWrite : EnvWrite Ω π_l
      (if res then
        .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
          (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω') :
    Env.CyclicSetsCoveredAt Γ Ω' ∧ Ω'.TransportHiddenFree := by
  have hb := Env.cyclicCut_headReadsBackExcept hloan hinner hdead hwrite hto hadtCut houterWrite
  have hborrow : EnvRead Ω ⟨π_l.pos, π_l.projs ++ (PathElem.loan :: P)⟩
      (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) :=
    hloan.append (Read.cons_iff.mpr ⟨current, rfl, hinner⟩)
  -- No old cyclic reserved loan / borrow of `ℓ` survives: the source's endpoints of `ℓ` are the
  -- reserved ones.
  have hnoL : ∀ {q : Path} {vis' : Bool} {Α_c : BC.LftSet} {β₀' β' : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {c : Value},
      EnvRead Ω' q (.cyclicResLoan vis' ℓ Α_c β₀' β' τ_f τs c) →
      (.cyclicResLoan vis' ℓ Α_c β₀' β' τ_f τs c : Value) =
        .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut := by
    intro q vis' Α_c β₀' β' τ_f τs c hr
    by_contra hne
    obtain ⟨q₀, w, hw, hhead, -, -⟩ := hb _ _ hr (by simp [Value.hiddenInvHead])
      (by
        rintro (h | h)
        case inl => exact hne h
        case inr => cases h)
    obtain ⟨vis₁, β₁, c₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hhead
    have hq := hlu hloan hw rfl rfl
    subst hq
    cases hloan.det hw
  have hnoB : ∀ {q : Path} {Α_c : BC.LftSet} {β₀' : Lifetime} {β' : Option Lifetime}
      {f_0 f p : BC.Value} {ts : List BC.Value},
      EnvRead Ω' q (.cyclicResBorrow ℓ Α_c β₀' β' f_0 f p ts) →
      (.cyclicResBorrow ℓ Α_c β₀' β' f_0 f p ts : Value) =
        .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b := by
    intro q Α_c β₀' β' f_0 f p ts hr
    by_contra hne
    obtain ⟨q₀, w, hw, hhead, -, -⟩ := hb _ _ hr (by simp [Value.hiddenInvHead])
      (by
        rintro (h | h)
        case inl => cases h
        case inr => exact hne h)
    obtain ⟨β₁, f₀₁, f₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hhead
    have hq := hbu hborrow hw rfl rfl
    subst hq
    cases hborrow.det hw
  constructor
  case left =>
    refine hcov.of_headReadsBackExcept hb ⟨?_, ?_⟩
    case refine_1 =>
      intro π_b π_l' ℓ' Α_c β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis' hbr hlr hE
      exact absurd hE (by simp)
    case refine_2 =>
      intro π_l' π_b ℓ' vis' Α_c β₀' β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c hlr hbr hE
      have hΑ : Α_c = ∅ := by
        rcases hE with (h | h) | (h | h)
        case inl.inl => cases h; rfl
        case inl.inr => cases h
        case inr.inl => cases h
        case inr.inr => cases h; rfl
      subst hΑ
      intro γ hγ
      exact absurd hγ (Finset.notMem_empty _)
  case right =>
    refine hfree.of_headReadsBackExcept hb ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_1 =>
      intro π_b π_l' ℓ' α₀' α₀'' α_l' α τ_p_0 τ_p τ_f τs v_c vis' hbr hlr hE
      exact absurd hE (by simp)
    case refine_2 =>
      intro π α₀' α v τ_f τs hvr hE
      exact absurd hE (by simp)
    case refine_3 =>
      intro π_b π_l' ℓ' Α_c Α_c' β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis' hbr hlr hE
      exact absurd hE (by simp)
    case refine_4 =>
      intro π_l' π_b res' res_b' vis' ℓ' α₀' α₀'' β₀' β₀'' α_b' α β β_b' τ_p τ_f p f_0 f τs ts
        current' hlr hbr hE
      exact absurd hE (by simp)
    case refine_5 =>
      intro π_l' π_b vis' ℓ' Α_c Α_c' β₀' β₀'' β β_b' τ_f f_0 f p τs ts current' hlr hbr hE
      have hℓ : ℓ' = ℓ := by
        rcases hE with (h | h) | (h | h)
        case inl.inl => cases h; rfl
        case inl.inr => cases h
        case inr.inl => cases h
        case inr.inr => cases h; rfl
      subst hℓ
      have hL := hnoL hlr
      have hB := hnoB hbr
      cases hL
      cases hB
      have h4 := hfree.2.2.2.1 hloan hborrow
      rw [hto, hadtCut]
      exact h4
    case refine_6 =>
      intro π vis' ℓ' Α_c β₀' β τ_f τs current' hlr hE
      rcases hE with h | h
      case inl =>
        cases h
        rw [hadtCut]
        exact hfree.2.2.2.2.2.2 hloan
      case inr => cases h
    case refine_7 =>
      intro π res' vis' ℓ' α₀' β₀' α β τ_p τ_f τs current' hlr hE
      exact absurd hE (by simp)

private theorem Value.cyclicMutBorrow_childAt_ne_cycle {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value} :
    ∀ e', e' ≠ .cycle → (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v).childAt e' = none := by
  intro e' he'
  cases e' with
  | cycle => exact (he' rfl).elim
  | deref | loan | bot | var | field | ifThenElse => rfl

private theorem Value.cyclicMutLoan_childAt_none {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} (e : PathElem) (c : Value)
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).childAt e = some c) : False := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h

/-- **Coverage and transport hidden-freeness across ReorgEnd-MutableBorrow-Cyclic**: the mutable
    borrow at `π_b` (of a dead `α₀`) becomes a cyclic mutable borrow of stored set `∅` whose
    retained value is the old content with the inner mutable loan at `P_l` converted to a cyclic
    one (same future views). The created pair is covered trivially and its transport clause is
    the mutable pair's; every other pair is read back through `cycle` (anchor `∅`, which keeps
    the source anchor `filter_{Γ,α₀}(…)` since `α₀` is dead). -/
theorem Env.mbCyclic_coveredAndTransportFree {Γ : LftCtx} {Ω Ω₁ : Env} {π_b : Path}
    {P_l : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α₀' α_l : Lifetime}
    {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_f : BC.Value} {τs : List BC.Value}
    {v v'_c : Value}
    (hcov : Env.CyclicSetsCoveredAt Γ Ω) (hfree : Ω.TransportHiddenFree)
    (hlu : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    (hbu : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ →
        π' = π)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀' α_l τ_f τs))
    (hdead : BC.LftDead Γ (some α₀)) (hα' : α'_l = some α_l ∨ α'_l = none)
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) v'_c)
    (hadtV : v'_c.hiddenAdt = v.hiddenAdt)
    (hwrite_b : EnvWrite Ω π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 v'_c.toBC v'_c) Ω₁) :
    Env.CyclicSetsCoveredAt Γ Ω₁ ∧ Ω₁.TransportHiddenFree := by
  have hkept : LftSetKept Γ (BC.LftSet.filterLe Γ (some α₀) (Ω.alphaAt Γ π_b)) ∅ :=
    LftSetKept.of_dead (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h) ∅
  have hcmlBC : (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC.lifetimes ⊆
      (Value.mutLoan vis ℓ α₀' α_l τ_f τs).toBC.lifetimes := by
    cases vis with
    | false => simp only [Value.toBC, subset_refl]
    | true =>
        rcases hα' with rfl | rfl
        case inl =>
          simp only [Value.toBC]
          exact subset_refl _
        case inr =>
          simp only [Value.toBC, BC.Value.lifetimes]
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          case inl => simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at h
          case inr => exact Finset.mem_union_right _ h
  have hvBC : v'_c.toBC.lifetimes ⊆ v.toBC.lifetimes := by
    simpa only [Finset.union_empty] using
      hwriteInner.toBC_lifetimes_subset_union (X := ∅) hreadInner
        (by simpa only [Finset.union_empty] using hcmlBC)
  have hb : Env.HeadReadsBackExcept Γ
      (fun w => w = .cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 v'_c.toBC v'_c ∨
        w = .cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) Ω₁ Ω := by
    refine hwrite_b.headReadsBackExcept hborrow ?_ ?_ ?_
    case refine_1 =>
      refine Value.HeadReadsBackExcept.wrapOld (e := .deref) rfl ?_
      refine Value.HeadReadsBackExcept.wrapNew (e := .cycle) (Or.inr (Or.inl rfl)) rfl
        (fun _ _ h => by
          by_contra hne
          rw [Value.cyclicMutBorrow_childAt_ne_cycle _ hne] at h
          cases h) ?_
      simp only [Value.alphaAt]
      refine Value.HeadReadsBackExcept.write hwriteInner hreadInner hkept ?_ ?_ ?_
      case refine_1 =>
        exact Value.HeadReadsBackExcept.leaf (Or.inr (Or.inr rfl))
          Value.cyclicMutLoan_childAt_none
      case refine_2 => simp only [Value.hiddenAdt]
      case refine_3 => exact hcmlBC
    case refine_2 =>
      simp only [Value.hiddenAdt]
      exact hadtV
    case refine_3 =>
      simp only [Value.toBC, BC.Value.lifetimes]
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      case inl =>
        rcases Finset.mem_union.mp h with h | h
        case inl => simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at h
        case inr => exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      case inr => exact Finset.mem_union_right _ (hvBC h)
  have hloan : EnvRead Ω ⟨π_b.pos, π_b.projs ++ (PathElem.deref :: P_l)⟩
      (.mutLoan vis ℓ α₀' α_l τ_f τs) :=
    hborrow.append (Read.cons_iff.mpr ⟨v, rfl, hreadInner⟩)
  have hnoB : ∀ {q : Path} {Α_c : BC.LftSet} {β : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {c : Value},
      EnvRead Ω₁ q (.cyclicMutBorrow ℓ Α_c β σ_p_0 σ_p σ_c_0 σ_c c) →
      (.cyclicMutBorrow ℓ Α_c β σ_p_0 σ_p σ_c_0 σ_c c : Value) =
        .cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 v'_c.toBC v'_c := by
    intro q Α_c β σ_p_0 σ_p σ_c_0 σ_c c hr
    by_contra hne
    obtain ⟨q₀, w, hw, hhead, -, -⟩ := hb _ _ hr (by simp [Value.hiddenInvHead])
      (by
        rintro (h | h)
        case inl => exact hne h
        case inr => cases h)
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hhead
    have hq := hbu hborrow hw rfl rfl
    subst hq
    cases hborrow.det hw
  have hnoL : ∀ {q : Path} {vis' : Bool} {Α_c : BC.LftSet} {β : Option Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₁ q (.cyclicMutLoan vis' ℓ Α_c β σ_f σs) →
      (.cyclicMutLoan vis' ℓ Α_c β σ_f σs : Value) = .cyclicMutLoan vis ℓ ∅ α'_l τ_f τs := by
    intro q vis' Α_c β σ_f σs hr
    by_contra hne
    obtain ⟨q₀, w, hw, hhead, -, -⟩ := hb _ _ hr (by simp [Value.hiddenInvHead])
      (by
        rintro (h | h)
        case inl => cases h
        case inr => exact hne h)
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hhead
    have hq := hlu hloan hw rfl rfl
    subst hq
    cases hloan.det hw
  constructor
  case left =>
    refine hcov.of_headReadsBackExcept hb ⟨?_, ?_⟩
    case refine_1 =>
      intro π_b' π_l' ℓ' Α_c β α₁ σ_p_0 σ_p σ_c_0 σ_c σ_f σs c vis' hbr hlr hE
      have hΑ : Α_c = ∅ := by
        rcases hE with (h | h) | (h | h)
        case inl.inl => cases h; rfl
        case inl.inr => cases h
        case inr.inl => cases h
        case inr.inr => cases h; rfl
      subst hΑ
      intro γ hγ
      exact absurd hγ (Finset.notMem_empty _)
    case refine_2 =>
      intro π_l' π_b' vis' ℓ' Α_c β₀ β β_b σ_f σ_b_0 σ_b σ_p σs σs' c hlr hbr hE
      exact absurd hE (by simp)
  case right =>
    refine hfree.of_headReadsBackExcept hb ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_1 =>
      intro π_b' π_l' ℓ' β₀ β₀' β_l β σ_p_0 σ_p σ_f σs c vis' hbr hlr hE
      exact absurd hE (by simp)
    case refine_2 =>
      intro π β₀ β c σ_f σs hvr hE
      exact absurd hE (by simp)
    case refine_3 =>
      intro π_b' π_l' ℓ' Α_c Α_c' β β' σ_p_0 σ_p σ_c_0 σ_c σ_f σs c vis' hbr hlr hE
      have hℓ : ℓ' = ℓ := by
        rcases hE with (h | h) | (h | h)
        case inl.inl => cases h; rfl
        case inl.inr => cases h
        case inr.inl => cases h
        case inr.inr => cases h; rfl
      subst hℓ
      have hB := hnoB hbr
      have hL := hnoL hlr
      cases hB
      cases hL
      have h1 := hfree.1 hborrow hloan
      rw [hadtV]
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ
      case inl => exact (h1 _ List.mem_cons_self).mono_left hvBC
      case inr => exact h1 σ (List.mem_cons_of_mem _ hσ)
    case refine_4 =>
      intro π_l' π_b' res' res_b' vis' ℓ' β₀ β₀' β₁ β₁' α_b' β β' β_b' σ_p σ_f p f_0 f σs ts c
        hlr hbr hE
      exact absurd hE (by simp)
    case refine_5 =>
      intro π_l' π_b' vis' ℓ' Α_c Α_c' β₀ β₀' β β_b' σ_f f_0 f p σs ts c hlr hbr hE
      exact absurd hE (by simp)
    case refine_6 =>
      intro π vis' ℓ' Α_c β₀ β σ_f σs c hlr hE
      exact absurd hE (by simp)
    case refine_7 =>
      intro π res' vis' ℓ' β₀ β₀' β β' σ_p σ_f σs c hlr hE
      exact absurd hE (by simp)

end BorrowCheck.LLBCA

end
