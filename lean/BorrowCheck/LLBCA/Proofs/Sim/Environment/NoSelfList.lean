/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.NoSelfList — hidden lists and "NoSelfList"

  `lists(v)` (`Value.hiddenLists`) related to the reads of `v` (finiteness, membership,
  reads and writes), and the proof-only predicate `Env.NoSelfList`: no mutable borrow or
  reserved loan of `Ω` has the lifetime killed by its kill-step in the hidden lists of its
  content (the counterpart of `β^? ∉ Γ.forbidden` in BC's ExtForgettable-MutableBorrow),
  with its stability under writes, pushes and read-preserving transfers.
  `reports/report-proof-w3d.md` (W3e) explains why the forgettability transports need it.
-/
module

public import BorrowCheck.LLBCA.Proofs.HiddenLists
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.BC.Proofs.Symbols

@[expose] public section

namespace BorrowCheck.LLBCA

/-- An ADT produced by a write strictly below the root has the header and hidden list of
    the value written into. -/
theorem Write.adt_out_inv {source new out : Value} {S : PathElems}
    (h : Write source S new out) (hS : S ≠ [])
    {T : String} {n : Nat} {c : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hout : out = .adt T n c αs? τs υs ηs τ_h_0?) :
    ∃ υs₀, source = .adt T n c αs? τs υs₀ ηs τ_h_0? := by
  cases h with
  | base hP _ => exact absurd hP hS
  | fieldAdt hv _ _ hout' _ =>
      subst hv
      rw [hout'] at hout
      injection hout with hT hn hc hα hτ _ hη hpin
      subst hT hn hc hα hτ hη hpin
      exact ⟨_, rfl⟩
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot
  | shrLoan | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | fieldTuple
  | ifThenElse => simp_all

/-- A write only adds the hidden lists of the written value. -/
theorem Write.hiddenLists_subset {source new out : Value} {P : PathElems}
    (h : Write source P new out) : out.hiddenLists ⊆ source.hiddenLists ∪ new.hiddenLists := by
  intro η hη
  obtain ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  rcases Write.read_cases h hr with ⟨-, hr'⟩ | ⟨S, -, hS⟩ | ⟨S, -, hSne, old, hold, hw⟩
  · exact Finset.mem_union_left _
      (Value.mem_hiddenLists.mpr ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr', hm⟩)
  · exact Finset.mem_union_right _
      (Value.mem_hiddenLists.mpr ⟨S, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hS, hm⟩)
  · obtain ⟨υs₀, rfl⟩ := Write.adt_out_inv hw hSne rfl
    exact Finset.mem_union_left _
      (Value.mem_hiddenLists.mpr ⟨R, T, n, cons, αs?, τs, υs₀, ηs, τ_h_0?, hold, hm⟩)

/-- A value in which no ADT is read has no hidden list. -/
theorem Value.hiddenLists_eq_empty_of_noAdt {v : Value}
    (h : ∀ S T n cons αs? τs υs ηs τ_h_0?, ¬ Read v S (.adt T n cons αs? τs υs ηs τ_h_0?)) :
    v.hiddenLists = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun η hη => ?_
  obtain ⟨S, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, -⟩ := Value.mem_hiddenLists.mp hη
  exact h S T n cons αs? τs υs ηs τ_h_0? hr

/-! ### NoSelfList -/

/-- No mutable borrow or reserved loan of `Ω` hides its own lifetime. Proof-only. -/
def Env.NoSelfList (Ω : Env) : Prop :=
  (∀ (π : Path) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (τ_p_0 τ_p : BC.Value)
      (v_c : Value),
    EnvRead Ω π (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c) →
    ∀ b, β = some b → b ∉ v_c.hiddenLists) ∧
  (∀ (π : Path) (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p : BC.Value) (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
      (τ_f : BC.Value) (τ_s : List BC.Value),
    EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s) →
    ∀ a, α = some a → a ∉ v_c.hiddenLists)

/-- The same point for the borrows and reserved loans read in a value. Proof-only. -/
def Value.NoSelfList (v : Value) : Prop :=
  (∀ (S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (v_c : Value),
    Read v S (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c) →
    ∀ b, β = some b → b ∉ v_c.hiddenLists) ∧
  (∀ (S : PathElems) (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p : BC.Value) (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
      (τ_f : BC.Value) (τ_s : List BC.Value),
    Read v S (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s) →
    ∀ a, α = some a → a ∉ v_c.hiddenLists)

/-- The hidden lists of a value read in the environment hold hidden lifetimes. -/
theorem Env.HiddenWf.hiddenLists_subset {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) : v.hiddenLists ⊆ Γ.hidden := by
  intro η hη
  obtain ⟨S, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hS, hm⟩ := Value.mem_hiddenLists.mp hη
  obtain ⟨pos, P⟩ := π
  exact (h.2.1 _ T n cons αs? τs υs ηs τ_h_0? (hr.append hS)).1 (List.mem_toFinset.mpr hm)

/-- `hidden_wf` points 1–2: the lists of a value read in the environment are
    unconstrained in the context. -/
theorem Env.HiddenWf.listsUnconstrained {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) : v.ListsUnconstrained Γ.toLftCtx := by
  intro x hx
  have hxh := h.hiddenLists_subset hr hx
  refine .of_ne (h.1.1 hxh) fun c hc heq => ?_
  exact (h.1.2.2 c.shorter c.longer hc).1 (heq ▸ hxh)

/-- `hidden_wf` points 1–2 for the value of a binding. -/
theorem Env.HiddenWf.listsUnconstrained_of_mem {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    {b : Binder} {v : Value} (hmem : (b, v) ∈ Ω.bindings) :
    v.ListsUnconstrained Γ.toLftCtx := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  refine h.listsUnconstrained (π := ⟨i, []⟩) (.base ?_ (.base rfl rfl))
  simp [Env.lookup, List.getElem?_eq_getElem hi, he]

/-- The hidden lists of the value of a binding hold hidden lifetimes. -/
theorem Env.HiddenWf.hiddenLists_subset_of_mem {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    {b : Binder} {v : Value} (hmem : (b, v) ∈ Ω.bindings) : v.hiddenLists ⊆ Γ.hidden := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  refine h.hiddenLists_subset (π := ⟨i, []⟩) (.base ?_ (.base rfl rfl))
  simp [Env.lookup, List.getElem?_eq_getElem hi, he]

open Classical in
/-- `hidden_wf` points 1–2 for the value of a binding, after killing a set of lifetimes
    disjoint from the hidden ones. -/
theorem Env.HiddenWf.listsUnconstrained_killSet_of_mem {Γ : LftCtx} {Ω : Env}
    (h : Env.HiddenWf Γ Ω) {A : Finset Lifetime} (hdisj : A ∩ Γ.hidden = ∅) {b : Binder}
    {v : Value} (hmem : (b, v) ∈ Ω.bindings) :
    v.ListsUnconstrained (Γ.toLftCtx.killSet A) := by
  intro x hx
  have hU := h.listsUnconstrained_of_mem hmem x hx
  have hxh := h.hiddenLists_subset_of_mem hmem hx
  refine ⟨?_, fun c hc => hU.2 c (Finset.mem_filter.mp hc).1⟩
  simp only [BC.LftCtx.killSet, Finset.mem_filter]
  refine ⟨hU.1, fun ⟨α, hα, hle⟩ => ?_⟩
  cases hU.le_eq hle
  exact Finset.notMem_empty x (hdisj ▸ Finset.mem_inter.mpr ⟨hα, hxh⟩)

/-- The point holds of every value read in the environment. -/
theorem Env.NoSelfList.read {Ω : Env} (h : Ω.NoSelfList) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : v.NoSelfList := by
  obtain ⟨pos, P⟩ := π
  refine ⟨fun S ℓ β₀ β τ_p_0 τ_p v_c hS => ?_, fun S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS => ?_⟩
  · exact h.1 ⟨pos, P ++ S⟩ ℓ β₀ β τ_p_0 τ_p v_c (hr.append hS)
  · exact h.2 ⟨pos, P ++ S⟩ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s (hr.append hS)

/-- The point holds of every value read in a value satisfying it. -/
theorem Value.NoSelfList.read {v w : Value} (h : v.NoSelfList) {P : PathElems}
    (hr : Read v P w) : w.NoSelfList := by
  refine ⟨fun S ℓ β₀ β τ_p_0 τ_p v_c hS => ?_, fun S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS => ?_⟩
  · exact h.1 (P ++ S) ℓ β₀ β τ_p_0 τ_p v_c (hr.append hS)
  · exact h.2 (P ++ S) res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s (hr.append hS)

/-- A value in which no ADT is read satisfies the point. -/
theorem Value.NoSelfList.of_noAdt {v : Value}
    (h : ∀ S T n cons αs? τs υs ηs τ_h_0?, ¬ Read v S (.adt T n cons αs? τs υs ηs τ_h_0?)) :
    v.NoSelfList := by
  have hempty : ∀ {S : PathElems} {w : Value}, Read v S w → w.hiddenLists = ∅ :=
    fun hr => Value.hiddenLists_eq_empty_of_noAdt fun S' T n c a t u η p hS' =>
      h _ T n c a t u η p (hr.append hS')
  refine ⟨fun S ℓ β₀ β τ_p_0 τ_p v_c hS b _ => ?_,
    fun S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS a _ => ?_⟩
  · rw [hempty (hS.append (.derefMutBorrow rfl rfl (.base rfl rfl)))]
    exact Finset.notMem_empty b
  · rw [hempty (hS.append (.resLoan rfl rfl (.base rfl rfl)))]
    exact Finset.notMem_empty a

/-- A value whose ADT values all have empty hidden lists satisfies the point. -/
theorem Value.NoSelfList.of_nilLists {v : Value}
    (h : ∀ S T n c a t u ηs p, Read v S (.adt T n c a t u ηs p) → ηs = []) :
    v.NoSelfList := by
  have hempty : ∀ {S : PathElems} {w : Value}, Read v S w → w.hiddenLists = ∅ := by
    intro S w hr
    refine Finset.eq_empty_of_forall_notMem fun η hη => ?_
    obtain ⟨S', T, n, c, a, t, u, ηs, p, hS', hm⟩ := Value.mem_hiddenLists.mp hη
    rw [h _ T n c a t u ηs p (hr.append hS')] at hm
    exact absurd hm List.not_mem_nil
  refine ⟨fun S ℓ β₀ β τ_p_0 τ_p v_c hS b _ => ?_,
    fun S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS a _ => ?_⟩
  · rw [hempty (hS.append (.derefMutBorrow rfl rfl (.base rfl rfl)))]
    exact Finset.notMem_empty b
  · rw [hempty (hS.append (.resLoan rfl rfl (.base rfl rfl)))]
    exact Finset.notMem_empty a

/-- The point transfers to an environment whose mutable borrows and reserved loans are
    read in the original one. -/
theorem Env.NoSelfList.of_reads {Ω Ω' : Env} (h : Ω.NoSelfList)
    (hmb : ∀ {π : Path} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v_c : Value},
      EnvRead Ω' π (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c) →
      ∃ σ, EnvRead Ω σ (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c))
    (hrl : ∀ {π : Path} {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value},
      EnvRead Ω' π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s) →
      ∃ σ, EnvRead Ω σ (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s)) :
    Ω'.NoSelfList := by
  refine ⟨fun π ℓ β₀ β τ_p_0 τ_p v_c hr => ?_,
    fun π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr => ?_⟩
  · obtain ⟨σ, hσ⟩ := hmb hr
    exact h.1 σ ℓ β₀ β τ_p_0 τ_p v_c hσ
  · obtain ⟨σ, hσ⟩ := hrl hr
    exact h.2 σ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hσ

/-- The point from the roots of the environment. -/
theorem Env.NoSelfList.of_roots {Ω : Env}
    (h : ∀ (i : Nat) (v : Value), Ω.lookup i = some v → v.NoSelfList) : Ω.NoSelfList := by
  refine ⟨fun π ℓ β₀ β τ_p_0 τ_p v_c hr => ?_,
    fun π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr => ?_⟩
  · obtain ⟨pos, P⟩ := π
    cases hr with
    | base hl hR => exact (h pos _ hl).1 P ℓ β₀ β τ_p_0 τ_p v_c hR
  · obtain ⟨pos, P⟩ := π
    cases hr with
    | base hl hR => exact (h pos _ hl).2 P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hR

/-- The point holds of the roots of the environment. -/
theorem Env.NoSelfList.root {Ω : Env} (h : Ω.NoSelfList) {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) : v.NoSelfList :=
  h.read (π := ⟨i, []⟩) (.base hl (.base rfl rfl))

/-- Replacing a root by a value satisfying the point preserves it. -/
theorem Env.NoSelfList.update {Ω : Env} (h : Ω.NoSelfList) {i : Nat} {new : Value}
    (hnew : new.NoSelfList) : (Ω.update i new).NoSelfList := by
  refine Env.NoSelfList.of_roots fun j v hl => ?_
  by_cases hij : i = j
  · subst hij
    cases hb : Ω.lookup i with
    | none =>
        unfold Env.lookup at hb hl
        rw [Option.map_eq_none_iff] at hb
        rw [Env.bindings_update_of_none _ _ _ hb] at hl
        rw [hb] at hl
        cases hl
    | some old =>
        rw [Env.lookup_update_self hb] at hl
        cases hl
        exact hnew
  · rw [Env.lookup_update_ne hij] at hl
    exact h.root hl

/-- The point from the children of `v` and its own head. -/
theorem Value.NoSelfList.of_node {v : Value}
    (hch : ∀ e c, v.childAt e = some c → c.NoSelfList)
    (hmb : ∀ ℓ β₀ β τ_p_0 τ_p v_c, v = .mutBorrow ℓ β₀ β τ_p_0 τ_p v_c →
      ∀ b, β = some b → b ∉ v_c.hiddenLists)
    (hrl : ∀ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s,
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s →
      ∀ a, α = some a → a ∉ v_c.hiddenLists) :
    v.NoSelfList := by
  refine ⟨fun S ℓ β₀ β τ_p_0 τ_p v_c hS => ?_,
    fun S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS => ?_⟩
  · cases S with
    | nil => exact hmb ℓ β₀ β τ_p_0 τ_p v_c (Read.det (.base rfl rfl) hS)
    | cons e S =>
        obtain ⟨c, hc, hS⟩ := Read.cons_iff.mp hS
        exact (hch e c hc).1 S ℓ β₀ β τ_p_0 τ_p v_c hS
  · cases S with
    | nil => exact hrl res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s (Read.det (.base rfl rfl) hS)
    | cons e S =>
        obtain ⟨c, hc, hS⟩ := Read.cons_iff.mp hS
        exact (hch e c hc).2 S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS

/-- The point holds of the children of a value satisfying it. -/
theorem Value.NoSelfList.child {v c : Value} (h : v.NoSelfList) {e : PathElem}
    (hc : v.childAt e = some c) : c.NoSelfList :=
  h.read (P := [e]) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- The head condition of a mutable borrow satisfying the point. -/
theorem Value.NoSelfList.head_mutBorrow {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} (h : (Value.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c).NoSelfList) :
    ∀ b, β = some b → b ∉ v_c.hiddenLists :=
  h.1 [] ℓ β₀ β τ_p_0 τ_p v_c (.base rfl rfl)

/-- The head condition of a reserved loan satisfying the point. -/
theorem Value.NoSelfList.head_resLoan {res : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value}
    (h : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s).NoSelfList) :
    ∀ a, α = some a → a ∉ v_c.hiddenLists :=
  h.2 [] res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s (.base rfl rfl)

/-- The content of a mutable borrow read at `q` is read at `q ++ [*]`. -/
private theorem read_ancestor_mutBorrow {Ω : Env} {q : Path} {S : PathElems} {old : Value}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hq : EnvRead Ω q (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c)) (hold : EnvRead Ω (q ++ S) old)
    (hS : S ≠ []) : old.hiddenLists ⊆ v_c.hiddenLists := by
  obtain ⟨pos, P⟩ := q
  cases hq with
  | base hl hr =>
      cases hold with
      | base hl' hr' =>
          change Ω.lookup pos = some _ at hl'
          change Read _ (P ++ S) _ at hr'
          rw [hl] at hl'
          cases hl'
          obtain ⟨mid, hmid, hrest⟩ := hr'.split
          rw [Read.det hmid hr] at hrest
          cases S with
          | nil => exact absurd rfl hS
          | cons e S =>
              obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
              cases e with
              | deref =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact Read.hiddenLists_subset hrc
              | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- The current value of a reserved loan read at `q` is read at `q ++ [loan]`. -/
private theorem read_ancestor_resLoan {Ω : Env} {q : Path} {S : PathElems} {old : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τ_s : List BC.Value}
    (hq : EnvRead Ω q (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s))
    (hold : EnvRead Ω (q ++ S) old)
    (hS : S ≠ []) : old.hiddenLists ⊆ v_c.hiddenLists := by
  obtain ⟨pos, P⟩ := q
  cases hq with
  | base hl hr =>
      cases hold with
      | base hl' hr' =>
          change Ω.lookup pos = some _ at hl'
          change Read _ (P ++ S) _ at hr'
          rw [hl] at hl'
          cases hl'
          obtain ⟨mid, hmid, hrest⟩ := hr'.split
          rw [Read.det hmid hr] at hrest
          cases S with
          | nil => exact absurd rfl hS
          | cons e S =>
              obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact Read.hiddenLists_subset hrc
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **Writes.** Writing at `p` a value satisfying the point, whose hidden lists are hidden
    lists of the value it replaces, preserves the point. -/
theorem Env.NoSelfList.write' {Ω Ω' : Env} {p : Path} {new : Value}
    (h : Ω.NoSelfList) (hw : EnvWrite Ω p new Ω')
    (hsub : ∀ η ∈ new.hiddenLists, ∃ old, EnvRead Ω p old ∧ η ∈ old.hiddenLists)
    (hnew : new.NoSelfList) :
    Ω'.NoSelfList := by
  refine ⟨fun π ℓ β₀ β τ_p_0 τ_p v_c hr b hb => ?_,
    fun π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr a ha => ?_⟩
  · rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hp, hSne, w, hw₀, hww⟩
    · exact h.1 π ℓ β₀ β τ_p_0 τ_p v_c hr₀ b hb
    · exact hnew.1 S ℓ β₀ β τ_p_0 τ_p v_c hS b hb
    · cases hww with
      | base hP _ => exact absurd hP hSne
      | derefMutBorrow hv hP hout hwc =>
          cases hv
          cases hout
          intro hm
          rcases Finset.mem_union.mp (hwc.hiddenLists_subset hm) with hm | hm
          · exact h.1 π ℓ β₀ β τ_p_0 τ_p _ hw₀ b hb hm
          · obtain ⟨old, hold, hm⟩ := hsub _ hm
            have hanc := read_ancestor_mutBorrow hw₀ (hp ▸ hold) hSne
            exact h.1 π ℓ β₀ β τ_p_0 τ_p _ hw₀ b hb (hanc hm)
      | var | derefBox | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt
      | ifThenElse => simp_all
  · rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hp, hSne, w, hw₀, hww⟩
    · exact h.2 π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr₀ a ha
    · exact hnew.2 S res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hS a ha
    · cases hww with
      | base hP _ => exact absurd hP hSne
      | resLoan hv hP hout hwc =>
          cases hv
          cases hout
          intro hm
          rcases Finset.mem_union.mp (hwc.hiddenLists_subset hm) with hm | hm
          · exact h.2 π res ℓ α₀ α τ_p _ vis β₀ β τ_f τ_s hw₀ a ha hm
          · obtain ⟨old, hold, hm⟩ := hsub _ hm
            have hanc := read_ancestor_resLoan hw₀ (hp ▸ hold) hSne
            exact h.2 π res ℓ α₀ α τ_p _ vis β₀ β τ_f τ_s hw₀ a ha (hanc hm)
      | var | derefBox | derefMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot
      | shrLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt
      | ifThenElse => simp_all

/-- Writing at `p` a value satisfying the point, whose hidden lists are hidden lists of the
    value `old` it replaces, preserves the point. -/
theorem Env.NoSelfList.write {Ω Ω' : Env} {p : Path} {old new : Value}
    (h : Ω.NoSelfList) (hw : EnvWrite Ω p new Ω') (hold : EnvRead Ω p old)
    (hsub : new.hiddenLists ⊆ old.hiddenLists) (hnew : new.NoSelfList) :
    Ω'.NoSelfList :=
  h.write' hw (fun _ hη => ⟨old, hold, hsub hη⟩) hnew

/-- Writing a value in which no ADT is read preserves the point. -/
theorem Env.NoSelfList.write_noAdt {Ω Ω' : Env} {p : Path} {new : Value}
    (h : Ω.NoSelfList) (hw : EnvWrite Ω p new Ω')
    (hnew : ∀ S T n cons αs? τs υs ηs τ_h_0?,
      ¬ Read new S (.adt T n cons αs? τs υs ηs τ_h_0?)) :
    Ω'.NoSelfList := by
  refine h.write' hw (fun η hη => ?_) (Value.NoSelfList.of_noAdt hnew)
  rw [Value.hiddenLists_eq_empty_of_noAdt hnew] at hη
  exact absurd hη (Finset.notMem_empty η)

/-- **Pushes.** Pushing an anonymous value satisfying the point preserves it. -/
theorem Env.NoSelfList.consAnon {Ω : Env} {w : Value} (h : Ω.NoSelfList)
    (hw : w.NoSelfList) : (Env.consAnon w Ω).NoSelfList := by
  have hcase : ∀ {π : Path} {v : Value}, EnvRead (Env.consAnon w Ω) π v →
      (π.pos = 0 ∧ Read w π.projs v) ∨ EnvRead Ω ⟨π.pos - 1, π.projs⟩ v := by
    intro π v hr
    cases hr with
    | base hl hr =>
        rcases π with ⟨_ | k, P⟩
        · simp only [Env.lookup, Env.consAnon] at hl
          cases hl
          exact Or.inl ⟨rfl, hr⟩
        · refine Or.inr (.base ?_ hr)
          change ((Env.consAnon w Ω).bindings[k + 1]?).map Prod.snd = _ at hl
          rw [Env.bindings_consAnon, List.getElem?_cons_succ] at hl
          exact hl
  refine ⟨fun π ℓ β₀ β τ_p_0 τ_p v_c hr => ?_,
    fun π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr => ?_⟩
  · rcases hcase hr with ⟨-, hr⟩ | hr
    · exact hw.1 _ ℓ β₀ β τ_p_0 τ_p v_c hr
    · exact h.1 _ ℓ β₀ β τ_p_0 τ_p v_c hr
  · rcases hcase hr with ⟨-, hr⟩ | hr
    · exact hw.2 _ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr
    · exact h.2 _ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s hr

end BorrowCheck.LLBCA

end
