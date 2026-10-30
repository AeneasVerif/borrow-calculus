module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenConsAnon
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenSaturated

/-! # Regrouping anonymous bindings into an aggregate

Op-Tuple and Op-Cons evaluate their operands onto the stack of anonymous bindings,
`consAnonList vals.reverse E`, and then regroup them into a single aggregate `W` (a tuple
or a constructor application whose fields are `vals`) pushed on `E`. Every path is relocated
(`Path.regroup`): the `k`-th pushed value becomes field `n - 1 - k` of the new root, the
other positions shift. This module transports the hidden conjuncts of the simulation
invariant (`hidden_wf`, `hidden_constraints_valid`, `cyclic_sets_covered`) along it. -/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: the relocation of a path of `consAnonList vals.reverse E` when the `n` pushed
    values are regrouped into the fields of one aggregate pushed on `E`. -/
def Path.regroup (n : Nat) (π : Path) : Path :=
  if π.pos < n then ⟨0, .field (n - 1 - π.pos) :: π.projs⟩ else ⟨π.pos - n + 1, π.projs⟩

theorem Path.regroup_append (n : Nat) (π : Path) (Q : PathElems) :
    Path.regroup n (π ++ Q) = Path.regroup n π ++ Q := by
  obtain ⟨pos, P⟩ := π
  show Path.regroup n ⟨pos, P ++ Q⟩ = Path.regroup n ⟨pos, P⟩ ++ Q
  by_cases h : pos < n
  case pos =>
    simp only [Path.regroup, h, if_true]
    rfl
  case neg =>
    simp only [Path.regroup, h, if_false]
    rfl

/-- Membership in a left fold of unions. -/
theorem mem_foldl_union_cases {α : Type} (f : α → Finset Lifetime) {x : Lifetime} :
    ∀ (l : List α) (acc : Finset Lifetime),
      x ∈ l.foldl (fun acc a => acc ∪ f a) acc → x ∈ acc ∨ ∃ a ∈ l, x ∈ f a
  | [], _, hx => Or.inl hx
  | a :: l, acc, hx => by
      rcases mem_foldl_union_cases f l _ hx with hx | ⟨b, hm, hx⟩
      case inl =>
        rcases Finset.mem_union.mp hx with hx | hx
        case inl => exact Or.inl hx
        case inr => exact Or.inr ⟨a, List.mem_cons_self, hx⟩
      case inr => exact Or.inr ⟨b, List.mem_cons_of_mem _ hm, hx⟩

private theorem mem_foldl_retained_cases {x : Lifetime} :
    ∀ (l : List Value) (acc : Multiset Lifetime),
      x ∈ l.foldl (fun acc v => acc + v.retained) acc → x ∈ acc ∨ ∃ v ∈ l, x ∈ v.retained
  | [], _, hx => Or.inl hx
  | v :: l, acc, hx => by
      rcases mem_foldl_retained_cases l _ hx with hx | ⟨w, hw, hxw⟩
      · rcases Multiset.mem_add.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨v, List.mem_cons_self, hx⟩
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hxw⟩

/-- A hidden lifetime of an aggregate hiding no lifetime of its own is hidden in one of its
    components. -/
theorem Value.mem_hiddenOf_fields {vs : List Value} {x : Lifetime}
    (hx : x ∈ (vs.foldl (fun (acc : Finset Lifetime) (v : Value) => acc ∪ v.hiddenAdt) ∅).val +
      vs.foldl (fun (acc : Multiset Lifetime) (v : Value) => acc + v.retained) 0) :
    ∃ c ∈ vs, x ∈ c.hiddenOf := by
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases mem_foldl_union_cases (fun v : Value => v.hiddenAdt) vs ∅ hx with hx | ⟨c, hc, hxc⟩
    · exact absurd hx (Finset.notMem_empty _)
    · exact ⟨c, hc, Multiset.mem_add.mpr (Or.inl hxc)⟩
  · rcases mem_foldl_retained_cases vs 0 hx with hx | ⟨c, hc, hxc⟩
    · exact absurd hx (Multiset.notMem_zero _)
    · exact ⟨c, hc, Multiset.mem_add.mpr (Or.inr hxc)⟩

/-- The children of a tuple are its fields. -/
theorem Value.childAt_tuple_inv {vs : List Value} {e : PathElem} {c : Value}
    (h : (Value.tuple vs).childAt e = some c) : ∃ j, e = .field j ∧ vs[j]? = some c := by
  cases e with
  | field j => exact ⟨j, rfl, h⟩
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h

/-- The children of an ADT value are its fields. -/
theorem Value.childAt_adt_inv {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {e : PathElem} {c : Value}
    (h : (Value.adt T n cons αs? τs vs ηs).childAt e = some c) :
    ∃ j, e = .field j ∧ vs[j]? = some c := by
  cases e with
  | field j => exact ⟨j, rfl, h⟩
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h

section Regroup

variable {vals : List Value} {W : Value} {E : Env}

/-- Forward transport of a read along the regrouping. -/
theorem Env.regroup_fwd
    (hW₁ : ∀ j c, vals[j]? = some c → W.childAt (.field j) = some c)
    {π : Path} {v : Value} (h : EnvRead (Env.consAnonList vals.reverse E) π v) :
    EnvRead (Env.consAnon W E) (Path.regroup vals.length π) v := by
  obtain ⟨pos, P⟩ := π
  by_cases hpos : pos < vals.length
  case pos =>
    have hr := (consAnonList_envRead_get (by simpa using hpos)).1 h
    rw [List.getElem_reverse] at hr
    have hj : vals.length - 1 - pos < vals.length := by omega
    show EnvRead _ (if pos < vals.length then _ else _) v
    rw [if_pos hpos, consAnon_envRead_zero]
    exact Read.cons_iff.mpr ⟨_, hW₁ _ _ (List.getElem?_eq_getElem hj), hr⟩
  case neg =>
    obtain ⟨k, rfl⟩ : ∃ k, pos = vals.length + k := ⟨pos - vals.length, by omega⟩
    have hr : EnvRead E ⟨k, P⟩ v :=
      (consAnonList_envRead_shift (held := vals.reverse)).1 (by simpa using h)
    show EnvRead _ (if vals.length + k < vals.length then _ else _) v
    rw [if_neg hpos]
    have hk : vals.length + k - vals.length + 1 = k + 1 := by omega
    rw [hk, consAnon_envRead_succ]
    exact hr

/-- Backward transport of a read along the regrouping: a read of the result is the new root
    or a relocated read of the stack. -/
theorem Env.regroup_back
    (hW₂ : ∀ e c, W.childAt e = some c → ∃ j, e = .field j ∧ vals[j]? = some c)
    {q : Path} {v : Value} (h : EnvRead (Env.consAnon W E) q v) :
    (q = ⟨0, []⟩ ∧ v = W) ∨
      ∃ π₀, EnvRead (Env.consAnonList vals.reverse E) π₀ v ∧ Path.regroup vals.length π₀ = q := by
  obtain ⟨pos, P⟩ := q
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases P with
      | nil => exact Or.inl ⟨rfl, h.det (.base rfl rfl)⟩
      | cons e P =>
          obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
          obtain ⟨j, rfl, hj⟩ := hW₂ e c hc
          obtain ⟨hjlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
          refine Or.inr ⟨⟨vals.length - 1 - j, P⟩, ?_, ?_⟩
          case refine_1 =>
            rw [consAnonList_envRead_get (by simp; omega), List.getElem_reverse]
            have hidx : vals.length - 1 - (vals.length - 1 - j) = j := by omega
            simp only [hidx]
            exact hr
          case refine_2 =>
            show (if vals.length - 1 - j < vals.length then _ else _) = _
            rw [if_pos (by omega)]
            have hidx : vals.length - 1 - (vals.length - 1 - j) = j := by omega
            simp only [hidx]
  | succ k =>
      rw [consAnon_envRead_succ] at h
      refine Or.inr ⟨⟨vals.length + k, P⟩, ?_, ?_⟩
      case refine_1 =>
        have h' := (consAnonList_envRead_shift (held := vals.reverse) (Ω := E) (k := k)
          (P := P) (r := v)).2 h
        simpa using h'
      case refine_2 =>
        show (if vals.length + k < vals.length then _ else _) = _
        rw [if_neg (by omega)]
        have hk : vals.length + k - vals.length + 1 = k + 1 := by omega
        simp only [hk]

variable (hW₁ : ∀ j c, vals[j]? = some c → W.childAt (.field j) = some c)
  (hW₂ : ∀ e c, W.childAt e = some c → ∃ j, e = .field j ∧ vals[j]? = some c)

include hW₁ hW₂ in
/-- **Regrouping preserves `cyclic_sets_covered`** when the aggregate itself is not cyclic: the
    pairs and anchor walks relocate (`CyclicSetsCovered.relocate`). -/
theorem CyclicSetsCovered.regroup {Γ : LftCtx} (hWnc : ¬ W.IsCyclic)
    (h : CyclicSetsCovered Γ (Env.consAnonList vals.reverse E)) :
    CyclicSetsCovered Γ (Env.consAnon W E) :=
  h.relocate (Path.regroup vals.length) (Path.regroup_append _)
    (fun hr => Env.regroup_fwd hW₁ hr)
    (fun hc hr => by
      rcases Env.regroup_back hW₂ hr with ⟨-, rfl⟩ | ⟨π₀, h₀, he⟩
      case inl => exact absurd hc hWnc
      case inr => exact ⟨π₀, h₀, he⟩)

include hW₁ in
/-- **Regrouping preserves `hidden_constraints_valid`**: the justifying shared loans and
    bottoms are read at the relocated paths; a constraint rooted at a regrouped temporary is
    rooted at the aggregate, one field step further. -/
theorem HiddenConstraintsValid.regroup {Γ : LftCtx}
    (h : HiddenConstraintsValid Γ (Env.consAnonList vals.reverse E)) :
    HiddenConstraintsValid Γ (Env.consAnon W E) := by
  have hall : ∀ {π : Path} {w : Value}, EnvRead (Env.consAnonList vals.reverse E) π w →
      ∃ π', EnvRead (Env.consAnon W E) π' w := fun hr => ⟨_, Env.regroup_fwd hW₁ hr⟩
  have hj : Env.JumpsIn (Env.consAnonList vals.reverse E) (Env.consAnon W E) :=
    ⟨fun hr => hall hr, fun hr => hall hr⟩
  intro c hc
  obtain ⟨v₀, w, hadt, hr, hlog⟩ := h c hc
  have hlog' := hlog.of_jumpsIn hj
  cases hr with
  | sharedLoan hr hle =>
      obtain ⟨π', hr'⟩ := hall hr
      exact ⟨v₀, w, hadt, .sharedLoan hr' hle, hlog'⟩
  | bot hr =>
      obtain ⟨π', hr'⟩ := hall hr
      exact ⟨v₀, w, hadt, .bot hr', hlog'⟩
  | anon hm =>
      rw [Env.bindings_consAnonList] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨x, hmem, he⟩ := List.mem_map.mp hm
        obtain ⟨-, rfl⟩ := Prod.mk.inj he
        obtain ⟨j, hjl, hget⟩ := List.getElem_of_mem (List.mem_reverse.mp hmem)
        have hch : W.childAt (.field j) = some x :=
          hW₁ j _ (hget ▸ List.getElem?_eq_getElem hjl)
        refine ⟨W, w, hadt, .anon (by rw [Env.bindings_consAnon]; exact List.mem_cons_self ..),
          HiddenLogicalRead.step hch ?_ ?_ ?_ ?_ hlog'⟩
        · intro _ _ _ _ _ _ _ _ he
          cases he
        · intro _ _ _ _ _ _ _ _ he
          cases he
        · intro _ _ _ _ _ _ he
          cases he
        · intro _ _ _ _ _ _ _ _ _ _ _ he
          cases he
      · exact ⟨v₀, w, hadt, .anon (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm),
          hlog'⟩

include hW₁ hW₂ in
/-- **Regrouping preserves `hidden_wf`** when the aggregate hides no lifetime of its own
    (a tuple, or a constructor application with `η⃗ = []`, whose type is declared): the ADT
    values are those of the stack at the relocated paths, the hidden lifetimes are those of
    the fields, and the named bindings are unchanged. -/
theorem HiddenWf.regroup {D : BC.DeclCtx} {Γ : LftCtx}
    (hWadt : ∀ T n cons αs? τs vs ηs, W = .adt T n cons αs? τs vs ηs →
      ηs = [] ∧ cons = true ∧ ∃ T_d, D.HasTypeDecl T T_d)
    (hWhid : ∀ x ∈ W.hiddenOf, ∃ c ∈ vals, x ∈ c.hiddenOf)
    (h : HiddenWf D Γ (Env.consAnonList vals.reverse E)) :
    HiddenWf D Γ (Env.consAnon W E) := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := h
  have hbind : (Env.consAnon W E).bindings = (.anon, W) :: E.bindings := by
    simp [Env.consAnon]
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
  case refine_1 =>
    rcases Env.regroup_back hW₂ hr with ⟨-, hW⟩ | ⟨π₀, h₀, -⟩
    case inl =>
      obtain ⟨rfl, rfl, T_d, hT⟩ := hWadt _ _ _ _ _ _ _ hW.symm
      exact ⟨T_d, hT, Or.inr ⟨rfl, rfl⟩⟩
    case inr => exact hdecl _ _ _ _ _ _ _ _ h₀
  case refine_2 =>
    rcases Env.regroup_back hW₂ hr with ⟨-, hW⟩ | ⟨π₀, h₀, -⟩
    case inl =>
      obtain ⟨rfl, -, -⟩ := hWadt _ _ _ _ _ _ _ hW.symm
      exact List.nodup_nil
    case inr => exact hnodup _ _ _ _ _ _ _ _ h₀
  case refine_3 =>
    rcases Env.regroup_back hW₂ hr with ⟨-, hW⟩ | ⟨π₀, h₀, he⟩
    case inl =>
      obtain ⟨rfl, -, -⟩ := hWadt _ _ _ _ _ _ _ hW.symm
      simp
    case inr =>
      rcases Env.regroup_back hW₂ hr' with ⟨-, hW'⟩ | ⟨π₀', h₀', he'⟩
      case inl =>
        obtain ⟨rfl, -, -⟩ := hWadt _ _ _ _ _ _ _ hW'.symm
        simp
      case inr =>
        refine hdisj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₀' ?_
        intro hπ
        subst hπ
        exact hne (he.symm.trans he')
  case refine_4 =>
    intro x hx
    have hread0 : ∀ {k : Nat} {w : Value}, EnvRead (Env.consAnonList vals.reverse E) ⟨k, []⟩ w →
        x ∈ w.hiddenOf → x ∈ Γ.hidden := fun hk hxw =>
      hsub (hk.hiddenOf_subset (Multiset.mem_toFinset.mpr hxw))
    obtain ⟨⟨b, w⟩, hm, hxw⟩ := Env.mem_hiddenOf_bindings.mp (Multiset.mem_toFinset.mp hx)
    rw [hbind] at hm
    rcases List.mem_cons.mp hm with hm | hm
    case inl =>
      simp only [Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨c, hc, hxc⟩ := hWhid x hxw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      refine hread0 (k := vals.length - 1 - j)
        ((consAnonList_envRead_get (by simp; omega)).2 ?_) hxc
      rw [List.getElem_reverse]
      have hidx : vals.length - 1 - (vals.length - 1 - j) = j := by omega
      simp only [hidx]
      exact .base rfl rfl
    case inr =>
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
      have hl : E.lookup k = some w := by simp [Env.lookup, hk]
      have h' := (consAnonList_envRead_shift (held := vals.reverse) (Ω := E) (k := k)
        (P := []) (r := w)).2 (.base hl (.base rfl rfl))
      exact hread0 (k := vals.length + k) (by simpa using h') hxw
  case refine_5 =>
    intro x w hm
    rw [hbind] at hm
    rcases List.mem_cons.mp hm with hm | hm
    case inl =>
      simp only [Prod.mk.injEq] at hm
      exact absurd hm.1 (by simp)
    case inr =>
      refine hnamed x w ?_
      rw [consAnonList_bindings]
      exact List.mem_append_right _ hm

include hW₂ in
/-- **Regrouping preserves `shc_closed`** when the aggregate is neither a shared borrow nor a
    shared loan: every other shared borrow or loan is read in the stack. -/
theorem ShcClosed.regroup {Γ : LftCtx}
    (hWb : ∀ ℓ α₀ τ₀ α τ, W ≠ .shrBorrow ℓ α₀ τ₀ α τ)
    (hWl : ∀ vis ℓ ρ v_l, W ≠ .shrLoan vis ℓ ρ v_l)
    (h : ShcClosed Γ (Env.consAnonList vals.reverse E)) :
    ShcClosed Γ (Env.consAnon W E) := by
  apply h.of_shared_read_imp
  · intro π ℓ α₀ τ₀ α τ hr
    rcases Env.regroup_back hW₂ hr with ⟨-, he⟩ | ⟨π₀, h₀, -⟩
    case inl => exact absurd he.symm (hWb ℓ α₀ τ₀ α τ)
    case inr => exact ⟨π₀, h₀⟩
  · intro π vis ℓ ρ v_l hr
    rcases Env.regroup_back hW₂ hr with ⟨-, he⟩ | ⟨π₀, h₀, -⟩
    case inl => exact absurd he.symm (hWl vis ℓ ρ v_l)
    case inr => exact ⟨π₀, h₀⟩

include hW₂ in
/-- Regrouping reads no new shared loan when the aggregate is not a shared loan. -/
theorem Env.SharedLoansIn.regroup (hWl : ∀ vis ℓ ρ v_l, W ≠ .shrLoan vis ℓ ρ v_l)
    (hWb : ∀ ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c, W ≠ .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hWr : ∀ vis ℓ Α β₀ β τ_f τs v_c, W ≠ .cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) :
    Env.SharedLoansIn (Env.consAnon W E) (Env.consAnonList vals.reverse E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π vis ℓ ρ v_l hr
    rcases Env.regroup_back hW₂ hr with ⟨-, he⟩ | ⟨π₀, h₀, -⟩
    case inl => exact absurd he.symm (hWl vis ℓ ρ v_l)
    case inr => exact ⟨π₀, h₀⟩
  · intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    rcases Env.regroup_back hW₂ hr with ⟨-, he⟩ | ⟨π₀, h₀, -⟩
    case inl => exact absurd he.symm (hWb ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)
    case inr => exact ⟨π₀, h₀⟩
  · intro π vis ℓ Α β₀ β τ_f τs v_c hr
    rcases Env.regroup_back hW₂ hr with ⟨-, he⟩ | ⟨π₀, h₀, -⟩
    case inl => exact absurd he.symm (hWr vis ℓ Α β₀ β τ_f τs v_c)
    case inr => exact ⟨π₀, h₀⟩

end Regroup

end BorrowCheck.LLBCA

end
