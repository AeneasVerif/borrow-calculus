module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.ExpandFn

@[expose] public section

/-! # P3 across a symbolic expansion (proof layer)

Round 21, `reports/bc3-w1-r21.md` part 2. `Env.expandFn s c` removes every conditional on `s`
(at both the value and the type level). Under F2, P3 reads box/borrow paths and structural
paths that pass conditionals, so a crossable borrow after the expansion was crossable before.

* (T) types: `BC.Ty.StructAtI.of_expandFn` (a `⊥` of an expanded type is one of the type),
  `BC.Ty.StructAtI.of_substDecl_expandFn` and
  `BC.TypeDecl.fieldTypes_structAtI_of_expandFn` (a folded value's expanded type arguments).
* (V) values: `Value.backProjs` (the path back, reinserting the steps into the conditionals on
  `s`); `Value.read_back_expandFn`, `Value.backProjs_append`, `Value.toBCI_backProjs`, the
  pull-backs of folded spines and box/borrow/conditional paths, and
  `Value.WrapCrossableAt.of_expandFn`.
* `Env.TrackedUncrossable.expandFn`: P3 across `Env.expandFn`, unconditionally. -/

namespace BorrowCheck.BC

/-- Peeling the conditionals on `s` off a type: the remaining type has the same expansion,
    and its conditional structural paths are the type's. -/
theorem Ty.expandFn_peel (s : SymbolicId) (b : Bool) :
    ∀ τ : Ty, ∃ τ' : Ty, (∀ P u, Ty.StructAtI τ' P u → Ty.StructAtI τ P u) ∧
      τ'.expandFn s b = τ.expandFn s b ∧ ∀ τ₀ τ₁, τ' ≠ .ifThenElse s τ₀ τ₁
  | .ifThenElse s' τ₀ τ₁ => by
      by_cases h : s = s'
      · subst h
        cases b with
        | true =>
            obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s true τ₀
            exact ⟨τ', fun P u hu => .ite₀ (hS P u hu), by simp [Ty.expandFn, hE], hn⟩
        | false =>
            obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s false τ₁
            exact ⟨τ', fun P u hu => .ite₁ (hS P u hu), by simp [Ty.expandFn, hE], hn⟩
      · refine ⟨_, fun _ _ h => h, rfl, fun _ _ he => ?_⟩
        simp only [Ty.ifThenElse.injEq] at he
        exact h he.1.symm
  | .lit _ | .var _ | .tuple _ | .mutBorrow _ _ _ | .shrBorrow _ _ | .mutLoan _ _
  | .shrLoan _ _ | .resBorrow _ _ _ _ | .resLoan _ _ _ _ _ | .box _ | .adt _ _ _
  | .cons _ _ _ _ | .variants _ _ _ | .bot _ | .fnPtr _ _ _ _ | .symbolic _ _ =>
      ⟨_, fun _ _ h => h, rfl, fun _ _ he => by cases he⟩

theorem Ty.expandFn_ite_ne {s s' : SymbolicId} {b : Bool} (hne : s ≠ s') (τ₀ τ₁ : Ty) :
    (Ty.ifThenElse s' τ₀ τ₁).expandFn s b =
      .ifThenElse s' (τ₀.expandFn s b) (τ₁.expandFn s b) := by
  simp [Ty.expandFn, hne]

/-- **(T1) A `⊥` along a conditional structural path of an expanded type is one of the type.** -/
theorem Ty.StructAtI.of_expandFn {s : SymbolicId} {b : Bool} {σ : Ty} {P : PathElems}
    {A : Ty} (h : Ty.StructAtI σ P (.bot A)) :
    ∀ τ : Ty, τ.expandFn s b = σ → ∃ A', Ty.StructAtI τ P (.bot A') := by
  generalize hm : Ty.bot A = m at h
  induction h with
  | nil =>
      subst hm
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | bot A' => exact ⟨A', hS _ _ .nil⟩
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          cases hτ
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | variants | fnPtr | symbolic => simp [Ty.expandFn] at hτ
  | box _ ih =>
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | box τ₁ =>
          simp only [Ty.expandFn, Ty.box.injEq] at hτ
          obtain ⟨A', hA⟩ := ih hm τ₁ hτ
          exact ⟨A', hS _ _ (.box hA)⟩
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          cases hτ
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | bot | adt | cons | variants | fnPtr | symbolic => simp [Ty.expandFn] at hτ
  | tuple hget _ ih =>
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | tuple τs =>
          simp only [Ty.expandFn, Ty.tuple.injEq] at hτ
          subst hτ
          rw [List.getElem?_map] at hget
          obtain ⟨τ₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨A', hA⟩ := ih hm τ₁ rfl
          exact ⟨A', hS _ _ (.tuple h₁ hA)⟩
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          cases hτ
      | lit | var | box | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | bot | adt | cons | variants | fnPtr | symbolic => simp [Ty.expandFn] at hτ
  | cons hget _ ih =>
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | cons T n τs υs =>
          simp only [Ty.expandFn, Ty.cons.injEq] at hτ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
          rw [List.getElem?_map] at hget
          obtain ⟨υ, h₁, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨A', hA⟩ := ih hm υ rfl
          exact ⟨A', hS _ _ (.cons h₁ hA)⟩
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          cases hτ
      | lit | var | box | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | bot | adt | tuple | variants | fnPtr | symbolic => simp [Ty.expandFn] at hτ
  | mutBorrow _ ih =>
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | mutBorrow α p c =>
          simp only [Ty.expandFn, Ty.mutBorrow.injEq] at hτ
          obtain ⟨A', hA⟩ := ih hm c hτ.2.2
          exact ⟨A', hS _ _ (.mutBorrow hA)⟩
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          cases hτ
      | lit | var | box | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | bot | adt | cons | variants | fnPtr | symbolic => simp [Ty.expandFn] at hτ
  | ite₀ _ ih =>
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          simp only [Ty.ifThenElse.injEq] at hτ
          obtain ⟨A', hA⟩ := ih hm τ₀ hτ.2.1
          exact ⟨A', hS _ _ (.ite₀ hA)⟩
      | lit | var | box | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
      | resLoan | bot | adt | cons | variants | fnPtr | symbolic =>
          simp [Ty.expandFn] at hτ
  | ite₁ _ ih =>
      intro τ hτ
      obtain ⟨τ', hS, hE, hn⟩ := Ty.expandFn_peel s b τ
      rw [← hE] at hτ
      cases τ' with
      | ifThenElse s' τ₀ τ₁ =>
          rw [Ty.expandFn_ite_ne (by rintro rfl; exact hn τ₀ τ₁ rfl)] at hτ
          simp only [Ty.ifThenElse.injEq] at hτ
          obtain ⟨A', hA⟩ := ih hm τ₁ hτ.2.2
          exact ⟨A', hS _ _ (.ite₁ hA)⟩
      | lit | var | box | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
      | resLoan | bot | adt | cons | variants | fnPtr | symbolic =>
          simp [Ty.expandFn] at hτ

/-! ### Inversions of `StructAtI` at a `⊥` -/

theorem Ty.StructAtI.box_inv {τ A : Ty} {P : PathElems}
    (h : Ty.StructAtI (.box τ) P (.bot A)) :
    ∃ P', P = .deref :: P' ∧ Ty.StructAtI τ P' (.bot A) := by
  cases h with
  | box h => exact ⟨_, rfl, h⟩

theorem Ty.StructAtI.tuple_inv {τs : List Ty} {A : Ty} {P : PathElems}
    (h : Ty.StructAtI (.tuple τs) P (.bot A)) :
    ∃ i τ P', P = .field i :: P' ∧ τs[i]? = some τ ∧ Ty.StructAtI τ P' (.bot A) := by
  cases h with
  | tuple hi h => exact ⟨_, _, _, rfl, hi, h⟩

theorem Ty.StructAtI.cons_inv {T : String} {n : Nat} {τs υs : List Ty} {A : Ty}
    {P : PathElems} (h : Ty.StructAtI (.cons T n τs υs) P (.bot A)) :
    ∃ k υ P', P = .field k :: P' ∧ υs[k]? = some υ ∧ Ty.StructAtI υ P' (.bot A) := by
  cases h with
  | cons hk h => exact ⟨_, _, _, rfl, hk, h⟩

theorem Ty.StructAtI.mutBorrow_inv {α : Option LftVar} {τ_p τ_c A : Ty} {P : PathElems}
    (h : Ty.StructAtI (.mutBorrow α τ_p τ_c) P (.bot A)) :
    ∃ P', P = .deref :: P' ∧ Ty.StructAtI τ_c P' (.bot A) := by
  cases h with
  | mutBorrow h => exact ⟨_, rfl, h⟩

theorem Ty.StructAtI.ite_inv {s : SymbolicId} {τ₀ τ₁ A : Ty} {P : PathElems}
    (h : Ty.StructAtI (.ifThenElse s τ₀ τ₁) P (.bot A)) :
    Ty.StructAtI τ₀ P (.bot A) ∨ Ty.StructAtI τ₁ P (.bot A) := by
  cases h with
  | ite₀ h => exact .inl h
  | ite₁ h => exact .inr h

theorem Ty.StructAtI.bot_inv {τ A : Ty} {P : PathElems}
    (h : Ty.StructAtI (.bot τ) P (.bot A)) : P = [] := by
  cases h with
  | nil => rfl

/-- **(T2) Expanding the type arguments of an instantiation adds no `⊥`** along a conditional
    structural path: a path through a type variable continues in the expanded argument
    (`Ty.StructAtI.of_expandFn`). -/
theorem Ty.StructAtI.of_substDecl_expandFn (s : SymbolicId) (b : Bool) (T_d : TypeDecl)
    (L : List (Option LftVar)) (τs : List Ty) (f : Ty) :
    ∀ (P : PathElems) (A : Ty),
      Ty.StructAtI (f.substDecl T_d L (τs.map (Ty.expandFn s b))) P (.bot A) →
      ∃ A', Ty.StructAtI (f.substDecl T_d L τs) P (.bot A') := by
  apply Ty.rec
    (motive_1 := fun f => ∀ (P : PathElems) (A : Ty),
      Ty.StructAtI (f.substDecl T_d L (τs.map (Ty.expandFn s b))) P (.bot A) →
      ∃ A', Ty.StructAtI (f.substDecl T_d L τs) P (.bot A'))
    (motive_2 := fun fs => ∀ f ∈ fs, ∀ (P : PathElems) (A : Ty),
      Ty.StructAtI (f.substDecl T_d L (τs.map (Ty.expandFn s b))) P (.bot A) →
      ∃ A', Ty.StructAtI (f.substDecl T_d L τs) P (.bot A'))
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (t := f)
  case var =>
    intro a P A h
    simp only [Ty.substDecl, TypeDecl.tyArg_map] at h ⊢
    cases hta : T_d.tyArg τs a with
    | none =>
        rw [hta] at h
        simp only [Option.map_none, Option.getD_none] at h
        cases h
    | some τ =>
        rw [hta] at h
        simp only [Option.map_some, Option.getD_some] at h ⊢
        exact h.of_expandFn τ rfl
  case tuple =>
    intro vs ih P A h
    simp only [Ty.substDecl] at h ⊢
    obtain ⟨i, σ, P', rfl, hi, h'⟩ := h.tuple_inv
    rw [List.getElem?_map] at hi
    obtain ⟨f₁, hf₁, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨A', hA⟩ := ih f₁ (List.mem_of_getElem? hf₁) _ _ h'
    exact ⟨A', .tuple (by rw [List.getElem?_map, hf₁]; rfl) hA⟩
  case mutBorrow =>
    intro α p c _ ihc P A h
    simp only [Ty.substDecl] at h ⊢
    obtain ⟨P', rfl, h'⟩ := h.mutBorrow_inv
    obtain ⟨A', hA⟩ := ihc _ _ h'
    exact ⟨A', .mutBorrow hA⟩
  case box =>
    intro τ ih P A h
    simp only [Ty.substDecl] at h ⊢
    obtain ⟨P', rfl, h'⟩ := h.box_inv
    obtain ⟨A', hA⟩ := ih _ _ h'
    exact ⟨A', .box hA⟩
  case cons =>
    intro T n υs ws _ ihw P A h
    simp only [Ty.substDecl] at h ⊢
    obtain ⟨k, σ, P', rfl, hk, h'⟩ := h.cons_inv
    rw [List.getElem?_map] at hk
    obtain ⟨f₁, hf₁, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨A', hA⟩ := ihw f₁ (List.mem_of_getElem? hf₁) _ _ h'
    exact ⟨A', .cons (by rw [List.getElem?_map, hf₁]; rfl) hA⟩
  case ifThenElse =>
    intro s' τ₀ τ₁ ih₀ ih₁ P A h
    simp only [Ty.substDecl] at h ⊢
    rcases h.ite_inv with h' | h'
    · obtain ⟨A', hA⟩ := ih₀ _ _ h'
      exact ⟨A', .ite₀ hA⟩
    · obtain ⟨A', hA⟩ := ih₁ _ _ h'
      exact ⟨A', .ite₁ hA⟩
  case bot =>
    intro τ _ P A h
    simp only [Ty.substDecl] at h ⊢
    obtain rfl := h.bot_inv
    exact ⟨_, .nil⟩
  case lit =>
    intro l P A h
    simp only [Ty.substDecl] at h
    cases h
  case shrBorrow =>
    intro α τ _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case mutLoan =>
    intro α τ _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case shrLoan =>
    intro α τ _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case resBorrow =>
    intro α p β f _ _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case resLoan =>
    intro α p c β f _ _ _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case adt =>
    intro T αs υs _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case fnPtr =>
    intro n C υs τ _ _ P A h
    simp only [Ty.substDecl] at h
    cases h
  case symbolic =>
    intro s' τ P A h
    simp only [Ty.substDecl] at h
    cases h
  case variants =>
    intro U υs V _ _ P A h
    rw [Ty.substDecl_variants] at h
    cases h
  case nil => exact fun f hf => absurd hf List.not_mem_nil
  case cons =>
    intro v vs ih ihs f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ih
    · exact ihs f hf
  case nil => trivial
  case cons => exact fun _ _ _ _ => trivial
  case none => trivial
  case some => exact fun _ _ => trivial

/-- **(T) The field types of a folded value whose type arguments were expanded** reach a `⊥` only
    where those of the unexpanded arguments do. -/
theorem TypeDecl.fieldTypes_structAtI_of_expandFn {s : SymbolicId} {b : Bool} {T_d : TypeDecl}
    {n k : Nat} {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    {P : PathElems} {A : Ty}
    (hk : k < (T_d.fieldTypesExists n αs (τs.map (Ty.expandFn s b)) γs).length)
    (hk₀ : k < (T_d.fieldTypesExists n αs τs γs).length)
    (h : Ty.StructAtI (T_d.fieldTypesExists n αs (τs.map (Ty.expandFn s b)) γs)[k] P (.bot A)) :
    ∃ A', Ty.StructAtI (T_d.fieldTypesExists n αs τs γs)[k] P (.bot A') := by
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] at h ⊢
  exact Ty.StructAtI.of_substDecl_expandFn s b _ _ τs _ _ _ h

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-! ### (V) Values: paths back across the expansion -/

/-- Proof-only: the path of `v` whose expansion is the path `S` of `v.expandFn s b`: the
    `.ifThenElse` steps into the conditionals on `s` are reinserted (also at the end, so that the
    node reached is not such a conditional). -/
def Value.backProjs (s : SymbolicId) (v : Value) (S : PathElems) : PathElems :=
  if v.isGuard s = true then
    match hc : v.childAt .ifThenElse with
    | some w =>
        have : sizeOf w < sizeOf v := Value.sizeOf_childAt hc
        .ifThenElse :: Value.backProjs s w S
    | none => S
  else
    match S with
    | [] => []
    | e :: S'' =>
        match hc : v.childAt e with
        | some w =>
            have : sizeOf w < sizeOf v := Value.sizeOf_childAt hc
            e :: Value.backProjs s w S''
        | none => e :: S''
termination_by sizeOf v

theorem Value.backProjs_guard {s : SymbolicId} {v w : Value} {S : PathElems}
    (hg : v.isGuard s = true) (hc : v.childAt .ifThenElse = some w) :
    Value.backProjs s v S = .ifThenElse :: Value.backProjs s w S := by
  rw [Value.backProjs.eq_def, if_pos hg]
  split
  · rename_i hc'
    rw [hc] at hc'
    cases hc'
    rfl
  · rename_i hc'
    rw [hc] at hc'
    cases hc'

theorem Value.backProjs_nil {s : SymbolicId} {v : Value} (hg : v.isGuard s = false) :
    Value.backProjs s v [] = [] := by
  rw [Value.backProjs.eq_def, if_neg (by rw [hg]; decide)]

theorem Value.backProjs_cons {s : SymbolicId} {v w : Value} {e : PathElem} {S : PathElems}
    (hg : v.isGuard s = false) (hc : v.childAt e = some w) :
    Value.backProjs s v (e :: S) = e :: Value.backProjs s w S := by
  rw [Value.backProjs.eq_def, if_neg (by rw [hg]; decide)]
  dsimp only
  split
  · rename_i hc'
    rw [hc] at hc'
    cases hc'
    rfl
  · rename_i hc'
    rw [hc] at hc'
    cases hc'

theorem Value.not_guard {s : SymbolicId} {v : Value} (hg : v.isGuard s = false) :
    ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ := by
  rintro b w τ_i_0 τ rfl
  simp [Value.isGuard] at hg

theorem Value.expandFn_guard {s : SymbolicId} {c b' : Bool} {w : Value} {τ_i_0 τ : BC.Ty} :
    (Value.ifThenElse s b' w τ_i_0 τ).expandFn s c = w.expandFn s c := by
  simp [Value.expandFn]

/-- **Reads pull back across the expansion**, along `Value.backProjs`, to a node that is not a
    conditional on `s` and expands to the node read. -/
theorem Value.read_back_expandFn (s : SymbolicId) (c : Bool) (v : Value) (S' : PathElems)
    {y' : Value} (h : Read (v.expandFn s c) S' y') :
    ∃ y, Read v (v.backProjs s S') y ∧ y.expandFn s c = y' ∧ y.isGuard s = false := by
  obtain ⟨n, hn⟩ : ∃ n, sizeOf v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v S' y' with
  | _ n ih =>
  cases hg : v.isGuard s with
  | true =>
      obtain ⟨b', w, τ₀, τ, hv⟩ := Value.isGuard_iff.mp hg
      have hc : v.childAt .ifThenElse = some w := by rw [hv]; rfl
      rw [Value.backProjs_guard hg hc]
      rw [hv, Value.expandFn_guard] at h
      obtain ⟨y, hy, hE, hg'⟩ := ih _ (hn ▸ Value.sizeOf_childAt hc) w S' h rfl
      exact ⟨y, Read.cons_iff.mpr ⟨w, hc, hy⟩, hE, hg'⟩
  | false =>
      cases S' with
      | nil =>
          rw [Value.backProjs_nil hg]
          exact ⟨v, .base rfl rfl, (Read.det h (.base rfl rfl)).symm, hg⟩
      | cons e S'' =>
          obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
          rw [Value.childAt_expand s c v e (Value.not_guard hg)] at hc'
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc'
          rw [Value.backProjs_cons hg hu]
          obtain ⟨y, hy, hE, hg'⟩ := ih _ (hn ▸ Value.sizeOf_childAt hu) u S'' hr rfl
          exact ⟨y, Read.cons_iff.mpr ⟨u, hu, hy⟩, hE, hg'⟩
/-- `Value.backProjs` splits at a read prefix. -/
theorem Value.backProjs_append (s : SymbolicId) (v : Value) (A B : PathElems) {x : Value}
    (hr : Read v (v.backProjs s A) x) :
    v.backProjs s (A ++ B) = v.backProjs s A ++ x.backProjs s B := by
  obtain ⟨n, hn⟩ : ∃ n, sizeOf v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v A with
  | _ n ih =>
  cases hg : v.isGuard s with
  | true =>
      obtain ⟨b', w, τ₀, τ, hv⟩ := Value.isGuard_iff.mp hg
      have hc : v.childAt .ifThenElse = some w := by rw [hv]; rfl
      rw [Value.backProjs_guard hg hc] at hr
      rw [Value.backProjs_guard hg hc, Value.backProjs_guard hg hc]
      obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hw'
      cases hw'
      rw [ih _ (hn ▸ Value.sizeOf_childAt hc) w A hr' rfl]
      rfl
  | false =>
      cases A with
      | nil =>
          rw [Value.backProjs_nil hg] at hr
          obtain rfl := Read.det hr (.base rfl rfl)
          rw [Value.backProjs_nil hg]
          rfl
      | cons e A'' =>
          cases hc : v.childAt e with
          | none =>
              exfalso
              have hr₀ := hr
              rw [Value.backProjs.eq_def, if_neg (by rw [hg]; decide)] at hr₀
              dsimp only at hr₀
              split at hr₀
              · rename_i hc'
                rw [hc] at hc'
                cases hc'
              · obtain ⟨w', hw', -⟩ := Read.cons_iff.mp hr₀
                rw [hc] at hw'
                cases hw'
          | some u =>
              rw [Value.backProjs_cons hg hc] at hr
              obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
              rw [hc] at hw'
              cases hw'
              rw [List.cons_append, Value.backProjs_cons hg hc, Value.backProjs_cons hg hc,
                ih _ (hn ▸ Value.sizeOf_childAt hc) u A'' hr' rfl]
              rfl
/-- The BC path (conditionals transparent) is unchanged by `Value.backProjs`. -/
theorem Value.toBCI_backProjs (s : SymbolicId) (v : Value) (S : PathElems) :
    PathElems.toBCI (v.backProjs s S) = PathElems.toBCI S := by
  obtain ⟨n, hn⟩ : ∃ n, sizeOf v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v S with
  | _ n ih =>
  cases hg : v.isGuard s with
  | true =>
      obtain ⟨b', w, τ₀, τ, hv⟩ := Value.isGuard_iff.mp hg
      have hc : v.childAt .ifThenElse = some w := by rw [hv]; rfl
      rw [Value.backProjs_guard hg hc]
      simp only [PathElems.toBCI]
      exact ih _ (hn ▸ Value.sizeOf_childAt hc) w S rfl
  | false =>
      cases S with
      | nil => rw [Value.backProjs_nil hg]
      | cons e S'' =>
          cases hc : v.childAt e with
          | none =>
              rw [Value.backProjs.eq_def, if_neg (by rw [hg]; decide)]
              dsimp only
              split
              · rename_i hc'
                rw [hc] at hc'
                cases hc'
              · rfl
          | some u =>
              rw [Value.backProjs_cons hg hc]
              have ih := ih _ (hn ▸ Value.sizeOf_childAt hc) u S'' rfl
              cases e with
              | ifThenElse => simpa only [PathElems.toBCI] using ih
              | field i => simp only [PathElems.toBCI, ih]
              | deref | loan | bot | var | cycle => simp only [PathElems.toBCI, ih]

/-- A single folded-spine step of the expansion of a node that is not a conditional on `s` is
    one of the node. -/
theorem Value.foldedSpineAlong_single_of_expandFn {s : SymbolicId} {c : Bool} {v : Value}
    {e : PathElem} (hg : v.isGuard s = false) (h : (v.expandFn s c).FoldedSpineAlong [e]) :
    v.FoldedSpineAlong [e] := by
  cases v with
  | resLoan res =>
      cases res with
      | false | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.expandFn, Value.FoldedSpineAlong]
  | ifThenElse s' b' w τ₀ τ =>
      have hne : s ≠ s' := by
        intro he
        subst he
        simp [Value.isGuard] at hg
      simp only [Value.expandFn, if_neg hne] at h
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.FoldedSpineAlong]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.expandFn, Value.FoldedSpineAlong]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.expandFn, Value.FoldedSpineAlong]

/-- A single box/borrow/conditional step of the expansion of a node that is not a conditional on
    `s` is one of the node. -/
theorem Value.boxBorrowIteAlong_single_of_expandFn {s : SymbolicId} {c : Bool} {v : Value}
    {e : PathElem} (hg : v.isGuard s = false) (h : (v.expandFn s c).BoxBorrowIteAlong [e]) :
    v.BoxBorrowIteAlong [e] := by
  cases v with
  | ifThenElse s' b' w τ₀ τ =>
      have hne : s ≠ s' := by
        intro he
        subst he
        simp [Value.isGuard] at hg
      simp only [Value.expandFn, if_neg hne] at h
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.BoxBorrowIteAlong]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.expandFn, Value.BoxBorrowIteAlong]
  | resLoan res =>
      cases res with
      | false | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.expandFn, Value.BoxBorrowIteAlong]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.expandFn, Value.BoxBorrowIteAlong]

/-- **Folded spines pull back across the expansion**, along `Value.backProjs` (folded spines
    pass conditionals). -/
theorem Value.foldedSpineAlong_back_expandFn (s : SymbolicId) (c : Bool) (v : Value)
    (S' : PathElems) (h : (v.expandFn s c).FoldedSpineAlong S') :
    v.FoldedSpineAlong (v.backProjs s S') := by
  obtain ⟨n, hn⟩ : ∃ n, sizeOf v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v S' with
  | _ n ih =>
  cases hg : v.isGuard s with
  | true =>
      obtain ⟨b', w, τ₀, τ, hv⟩ := Value.isGuard_iff.mp hg
      have hc : v.childAt .ifThenElse = some w := by rw [hv]; rfl
      rw [Value.backProjs_guard hg hc]
      rw [hv, Value.expandFn_guard] at h
      have h' := ih _ (hn ▸ Value.sizeOf_childAt hc) w S' h rfl
      rw [hv]
      simpa [Value.FoldedSpineAlong] using h'
  | false =>
      cases S' with
      | nil =>
          rw [Value.backProjs_nil hg]
          trivial
      | cons e S'' =>
          obtain ⟨hs, c', hc', hY⟩ := Value.foldedSpineAlong_cons_iff.mp h
          rw [Value.childAt_expand s c v e (Value.not_guard hg)] at hc'
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc'
          rw [Value.backProjs_cons hg hu]
          exact Value.foldedSpineAlong_cons_iff.mpr
            ⟨Value.foldedSpineAlong_single_of_expandFn hg hs, u, hu,
              ih _ (hn ▸ Value.sizeOf_childAt hu) u S'' hY rfl⟩

/-- **Box/borrow/conditional paths pull back across the expansion.** -/
theorem Value.boxBorrowIteAlong_back_expandFn (s : SymbolicId) (c : Bool) (v : Value)
    (S' : PathElems) (h : (v.expandFn s c).BoxBorrowIteAlong S') :
    v.BoxBorrowIteAlong (v.backProjs s S') := by
  obtain ⟨n, hn⟩ : ∃ n, sizeOf v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v S' with
  | _ n ih =>
  cases hg : v.isGuard s with
  | true =>
      obtain ⟨b', w, τ₀, τ, hv⟩ := Value.isGuard_iff.mp hg
      have hc : v.childAt .ifThenElse = some w := by rw [hv]; rfl
      rw [Value.backProjs_guard hg hc]
      rw [hv, Value.expandFn_guard] at h
      have h' := ih _ (hn ▸ Value.sizeOf_childAt hc) w S' h rfl
      rw [hv]
      simpa [Value.BoxBorrowIteAlong] using h'
  | false =>
      cases S' with
      | nil =>
          rw [Value.backProjs_nil hg]
          trivial
      | cons e S'' =>
          obtain ⟨hs, c', hc', hY⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
          rw [Value.childAt_expand s c v e (Value.not_guard hg)] at hc'
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc'
          rw [Value.backProjs_cons hg hu]
          exact Value.boxBorrowIteAlong_cons_iff.mpr
            ⟨Value.boxBorrowIteAlong_single_of_expandFn hg hs, u, hu,
              ih _ (hn ▸ Value.sizeOf_childAt hu) u S'' hY rfl⟩

/-- A mutable borrow of the expansion comes from a mutable borrow with the same fields. -/
theorem Value.mutBorrow_of_expandFn {s : SymbolicId} {c : Bool} {y : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ₁ τ₂ : BC.Ty} {w' : Value}
    (hg : y.isGuard s = false) (h : y.expandFn s c = .mutBorrow ℓ α₀ α τ₁ τ₂ w') :
    ∃ τ₁' τ₂' w, y = .mutBorrow ℓ α₀ α τ₁' τ₂' w ∧ w.expandFn s c = w' := by
  cases y with
  | mutBorrow ℓ' α₀' α' τ₁' τ₂' w =>
      simp only [Value.expandFn, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := h
      exact ⟨τ₁', τ₂', w, rfl, rfl⟩
  | ifThenElse s' b' w τ₀ τ =>
      have hne : s ≠ s' := by
        intro he
        subst he
        simp [Value.isGuard] at hg
      simp [Value.expandFn, hne] at h
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with | none | some _ => simp [Value.expandFn] at h
  | _ => simp [Value.expandFn] at h

/-- A folded value of the expansion comes from a folded value with the same header lifetimes,
    its type arguments and fields expanded. -/
theorem Value.adt_of_expandFn {s : SymbolicId} {c : Bool} {y : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀' : BC.Ty} {τs' : List BC.Ty} {vs' : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hg : y.isGuard s = false) (h : y.expandFn s c = .adt T n false (some (αs, θ₀')) τs' vs' ηs ζ φ) :
    ∃ θ₀ τs vs, y = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ ∧
      τs' = τs.map (BC.Ty.expandFn s c) ∧ vs' = vs.map (Value.expandFn s c) := by
  cases y with
  | adt T₀ n₀ cons hd τs vs ηs₀ ζ₀ φ₀ =>
      cases cons with
      | true => simp [Value.expandFn] at h
      | false =>
          cases hd with
          | none => simp [Value.expandFn] at h
          | some hd =>
              obtain ⟨αs₀, θ₀⟩ := hd
              simp only [Value.expandFn, Bool.false_eq_true, if_false, Option.map_some,
                Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -, ⟨rfl, -⟩, rfl, rfl, rfl, rfl, rfl⟩ := h
              exact ⟨θ₀, τs, vs, rfl, rfl, rfl⟩
  | ifThenElse s' b' w τ₀ τ =>
      have hne : s ≠ s' := by
        intro he
        subst he
        simp [Value.isGuard] at hg
      simp [Value.expandFn, hne] at h
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with | none | some _ => simp [Value.expandFn] at h
  | _ => simp [Value.expandFn] at h

variable {D : BC.DeclCtx} in
/-- **(V) A crossable borrow of the expansion is a crossable borrow of the value**, along
    `Value.backProjs`, with the same initial lifetime and view. -/
theorem Value.WrapCrossableAt.of_expandFn {s : SymbolicId} {c : Bool} {root : Value}
    {S' : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ₁ τ₂ : BC.Ty}
    {w' : Value} (hr : Read (root.expandFn s c) S' (.mutBorrow ℓ α₀ α τ₁ τ₂ w'))
    (hcr : (root.expandFn s c).WrapCrossableAt D S') :
    (∃ τ₁' τ₂' w, Read root (root.backProjs s S') (.mutBorrow ℓ α₀ α τ₁' τ₂' w)) ∧
      root.WrapCrossableAt D (root.backProjs s S') := by
  obtain ⟨y, hy, hEy, hgy⟩ := Value.read_back_expandFn s c root S' hr
  obtain ⟨τ₁', τ₂', w, rfl, -⟩ := Value.mutBorrow_of_expandFn hgy hEy
  refine ⟨⟨τ₁', τ₂', w, hy⟩, ?_⟩
  obtain ⟨Q', T, n, αs, θ₀', τs', vs', ηs, ζ, φ, k, hk, R', P₂', rfl, hQ, hrK, hB, hT⟩ := hcr
  obtain ⟨K, hK, hEK, hgK⟩ := Value.read_back_expandFn s c root Q' hrK
  obtain ⟨θ₀, τs, vs, rfl, rfl, rfl⟩ := Value.adt_of_expandFn hgK hEK
  have hk₀ : k < vs.length := by simpa using hk
  have hvk : (vs.map (Value.expandFn s c))[k] = vs[k].expandFn s c := by simp
  have hcK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk₀]
  /- the borrow inside the field, read back -/
  obtain ⟨m, hm, hmR⟩ := Read.split hr
  obtain rfl := Read.det hm hrK
  obtain ⟨f, hf, hfR⟩ := Read.cons_iff.mp hmR
  have hf' : f = vs[k].expandFn s c := by
    simp only [Value.childAt, List.getElem?_map,
      List.getElem?_eq_getElem hk₀, Option.map_some, Option.some.injEq] at hf
    exact hf.symm
  subst hf'
  obtain ⟨y₂, hy₂, hEy₂, hgy₂⟩ := Value.read_back_expandFn s c vs[k] R' hfR
  obtain ⟨σ₁, σ₂, w₂, rfl, -⟩ := Value.mutBorrow_of_expandFn hgy₂ hEy₂
  have hcd : (Value.mutBorrow ℓ α₀ α σ₁ σ₂ w₂).childAt .deref = some w₂ := rfl
  have hpath : root.backProjs s (Q' ++ .field k :: R') =
      root.backProjs s Q' ++ .field k :: vs[k].backProjs s R' := by
    rw [Value.backProjs_append s root Q' _ hK, Value.backProjs_cons (by rfl) hcK]
  have hBpath : vs[k].backProjs s (R' ++ .deref :: P₂') =
      vs[k].backProjs s R' ++ .deref :: w₂.backProjs s P₂' := by
    rw [Value.backProjs_append s vs[k] R' _ hy₂, Value.backProjs_cons hgy₂ hcd]
  rw [hpath]
  refine ⟨root.backProjs s Q', T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk₀, vs[k].backProjs s R',
    w₂.backProjs s P₂', rfl, Value.foldedSpineAlong_back_expandFn s c root Q' hQ, hK, ?_, ?_⟩
  · have h₁ := Value.boxBorrowIteAlong_back_expandFn s c vs[k] _ (hvk ▸ hB)
    rwa [hBpath] at h₁
  · intro T_d hT' hk'
    have hk'' : k < (T_d.fieldTypesExists n αs (τs.map (BC.Ty.expandFn s c)) (ηs.map some)).length := by
      simpa [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl] using hk'
    obtain ⟨A, hA⟩ := hT T_d hT' hk''
    have he : PathElems.toBCI (vs[k].backProjs s R' ++ .deref :: w₂.backProjs s P₂') =
        PathElems.toBCI (R' ++ .deref :: P₂') := by
      rw [← hBpath, Value.toBCI_backProjs]
    rw [he]
    exact BC.TypeDecl.fieldTypes_structAtI_of_expandFn hk'' hk' hA

variable {D : BC.DeclCtx} in
/-- **P3 across a symbolic expansion** (the twin of `Env.KillCarry.expandFn`; round 21): every
    outer binding is expanded in place, and a crossable tracked borrow of the expansion pulls back
    to one of the source (`Value.WrapCrossableAt.of_expandFn`). No premise: F2 makes the pull-back
    unconditional.
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.expandFn {L Φ : Nat → Finset Lifetime} {Ω : Env} (s : SymbolicId)
    (c : Bool) (hP3 : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D L Φ (Ω.expandFn s c) := by
  intro d π x root' ℓ α₀ α τ₁ τ₂ w' ho hb hr htr hcr
  rw [Call.Env.iterate_outFrames_expandFn] at ho hb
  have ho' : ∀ P, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, P⟩ := by
    intro P
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.expand_curFrame, Env.expand_bindings, List.length_map] at ho
    exact ho
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨⟨τ₁', τ₂', w, hr₀⟩, hcr₀⟩ := Value.WrapCrossableAt.of_expandFn hr hcr
  exact hP3 d ⟨π.pos, root.backProjs s π.projs⟩ x root ℓ α₀ α τ₁' τ₂' w (ho' _) hv hr₀ htr hcr₀

end BorrowCheck.LLBCA

end
