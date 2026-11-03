/-
  Facts about LLBCα conditional simplification `Value.expandFn`/`Env.expandFn`
  (doc/Proofs/llbca.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.ExpandFn

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Every conditional guarded by `s` inside `v`, including hidden payloads,
    records the selected branch `c`. -/
def Value.GuardsAgree (s : SymbolId) (c : Bool) (v : Value) : Prop :=
  ∀ {P : PathElems} {b : Bool} {w : Value} {τ_i_0 τ : BC.Value},
    Read v P (.ifThenElse s b w τ_i_0 τ) → b = c

/-- Every conditional guarded by `s` in the environment records `c`. -/
def Env.GuardsAgree (s : SymbolId) (c : Bool) (Ω : Env) : Prop :=
  ∀ {π : Path} {b : Bool} {w : Value} {τ_i_0 τ : BC.Value},
    EnvRead Ω π (.ifThenElse s b w τ_i_0 τ) → b = c

theorem latestFuture_map (f : BC.Value → BC.Value) (τ : BC.Value) (τs : List BC.Value) :
    latestFuture (f τ) (τs.map f) = f (latestFuture τ τs) := by
  induction τs generalizing τ with
  | nil => rfl
  | cons t ts ih => exact ih t

theorem Env.expand_bindings (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).bindings = Ω.bindings.map (fun p => (p.1, p.2.expandFn s c)) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.expandFn s c)) ih

theorem Env.expand_curFrame (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).curFrame = Ω.curFrame.expandFn s c := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              have h := congrArg Env.elems ih
              simp only [Env.expandFn, Env.curFrame, List.map_cons,
                List.takeWhile_cons] at h ⊢
              simp only [↓reduceIte, List.map_cons, h]

theorem Env.GuardsAgree.lookup {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) {i : Nat} {v : Value} (hl : Ω.lookup i = some v) :
    v.GuardsAgree s c :=
  fun hr => h (π := ⟨i, _⟩) (.base hl hr)

theorem Env.GuardsAgree.mem {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) {p : Binder × Value} (hm : p ∈ Ω.bindings) :
    p.2.GuardsAgree s c := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact h.lookup (i := i) (by simp only [Env.lookup, hi, Option.map_some])

/-- Under guard agreement, conversion commutes with simplification. -/
theorem Value.toBC_expand (s : SymbolId) (c : Bool) (v : Value)
    (h : v.GuardsAgree s c) :
    (v.expandFn s c).toBC = v.toBC.expandFn s c := by
  revert h
  apply Value.rec
    (motive_1 := fun v => v.GuardsAgree s c →
      (v.expandFn s c).toBC = v.toBC.expandFn s c)
    (motive_2 := fun vs => ∀ v ∈ vs, v.GuardsAgree s c →
      (v.expandFn s c).toBC = v.toBC.expandFn s c)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q lv _
    rcases q with _ | ⟨t, vis⟩
    · simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
    · cases vis with
      | false => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
      | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
  case var | cyclicMutBorrow | shrBorrow | activatedResBorrow | activatedResLoan =>
    intros
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
  case fnPtr =>
    intros
    simp only [Value.expandFn, Value.toBC]
  case cyclicResBorrow =>
    intros
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case deadMutBorrow | deadShrBorrow =>
    intros
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
  case bot =>
    intro ov τ _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
    | some v => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn]
  case tuple =>
    intro vs ih h
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    exact ih v hv (fun hr => h (.fieldTuple rfl hi rfl hr))
  case mutLoan =>
    intro vis ℓ α₀ α f ts _
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts _
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih h
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn,
      ih (fun hr => h (.derefMutBorrow rfl rfl hr))]
  case virtualMutLoan =>
    intro α₀ α v f ts ih _
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn,
      ih (fun hr => h (.fakeMutLoan rfl rfl hr))]
  case shrLoan =>
    intro vis ℓ α v ih h
    have hv := ih (fun hr => h (.shrLoan rfl rfl hr))
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, hv]
    | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, hv]
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f _
    cases res with
    | false => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
    | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    have hv := ih (fun hr => h (.resLoan rfl rfl hr))
    cases res with
    | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map, hv]
    | false =>
        cases vis with
        | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
        | true =>
            simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih _
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
    | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, latestFuture_map]
  case box =>
    intro v ih h
    simp only [Value.expandFn, Value.toBC, BC.Value.expandFn,
      ih (fun hr => h (.derefBox rfl rfl hr))]
  case adt =>
    intro T n cons αs ts vs ηs τ_h_0? ih h
    cases cons with
    | true =>
        simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, List.map_map,
          ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro v hv
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        exact ih v hv (fun hr => h (.fieldAdt rfl hi rfl hr))
    | false =>
        cases αs with
        | none => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, Bool.false_eq_true, ↓reduceIte]
        | some αs => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, Bool.false_eq_true, ↓reduceIte]
  case ifThenElse =>
    intro s' b' v τ_i_0 τ ih h
    have hv := ih (fun hr => h (.ifThenElse rfl rfl hr))
    by_cases he : s = s'
    · subst s'
      have hb : b' = c := h (.base rfl rfl)
      subst b'
      cases c with
      | false =>
          simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, ↓reduceIte, hv]
    · cases b' with
      | false =>
          simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, he, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandFn, Value.toBC, BC.Value.expandFn, he, ↓reduceIte, hv]
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => trivial
  case some => intros; trivial

theorem bindingsToBC_expand (s : SymbolId) (c : Bool) :
    ∀ (ps : List (Binder × Value)), (∀ p ∈ ps, p.2.GuardsAgree s c) →
      bindingsToBC (ps.map (fun p => (p.1, p.2.expandFn s c))) =
        (bindingsToBC ps).map (fun p => (p.1, p.2.expandFn s c))
  | [], _ => rfl
  | (b, v) :: ps, h => by
      have ht := bindingsToBC_expand s c ps (fun p hp => h p (List.mem_cons_of_mem _ hp))
      cases b with
      | anon => simpa only [List.map_cons, bindingsToBC, List.filterMap_cons] using ht
      | named x =>
          simp only [List.map_cons, bindingsToBC, List.filterMap_cons] at ht ⊢
          rw [Value.toBC_expand s c v (h (.named x, v) (List.mem_cons_self ..)), ht]

/-- Under guard agreement, the BC image of a simplified environment is the
    simplified BC image. -/
theorem Env.toBC_expand {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) :
    (Ω.expandFn s c).toBC = Ω.toBC.expandFn s c := by
  simp only [Env.toBC, BC.Env.expandFn, Env.expand_curFrame, Env.expand_bindings]
  rw [bindingsToBC_expand s c _
    (fun p hp => h.mem (Env.mem_bindings_of_mem_curFrame hp))]

theorem Env.toBCWithSymbols_expand {s : SymbolId} {c : Bool} {Ω : Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν) (h : Ω.GuardsAgree s c) :
    (Ω.expandFn s c).toBCWithSymbols ν = (Ω.toBCWithSymbols ν).expandFn (ν s) c := by
  rw [Env.toBCWithSymbols, Env.toBC_expand h, BC.Env.substSymbols_expand ν hinj]
  rfl

private theorem forall_mem_map_of {α : Type} {P : α → Prop} {f : α → α} {xs : List α}
    (hf : ∀ x ∈ xs, P x → P (f x)) (h : ∀ x ∈ xs, P x) : ∀ y ∈ xs.map f, P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hf x hx (h x hx)

theorem BCValueAllFrozenDeep.expandFn (s : SymbolId) (b : Bool)
    (τ : BC.Value) : ∀ {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.expandFn s b) := by
  refine BC.Value.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.expandFn s b)) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan
    ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit =>
    intros
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep]
  case var =>
    intros
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep]
  case bot =>
    intros
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep]
  case symbolic =>
    intros
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact forall_mem_map_of (fun τ hτ => ih τ hτ) h
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, forall_mem_map_of (fun τ hτ => ih τ hτ) h.2⟩
  case cons =>
    intro T n ts vs iht ihv Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact forall_mem_map_of (fun τ hτ => ihv τ hτ) h
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BC.Value.expandFn, BCValueAllFrozenDeep] at h ⊢
    obtain ⟨βs, hfr, hC, hfz, hτs, hτ⟩ := h
    refine ⟨βs, hfr.mono ?_, hC, hfz, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union] at hx ⊢
      refine hx.imp id (fun hx => ?_)
      have := BC.Value.allLifetimes_expand s b (.fnPtr n C τs τ) x
      simp only [BC.Value.expandFn] at this
      exact this hx
    · intro τ' hτ'
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      rw [BC.Value.openBody, ← BC.Value.openLft_expand]
      exact (ihop 0 (βs.map some)).1 τ₀ hτ₀ (hτs τ₀ hτ₀)
    · rw [BC.Value.openBody, ← BC.Value.openLft_expand]
      exact (ihop 0 (βs.map some)).2 hτ
  case ifThenElse =>
    intro symbol left right ihl ihr Γ h
    simp only [BCValueAllFrozenDeep] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false => simpa only [BC.Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [BC.Value.expandFn, ↓reduceIte] using ihl h.1
    · simp only [BC.Value.expandFn, hs, ↓reduceIte, BCValueAllFrozenDeep]
      exact ⟨ihl h.1, ihr h.2⟩

theorem Value.FrozenIn.expandFn {Γ : BC.LftCtx} (s : SymbolId) (b : Bool) (v : Value) :
    v.FrozenIn Γ → (v.expandFn s b).FrozenIn Γ := by
  apply Value.rec
    (motive_1 := fun v => v.FrozenIn Γ → (v.expandFn s b).FrozenIn Γ)
    (motive_2 := fun vs => Values.FrozenIn Γ vs →
      Values.FrozenIn Γ (vs.map (Value.expandFn s b)))
    (motive_3 := fun ov => ∀ v, ov = some v → v.FrozenIn Γ → (v.expandFn s b).FrozenIn Γ)
    (t := v)
  case lit =>
    intros
    simp only [Value.expandFn, Value.FrozenIn]
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ_fn h.2.1,
      BCValueAllFrozenDeep.expandFn s b τ_fn_0 h.2.2⟩
  case var =>
    intro a v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ih h
  case tuple =>
    intro vs ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ih h
  case mutLoan =>
    intro vis ℓ α₀ α f ts h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2⟩
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1, ih h.2.2.2.2⟩
  case deadMutBorrow =>
    intro α p₀ p c₀ c h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts h
    simp only [Value.FrozenIn] at h
  case cyclicMutBorrow =>
    intro ℓ _ β p₀ p c₀ c v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1, ih h.2.2.2.2.2⟩
  case virtualMutLoan =>
    intro α₀ α v f ts ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2⟩
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro vis ℓ α v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrBorrow =>
    intro ℓ α₀ τ₀ α τ h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1, h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b τ h.2.2.2⟩
  case deadShrBorrow =>
    intro α τ₀ τ h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1,
      BCValueAllFrozenDeep.expandFn s b τ h.2.2⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f₀ h.2.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2.2.2⟩
  case activatedResBorrow =>
    intro α p β f v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2⟩
  case cyclicResBorrow =>
    intro ℓ _ β₀ β f₀ f p ts h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b f₀ h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2⟩
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2.2.2⟩
  case activatedResLoan =>
    intro α p c β f v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2⟩
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    exact ih h
  case adt =>
    intro T n cons αs ts vs ηs τ_h_0? ih h
    simp only [Value.expandFn, Value.FrozenIn] at h ⊢
    refine ⟨ih h.1, h.2.1, ?_, ?_⟩
    · intro hc
      subst hc
      obtain ⟨αs', hαs, hl, ht⟩ := h.2.2.1 rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨αs', hαs, hl, forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) ht⟩
    · intro hc hne τ hτ
      subst hc
      simp only [Bool.false_eq_true, ↓reduceIte, Option.mem_def, Option.map_eq_some_iff] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := hτ
      exact BCValueAllFrozenDeep.expandFn s b τ₀ (h.2.2.2 rfl hne τ₀ hτ₀)
  case bot =>
    intro ov τ ih h
    cases ov with
    | none => simp only [Value.expandFn, Value.FrozenIn]
    | some v =>
        simp only [Value.expandFn, Value.FrozenIn] at h ⊢
        exact ih v rfl h
  case ifThenElse =>
    intro s' b' v τ_i_0 τ ih h
    simp only [Value.FrozenIn] at h
    by_cases hs : s = s'
    · subst s'
      simpa only [Value.expandFn, ↓reduceIte] using ih h.1
    · simp only [Value.expandFn, hs, ↓reduceIte, Value.FrozenIn]
      exact ⟨ih h.1, BCValueAllFrozenDeep.expandFn s b τ_i_0 h.2.1,
        BCValueAllFrozenDeep.expandFn s b τ h.2.2⟩
  case nil => intro h; exact h
  case cons =>
    intro v vs ih iht h
    simp only [Values.FrozenIn, List.map_cons] at h ⊢
    exact ⟨ih h.1, iht h.2⟩
  case none => intro v hv; cases hv
  case some =>
    intro v ih w hw
    cases hw
    exact ih

/-- Simplification keeps `inits_frozen`: it never changes a loan or a borrow of `v`. -/
theorem Value.InitsFrozen.expandFn {Γ : BC.LftCtx} {X : Finset Lifetime} (s : SymbolId)
    (b : Bool) {v : Value} (h : v.InitsFrozen Γ X) : (v.expandFn s b).InitsFrozen Γ X := by
  induction h with
  | lit hv => subst hv; simp only [Value.expandFn]; exact .lit rfl
  | var hv => subst hv; simp only [Value.expandFn]; exact .var rfl
  | @bot _ v? _ hv =>
      subst hv
      cases v? with
      | none => simp only [Value.expandFn]; exact .bot rfl
      | some w => simp only [Value.expandFn]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [Value.expandFn]; exact .fnPtr rfl
  | deadMutBorrow hv => subst hv; simp only [Value.expandFn]; exact .deadMutBorrow rfl
  | deadShrBorrow hv => subst hv; simp only [Value.expandFn]; exact .deadShrBorrow rfl
  | cyclicMutLoan hv => subst hv; simp only [Value.expandFn]; exact .cyclicMutLoan rfl
  | cyclicMutBorrow hv => subst hv; simp only [Value.expandFn]; exact .cyclicMutBorrow rfl
  | cyclicResBorrow hv => subst hv; simp only [Value.expandFn]; exact .cyclicResBorrow rfl
  | activatedResBorrow hv => subst hv; simp only [Value.expandFn]; exact .activatedResBorrow rfl
  | adtFolded hv => subst hv; simp only [Value.expandFn]; exact .adtFolded rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.expandFn]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | adt hv _ ih =>
      subst hv
      simp only [Value.expandFn, ↓reduceIte]
      refine .adt rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | box hv _ ih => subst hv; simp only [Value.expandFn]; exact .box rfl ih
  | fakeMutLoan hv _ ih => subst hv; simp only [Value.expandFn]; exact .fakeMutLoan rfl ih
  | shrLoan hv _ ih => subst hv; simp only [Value.expandFn]; exact .shrLoan rfl ih
  | @ifThenElse _ _ s' _ _ _ hv _ ih =>
      subst hv
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte]
        subst hs
        exact ih
      · simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElse rfl ih
  | mutBorrow hv hα _ ih => subst hv; simp only [Value.expandFn]; exact .mutBorrow rfl hα ih
  | shrBorrow hv hα => subst hv; simp only [Value.expandFn]; exact .shrBorrow rfl hα
  | mutLoan hv hα => subst hv; simp only [Value.expandFn]; exact .mutLoan rfl hα
  | virtualMutLoan hv hα => subst hv; simp only [Value.expandFn]; exact .virtualMutLoan rfl hα
  | resBorrow hv hα hβ => subst hv; simp only [Value.expandFn]; exact .resBorrow rfl hα hβ
  | activatedResLoan hv => subst hv; simp only [Value.expandFn]; exact .activatedResLoan rfl
  | resLoan hv hα hβ _ ih => subst hv; simp only [Value.expandFn]; exact .resLoan rfl hα hβ ih
  | cyclicResLoan hv hβ => subst hv; simp only [Value.expandFn]; exact .cyclicResLoan rfl hβ

/-- Simplification keeps `inits_kept`: it never changes a loan, a borrow or a hidden list
    of `v`. -/
theorem Value.InitsKept.expandFn {Γ : BC.LftCtx} {X : Finset Lifetime} (s : SymbolId)
    (b : Bool) {v : Value} (h : v.InitsKept Γ X) : (v.expandFn s b).InitsKept Γ X := by
  induction h with
  | lit hv => subst hv; simp only [Value.expandFn]; exact .lit rfl
  | var hv => subst hv; simp only [Value.expandFn]; exact .var rfl
  | @bot _ _ v? _ hv =>
      subst hv
      cases v? with
      | none => simp only [Value.expandFn]; exact .bot rfl
      | some w => simp only [Value.expandFn]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [Value.expandFn]; exact .fnPtr rfl
  | deadMutBorrow hv => subst hv; simp only [Value.expandFn]; exact .deadMutBorrow rfl
  | deadShrBorrow hv => subst hv; simp only [Value.expandFn]; exact .deadShrBorrow rfl
  | cyclicMutLoan hv => subst hv; simp only [Value.expandFn]; exact .cyclicMutLoan rfl
  | cyclicMutBorrow hv => subst hv; simp only [Value.expandFn]; exact .cyclicMutBorrow rfl
  | cyclicResBorrow hv => subst hv; simp only [Value.expandFn]; exact .cyclicResBorrow rfl
  | shrBorrow hv => subst hv; simp only [Value.expandFn]; exact .shrBorrow rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.expandFn]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | adt hv _ ih =>
      subst hv
      simp only [Value.expandFn, ↓reduceIte]
      refine .adt rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | adtFolded hv _ ih =>
      subst hv
      simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte]
      refine .adtFolded rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | box hv _ ih => subst hv; simp only [Value.expandFn]; exact .box rfl ih
  | fakeMutLoan hv _ ih => subst hv; simp only [Value.expandFn]; exact .fakeMutLoan rfl ih
  | shrLoan hv _ ih => subst hv; simp only [Value.expandFn]; exact .shrLoan rfl ih
  | @ifThenElse _ _ _ s' _ _ _ hv _ ih =>
      subst hv
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte]
        subst hs
        exact ih
      · simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElse rfl ih
  | activatedResBorrow hv _ ih =>
      subst hv; simp only [Value.expandFn]; exact .activatedResBorrow rfl ih
  | activatedResLoan hv _ ih =>
      subst hv; simp only [Value.expandFn]; exact .activatedResLoan rfl ih
  | mutBorrow hv hα _ ih => subst hv; simp only [Value.expandFn]; exact .mutBorrow rfl hα ih
  | mutLoan hv hα => subst hv; simp only [Value.expandFn]; exact .mutLoan rfl hα
  | virtualMutLoan hv hα₀ hα =>
      subst hv; simp only [Value.expandFn]; exact .virtualMutLoan rfl hα₀ hα
  | resBorrow hv hα hβ => subst hv; simp only [Value.expandFn]; exact .resBorrow rfl hα hβ
  | resLoan hv hα hβ _ ih => subst hv; simp only [Value.expandFn]; exact .resLoan rfl hα hβ ih
  | cyclicResLoan hv hβ => subst hv; simp only [Value.expandFn]; exact .cyclicResLoan rfl hβ

mutual
/-- Simplification keeps `frozen_local`. -/
theorem Value.FrozenLocal.expandFn (s : SymbolId) (b : Bool) :
    ∀ {Γ : BC.LftCtx} (v : Value), v.FrozenLocal Γ → (v.expandFn s b).FrozenLocal Γ
  | _, .lit _ _, h => by
      simp only [Value.expandFn]
      exact h
  | _, .var _ v, h => by
      simp only [Value.expandFn]
      exact Value.FrozenLocal.expandFn s b v h
  | _, .tuple vs, h => by
      simp only [Value.expandFn]
      exact Values.FrozenLocal.expandFn s b vs h
  | _, .mutLoan _ _ _ _ f _, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.1,
        forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2⟩
  | _, .mutBorrow _ _ _ p₀ p v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1, Value.FrozenLocal.expandFn s b v h.2.2.2.2⟩
  | _, .deadMutBorrow _ p₀ p c₀ c, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2⟩
  | _, .cyclicMutLoan _ _ _ _ _ _, h => by
      simp only [Value.expandFn]
      exact h.elim
  | _, .cyclicMutBorrow _ _ _ p₀ p c₀ c v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1,
        Value.FrozenLocal.expandFn s b v h.2.2.2.2.2⟩
  | _, .virtualMutLoan _ _ v f _, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, Value.FrozenLocal.expandFn s b v h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
        forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2⟩
  | _, .fakeMutLoan _ v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, Value.FrozenLocal.expandFn s b v h.2⟩
  | _, .shrLoan _ _ _ v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, Value.FrozenLocal.expandFn s b v h.2⟩
  | _, .shrBorrow _ _ τ₀ _ τ, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1, h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b τ h.2.2.2⟩
  | _, .deadShrBorrow _ τ₀ τ, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1,
        BCValueAllFrozenDeep.expandFn s b τ h.2.2⟩
  | _, .resBorrow _ _ _ _ p _ _ _ f₀ f, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f₀ h.2.2.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2.2.1,
        forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2.2.2⟩
  | _, .activatedResBorrow _ p _ f v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, Value.FrozenLocal.expandFn s b v h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2⟩
  | _, .cyclicResBorrow _ _ _ _ f₀ f p _, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b f₀ h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.1,
        forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2⟩
  | _, .resLoan _ _ _ _ p v _ _ _ f _, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.FrozenLocal.expandFn s b v h.2.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2.2.1,
        forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2.2.2⟩
  | _, .activatedResLoan _ p c _ f v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, Value.FrozenLocal.expandFn s b v h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2⟩
  | _, .cyclicResLoan _ _ _ _ _ f _ v, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, h.2.1, Value.FrozenLocal.expandFn s b v h.2.2.1,
        BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
        forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2⟩
  | _, .box v, h => by
      simp only [Value.expandFn]
      exact Value.FrozenLocal.expandFn s b v h
  | _, .adt _ _ true _ _ vs _ _, h => by
      simp only [Value.expandFn, ↓reduceIte]
      exact ⟨Values.FrozenLocal.expandFn s b vs h.1, h.2⟩
  | _, .adt _ _ false _ _ vs _ _, h => by
      simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨hvs, ⟨αs, hαs, hl, ht⟩, hpin⟩ := h
      refine ⟨Values.FrozenLocal.expandFn s b vs hvs,
        ⟨αs, hαs, hl, forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) ht⟩,
        ?_⟩
      intro hne τ hτ
      simp only [Option.mem_def, Option.map_eq_some_iff] at hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := hτ
      exact BCValueAllFrozenDeep.expandFn s b τ₀ (hpin hne τ₀ hτ₀)
  | _, .bot none _, h => by
      simp only [Value.expandFn]
      exact h
  | _, .bot (some v) _, h => by
      simp only [Value.expandFn]
      exact Value.FrozenLocal.expandFn s b v h
  | _, .fnPtr _ _ τ_fn τ_fn_0, h => by
      simp only [Value.expandFn]
      exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ_fn h.2.1,
        BCValueAllFrozenDeep.expandFn s b τ_fn_0 h.2.2⟩
  | _, .ifThenElse s' _ v τ_i_0 τ, h => by
      by_cases hs : s = s'
      · subst s'
        simpa only [Value.expandFn, ↓reduceIte] using Value.FrozenLocal.expandFn s b v h.1
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.FrozenLocal]
        exact ⟨Value.FrozenLocal.expandFn s b v h.1, BCValueAllFrozenDeep.expandFn s b τ_i_0 h.2.1,
          BCValueAllFrozenDeep.expandFn s b τ h.2.2⟩

/-- `Value.FrozenLocal.expandFn` on lists. -/
theorem Values.FrozenLocal.expandFn (s : SymbolId) (b : Bool) :
    ∀ {Γ : BC.LftCtx} (vs : List Value), Values.FrozenLocal Γ vs →
      Values.FrozenLocal Γ (vs.map (Value.expandFn s b))
  | _, [], h => h
  | _, v :: vs, h =>
      ⟨Value.FrozenLocal.expandFn s b v h.1, Values.FrozenLocal.expandFn s b vs h.2⟩
end

theorem Value.Frozen.expandFn {Γ : LftCtx} (s : SymbolId) (b : Bool) (v : Value) :
    v.Frozen Γ → (v.expandFn s b).Frozen Γ :=
  Value.FrozenIn.expandFn s b v

/-- Simplification under guard agreement keeps `valuefrozen`. -/
theorem Value.FrozenValue.expandFn {Γ : LftCtx} (s : SymbolId) (b : Bool) (v : Value)
    (hg : v.GuardsAgree s b) :
    v.FrozenValue Γ → (v.expandFn s b).FrozenValue Γ := by
  intro h
  refine ⟨?_, h.2.1.expandFn s b, Value.FrozenLocal.expandFn s b v h.2.2⟩
  rw [Value.toBC_expand s b v hg]
  exact BCValueAllFrozenDeep.expandFn s b _ h.1

theorem Value.AllValidLifetimes.expandFn {Γ : BC.LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) : v.AllValidLifetimes Γ → (v.expandFn s b).AllValidLifetimes Γ := by
  have hτ := fun τ => BC.Value.AllValidLifetimes.expandFn (Γ := Γ) s b τ
  have hτs : ∀ τs : List BC.Value, (∀ τ ∈ τs, τ.AllValidLifetimes Γ) →
      ∀ τ ∈ τs.map (BC.Value.expandFn s b), τ.AllValidLifetimes Γ :=
    fun τs h => forall_mem_map_of (fun τ _ => hτ τ) h
  apply Value.rec
    (motive_1 := fun v => v.AllValidLifetimes Γ → (v.expandFn s b).AllValidLifetimes Γ)
    (motive_2 := fun vs => Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (vs.map (Value.expandFn s b)))
    (motive_3 := fun ov => ∀ v, ov = some v →
      v.AllValidLifetimes Γ → (v.expandFn s b).AllValidLifetimes Γ)
    (t := v)
  case lit =>
    intros
    simp only [Value.expandFn, Value.AllValidLifetimes]
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ τ_fn h.2.1, hτ τ_fn_0 h.2.2⟩
  case var =>
    intro a v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case tuple =>
    intro vs ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case mutLoan =>
    intro vis ℓ α₀ α f ts h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ f h.2.2.1, hτs ts h.2.2.2⟩
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ p₀ h.2.2.1, hτ p h.2.2.2.1, ih h.2.2.2.2⟩
  case deadMutBorrow =>
    intro α p₀ p c₀ c h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ p₀ h.2.1, hτ p h.2.2.1, hτ c₀ h.2.2.2.1, hτ c h.2.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ f h.2.2.1, hτs ts h.2.2.2⟩
  case cyclicMutBorrow =>
    intro ℓ _ β p₀ p c₀ c v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ p₀ h.2.2.1, hτ p h.2.2.2.1, hτ c₀ h.2.2.2.2.1,
      hτ c h.2.2.2.2.2.1, ih h.2.2.2.2.2.2⟩
  case virtualMutLoan =>
    intro α₀ α v f ts ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ f h.2.2.2.1, hτs ts h.2.2.2.2⟩
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro vis ℓ α v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrBorrow =>
    intro ℓ α₀ τ₀ α τ h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ τ₀ h.2.1, h.2.2.1, hτ τ h.2.2.2⟩
  case deadShrBorrow =>
    intro α τ₀ τ h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ τ₀ h.2.1, hτ τ h.2.2⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hτ p h.2.2.2.2.1, hτ f₀ h.2.2.2.2.2.1,
      hτ f h.2.2.2.2.2.2.1, hτs ts h.2.2.2.2.2.2.2⟩
  case activatedResBorrow =>
    intro α p β f v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ p h.2.2.2.1, hτ f h.2.2.2.2⟩
  case cyclicResBorrow =>
    intro ℓ _ β₀ β f₀ f p ts h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, hτ f₀ h.2.2.2.1, hτ f h.2.2.2.2.1, hτ p h.2.2.2.2.2.1,
      hτs ts h.2.2.2.2.2.2⟩
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1, hτ p h.2.2.2.2.2.1,
      hτ f h.2.2.2.2.2.2.1, hτs ts h.2.2.2.2.2.2.2⟩
  case activatedResLoan =>
    intro α p c β f v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ p h.2.2.2.1, hτ c h.2.2.2.2.1, hτ f h.2.2.2.2.2⟩
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2.1, hτ f h.2.2.2.2.1, hτs ts h.2.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case adt =>
    intro T n cons αs ts vs ηs τ_h_0? ih h
    cases αs with
    | none =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        exact ⟨ih h.1, h.2⟩
    | some αs =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        refine ⟨h.1, ?_, ih h.2.2.1, h.2.2.2.1, ?_⟩
        · cases cons with
          | true => simpa only [↓reduceIte] using h.2.1
          | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hτs ts h.2.1
        · intro τ hpin
          cases cons with
          | true => exact h.2.2.2.2 τ (by simpa only [↓reduceIte] using hpin)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hpin
              obtain ⟨τ₀, hτ₀, rfl⟩ := hpin
              exact hτ τ₀ (h.2.2.2.2 τ₀ hτ₀)
  case bot =>
    intro ov τ ih h
    cases ov with
    | none => simp only [Value.expandFn, Value.AllValidLifetimes]
    | some v =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        exact ih v rfl h
  case ifThenElse =>
    intro s' b' v τ_i_0 τ ih h
    simp only [Value.AllValidLifetimes] at h
    by_cases hs : s = s'
    · subst s'
      simpa only [Value.expandFn, ↓reduceIte] using ih h.1
    · simp only [Value.expandFn, hs, ↓reduceIte, Value.AllValidLifetimes]
      exact ⟨ih h.1, hτ τ_i_0 h.2.1, hτ τ h.2.2⟩
  case nil => intro h; exact h
  case cons =>
    intro v vs ih iht h
    simp only [Values.AllValidLifetimes, List.map_cons] at h ⊢
    exact ⟨ih h.1, iht h.2⟩
  case none => intro v hv; cases hv
  case some =>
    intro v ih w hw
    cases hw
    exact ih

/-- Strip the conditionals guarded by `s` at the root of a value. -/
def Value.stripGuard (s : SymbolId) : Value → Value
  | .ifThenElse s' b w τ_i_0 τ => if s = s' then Value.stripGuard s w else .ifThenElse s' b w τ_i_0 τ
  | v => v

theorem Value.expand_stripGuard (s : SymbolId) (b : Bool) (v : Value) :
    (v.stripGuard s).expandFn s b = v.expandFn s b := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ_i_0 τ ih => simp only [Value.stripGuard, ↓reduceIte, ih, Value.expandFn]
  | case2 s' b' w τ_i_0 τ hs => simp only [Value.stripGuard, hs, ↓reduceIte]
  | case3 v hv =>
      rw [Value.stripGuard.eq_def]
      split
      · rename_i s' b' w τ_i_0 τ
        exact absurd rfl (hv s' b' w τ_i_0 τ)
      · rfl

theorem Value.stripGuard_ne (s : SymbolId) (v : Value) :
    ∀ b' w τ_i_0 τ, v.stripGuard s ≠ .ifThenElse s b' w τ_i_0 τ := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ_i_0 τ ih => simpa only [Value.stripGuard, ↓reduceIte] using ih
  | case2 s' b' w τ_i_0 τ hs =>
      intro b'' w' τ'_i_0 τ' he
      simp only [Value.stripGuard, hs, ↓reduceIte, Value.ifThenElse.injEq] at he
      exact hs he.1.symm
  | case3 v hv =>
      intro b'' w' τ'_i_0 τ' he
      rw [Value.stripGuard.eq_def] at he
      split at he
      · rename_i s' b' w τ_i_0 τ
        exact hv s' b' w τ_i_0 τ rfl
      · rename_i hnot
        exact hnot s b'' w' τ'_i_0 τ' he

theorem Read.stripGuard (s : SymbolId) (v : Value) :
    ∃ G, Read v G (v.stripGuard s) := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ_i_0 τ ih =>
      obtain ⟨G, hG⟩ := ih
      refine ⟨.ifThenElse :: G, ?_⟩
      simpa only [Value.stripGuard, ↓reduceIte] using Read.ifThenElse rfl rfl hG
  | case2 s' b' w τ_i_0 τ hs =>
      exact ⟨[], by simpa only [Value.stripGuard, hs, ↓reduceIte] using Read.base rfl rfl⟩
  | case3 v hv =>
      refine ⟨[], ?_⟩
      rw [Value.stripGuard.eq_def]
      split
      · rename_i s' b' w τ_i_0 τ
        exact absurd rfl (hv s' b' w τ_i_0 τ)
      · exact .base rfl rfl

/-- Away from a conditional guarded by `s`, simplification commutes with taking a child. -/
theorem Value.childAt_expand (s : SymbolId) (b : Bool) (v : Value) (e : PathElem)
    (hv : ∀ b' w τ_i_0 τ, v ≠ .ifThenElse s b' w τ_i_0 τ) :
    (v.expandFn s b).childAt e = (v.childAt e).map (Value.expandFn s b) := by
  cases v with
  | lit q lv =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | var a w =>
      cases e with
      | var => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | tuple vs =>
      cases e with
      | field i => simp only [Value.expandFn, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | mutLoan vis ℓ α₀ α f ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | mutBorrow ℓ α₀ α p w =>
      cases e with
      | deref => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c w =>
      cases e with
      | cycle => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | loan | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | virtualMutLoan α₀ α w f ts =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | fakeMutLoan α w =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | shrLoan vis ℓ α w =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | deadShrBorrow α τ₀ τ =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | resBorrow res ℓ α₀ α p ts β₀ β f =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | activatedResBorrow α p β f w =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | cyclicResBorrow ℓ Α_c β₀ β f p ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | activatedResLoan α p c β f w =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
      cases e with
      | loan => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | box w =>
      cases e with
      | deref => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | adt T n cons αs ts vs =>
      cases e with
      | field i => simp only [Value.expandFn, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | bot ow τ =>
      cases ow with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp only [Value.expandFn, Value.childAt, Option.map_none]
      | some w =>
          cases e with
          | bot => simp only [Value.expandFn, Value.childAt, Option.map_some]
          | var | deref | loan | cycle | field i | ifThenElse =>
              simp only [Value.expandFn, Value.childAt, Option.map_none]
  | fnPtr f τs τ_fn =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | ifThenElse s' b' w τ'_i_0 τ =>
      have hs : s ≠ s' := fun h => hv b' w τ'_i_0 τ (h ▸ rfl)
      cases e with
      | ifThenElse =>
          simp only [Value.expandFn, hs, ↓reduceIte, Value.childAt, Option.map_some]
      | var | deref | loan | cycle | bot | field i =>
          simp only [Value.expandFn, hs, ↓reduceIte, Value.childAt, Option.map_none]

/-- **Read pullback.** Every read in a simplified value is the simplification of a
    read in the original value, at a value which is not itself a conditional
    guarded by `s`. -/
theorem Read.of_expand {s : SymbolId} {b : Bool} {P : PathElems} :
    ∀ {v x : Value}, Read (v.expandFn s b) P x →
      ∃ P' y, Read v P' y ∧ x = y.expandFn s b ∧
        ∀ b' w τ_i_0 τ, y ≠ .ifThenElse s b' w τ_i_0 τ := by
  induction P with
  | nil =>
      intro v x hr
      obtain ⟨G, hG⟩ := Read.stripGuard s v
      refine ⟨G, v.stripGuard s, hG, ?_, Value.stripGuard_ne s v⟩
      rw [Value.expand_stripGuard]
      exact (hr.det (.base rfl rfl))
  | cons e P ih =>
      intro v x hr
      obtain ⟨G, hG⟩ := Read.stripGuard s v
      rw [← Value.expand_stripGuard] at hr
      obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_expand s b _ e (Value.stripGuard_ne s v)] at hw'
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hw'
      obtain ⟨P', y, hry, hx, hy⟩ := ih hr'
      exact ⟨G ++ e :: P', y, hG.append (Read.cons_iff.mpr ⟨w, hw, hry⟩), hx, hy⟩

/-- Opaque payloads of a simplified value are simplifications of opaque payloads. -/
theorem Read.var_of_expand {s : SymbolId} {b : Bool} {v : Value} {P : PathElems}
    {name : String} {w : Value} (hr : Read (v.expandFn s b) P (.var name w)) :
    ∃ P' w₀, Read v P' (.var name w₀) ∧ w = w₀.expandFn s b := by
  obtain ⟨P', y, hry, hx, hy⟩ := Read.of_expand hr
  cases y with
  | var a w₀ =>
      simp only [Value.expandFn, Value.var.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨P', w₀, hry, rfl⟩
  | ifThenElse s' b' u τ'_i_0 τ =>
      have hs : s ≠ s' := fun h => hy b' u τ'_i_0 τ (h ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at hx
  | deadMutBorrow α τ_p_0 p τ_c_0 c => simp only [Value.expandFn, reduceCtorEq] at hx
  | deadShrBorrow α τ₀ τ => simp only [Value.expandFn, reduceCtorEq] at hx
  | bot ow τ =>
      cases ow with
      | none => simp only [Value.expandFn, reduceCtorEq] at hx
      | some u => simp only [Value.expandFn, reduceCtorEq] at hx
  | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at hx

theorem Env.expand_outFrames (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).outFrames = Ω.outFrames.expandFn s c := by
  cases Ω with
  | mk es =>
      simp only [Env.expandFn, Env.outFrames, Env.mk.injEq]
      rw [List.map_drop]
      congr 1
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa only [List.map_cons, List.dropWhile_cons, ite_true] using ih

theorem Env.GuardsAgree.outFrames {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) {p : Binder × Value} (hm : p ∈ Ω.outFrames.bindings) :
    p.2.GuardsAgree s c := by
  apply h.mem
  rw [Env.bindings_eq_curFrame_append, ← Env.outFrames_bindings]
  exact List.mem_append_right _ hm

/-- Simplification keeps every opaque payload frozen. -/
theorem Env.varPayloads_expand {Γ₀ : LftCtx} {s : SymbolId} {c : Bool} {Ω : Env}
    (hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ q ∈ (Ω.expandFn s c).bindings, ∀ {P name w},
      Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  intro q hq P name w hr
  rw [Env.expand_bindings] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  obtain ⟨P', w₀, hr₀, rfl⟩ := Read.var_of_expand hr
  exact Value.Frozen.expandFn s c w₀ (hv q₀ hq₀ hr₀)

/-! ### Path translation along a simplification -/

/-- `v` is a conditional guarded by `s`. -/
def Value.isGuard (s : SymbolId) : Value → Bool
  | .ifThenElse s' _ _ _ _ => decide (s = s')
  | _ => false

theorem Value.isGuard_iff {s : SymbolId} {v : Value} :
    v.isGuard s = true ↔ ∃ b w τ_i_0 τ, v = .ifThenElse s b w τ_i_0 τ := by
  cases v with
  | ifThenElse s' b w τ'_i_0 τ =>
      simp only [Value.isGuard, decide_eq_true_eq, Value.ifThenElse.injEq]
      constructor
      · intro h; exact ⟨b, w, τ'_i_0, τ, h.symm, rfl, rfl, rfl, rfl⟩
      · rintro ⟨-, -, -, -, h, -, -, -, -⟩; exact h.symm
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | bot | fnPtr =>
      simp only [Value.isGuard, Bool.false_eq_true, reduceCtorEq, exists_false]

theorem Value.isGuard_false {s : SymbolId} {v : Value}
    (h : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ) : v.isGuard s = false := by
  cases hv : v.isGuard s with
  | false => rfl
  | true =>
      obtain ⟨b, w, τ_i_0, τ, rfl⟩ := Value.isGuard_iff.mp hv
      exact absurd rfl (h b w τ_i_0 τ)

/-- Translate a path in `v` to the corresponding path in `v.expandFn s c`:
    the `ifThenElse` projections through conditionals guarded by `s` vanish. -/
def Value.trProjs (s : SymbolId) : Value → PathElems → PathElems
  | _, [] => []
  | v, e :: P =>
      let rest := match v.childAt e with
        | some w => Value.trProjs s w P
        | none => P
      if v.isGuard s && e == .ifThenElse then rest else e :: rest

theorem Value.trProjs_cons_guard {s : SymbolId} {b : Bool} {w : Value} {τ_i_0 τ : BC.Value}
    (P : PathElems) :
    Value.trProjs s (.ifThenElse s b w τ_i_0 τ) (.ifThenElse :: P) = Value.trProjs s w P := by
  simp only [Value.trProjs, Value.childAt, Value.isGuard, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

theorem Value.trProjs_cons_of_ne {s : SymbolId} {v w : Value} {e : PathElem} {P : PathElems}
    (hv : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ) (hc : v.childAt e = some w) :
    Value.trProjs s v (e :: P) = e :: Value.trProjs s w P := by
  simp only [Value.trProjs, hc, Value.isGuard_false hv, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

/-- **Read pushforward.** -/
theorem Read.expandFn {s : SymbolId} {c : Bool} {v y : Value} {P : PathElems}
    (h : Read v P y) : Read (v.expandFn s c) (Value.trProjs s v P) (y.expandFn s c) := by
  induction P generalizing v with
  | nil =>
      have he := h.det (.base rfl rfl)
      subst he
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard]
            simpa only [Value.expandFn, ↓reduceIte] using ih hr
        | var | deref | loan | cycle | bot | field i =>
            simp only [Value.childAt, reduceCtorEq] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hg ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw]
        refine Read.cons_iff.mpr ⟨w.expandFn s c, ?_, ih hr⟩
        rw [Value.childAt_expand s c v e hne, hw]
        rfl

theorem Value.trProjs_stripGuard (s : SymbolId) (v : Value) :
    ∃ G, Read v G (v.stripGuard s) ∧
      ∀ Q, Value.trProjs s v (G ++ Q) = Value.trProjs s (v.stripGuard s) Q := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ_i_0 τ ih =>
      obtain ⟨G, hG, htr⟩ := ih
      refine ⟨.ifThenElse :: G, ?_, ?_⟩
      · simpa only [Value.stripGuard, ↓reduceIte] using Read.ifThenElse rfl rfl hG
      · intro Q
        simp only [List.cons_append, Value.trProjs_cons_guard, htr, Value.stripGuard,
          ↓reduceIte]
  | case2 s' b' w τ_i_0 τ hs =>
      refine ⟨[], ?_, fun Q => ?_⟩
      · simpa only [Value.stripGuard, hs, ↓reduceIte] using Read.base rfl rfl
      · simp only [List.nil_append, Value.stripGuard, hs, ↓reduceIte]
  | case3 v hv =>
      have hstrip : v.stripGuard s = v := by
        rw [Value.stripGuard.eq_def]
        split
        · rename_i s' b' w τ_i_0 τ
          exact absurd rfl (hv s' b' w τ_i_0 τ)
        · rfl
      refine ⟨[], ?_, fun Q => ?_⟩
      · rw [hstrip]; exact .base rfl rfl
      · rw [hstrip]; rfl

/-- **Read pullback with path translation.** -/
theorem Read.of_expand_tr {s : SymbolId} {c : Bool} {P : PathElems} :
    ∀ {v x : Value}, Read (v.expandFn s c) P x →
      ∃ P' y, Read v P' y ∧ x = y.expandFn s c ∧
        (∀ b' w τ_i_0 τ, y ≠ .ifThenElse s b' w τ_i_0 τ) ∧ Value.trProjs s v P' = P := by
  induction P with
  | nil =>
      intro v x hr
      obtain ⟨G, hG, htr⟩ := Value.trProjs_stripGuard s v
      refine ⟨G, v.stripGuard s, hG, ?_, Value.stripGuard_ne s v, ?_⟩
      · rw [Value.expand_stripGuard]
        exact hr.det (.base rfl rfl)
      · have h₀ := htr []
        rw [List.append_nil] at h₀
        rw [h₀]
        simp only [Value.trProjs]
  | cons e P ih =>
      intro v x hr
      obtain ⟨G, hG, htr⟩ := Value.trProjs_stripGuard s v
      rw [← Value.expand_stripGuard] at hr
      obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_expand s c _ e (Value.stripGuard_ne s v)] at hw'
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hw'
      obtain ⟨P', y, hry, hx, hy, htrP⟩ := ih hr'
      refine ⟨G ++ e :: P', y, hG.append (Read.cons_iff.mpr ⟨w, hw, hry⟩), hx, hy, ?_⟩
      rw [htr, Value.trProjs_cons_of_ne (Value.stripGuard_ne s v) hw, htrP]

theorem Value.trProjs_append {s : SymbolId} {v y : Value} {P : PathElems}
    (h : Read v P y) (Q : PathElems) :
    Value.trProjs s v (P ++ Q) = Value.trProjs s v P ++ Value.trProjs s y Q := by
  induction P generalizing v with
  | nil =>
      have he := h.det (.base rfl rfl)
      subst he
      rfl
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      simp only [List.cons_append, Value.trProjs, hw, ih hr]
      split
      · rfl
      · rfl

end BorrowCheck.LLBCA

end
