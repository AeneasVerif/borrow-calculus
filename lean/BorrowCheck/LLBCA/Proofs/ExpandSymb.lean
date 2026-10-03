/-
  Facts about LLBCα conditional expansion `Value.expandSymb`/`Env.expandSymb`
  (doc/Proofs/llbca.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.ExpandSymb

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Every conditional guarded by `s` inside `v`, including hidden payloads,
    records the selected branch `c`. -/
def Value.GuardsAgree (s : SymbolId) (c : Bool) (v : Value) : Prop :=
  ∀ {P : PathElems} {b : Bool} {w : Value} {τ : BC.Value},
    Read v P (.ifThenElse s b w τ) → b = c

/-- Every conditional guarded by `s` in the environment records `c`. -/
def Env.GuardsAgree (s : SymbolId) (c : Bool) (Ω : Env) : Prop :=
  ∀ {π : Path} {b : Bool} {w : Value} {τ : BC.Value},
    EnvRead Ω π (.ifThenElse s b w τ) → b = c

theorem latestFuture_map (f : BC.Value → BC.Value) (τ : BC.Value) (τs : List BC.Value) :
    latestFuture (f τ) (τs.map f) = f (latestFuture τ τs) := by
  induction τs generalizing τ with
  | nil => rfl
  | cons t ts ih => exact ih t

theorem Env.expandSymb_bindings (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandSymb s c).bindings = Ω.bindings.map (fun p => (p.1, p.2.expandSymb s c)) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.expandSymb s c)) ih

theorem Env.expandSymb_curFrame (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandSymb s c).curFrame = Ω.curFrame.expandSymb s c := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              have h := congrArg Env.elems ih
              simp only [Env.expandSymb, Env.curFrame, List.map_cons,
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

/-- Under guard agreement, conversion commutes with expansion. -/
theorem Value.toBC_expandSymb (s : SymbolId) (c : Bool) (v : Value)
    (h : v.GuardsAgree s c) :
    (v.expandSymb s c).toBC = v.toBC.expandSymb s c := by
  revert h
  apply Value.rec
    (motive_1 := fun v => v.GuardsAgree s c →
      (v.expandSymb s c).toBC = v.toBC.expandSymb s c)
    (motive_2 := fun vs => ∀ v ∈ vs, v.GuardsAgree s c →
      (v.expandSymb s c).toBC = v.toBC.expandSymb s c)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q lv _
    rcases q with _ | ⟨t, vis⟩
    · simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
    · cases vis with
      | false => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
      | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
  case var | cyclicMutBorrow | shrBorrow | activatedResBorrow | activatedResLoan =>
    intros
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
  case cyclicResBorrow =>
    intros
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case deadMutBorrow =>
    intro α p c ov _ _
    cases ov with
    | none => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
    | some v => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
  case deadShrBorrow =>
    intro α τ ov _ _
    cases ov with
    | none => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
    | some v => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
  case bot =>
    intro ov τ _ _
    cases ov with
    | none => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
    | some v => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb]
  case tuple =>
    intro vs ih h
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    exact ih v hv (fun hr => h (.fieldTuple rfl hi rfl hr))
  case mutLoan =>
    intro vis ℓ α₀ α f ts _
    cases vis with
    | false => simp only [Value.expandSymb, Value.toBC, latestFuture_map]
    | true =>
        simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case cyclicMutLoan =>
    intro vis ℓ α f ts _
    cases vis with
    | false => simp only [Value.expandSymb, Value.toBC, latestFuture_map]
    | true =>
        simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case mutBorrow =>
    intro ℓ α₀ α p v ih h
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb,
      ih (fun hr => h (.derefMutBorrow rfl rfl hr))]
  case virtualMutLoan =>
    intro α₀ α v f ts ih _
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb,
      ih (fun hr => h (.fakeMutLoan rfl rfl hr))]
  case shrLoan =>
    intro vis ℓ α v ih h
    have hv := ih (fun hr => h (.shrLoan rfl rfl hr))
    cases vis with
    | false => simp only [Value.expandSymb, Value.toBC, hv]
    | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, hv]
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f _
    cases res with
    | false => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
    | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    have hv := ih (fun hr => h (.resLoan rfl rfl hr))
    cases res with
    | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map, hv]
    | false =>
        cases vis with
        | false => simp only [Value.expandSymb, Value.toBC, latestFuture_map]
        | true =>
            simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case cyclicResLoan =>
    intro vis ℓ β₀ β f ts v ih _
    cases vis with
    | false => simp only [Value.expandSymb, Value.toBC, latestFuture_map]
    | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, latestFuture_map]
  case box =>
    intro v ih h
    simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb,
      ih (fun hr => h (.derefBox rfl rfl hr))]
  case adt =>
    intro T n cons αs ts vs ih h
    cases cons with
    | true =>
        simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, List.map_map,
          ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro v hv
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        exact ih v hv (fun hr => h (.fieldAdt rfl hi rfl hr))
    | false =>
        cases αs with
        | none => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, Bool.false_eq_true, ↓reduceIte]
        | some αs => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, Bool.false_eq_true, ↓reduceIte]
  case ifThenElse =>
    intro s' b' v τ ih h
    have hv := ih (fun hr => h (.ifThenElse rfl rfl hr))
    by_cases he : s = s'
    · subst s'
      have hb : b' = c := h (.base rfl rfl)
      subst b'
      cases c with
      | false =>
          simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, ↓reduceIte, hv]
    · cases b' with
      | false =>
          simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, he, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandSymb, Value.toBC, BC.Value.expandSymb, he, ↓reduceIte, hv]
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

theorem bindingsToBC_expandSymb (s : SymbolId) (c : Bool) :
    ∀ (ps : List (Binder × Value)), (∀ p ∈ ps, p.2.GuardsAgree s c) →
      bindingsToBC (ps.map (fun p => (p.1, p.2.expandSymb s c))) =
        (bindingsToBC ps).map (fun p => (p.1, p.2.expandSymb s c))
  | [], _ => rfl
  | (b, v) :: ps, h => by
      have ht := bindingsToBC_expandSymb s c ps (fun p hp => h p (List.mem_cons_of_mem _ hp))
      cases b with
      | anon => simpa only [List.map_cons, bindingsToBC, List.filterMap_cons] using ht
      | named x =>
          simp only [List.map_cons, bindingsToBC, List.filterMap_cons] at ht ⊢
          rw [Value.toBC_expandSymb s c v (h (.named x, v) (List.mem_cons_self ..)), ht]

/-- Under guard agreement, the BC image of an expanded environment is the
    expanded BC image. -/
theorem Env.toBC_expandSymb {s : SymbolId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) :
    (Ω.expandSymb s c).toBC = Ω.toBC.expandSymb s c := by
  simp only [Env.toBC, BC.Env.expandSymb, Env.expandSymb_curFrame, Env.expandSymb_bindings]
  rw [bindingsToBC_expandSymb s c _
    (fun p hp => h.mem (Env.mem_bindings_of_mem_curFrame hp))]

theorem Env.toBCWithSymbols_expandSymb {s : SymbolId} {c : Bool} {Ω : Env}
    {ν : SymbolId → SymbolId} (hinj : Function.Injective ν) (h : Ω.GuardsAgree s c) :
    (Ω.expandSymb s c).toBCWithSymbols ν = (Ω.toBCWithSymbols ν).expandSymb (ν s) c := by
  rw [Env.toBCWithSymbols, Env.toBC_expandSymb h, BC.Env.substSymbols_expandSymb ν hinj]
  rfl

private theorem forall_mem_map_of {α : Type} {P : α → Prop} {f : α → α} {xs : List α}
    (hf : ∀ x ∈ xs, P x → P (f x)) (h : ∀ x ∈ xs, P x) : ∀ y ∈ xs.map f, P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hf x hx (h x hx)

theorem BCValueAllFrozenDeep.expandSymb {Γ : BC.LftCtx} (s : SymbolId) (b : Bool)
    (τ : BC.Value) : BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ (τ.expandSymb s b) := by
  apply BC.Value.rec
    (motive_1 := fun τ => BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.expandSymb s b))
    (motive_2 := fun τs => ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.expandSymb s b))
    (t := τ)
  case lit | var | bot | symbolic =>
    intros
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact forall_mem_map_of ih h
  case mutBorrow =>
    intro α p c ihp ihc h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro τ ih h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, forall_mem_map_of ih h.2⟩
  case cons =>
    intro T n ts vs iht ihv h
    simp only [BC.Value.expandSymb, BCValueAllFrozenDeep] at h ⊢
    exact forall_mem_map_of ihv h
  case ifThenElse =>
    intro symbol left right ihl ihr h
    simp only [BCValueAllFrozenDeep] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false => simpa only [BC.Value.expandSymb, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [BC.Value.expandSymb, ↓reduceIte] using ihl h.1
    · simp only [BC.Value.expandSymb, hs, ↓reduceIte, BCValueAllFrozenDeep]
      exact ⟨ihl h.1, ihr h.2⟩
  case nil => intro τ hτ; cases hτ
  case cons =>
    intro τ τs ih iht υ hυ
    rcases List.mem_cons.mp hυ with rfl | hυ
    · exact ih
    · exact iht υ hυ

theorem Value.Frozen.expandSymb {Γ : BC.LftCtx} (s : SymbolId) (b : Bool) (v : Value) :
    v.Frozen Γ → (v.expandSymb s b).Frozen Γ := by
  apply Value.rec
    (motive_1 := fun v => v.Frozen Γ → (v.expandSymb s b).Frozen Γ)
    (motive_2 := fun vs => Values.Frozen Γ vs →
      Values.Frozen Γ (vs.map (Value.expandSymb s b)))
    (motive_3 := fun ov => ∀ v, ov = some v → v.Frozen Γ → (v.expandSymb s b).Frozen Γ)
    (t := v)
  case lit =>
    intros
    simp only [Value.expandSymb, Value.Frozen]
  case var =>
    intro a v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ih h
  case tuple =>
    intro vs ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ih h
  case mutLoan =>
    intro vis ℓ α₀ α f ts h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandSymb s b f h.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) h.2.2.2⟩
  case mutBorrow =>
    intro ℓ α₀ α p v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandSymb s b p h.2.2.1, ih h.2.2.2⟩
  case deadMutBorrow =>
    intro α p c ov ih h
    cases ov with
    | none =>
        simp only [Value.expandSymb, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandSymb s b p h.2.1,
          BCValueAllFrozenDeep.expandSymb s b c h.2.2⟩
    | some v =>
        simp only [Value.expandSymb, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandSymb s b p h.2.1,
          BCValueAllFrozenDeep.expandSymb s b c h.2.2.1, ih v rfl h.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ α f ts h
    simp only [Value.Frozen] at h
  case cyclicMutBorrow =>
    intro ℓ β p c v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandSymb s b p h.2.1,
      BCValueAllFrozenDeep.expandSymb s b c h.2.2.1, ih h.2.2.2⟩
  case virtualMutLoan =>
    intro α₀ α v f ts ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandSymb s b f h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) h.2.2.2.2⟩
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro vis ℓ α v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrBorrow =>
    intro ℓ P α₀ τ₀ α τ h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandSymb s b τ₀ h.2.1, h.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b τ h.2.2.2⟩
  case deadShrBorrow =>
    intro α τ ov ih h
    cases ov with
    | none =>
        simp only [Value.expandSymb, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandSymb s b τ h.2⟩
    | some v =>
        simp only [Value.expandSymb, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandSymb s b τ h.2.1, ih v rfl h.2.2⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b p h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b f h.2.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) h.2.2.2.2.2.2⟩
  case activatedResBorrow =>
    intro α p β f v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandSymb s b p h.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b f h.2.2.2.2⟩
  case cyclicResBorrow =>
    intro ℓ β₀ β f p ts h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandSymb s b f h.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b p h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) h.2.2.2.2⟩
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b p h.2.2.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b f h.2.2.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) h.2.2.2.2.2.2.2⟩
  case activatedResLoan =>
    intro α p c β f v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandSymb s b p h.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b c h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandSymb s b f h.2.2.2.2.2⟩
  case cyclicResLoan =>
    intro vis ℓ β₀ β f ts v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandSymb s b f h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) h.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    exact ih h
  case adt =>
    intro T n cons αs ts vs ih h
    simp only [Value.expandSymb, Value.Frozen] at h ⊢
    refine ⟨ih h.1, ?_⟩
    intro hc
    subst hc
    obtain ⟨αs', hαs, hl, ht⟩ := h.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨αs', hαs, hl, forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandSymb s b τ) ht⟩
  case bot =>
    intro ov τ ih h
    cases ov with
    | none => simp only [Value.expandSymb, Value.Frozen]
    | some v =>
        simp only [Value.expandSymb, Value.Frozen] at h ⊢
        exact ih v rfl h
  case ifThenElse =>
    intro s' b' v τ ih h
    simp only [Value.Frozen] at h
    by_cases hs : s = s'
    · subst s'
      simpa only [Value.expandSymb, ↓reduceIte] using ih h.1
    · simp only [Value.expandSymb, hs, ↓reduceIte, Value.Frozen]
      exact ⟨ih h.1, BCValueAllFrozenDeep.expandSymb s b τ h.2⟩
  case nil => intro h; exact h
  case cons =>
    intro v vs ih iht h
    simp only [Values.Frozen, List.map_cons] at h ⊢
    exact ⟨ih h.1, iht h.2⟩
  case none => intro v hv; cases hv
  case some =>
    intro v ih w hw
    cases hw
    exact ih

theorem Value.AllValidLifetimes.expandSymb {Γ : BC.LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) : v.AllValidLifetimes Γ → (v.expandSymb s b).AllValidLifetimes Γ := by
  have hτ := fun τ => BC.Value.AllValidLifetimes.expandSymb (Γ := Γ) s b τ
  have hτs : ∀ τs : List BC.Value, (∀ τ ∈ τs, τ.AllValidLifetimes Γ) →
      ∀ τ ∈ τs.map (BC.Value.expandSymb s b), τ.AllValidLifetimes Γ :=
    fun τs h => forall_mem_map_of (fun τ _ => hτ τ) h
  apply Value.rec
    (motive_1 := fun v => v.AllValidLifetimes Γ → (v.expandSymb s b).AllValidLifetimes Γ)
    (motive_2 := fun vs => Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (vs.map (Value.expandSymb s b)))
    (motive_3 := fun ov => ∀ v, ov = some v →
      v.AllValidLifetimes Γ → (v.expandSymb s b).AllValidLifetimes Γ)
    (t := v)
  case lit =>
    intros
    simp only [Value.expandSymb, Value.AllValidLifetimes]
  case var =>
    intro a v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case tuple =>
    intro vs ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case mutLoan =>
    intro vis ℓ α₀ α f ts h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ f h.2.2.1, hτs ts h.2.2.2⟩
  case mutBorrow =>
    intro ℓ α₀ α p v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ p h.2.2.1, ih h.2.2.2⟩
  case deadMutBorrow =>
    intro α p c ov ih h
    cases ov with
    | none =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ p h.2.1, hτ c h.2.2⟩
    | some v =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ p h.2.1, hτ c h.2.2.1, ih v rfl h.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ α f ts h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ f h.2.1, hτs ts h.2.2⟩
  case cyclicMutBorrow =>
    intro ℓ β p c v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ p h.2.1, hτ c h.2.2.1, ih h.2.2.2⟩
  case virtualMutLoan =>
    intro α₀ α v f ts ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ f h.2.2.2.1, hτs ts h.2.2.2.2⟩
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro vis ℓ α v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrBorrow =>
    intro ℓ P α₀ τ₀ α τ h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, hτ τ₀ h.2.1, h.2.2.1, hτ τ h.2.2.2⟩
  case deadShrBorrow =>
    intro α τ ov ih h
    cases ov with
    | none =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ τ h.2⟩
    | some v =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ τ h.2.1, ih v rfl h.2.2⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hτ p h.2.2.2.2.1, hτ f h.2.2.2.2.2.1,
      hτs ts h.2.2.2.2.2.2⟩
  case activatedResBorrow =>
    intro α p β f v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ p h.2.2.2.1, hτ f h.2.2.2.2⟩
  case cyclicResBorrow =>
    intro ℓ β₀ β f p ts h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ f h.2.2.1, hτ p h.2.2.2.1, hτs ts h.2.2.2.2⟩
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1, hτ p h.2.2.2.2.2.1,
      hτ f h.2.2.2.2.2.2.1, hτs ts h.2.2.2.2.2.2.2⟩
  case activatedResLoan =>
    intro α p c β f v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ p h.2.2.2.1, hτ c h.2.2.2.2.1, hτ f h.2.2.2.2.2⟩
  case cyclicResLoan =>
    intro vis ℓ β₀ β f ts v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, hτ f h.2.2.2.1, hτs ts h.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case adt =>
    intro T n cons αs ts vs ih h
    cases αs with
    | none =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        exact ih h
    | some αs =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        refine ⟨h.1, ?_, ih h.2.2⟩
        cases cons with
        | true => simpa only [↓reduceIte] using h.2.1
        | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hτs ts h.2.1
  case bot =>
    intro ov τ ih h
    cases ov with
    | none => simp only [Value.expandSymb, Value.AllValidLifetimes]
    | some v =>
        simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
        exact ih v rfl h
  case ifThenElse =>
    intro s' b' v τ ih h
    simp only [Value.AllValidLifetimes] at h
    by_cases hs : s = s'
    · subst s'
      simpa only [Value.expandSymb, ↓reduceIte] using ih h.1
    · simp only [Value.expandSymb, hs, ↓reduceIte, Value.AllValidLifetimes]
      exact ⟨ih h.1, hτ τ h.2⟩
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
  | .ifThenElse s' b w τ => if s = s' then Value.stripGuard s w else .ifThenElse s' b w τ
  | v => v

theorem Value.expandSymb_stripGuard (s : SymbolId) (b : Bool) (v : Value) :
    (v.stripGuard s).expandSymb s b = v.expandSymb s b := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ ih => simp only [Value.stripGuard, ↓reduceIte, ih, Value.expandSymb]
  | case2 s' b' w τ hs => simp only [Value.stripGuard, hs, ↓reduceIte]
  | case3 v hv =>
      rw [Value.stripGuard.eq_def]
      split
      · rename_i s' b' w τ
        exact absurd rfl (hv s' b' w τ)
      · rfl

theorem Value.stripGuard_ne (s : SymbolId) (v : Value) :
    ∀ b' w τ, v.stripGuard s ≠ .ifThenElse s b' w τ := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ ih => simpa only [Value.stripGuard, ↓reduceIte] using ih
  | case2 s' b' w τ hs =>
      intro b'' w' τ' he
      simp only [Value.stripGuard, hs, ↓reduceIte, Value.ifThenElse.injEq] at he
      exact hs he.1.symm
  | case3 v hv =>
      intro b'' w' τ' he
      rw [Value.stripGuard.eq_def] at he
      split at he
      · rename_i s' b' w τ
        exact hv s' b' w τ rfl
      · rename_i hnot
        exact hnot s b'' w' τ' he

theorem Read.stripGuard (s : SymbolId) (v : Value) :
    ∃ G, Read v G (v.stripGuard s) := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ ih =>
      obtain ⟨G, hG⟩ := ih
      refine ⟨.ifThenElse :: G, ?_⟩
      simpa only [Value.stripGuard, ↓reduceIte] using Read.ifThenElse rfl rfl hG
  | case2 s' b' w τ hs =>
      exact ⟨[], by simpa only [Value.stripGuard, hs, ↓reduceIte] using Read.base rfl rfl⟩
  | case3 v hv =>
      refine ⟨[], ?_⟩
      rw [Value.stripGuard.eq_def]
      split
      · rename_i s' b' w τ
        exact absurd rfl (hv s' b' w τ)
      · exact .base rfl rfl

/-- Away from a conditional guarded by `s`, expansion commutes with taking a child. -/
theorem Value.childAt_expandSymb (s : SymbolId) (b : Bool) (v : Value) (e : PathElem)
    (hv : ∀ b' w τ, v ≠ .ifThenElse s b' w τ) :
    (v.expandSymb s b).childAt e = (v.childAt e).map (Value.expandSymb s b) := by
  cases v with
  | lit q lv =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | var a w =>
      cases e with
      | var => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | tuple vs =>
      cases e with
      | field i => simp only [Value.expandSymb, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | mutLoan vis ℓ α₀ α f ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | mutBorrow ℓ α₀ α p w =>
      cases e with
      | deref => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | deadMutBorrow α p c ow =>
      cases ow with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp only [Value.expandSymb, Value.childAt, Option.map_none]
      | some w =>
          cases e with
          | bot => simp only [Value.expandSymb, Value.childAt, Option.map_some]
          | var | deref | loan | cycle | field i | ifThenElse =>
              simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | cyclicMutLoan vis ℓ α f ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | cyclicMutBorrow ℓ β p c w =>
      cases e with
      | cycle => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | loan | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | virtualMutLoan α₀ α w f ts =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | fakeMutLoan α w =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | shrLoan vis ℓ α w =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | deadShrBorrow α τ ow =>
      cases ow with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp only [Value.expandSymb, Value.childAt, Option.map_none]
      | some w =>
          cases e with
          | bot => simp only [Value.expandSymb, Value.childAt, Option.map_some]
          | var | deref | loan | cycle | field i | ifThenElse =>
              simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | resBorrow res ℓ α₀ α p ts β₀ β f =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | activatedResBorrow α p β f w =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | cyclicResBorrow ℓ β₀ β f p ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | activatedResLoan α p c β f w =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | cyclicResLoan vis ℓ β₀ β f ts w =>
      cases e with
      | loan => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | deref | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | box w =>
      cases e with
      | deref => simp only [Value.expandSymb, Value.childAt, Option.map_some]
      | var | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | adt T n cons αs ts vs =>
      cases e with
      | field i => simp only [Value.expandSymb, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | bot ow τ =>
      cases ow with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp only [Value.expandSymb, Value.childAt, Option.map_none]
      | some w =>
          cases e with
          | bot => simp only [Value.expandSymb, Value.childAt, Option.map_some]
          | var | deref | loan | cycle | field i | ifThenElse =>
              simp only [Value.expandSymb, Value.childAt, Option.map_none]
  | ifThenElse s' b' w τ =>
      have hs : s ≠ s' := fun h => hv b' w τ (h ▸ rfl)
      cases e with
      | ifThenElse =>
          simp only [Value.expandSymb, hs, ↓reduceIte, Value.childAt, Option.map_some]
      | var | deref | loan | cycle | bot | field i =>
          simp only [Value.expandSymb, hs, ↓reduceIte, Value.childAt, Option.map_none]

/-- **Read pullback.** Every read in an expanded value is the expansion of a
    read in the original value, at a value which is not itself a conditional
    guarded by `s`. -/
theorem Read.of_expandSymb {s : SymbolId} {b : Bool} {P : PathElems} :
    ∀ {v x : Value}, Read (v.expandSymb s b) P x →
      ∃ P' y, Read v P' y ∧ x = y.expandSymb s b ∧
        ∀ b' w τ, y ≠ .ifThenElse s b' w τ := by
  induction P with
  | nil =>
      intro v x hr
      obtain ⟨G, hG⟩ := Read.stripGuard s v
      refine ⟨G, v.stripGuard s, hG, ?_, Value.stripGuard_ne s v⟩
      rw [Value.expandSymb_stripGuard]
      exact (hr.det (.base rfl rfl))
  | cons e P ih =>
      intro v x hr
      obtain ⟨G, hG⟩ := Read.stripGuard s v
      rw [← Value.expandSymb_stripGuard] at hr
      obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_expandSymb s b _ e (Value.stripGuard_ne s v)] at hw'
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hw'
      obtain ⟨P', y, hry, hx, hy⟩ := ih hr'
      exact ⟨G ++ e :: P', y, hG.append (Read.cons_iff.mpr ⟨w, hw, hry⟩), hx, hy⟩

/-- Opaque payloads of an expanded value are expansions of opaque payloads. -/
theorem Read.var_of_expandSymb {s : SymbolId} {b : Bool} {v : Value} {P : PathElems}
    {name : String} {w : Value} (hr : Read (v.expandSymb s b) P (.var name w)) :
    ∃ P' w₀, Read v P' (.var name w₀) ∧ w = w₀.expandSymb s b := by
  obtain ⟨P', y, hry, hx, hy⟩ := Read.of_expandSymb hr
  cases y with
  | var a w₀ =>
      simp only [Value.expandSymb, Value.var.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨P', w₀, hry, rfl⟩
  | ifThenElse s' b' u τ =>
      have hs : s ≠ s' := fun h => hy b' u τ (h ▸ rfl)
      simp only [Value.expandSymb, hs, ↓reduceIte, reduceCtorEq] at hx
  | deadMutBorrow α p c ow =>
      cases ow with
      | none => simp only [Value.expandSymb, reduceCtorEq] at hx
      | some u => simp only [Value.expandSymb, reduceCtorEq] at hx
  | deadShrBorrow α τ ow =>
      cases ow with
      | none => simp only [Value.expandSymb, reduceCtorEq] at hx
      | some u => simp only [Value.expandSymb, reduceCtorEq] at hx
  | bot ow τ =>
      cases ow with
      | none => simp only [Value.expandSymb, reduceCtorEq] at hx
      | some u => simp only [Value.expandSymb, reduceCtorEq] at hx
  | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt =>
      simp only [Value.expandSymb, reduceCtorEq] at hx

theorem Env.expandSymb_outFrames (s : SymbolId) (c : Bool) (Ω : Env) :
    (Ω.expandSymb s c).outFrames = Ω.outFrames.expandSymb s c := by
  cases Ω with
  | mk es =>
      simp only [Env.expandSymb, Env.outFrames, Env.mk.injEq]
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

/-- Expansion keeps every opaque payload frozen. -/
theorem Env.varPayloads_expandSymb {Γ₀ : BC.LftCtx} {s : SymbolId} {c : Bool} {Ω : Env}
    (hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ q ∈ (Ω.expandSymb s c).bindings, ∀ {P name w},
      Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  intro q hq P name w hr
  rw [Env.expandSymb_bindings] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  obtain ⟨P', w₀, hr₀, rfl⟩ := Read.var_of_expandSymb hr
  exact Value.Frozen.expandSymb s c w₀ (hv q₀ hq₀ hr₀)

/-! ### Path translation along an expansion -/

/-- `v` is a conditional guarded by `s`. -/
def Value.isGuard (s : SymbolId) : Value → Bool
  | .ifThenElse s' _ _ _ => decide (s = s')
  | _ => false

theorem Value.isGuard_iff {s : SymbolId} {v : Value} :
    v.isGuard s = true ↔ ∃ b w τ, v = .ifThenElse s b w τ := by
  cases v with
  | ifThenElse s' b w τ =>
      simp only [Value.isGuard, decide_eq_true_eq, Value.ifThenElse.injEq]
      constructor
      · intro h; exact ⟨b, w, τ, h.symm, rfl, rfl, rfl⟩
      · rintro ⟨-, -, -, h, -, -, -⟩; exact h.symm
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | bot =>
      simp only [Value.isGuard, Bool.false_eq_true, reduceCtorEq, exists_false]

theorem Value.isGuard_false {s : SymbolId} {v : Value}
    (h : ∀ b w τ, v ≠ .ifThenElse s b w τ) : v.isGuard s = false := by
  cases hv : v.isGuard s with
  | false => rfl
  | true =>
      obtain ⟨b, w, τ, rfl⟩ := Value.isGuard_iff.mp hv
      exact absurd rfl (h b w τ)

/-- Translate a path in `v` to the corresponding path in `v.expandSymb s c`:
    the `ifThenElse` projections through conditionals guarded by `s` vanish. -/
def Value.trProjs (s : SymbolId) : Value → PathElems → PathElems
  | _, [] => []
  | v, e :: P =>
      let rest := match v.childAt e with
        | some w => Value.trProjs s w P
        | none => P
      if v.isGuard s && e == .ifThenElse then rest else e :: rest

theorem Value.trProjs_cons_guard {s : SymbolId} {b : Bool} {w : Value} {τ : BC.Value}
    (P : PathElems) :
    Value.trProjs s (.ifThenElse s b w τ) (.ifThenElse :: P) = Value.trProjs s w P := by
  simp only [Value.trProjs, Value.childAt, Value.isGuard, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

theorem Value.trProjs_cons_of_ne {s : SymbolId} {v w : Value} {e : PathElem} {P : PathElems}
    (hv : ∀ b w τ, v ≠ .ifThenElse s b w τ) (hc : v.childAt e = some w) :
    Value.trProjs s v (e :: P) = e :: Value.trProjs s w P := by
  simp only [Value.trProjs, hc, Value.isGuard_false hv, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

/-- **Read pushforward.** -/
theorem Read.expandSymb {s : SymbolId} {c : Bool} {v y : Value} {P : PathElems}
    (h : Read v P y) : Read (v.expandSymb s c) (Value.trProjs s v P) (y.expandSymb s c) := by
  induction P generalizing v with
  | nil =>
      have he := h.det (.base rfl rfl)
      subst he
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      by_cases hg : ∃ b u τ, v = .ifThenElse s b u τ
      · obtain ⟨b, u, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard]
            simpa only [Value.expandSymb, ↓reduceIte] using ih hr
        | var | deref | loan | cycle | bot | field i =>
            simp only [Value.childAt, reduceCtorEq] at hw
      · have hne : ∀ b u τ, v ≠ .ifThenElse s b u τ := fun b u τ he => hg ⟨b, u, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw]
        refine Read.cons_iff.mpr ⟨w.expandSymb s c, ?_, ih hr⟩
        rw [Value.childAt_expandSymb s c v e hne, hw]
        rfl

theorem Value.trProjs_stripGuard (s : SymbolId) (v : Value) :
    ∃ G, Read v G (v.stripGuard s) ∧
      ∀ Q, Value.trProjs s v (G ++ Q) = Value.trProjs s (v.stripGuard s) Q := by
  induction v using Value.stripGuard.induct s with
  | case1 b' w τ ih =>
      obtain ⟨G, hG, htr⟩ := ih
      refine ⟨.ifThenElse :: G, ?_, ?_⟩
      · simpa only [Value.stripGuard, ↓reduceIte] using Read.ifThenElse rfl rfl hG
      · intro Q
        simp only [List.cons_append, Value.trProjs_cons_guard, htr, Value.stripGuard,
          ↓reduceIte]
  | case2 s' b' w τ hs =>
      refine ⟨[], ?_, fun Q => ?_⟩
      · simpa only [Value.stripGuard, hs, ↓reduceIte] using Read.base rfl rfl
      · simp only [List.nil_append, Value.stripGuard, hs, ↓reduceIte]
  | case3 v hv =>
      have hstrip : v.stripGuard s = v := by
        rw [Value.stripGuard.eq_def]
        split
        · rename_i s' b' w τ
          exact absurd rfl (hv s' b' w τ)
        · rfl
      refine ⟨[], ?_, fun Q => ?_⟩
      · rw [hstrip]; exact .base rfl rfl
      · rw [hstrip]; rfl

/-- **Read pullback with path translation.** -/
theorem Read.of_expandSymb_tr {s : SymbolId} {c : Bool} {P : PathElems} :
    ∀ {v x : Value}, Read (v.expandSymb s c) P x →
      ∃ P' y, Read v P' y ∧ x = y.expandSymb s c ∧
        (∀ b' w τ, y ≠ .ifThenElse s b' w τ) ∧ Value.trProjs s v P' = P := by
  induction P with
  | nil =>
      intro v x hr
      obtain ⟨G, hG, htr⟩ := Value.trProjs_stripGuard s v
      refine ⟨G, v.stripGuard s, hG, ?_, Value.stripGuard_ne s v, ?_⟩
      · rw [Value.expandSymb_stripGuard]
        exact hr.det (.base rfl rfl)
      · have h₀ := htr []
        rw [List.append_nil] at h₀
        rw [h₀]
        simp only [Value.trProjs]
  | cons e P ih =>
      intro v x hr
      obtain ⟨G, hG, htr⟩ := Value.trProjs_stripGuard s v
      rw [← Value.expandSymb_stripGuard] at hr
      obtain ⟨w', hw', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_expandSymb s c _ e (Value.stripGuard_ne s v)] at hw'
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
