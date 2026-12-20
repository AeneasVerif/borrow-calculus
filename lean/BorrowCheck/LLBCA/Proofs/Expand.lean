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
public import BorrowCheck.BC.Proofs.VariantsPointwise

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Every conditional guarded by `s` inside `v`, including hidden payloads,
    records the selected branch `c`. -/
def Value.GuardsAgree (s : SymbolicId) (c : Bool) (v : Value) : Prop :=
  ∀ {P : PathElems} {b : Bool} {w : Value} {τ_i_0 τ : BC.Ty},
    Read v P (.ifThenElse s b w τ_i_0 τ) → b = c

/-- Every conditional guarded by `s` in the environment records `c`. -/
def Env.GuardsAgree (s : SymbolicId) (c : Bool) (Ω : Env) : Prop :=
  ∀ {π : Path} {b : Bool} {w : Value} {τ_i_0 τ : BC.Ty},
    EnvRead Ω π (.ifThenElse s b w τ_i_0 τ) → b = c

theorem latestFuture_map (f : BC.Ty → BC.Ty) (τ : BC.Ty) (τs : List BC.Ty) :
    latestFuture (f τ) (τs.map f) = f (latestFuture τ τs) := by
  induction τs generalizing τ with
  | nil => rfl
  | cons t ts ih => exact ih t

theorem Env.expand_bindings (s : SymbolicId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).bindings = Ω.bindings.map (fun p => (p.1, p.2.expandFn s c)) := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.expandFn s c)) ih

theorem Env.expand_curFrame (s : SymbolicId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).curFrame = Ω.curFrame.expandFn s c := by
  cases Ω with
  | mk es U =>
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

theorem Env.GuardsAgree.lookup {s : SymbolicId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) {i : Nat} {v : Value} (hl : Ω.lookup i = some v) :
    v.GuardsAgree s c :=
  fun hr => h (π := ⟨i, _⟩) (.base hl hr)

theorem Env.GuardsAgree.mem {s : SymbolicId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) {p : Binder × Value} (hm : p ∈ Ω.bindings) :
    p.2.GuardsAgree s c := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact h.lookup (i := i) (by simp only [Env.lookup, hi, Option.map_some])

/-- Under guard agreement, conversion commutes with simplification. -/
theorem Value.toBC_expand (s : SymbolicId) (c : Bool) (v : Value)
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
    · simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
    · cases vis with
      | false => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
      | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
  case var | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | activatedResBorrow | activatedResLoan =>
    intros
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
  case fnPtr =>
    intros
    simp only [Value.expandFn, Value.toBC]
  case cyclicResBorrow =>
    intros
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case deadMutBorrow =>
    intro α p₀ p c₀ c ov _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
    | some v => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
  case deadShrBorrow =>
    intro α τ₀ τ ov _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
    | some v => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
  case bot =>
    intro ov τ _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
    | some v => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn]
  case tuple =>
    intro vs ih h
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, List.map_map]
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
        simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts _
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih h
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn,
      ih (fun hr => h (.derefMutBorrow rfl rfl hr))]
  case virtualMutLoan =>
    intro α₀ α v f ts ih _
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn,
      ih (fun hr => h (.fakeMutLoan rfl rfl hr))]
  case shrLoan =>
    intro vis ℓ α v ih h
    have hv := ih (fun hr => h (.shrLoan rfl rfl hr))
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, hv]
    | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, hv]
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f _
    cases res with
    | false => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
    | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    have hv := ih (fun hr => h (.resLoan rfl rfl hr))
    cases res with
    | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map, hv]
    | false =>
        cases vis with
        | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
        | true =>
            simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih _
    cases vis with
    | false => simp only [Value.expandFn, Value.toBC, latestFuture_map]
    | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, latestFuture_map]
  case box =>
    intro v ih h
    simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn,
      ih (fun hr => h (.derefBox rfl rfl hr))]
  case adt =>
    intro T n cons αs ts vs ηs ζ φ ih h
    cases cons with
    | true =>
        simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, List.map_map,
          ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro v hv
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        exact ih v hv (fun hr => h (.fieldAdt rfl hi rfl hr))
    | false =>
        cases αs with
        | none =>
            simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, Bool.false_eq_true, ↓reduceIte,
              Option.map_none]
        | some hd =>
            obtain ⟨αs, θ₀⟩ := hd
            simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, Bool.false_eq_true, ↓reduceIte,
              Option.map_some]
  case variants =>
    intro T n τs vs V ih h
    simp only [Value.expandFn, Value.toBC]
    rw [BC.Ty.expandFn_variants, List.map_set]
    simp only [Option.map_some, List.map_map]
    congr 3
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    exact ih v hv (fun hr => h (.fieldVariants rfl hi rfl hr))
  case ifThenElse =>
    intro s' b' v τ_i_0 τ ih h
    have hv := ih (fun hr => h (.ifThenElse rfl rfl hr))
    by_cases he : s = s'
    · subst s'
      have hb : b' = c := h (.base rfl rfl)
      subst b'
      cases c with
      | false =>
          simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, ↓reduceIte, hv]
    · cases b' with
      | false =>
          simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, he, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandFn, Value.toBC, BC.Ty.expandFn, he, ↓reduceIte, hv]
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

theorem bindingsToBC_expand (s : SymbolicId) (c : Bool) :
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
theorem Env.toBC_expand {s : SymbolicId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) :
    (Ω.expandFn s c).toBC = Ω.toBC.expandFn s c := by
  simp only [Env.toBC, BC.Env.expandFn, Env.expand_curFrame, Env.expand_bindings]
  rw [bindingsToBC_expand s c _
    (fun p hp => h.mem (Env.mem_bindings_of_mem_curFrame hp))]

theorem Env.toBCWithSymbolicIds_expand {s : SymbolicId} {c : Bool} {Ω : Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν) (h : Ω.GuardsAgree s c) :
    (Ω.expandFn s c).toBCWithSymbolicIds ν = (Ω.toBCWithSymbolicIds ν).expandFn (ν s) c := by
  rw [Env.toBCWithSymbolicIds, Env.toBC_expand h, BC.Env.substSymbolicIds_expand ν hinj]
  rfl

private theorem forall_mem_map_of {α : Type} {P : α → Prop} {f : α → α} {xs : List α}
    (hf : ∀ x ∈ xs, P x → P (f x)) (h : ∀ x ∈ xs, P x) : ∀ y ∈ xs.map f, P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hf x hx (h x hx)

theorem BCValueAllFrozenDeep.expandFn (s : SymbolicId) (b : Bool)
    (τ : BC.Ty) : ∀ {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.expandFn s b) := by
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.expandFn s b)) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan
    ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants τ
  case lit =>
    intros
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep]
  case var =>
    intros
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep]
  case bot =>
    intros
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep]
  case symbolic =>
    intros
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact forall_mem_map_of (fun τ hτ => ih τ hτ) h
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, forall_mem_map_of (fun τ hτ => ih τ hτ) h.2⟩
  case cons =>
    intro T n ts vs iht ihv Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    exact forall_mem_map_of (fun τ hτ => ihv τ hτ) h
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BC.Ty.expandFn, BCValueAllFrozenDeep] at h ⊢
    obtain ⟨βs, C_o, hfr, hC, hfz, hτs, hτ⟩ := h
    refine ⟨βs, C_o, hfr.mono ?_, hC, hfz, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union] at hx ⊢
      refine hx.imp id (fun hx => ?_)
      have := BC.Ty.lifetimes_expand s b (.fnPtr n C τs τ) x
      simp only [BC.Ty.expandFn] at this
      exact this hx
    · intro τ' hτ'
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      rw [← BC.Ty.openLft_expand]
      exact (ihop 0 (βs.map some)).1 τ₀ hτ₀ (hτs τ₀ hτ₀)
    · rw [← BC.Ty.openLft_expand]
      exact (ihop 0 (βs.map some)).2 hτ
  case ifThenElse =>
    intro symbol left right ihl ihr Γ h
    simp only [BCValueAllFrozenDeep] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false => simpa only [BC.Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [BC.Ty.expandFn, ↓reduceIte] using ihl h.1
    · simp only [BC.Ty.expandFn, hs, ↓reduceIte, BCValueAllFrozenDeep]
      exact ⟨ihl h.1, ihr h.2⟩
  case variants =>
    intro T τs V _ ihV Γ h
    rw [BC.Ty.expandFn_variants]
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact BC.Variants.forall_map_optMap_of (fun υs hυs υ hυ hf => ihV υs hυs υ hυ hf) h

theorem Value.Frozen.expandFn {Γ : BC.LftCtx} (s : SymbolicId) (b : Bool) (v : Value) :
    v.Frozen Γ → (v.expandFn s b).Frozen Γ := by
  apply Value.rec
    (motive_1 := fun v => v.Frozen Γ → (v.expandFn s b).Frozen Γ)
    (motive_2 := fun vs => Values.Frozen Γ vs →
      Values.Frozen Γ (vs.map (Value.expandFn s b)))
    (motive_3 := fun ov => ∀ v, ov = some v → v.Frozen Γ → (v.expandFn s b).Frozen Γ)
    (t := v)
  case lit =>
    intros
    simp only [Value.expandFn, Value.Frozen]
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ_fn h.2.1,
      BCValueAllFrozenDeep.expandFn s b τ_fn_0 h.2.2⟩
  case var =>
    intro a v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ih h
  case tuple =>
    intro vs ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ih h
  case mutLoan =>
    intro vis ℓ α₀ α f ts h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2⟩
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1, ih h.2.2.2.2⟩
  case deadMutBorrow =>
    intro α p₀ p c₀ c ov ih h
    cases ov with
    | none =>
        simp only [Value.expandFn, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
          BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
          BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
          BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2⟩
    | some v =>
        simp only [Value.expandFn, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
          BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
          BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
          BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1, ih v rfl h.2.2.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts h
    simp only [Value.Frozen] at h
  case cyclicMutBorrow =>
    intro ℓ _ β p₀ p c₀ c v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c₀ h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1, ih h.2.2.2.2.2⟩
  case pinnedMutBorrow =>
    intro ℓ α₀ β_c p₀ p c v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b p₀ h.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c h.2.2.2.1, ih h.2.2.2.2⟩
  case virtualMutLoan =>
    intro α₀ α v f ts ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2⟩
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro vis ℓ α v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case shrBorrow =>
    intro ℓ α₀ τ₀ α τ h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1, h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b τ h.2.2.2⟩
  case deadShrBorrow =>
    intro α τ₀ τ ov ih h
    cases ov with
    | none =>
        simp only [Value.expandFn, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1,
          BCValueAllFrozenDeep.expandFn s b τ h.2.2⟩
    | some v =>
        simp only [Value.expandFn, Value.Frozen] at h ⊢
        exact ⟨h.1, BCValueAllFrozenDeep.expandFn s b τ₀ h.2.1,
          BCValueAllFrozenDeep.expandFn s b τ h.2.2.1, ih v rfl h.2.2.2⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f₀ h.2.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2.2.2⟩
  case activatedResBorrow =>
    intro α p β f v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2⟩
  case cyclicResBorrow =>
    intro ℓ _ β₀ β f₀ f p ts h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, BCValueAllFrozenDeep.expandFn s b f₀ h.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2⟩
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b p h.2.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2.2.2.2⟩
  case activatedResLoan =>
    intro α p c β f v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b p h.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b c h.2.2.2.2.1,
      BCValueAllFrozenDeep.expandFn s b f h.2.2.2.2.2⟩
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2.1, BCValueAllFrozenDeep.expandFn s b f h.2.2.2.1,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) h.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    exact ih h
  case adt =>
    intro T n cons αs ts vs ηs ζ φ ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    refine ⟨ih h.1, ?_⟩
    intro hc
    subst hc
    obtain ⟨αs', θ₀, hαs, hl, ht, hθ⟩ := h.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hαs, Option.map_some]
    exact ⟨αs', θ₀.expandFn s b, rfl, hl,
      forall_mem_map_of (fun τ _ => BCValueAllFrozenDeep.expandFn s b τ) ht,
      BCValueAllFrozenDeep.expandFn s b θ₀ hθ⟩
  case variants =>
    intro T n τs vs V ih h
    simp only [Value.expandFn, Value.Frozen] at h ⊢
    refine ⟨ih h.1, ?_⟩
    simpa only [BC.Ty.expandFn_variants] using
      BCValueAllFrozenDeep.expandFn s b (.variants T τs V) h.2
  case bot =>
    intro ov τ ih h
    cases ov with
    | none => simp only [Value.expandFn, Value.Frozen]
    | some v =>
        simp only [Value.expandFn, Value.Frozen] at h ⊢
        exact ih v rfl h
  case ifThenElse =>
    intro s' b' v τ_i_0 τ ih h
    simp only [Value.Frozen] at h
    by_cases hs : s = s'
    · subst s'
      simpa only [Value.expandFn, ↓reduceIte] using ih h.1
    · simp only [Value.expandFn, hs, ↓reduceIte, Value.Frozen]
      exact ⟨ih h.1, BCValueAllFrozenDeep.expandFn s b τ_i_0 h.2.1,
        BCValueAllFrozenDeep.expandFn s b τ h.2.2⟩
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

theorem Value.AllValidLifetimes.expandFn {Γ : BC.LftCtx} (s : SymbolicId) (b : Bool)
    (v : Value) : v.AllValidLifetimes Γ → (v.expandFn s b).AllValidLifetimes Γ := by
  have hτ := fun τ => BC.Ty.ValidLifetimes.expandFn (Γ := Γ) s b τ
  have hτs : ∀ τs : List BC.Ty, (∀ τ ∈ τs, τ.ValidLifetimes Γ) →
      ∀ τ ∈ τs.map (BC.Ty.expandFn s b), τ.ValidLifetimes Γ :=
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
    intro α p₀ p c₀ c ov ih h
    cases ov with
    | none =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ p₀ h.2.1, hτ p h.2.2.1, hτ c₀ h.2.2.2.1, hτ c h.2.2.2.2⟩
    | some v =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ p₀ h.2.1, hτ p h.2.2.1, hτ c₀ h.2.2.2.1, hτ c h.2.2.2.2.1,
          ih v rfl h.2.2.2.2.2⟩
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ f h.2.2.1, hτs ts h.2.2.2⟩
  case cyclicMutBorrow =>
    intro ℓ _ β p₀ p c₀ c v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ p₀ h.2.2.1, hτ p h.2.2.2.1, hτ c₀ h.2.2.2.2.1,
      hτ c h.2.2.2.2.2.1, ih h.2.2.2.2.2.2⟩
  case pinnedMutBorrow =>
    intro ℓ α₀ β_c p₀ p c v ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, hτ p₀ h.2.2.1, hτ p h.2.2.2.1, hτ c h.2.2.2.2.1, ih h.2.2.2.2.2⟩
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
    intro α τ₀ τ ov ih h
    cases ov with
    | none =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ τ₀ h.2.1, hτ τ h.2.2⟩
    | some v =>
        simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, hτ τ₀ h.2.1, hτ τ h.2.2.1, ih v rfl h.2.2.2⟩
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
    intro T n cons αs ts vs ηs ζ φ ih h
    cases αs with
    | none =>
        simp only [Value.expandFn, Value.AllValidLifetimes, Option.map_none, ite_self] at h ⊢
        exact ⟨h.1, ih h.2⟩
    | some hd =>
        obtain ⟨αs, θ₀⟩ := hd
        cases cons with
        | true =>
            simp only [Value.expandFn, Value.AllValidLifetimes, ↓reduceIte] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
        | false =>
            simp only [Value.expandFn, Value.AllValidLifetimes, Bool.false_eq_true, ↓reduceIte,
              Option.map_some] at h ⊢
            exact ⟨h.1, hτs ts h.2.1, hτ θ₀ h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  case variants =>
    intro T n τs vs V ih h
    simp only [Value.expandFn, Value.AllValidLifetimes] at h ⊢
    refine ⟨ih h.1, ?_⟩
    simpa only [BC.Ty.expandFn_variants] using hτ (.variants T τs V) h.2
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
def Value.stripGuard (s : SymbolicId) : Value → Value
  | .ifThenElse s' b w τ_i_0 τ => if s = s' then Value.stripGuard s w else .ifThenElse s' b w τ_i_0 τ
  | v => v

theorem Value.expand_stripGuard (s : SymbolicId) (b : Bool) (v : Value) :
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

theorem Value.stripGuard_ne (s : SymbolicId) (v : Value) :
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

theorem Read.stripGuard (s : SymbolicId) (v : Value) :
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
theorem Value.childAt_expand (s : SymbolicId) (b : Bool) (v : Value) (e : PathElem)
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
  | deadMutBorrow α τ_p_0 p τ_c_0 c ow =>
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
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c w =>
      cases e with
      | cycle => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | deref | loan | bot | field i | ifThenElse =>
          simp only [Value.expandFn, Value.childAt, Option.map_none]
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c w =>
      cases e with
      | deref => simp only [Value.expandFn, Value.childAt, Option.map_some]
      | var | loan | cycle | bot | field i | ifThenElse =>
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
  | deadShrBorrow α τ₀ τ ow =>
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
  | variants T n ts vs V =>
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
theorem Read.of_expand {s : SymbolicId} {b : Bool} {P : PathElems} :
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
theorem Read.var_of_expand {s : SymbolicId} {b : Bool} {v : Value} {P : PathElems}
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
  | deadMutBorrow α τ_p_0 p τ_c_0 c ow =>
      cases ow with
      | none => simp only [Value.expandFn, reduceCtorEq] at hx
      | some u => simp only [Value.expandFn, reduceCtorEq] at hx
  | deadShrBorrow α τ₀ τ ow =>
      cases ow with
      | none => simp only [Value.expandFn, reduceCtorEq] at hx
      | some u => simp only [Value.expandFn, reduceCtorEq] at hx
  | bot ow τ =>
      cases ow with
      | none => simp only [Value.expandFn, reduceCtorEq] at hx
      | some u => simp only [Value.expandFn, reduceCtorEq] at hx
  | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | adt | variants | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at hx

theorem Env.expand_outFrames (s : SymbolicId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).outFrames = Ω.outFrames.expandFn s c := by
  cases Ω with
  | mk es U =>
      simp only [Env.expandFn, Env.outFrames, Env.mk.injEq, and_true]
      rw [List.map_drop]
      congr 1
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa only [List.map_cons, List.dropWhile_cons, ite_true] using ih

theorem Env.GuardsAgree.outFrames {s : SymbolicId} {c : Bool} {Ω : Env}
    (h : Ω.GuardsAgree s c) {p : Binder × Value} (hm : p ∈ Ω.outFrames.bindings) :
    p.2.GuardsAgree s c := by
  apply h.mem
  rw [Env.bindings_eq_curFrame_append, ← Env.outFrames_bindings]
  exact List.mem_append_right _ hm

/-- Simplification keeps every opaque payload frozen. -/
theorem Env.varPayloads_expand {Γ₀ : BC.LftCtx} {s : SymbolicId} {c : Bool} {Ω : Env}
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
def Value.isGuard (s : SymbolicId) : Value → Bool
  | .ifThenElse s' _ _ _ _ => decide (s = s')
  | _ => false

theorem Value.isGuard_iff {s : SymbolicId} {v : Value} :
    v.isGuard s = true ↔ ∃ b w τ_i_0 τ, v = .ifThenElse s b w τ_i_0 τ := by
  cases v with
  | ifThenElse s' b w τ'_i_0 τ =>
      simp only [Value.isGuard, decide_eq_true_eq, Value.ifThenElse.injEq]
      constructor
      · intro h; exact ⟨b, w, τ'_i_0, τ, h.symm, rfl, rfl, rfl, rfl⟩
      · rintro ⟨-, -, -, -, h, -, -, -, -⟩; exact h.symm
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | bot | fnPtr =>
      simp only [Value.isGuard, Bool.false_eq_true, reduceCtorEq, exists_false]

theorem Value.isGuard_false {s : SymbolicId} {v : Value}
    (h : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ) : v.isGuard s = false := by
  cases hv : v.isGuard s with
  | false => rfl
  | true =>
      obtain ⟨b, w, τ_i_0, τ, rfl⟩ := Value.isGuard_iff.mp hv
      exact absurd rfl (h b w τ_i_0 τ)

/-- Translate a path in `v` to the corresponding path in `v.expandFn s c`:
    the `ifThenElse` projections through conditionals guarded by `s` vanish. -/
def Value.trProjs (s : SymbolicId) : Value → PathElems → PathElems
  | _, [] => []
  | v, e :: P =>
      let rest := match v.childAt e with
        | some w => Value.trProjs s w P
        | none => P
      if v.isGuard s && e == .ifThenElse then rest else e :: rest

theorem Value.trProjs_cons_guard {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ : BC.Ty}
    (P : PathElems) :
    Value.trProjs s (.ifThenElse s b w τ_i_0 τ) (.ifThenElse :: P) = Value.trProjs s w P := by
  simp only [Value.trProjs, Value.childAt, Value.isGuard, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

theorem Value.trProjs_cons_of_ne {s : SymbolicId} {v w : Value} {e : PathElem} {P : PathElems}
    (hv : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ) (hc : v.childAt e = some w) :
    Value.trProjs s v (e :: P) = e :: Value.trProjs s w P := by
  simp only [Value.trProjs, hc, Value.isGuard_false hv, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

/-- **Read pushforward.** -/
theorem Read.expandFn {s : SymbolicId} {c : Bool} {v y : Value} {P : PathElems}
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

theorem Value.trProjs_stripGuard (s : SymbolicId) (v : Value) :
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
theorem Read.of_expand_tr {s : SymbolicId} {c : Bool} {P : PathElems} :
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

theorem Value.trProjs_append {s : SymbolicId} {v y : Value} {P : PathElems}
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
