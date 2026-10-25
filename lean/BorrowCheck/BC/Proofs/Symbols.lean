module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Proofs.ExpandFn
public import BorrowCheck.BC.EvalRvalue
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace BorrowCheck

theorem mem_foldl_union {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (xs : List α) (a : Finset β) (b : β) :
    b ∈ xs.foldl (fun acc x => acc ∪ f x) a ↔
      b ∈ a ∨ ∃ x ∈ xs, b ∈ f x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, or_assoc]

theorem foldl_union_cons {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (x : α) (xs : List α) :
    (x :: xs).foldl (fun acc y => acc ∪ f y) ∅ =
      f x ∪ xs.foldl (fun acc y => acc ∪ f y) ∅ := by
  ext b
  simp [mem_foldl_union]

namespace BC

@[simp] theorem Value.substSymbols_id (v : Value) : v.substSymbols id = v := by
  apply Value.rec
    (motive_1 := fun v => v.substSymbols id = v)
    (motive_2 := fun vs => vs.map (Value.substSymbols id) = vs)
    (t := v)
  case lit | var | bot => intros; simp only [Value.substSymbols]
  case symbolic => intros; simp only [Value.substSymbols, id_eq]
  case tuple =>
    intro vs ih
    simp only [Value.substSymbols, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.substSymbols, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simp only [Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.substSymbols, ihp, ihc, ihf]
  case adt =>
    intro T αs vs ih
    simp only [Value.substSymbols, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.substSymbols, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.substSymbols, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.substSymbols, id_eq, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]

theorem Value.substSymbols_comp (σ ρ : SymbolId → SymbolId) (v : Value) :
    (v.substSymbols σ).substSymbols ρ = v.substSymbols (ρ ∘ σ) := by
  apply Value.rec
    (motive_1 := fun v => (v.substSymbols σ).substSymbols ρ = v.substSymbols (ρ ∘ σ))
    (motive_2 := fun vs => (vs.map (Value.substSymbols σ)).map (Value.substSymbols ρ) =
      vs.map (Value.substSymbols (ρ ∘ σ)))
    (t := v)
  case lit | var | bot => intros; simp only [Value.substSymbols]
  case symbolic => intros; simp only [Value.substSymbols, Function.comp_apply]
  case tuple =>
    intro vs ih
    simp only [Value.substSymbols, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.substSymbols, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simp only [Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.substSymbols, ihp, ihc, ihf]
  case adt =>
    intro T αs vs ih
    simp only [Value.substSymbols, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.substSymbols, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.substSymbols, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.substSymbols, Function.comp_apply, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]

/-- Only non-layout symbol occurrences constrain the renaming. -/
theorem Value.substSymbols_congr (v : Value) {σ ρ : SymbolId → SymbolId}
    (h : ∀ s ∈ v.symbols, σ s = ρ s) :
    v.substSymbols σ = v.substSymbols ρ := by
  revert h
  apply Value.rec
    (motive_1 := fun v => (∀ s ∈ v.symbols, σ s = ρ s) →
      v.substSymbols σ = v.substSymbols ρ)
    (motive_2 := fun vs =>
      (∀ s ∈ vs.foldl (fun acc v => acc ∪ v.symbols) ∅, σ s = ρ s) →
      vs.map (Value.substSymbols σ) = vs.map (Value.substSymbols ρ))
    (t := v)
  case lit | var | bot => intros; simp only [Value.substSymbols]
  case symbolic =>
    intro s l h
    have hs := h s (by simp [Value.symbols])
    simp only [Value.substSymbols, hs]
  case tuple =>
    intro vs ih h
    simp only [Value.symbols] at h
    simp only [Value.substSymbols, ih h]
  case mutBorrow =>
    intro α p c ihp ihc h
    simp only [Value.symbols, Finset.mem_union, or_imp, forall_and] at h
    simp only [Value.substSymbols, ihp h.1, ihc h.2]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih h
    simp only [Value.symbols] at h
    simp only [Value.substSymbols, ih h]
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [Value.symbols, Finset.mem_union, or_imp, forall_and] at h
    simp only [Value.substSymbols, ihp h.1, ihf h.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    simp only [Value.symbols, Finset.mem_union, or_imp, forall_and] at h
    simp only [Value.substSymbols, ihp h.1.1, ihc h.1.2, ihf h.2]
  case adt =>
    intro T αs vs ih h
    simp only [Value.symbols] at h
    simp only [Value.substSymbols, ih h]
  case cons =>
    intro T n ts vs iht ihv h
    simp only [Value.symbols] at h
    simp only [Value.substSymbols, ihv h]
  case fnPtr =>
    intro n C τs τ ihs ih h
    simp only [Value.symbols, Finset.mem_union, or_imp, forall_and] at h
    simp only [Value.substSymbols, ihs h.1, ih h.2]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    have hs := h s (by simp [Value.symbols])
    have h₀ := ih₀ (fun u hu => h u (by simp [Value.symbols, hu]))
    have h₁ := ih₁ (fun u hu => h u (by simp [Value.symbols, hu]))
    simp only [Value.substSymbols, hs, h₀, h₁]
  case nil => intros; rfl
  case cons =>
    intro v vs ih iht h
    simp only [foldl_union_cons, Finset.mem_union, or_imp, forall_and] at h
    simp only [List.map_cons, ih h.1, iht h.2]

theorem Value.symbols_substSymbols (σ : SymbolId → SymbolId) (v : Value) :
    (v.substSymbols σ).symbols = v.symbols.image σ := by
  apply Value.rec
    (motive_1 := fun v => (v.substSymbols σ).symbols = v.symbols.image σ)
    (motive_2 := fun (vs : List Value) =>
      (vs.map (Value.substSymbols σ)).foldl (fun acc v => acc ∪ v.symbols) ∅ =
        (vs.foldl (fun acc (v : Value) => acc ∪ v.symbols) ∅).image σ)
    (t := v)
  case lit | var | bot => intros; simp only [Value.substSymbols, Value.symbols, Finset.image_empty]
  case symbolic => intros; simp only [Value.substSymbols, Value.symbols, Finset.image_singleton]
  case tuple =>
    intro vs ih
    simp only [Value.substSymbols, Value.symbols, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.substSymbols, Value.symbols, ihp, ihc, Finset.image_union]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Value.substSymbols, Value.symbols] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.substSymbols, Value.symbols, ihp, ihf, Finset.image_union]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.substSymbols, Value.symbols, ihp, ihc, ihf, Finset.image_union]
  case adt =>
    intro T αs vs ih
    simp only [Value.substSymbols, Value.symbols, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.substSymbols, Value.symbols, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.substSymbols, Value.symbols, ihs, ih, Finset.image_union]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.substSymbols, Value.symbols, ih₀, ih₁, Finset.image_union, Finset.image_singleton]
  case nil => simp only [List.map_nil, List.foldl_nil, Finset.image_empty]
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, foldl_union_cons, ih, iht, Finset.image_union]

@[simp] theorem Env.substSymbols_id (Ω : Env) : Ω.substSymbols id = Ω := by
  cases Ω
  simp [Env.substSymbols]

theorem Env.substSymbols_comp (σ ρ : SymbolId → SymbolId) (Ω : Env) :
    (Ω.substSymbols σ).substSymbols ρ = Ω.substSymbols (ρ ∘ σ) := by
  cases Ω
  simp [Env.substSymbols, Value.substSymbols_comp, List.map_map, Function.comp_def]

theorem Env.substSymbols_congr (Ω : Env) {σ ρ : SymbolId → SymbolId}
    (h : ∀ s ∈ Ω.symbols, σ s = ρ s) :
    Ω.substSymbols σ = Ω.substSymbols ρ := by
  cases Ω with
  | mk bs =>
      apply congrArg Env.mk
      apply List.map_congr_left
      intro p hp
      apply congrArg (Prod.mk p.1)
      apply Value.substSymbols_congr
      intro s hs
      exact h s ((mem_foldl_union (fun p : String × Value => p.2.symbols) bs ∅ s).mpr
        (Or.inr ⟨p, hp, hs⟩))

theorem Env.symbols_substSymbols (σ : SymbolId → SymbolId) (Ω : Env) :
    (Ω.substSymbols σ).symbols = Ω.symbols.image σ := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [Env.substSymbols, Env.symbols]
      | cons p bs ih =>
          simp only [Env.substSymbols, Env.symbols] at ih
          simp only [Env.substSymbols, Env.symbols, List.map_cons, foldl_union_cons,
            Value.symbols_substSymbols, Finset.image_union, ih]

private theorem values_closedIn_mem {A : List Nat} :
    ∀ {τs : List Value} {τ : Value}, Values.ClosedIn A τs → τ ∈ τs → τ.ClosedIn A
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, _, hc, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hc.1
      · exact values_closedIn_mem hc.2 h

/-- Projecting into a closed BC type yields a closed BC type. -/
theorem Access.closed {Γ : LftCtx} {τ τ' : Value} {P : Projs} {k : Capa} {Pi : PathElems}
    (hacc : Access Γ τ P k τ' Pi) (hcl : τ.Closed) : τ'.Closed := by
  induction hacc with
  | enterReservedLoan hv _ _ _ _ _ ih => subst hv; exact ih hcl.2.2.1
  | base _ hout _ => subst hout; exact hcl
  | derefBox hv _ _ _ ih => subst hv; exact ih hcl
  | derefMutBorrow hv _ _ _ _ ih => subst hv; exact ih hcl.2.2
  | derefSharedBorrow hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | enterMutableLoan hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | enterSharedLoan hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | fieldTuple hv hlookup _ _ _ ih =>
      subst hv
      exact ih (values_closedIn_mem hcl (List.mem_of_getElem? hlookup))
  | fieldCons hv hlookup _ _ _ ih =>
      subst hv
      exact ih (values_closedIn_mem hcl.2 (List.mem_of_getElem? hlookup))

/-- A fresh internal name can realize any BC name fresh for the visible image.
    Hidden images may collide with the requested name; only visible images
    are fixed by the target-side swap. -/
theorem SymbolId.fresh_namespace {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {U V : Finset SymbolId} (hVU : V ⊆ U)
    {s : SymbolId} (hs : s ∉ V.image σ) :
    ∃ t σ', t ∉ U ∧ Function.Injective σ' ∧ σ' t = s ∧
      ∀ u ∈ V, σ' u = σ u := by
  let t : SymbolId := ⟨U.sup SymbolId.id + 1⟩
  have ht : t ∉ U := by
    intro hm
    have hb := Finset.le_sup (f := SymbolId.id) hm
    change U.sup SymbolId.id + 1 ≤ U.sup SymbolId.id at hb
    omega
  let σ' : SymbolId → SymbolId := Equiv.swap s (σ t) ∘ σ
  refine ⟨t, σ', ht, (Equiv.swap s (σ t)).injective.comp hinj, ?_, ?_⟩
  · exact Equiv.swap_apply_right s (σ t)
  · intro u hu
    have h₀ : σ u ≠ s := by
      intro he
      exact hs (Finset.mem_image.mpr ⟨u, hu, he⟩)
    have h₁ : σ u ≠ σ t := by
      intro he
      exact ht (hinj he ▸ hVU hu)
    exact Equiv.swap_apply_of_ne_of_ne h₀ h₁

theorem Read.substSymbols {v w : Value} {P : PathElems}
    (h : Read v P w) (σ : SymbolId → SymbolId) :
    Read (v.substSymbols σ) P (w.substSymbols σ) := by
  induction h with
  | base hp hv => subst hv; exact .base hp rfl
  | derefBox hv hp hi ih => subst hv; simp only [Value.substSymbols]; exact .derefBox rfl hp ih
  | derefMutBorrow hv hp hi ih => subst hv; simp only [Value.substSymbols]; exact .derefMutBorrow rfl hp ih
  | derefShrBorrow hv hp hi ih => subst hv; simp only [Value.substSymbols]; exact .derefShrBorrow rfl hp ih
  | mutLoan hv hp hi ih => subst hv; simp only [Value.substSymbols]; exact .mutLoan rfl hp ih
  | shrLoan hv hp hi ih => subst hv; simp only [Value.substSymbols]; exact .shrLoan rfl hp ih
  | resLoan hv hp hi ih => subst hv; simp only [Value.substSymbols]; exact .resLoan rfl hp ih
  | fieldTuple hv hg hp hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .fieldTuple rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih
  | fieldCons hv hg hp hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .fieldCons rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih

theorem Write.substSymbols {v new out : Value} {P : PathElems}
    (h : Write v P new out) (σ : SymbolId → SymbolId) :
    Write (v.substSymbols σ) P (new.substSymbols σ) (out.substSymbols σ) := by
  induction h with
  | base hp ho => subst ho; exact .base hp rfl
  | derefBox hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols]
      exact .derefBox rfl hp rfl ih
  | derefMutBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols]
      exact .derefMutBorrow rfl hp rfl ih
  | derefShrBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols]
      exact .derefShrBorrow rfl hp rfl ih
  | mutLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols]
      exact .mutLoan rfl hp rfl ih
  | shrLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols]
      exact .shrLoan rfl hp rfl ih
  | resLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols]
      exact .resLoan rfl hp rfl ih
  | fieldTuple hv hg hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols, List.map_set]
      exact .fieldTuple rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp
        rfl ih
  | fieldCons hv hg hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.substSymbols, List.map_set]
      exact .fieldCons rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp
        rfl ih

@[simp] theorem Env.lookup_substSymbols (Ω : Env) (σ : SymbolId → SymbolId) (i : Nat) :
    (Ω.substSymbols σ).lookup i = (Ω.lookup i).map (Value.substSymbols σ) := by
  simp [Env.lookup, Env.substSymbols, List.getElem?_map, Option.map_map, Function.comp_def]

theorem Env.update_substSymbols (Ω : Env) (σ : SymbolId → SymbolId) (i : Nat) (v : Value) :
    (Ω.update i v).substSymbols σ = (Ω.substSymbols σ).update i (v.substSymbols σ) := by
  cases h : Ω.bindings[i]? with
  | none => simp [Env.update, Env.substSymbols, List.getElem?_map, h]
  | some p => simp [Env.update, Env.substSymbols, List.getElem?_map, h, List.map_set]

@[simp] theorem Env.findVarPos_substSymbols (Ω : Env) (σ : SymbolId → SymbolId) (x : String) :
    (Ω.substSymbols σ).findVarPos x = Ω.findVarPos x := by
  simp [Env.findVarPos, Env.substSymbols, List.findIdx?_map, Function.comp_def]

theorem EnvRead.substSymbols {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) (σ : SymbolId → SymbolId) :
    EnvRead (Ω.substSymbols σ) π (v.substSymbols σ) := by
  cases h with
  | base hl hr =>
      exact .base (by simp only [Env.lookup_substSymbols, hl, Option.map_some]) (hr.substSymbols σ)

theorem EnvWrite.substSymbols {Ω Ω' : Env} {π : Path} {v : Value}
    (h : EnvWrite Ω π v Ω') (σ : SymbolId → SymbolId) :
    EnvWrite (Ω.substSymbols σ) π (v.substSymbols σ) (Ω'.substSymbols σ) := by
  cases h with
  | base hl hw he =>
      subst Ω'
      exact .base (by simp only [Env.lookup_substSymbols, hl, Option.map_some])
        (hw.substSymbols σ) (Env.update_substSymbols _ _ _ _)

theorem Access.substSymbols {Γ : LftCtx} {v w : Value} {P : List Proj} {k : Capa}
    {Pi : PathElems} (h : Access Γ v P k w Pi) (σ : SymbolId → SymbolId) :
    Access Γ (v.substSymbols σ) P k (w.substSymbols σ) Pi := by
  induction h with
  | base hp hv hpi => subst hv; exact .base hp rfl hpi
  | derefBox hv hp hpi hi ih => subst hv; simp only [Value.substSymbols]; exact .derefBox rfl hp hpi ih
  | derefMutBorrow hv hp hpi hk hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .derefMutBorrow rfl hp hpi hk ih
  | derefSharedBorrow hv hp hpi hk hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .derefSharedBorrow rfl hp hpi hk ih
  | enterMutableLoan hv hd hp hpi hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .enterMutableLoan rfl hd hp hpi ih
  | enterSharedLoan hv hk hp hpi hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .enterSharedLoan rfl hk hp hpi ih
  | enterReservedLoan hv hl hk hp hpi hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .enterReservedLoan rfl hl hk hp hpi ih
  | fieldTuple hv hg hp hpi hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .fieldTuple rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp hpi ih
  | fieldCons hv hg hp hpi hi ih =>
      subst hv
      simp only [Value.substSymbols]
      exact .fieldCons rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp hpi ih

theorem EnvAccess.substSymbols {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa}
    {v : Value} {π : Path} (h : EnvAccess Γ Ω p k v π) (σ : SymbolId → SymbolId) :
    EnvAccess Γ (Ω.substSymbols σ) p k (v.substSymbols σ) π := by
  cases h with
  | base hf hl ha hp =>
      exact .base (by simpa only [Env.findVarPos_substSymbols] using hf)
        (by simp only [Env.lookup_substSymbols, hl, Option.map_some]) (ha.substSymbols σ) hp

theorem Copyable.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : Copyable D Δ v) (σ : SymbolId → SymbolId) : Copyable D Δ (v.substSymbols σ) := by
  induction h with
  | lit hv => subst hv; simp only [Value.substSymbols]; exact .lit rfl
  | var hv hc => subst hv; simp only [Value.substSymbols]; exact .var rfl hc
  | shrBorrow hv => subst hv; simp only [Value.substSymbols]; exact .shrBorrow rfl
  | tuple hv hs ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .tuple rfl ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | shrLoan hv hi ih => subst hv; simp only [Value.substSymbols]; exact .shrLoan rfl ih
  | symbolic hv => subst hv; simp only [Value.substSymbols]; exact .symbolic rfl
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simp only [Value.substSymbols]
      exact .ifThenElse rfl ih₀ ih₁
  | fnPtr hv => subst hv; simp only [Value.substSymbols]; exact .fnPtr rfl
  | adt hv hT hC hτs hargs ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .adt rfl hT hC (by simpa only [List.length_map] using hτs) ?_
      intro j hj hCj
      simpa only [List.getElem_map] using ih j (by simpa only [List.length_map] using hj) hCj
  | cons hv hυs ih =>
      subst hv
      simp only [Value.substSymbols]
      refine .cons rfl ?_
      intro k hk
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)

theorem Copy.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Copy D Δ v w) (σ : SymbolId → SymbolId) :
    Copy D Δ (v.substSymbols σ) (w.substSymbols σ) := by
  induction h with
  | lit hv hw => subst hv; subst hw; simp only [Value.substSymbols]; exact .lit rfl rfl
  | var hv hw hc => subst hv; subst hw; simp only [Value.substSymbols]; exact .var rfl rfl hc
  | shrBorrow hv hw => subst hv; subst hw; simp only [Value.substSymbols]; exact .shrBorrow rfl rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .tuple rfl rfl
        (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | shrLoan hv hi ih => subst hv; simp only [Value.substSymbols]; exact .shrLoan rfl ih
  | symbolic hv hw =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .symbolic rfl rfl
  | ifThenElse hv hw h₀ h₁ ih₀ ih₁ =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .ifThenElse rfl rfl ih₀ ih₁
  | fnPtr hv hw =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .fnPtr rfl rfl
  | adt hv hw hT hC hτs hargs =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .adt rfl rfl hT hC (by simpa only [List.length_map] using hτs) ?_
      intro j hj hCj
      simpa only [List.getElem_map] using
        (hargs j (by simpa only [List.length_map] using hj) hCj).substSymbols σ
  | cons hv hw hlen hυs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)

theorem Value.substSymbols_expand (σ : SymbolId → SymbolId)
    (hinj : Function.Injective σ) (s : SymbolId) (b : Bool) (v : Value) :
    (v.expandFn s b).substSymbols σ = (v.substSymbols σ).expandFn (σ s) b := by
  apply Value.rec
    (motive_1 := fun v =>
      (v.expandFn s b).substSymbols σ = (v.substSymbols σ).expandFn (σ s) b)
    (motive_2 := fun vs =>
      (vs.map (Value.expandFn s b)).map (Value.substSymbols σ) =
        (vs.map (Value.substSymbols σ)).map (Value.expandFn (σ s) b))
    (t := v)
  case lit | var | bot | symbolic => intros; simp only [Value.expandFn, Value.substSymbols]
  case tuple =>
    intro vs ih
    simp only [Value.expandFn, Value.substSymbols, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.expandFn, Value.substSymbols, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simp only [Value.expandFn, Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.expandFn, Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.expandFn, Value.substSymbols, ihp, ihc, ihf]
  case adt =>
    intro T αs vs ih
    simp only [Value.expandFn, Value.substSymbols, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.expandFn, Value.substSymbols, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.expandFn, Value.substSymbols, ihs, ih]
  case ifThenElse =>
    intro s' τ₀ τ₁ ih₀ ih₁
    by_cases he : s = s'
    · subst s'
      cases b with
      | false => simpa only [Value.expandFn, Value.substSymbols, ↓reduceIte, Bool.false_eq_true] using ih₁
      | true => simpa only [Value.expandFn, Value.substSymbols, ↓reduceIte] using ih₀
    · have hne : σ s ≠ σ s' := fun h => he (hinj h)
      simp only [Value.expandFn, he, hne, ↓reduceIte, Value.substSymbols, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]

theorem Env.substSymbols_expand (σ : SymbolId → SymbolId)
    (hinj : Function.Injective σ) (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).substSymbols σ = (Ω.substSymbols σ).expandFn (σ s) b := by
  cases Ω
  simp [Env.expandFn, Env.substSymbols, List.map_map, Function.comp_def,
    Value.substSymbols_expand σ hinj]

/-- Realize every requested external name. Names already visible retain their
    existing preimage; every other requested name gets a distinct fresh
    internal preimage outside U. -/
theorem SymbolId.finite_namespace {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {U V : Finset SymbolId} (hVU : V ⊆ U)
    (T : Finset SymbolId) :
    ∃ (σ' ι : SymbolId → SymbolId), Function.Injective σ' ∧
      (∀ u ∈ V, σ' u = σ u) ∧
      (∀ s ∈ T, σ' (ι s) = s) ∧
      (∀ s ∈ T, s ∉ V.image σ → ι s ∉ U) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨σ, (fun s => s), hinj, fun _ _ => rfl, by simp, by simp⟩
  | @insert s T hs ih =>
      obtain ⟨ρ, ι, hρ, hfix, hpre, hfresh⟩ := ih
      by_cases hvis : s ∈ V.image σ
      · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hvis
        let ι' : SymbolId → SymbolId := Function.update ι s u
        refine ⟨ρ, ι', hρ, hfix, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa [ι'] using (hfix u hu).trans he
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            simpa [ι', hxs] using hpre x hx
        · intro x hx hnv
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (hnv (Finset.mem_image.mpr ⟨u, hu, he⟩)).elim
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            simpa [ι', hxs] using hfresh x hx hnv
      · have hprotected : V ∪ T.image ι ⊆ U ∪ T.image ι :=
          Finset.union_subset_union hVU (Finset.Subset.refl _)
        have hsρ : s ∉ (V ∪ T.image ι).image ρ := by
          intro hm
          obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
          rcases Finset.mem_union.mp hu with hu | hu
          · exact hvis (Finset.mem_image.mpr ⟨u, hu, (hfix u hu).symm.trans he⟩)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            exact hs ((hpre x hx).symm.trans he ▸ hx)
        obtain ⟨t, ρ', ht, hi, he, hkeep⟩ :=
          SymbolId.fresh_namespace hρ hprotected hsρ
        let ι' : SymbolId → SymbolId := Function.update ι s t
        refine ⟨ρ', ι', hi, ?_, ?_, ?_⟩
        · intro u hu
          exact (hkeep u (Finset.mem_union_left _ hu)).trans (hfix u hu)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa [ι'] using he
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            have hkept := hkeep (ι x) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
            simpa [ι', hxs] using hkept.trans (hpre x hx)
        · intro x hx hnv
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa [ι'] using fun hu => ht (Finset.mem_union_left _ hu)
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            simpa [ι', hxs] using hfresh x hx hnv

end BC
end BorrowCheck

end
