module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Dropping the hidden shared loans of the empty lifetime

`Env.ReorgInvariant.finish` exits the lifetime-ending phase at the **permissive**
well-formedness mode: `ReorgEnd-SharedLoan` retargets a shared loan of a dead
lifetime to `∅` while preserving its visibility, so the phase necessarily
produces *hidden* shared loans at `∅` whose only enclosing justifier is itself
dead — a shape the strict mode rejects, and one that no further retargeting can
repair (`report-proof-z20` §3.2–§3.5).

This module computes the closing drop of hidden shared loans at `∅`.
The drop leaves CRL retained currents fixed: ordinary annotated subtyping
does not modify them, and local well-formedness checks them permissively
even when the enclosing value is checked strictly.

* Outside a fixed CRL current, `Subtype-SharedLoan-Dead-Left` drops a shared loan
  of a dead lifetime irrespective of its visibility, and `Lft-Empty-Dead`
  gives `Γ ⊢ dead(∅)`.
* It leaves `Ω.toBC` **unchanged**: `toBC`'s hidden-SL case erases a hidden
  shared loan outright, so the dropped node had no BC image at all
  (`Value.toBC_dropDeadHidden`).
* Outside the fixed payloads, it is exactly sufficient: `Env.AllValidLifetimes`
  forces every *remaining* hidden shared loan to carry `some a` with `a` live,
  hence not dead, hence its
  permissive-mode justification is already the live-justifier disjunct — which
  is the strict-mode one. The drop is precisely the difference between the two
  modes (`Value.WellFormed.dropDeadHidden`).

The five **BC-invisible payloads** — the value under a `.var` wrapper and the
values retained by `DMB`, `DSB`, `CMB` and `CRL` — are left untouched: `Value.toBC`
erases them and `Subtype` carries them *invariantly*
(`Subtype-DeadMutableBorrow`, `-DeadSharedBorrow`, `-CyclicMutableBorrow`,
`-CyclicReservedLoan`), so the closing subtype cannot modify them.
They are exactly the payloads
`Value.WellFormed` checks at the permissive mode in either mode, so leaving them
alone is not merely allowed but required. -/

mutual
/-- Erase every hidden shared loan of the empty lifetime, structurally.

    The recursion deliberately stops at the five BC-invisible payloads. -/
noncomputable def Value.dropDeadHidden : Value → Value
  | .lit q lv => .lit q lv
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts => .resLoan res ℓ a₀ α p c.dropDeadHidden vis b₀ β f ts
  | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f
  | .activatedResLoan α p c β f v ηs => .activatedResLoan α p c β f v.dropDeadHidden ηs
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.dropDeadHidden
  | .ghost v ηs => .ghost v.dropDeadHidden ηs
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts c => .cyclicResLoan vis ℓ Α_c b₀ β f ts c
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts
  | .var name v => .var name v
  | .tuple vs => .tuple (Values.dropDeadHidden vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p c => .mutBorrow ℓ α₀ α τ_p_0 τ_p c.dropDeadHidden
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs => .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c => .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.dropDeadHidden τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.dropDeadHidden
  | .shrLoan false _ none v => v.dropDeadHidden
  | .shrLoan false ℓ (some a) v => .shrLoan false ℓ (some a) v.dropDeadHidden
  | .shrLoan true ℓ α v => .shrLoan true ℓ α v.dropDeadHidden
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α τ₀ τ
  | .box v => .box v.dropDeadHidden
  | .adt T n? cons αs τs vs ηs => .adt T n? cons αs τs (Values.dropDeadHidden vs) ηs
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some v.dropDeadHidden) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.dropDeadHidden τ_i_0 τ

noncomputable def Values.dropDeadHidden : List Value → List Value
  | [] => []
  | v :: vs => v.dropDeadHidden :: Values.dropDeadHidden vs
end

/-- The pointwise environment-level drop: frames are left where they are. -/
noncomputable def Env.dropDeadHidden (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b v.dropDeadHidden
    | .frame => .frame⟩

@[simp] theorem Env.frames_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.frames = Ω.frames :=
  Env.frames_map _ (fun _ _ => ⟨_, _, rfl⟩) rfl Ω

@[simp] theorem Env.bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.bindings =
      Ω.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.dropDeadHidden] using ih
          | binding b v => simpa [Env.dropDeadHidden] using ih

@[simp] theorem Env.outFrames_bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.outFrames.bindings =
      Ω.outFrames.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.dropDeadHidden, Env.outFrames] using
                Env.bindings_dropDeadHidden ⟨rest⟩
          | binding b v => exact ih

@[simp] theorem Env.curFrame_bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.curFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.dropDeadHidden] using ih

@[simp] theorem Values.dropDeadHidden_length {vs : List Value} :
    (Values.dropDeadHidden vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [Values.dropDeadHidden, List.length_cons, ih]

theorem Values.dropDeadHidden_getElem {vs : List Value} {i : Nat}
    (hi : i < vs.length) :
    (Values.dropDeadHidden vs)[i]'(by simpa using hi) =
      vs[i].dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [Values.dropDeadHidden, List.getElem_cons_succ]
          exact ih (by simpa using hi)

theorem Values.dropDeadHidden_getElem? {vs : List Value} {i : Nat}
    {v : Value} (hget : vs[i]? = some v) :
    (Values.dropDeadHidden vs)[i]? = some v.dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons w vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simpa only [Values.dropDeadHidden, List.getElem?_cons_succ]
            using ih hget

theorem Values.dropDeadHidden_eq_map {vs : List Value} :
    Values.dropDeadHidden vs = vs.map Value.dropDeadHidden := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.dropDeadHidden, List.map_cons, ih]

/-! ### The BC image is unchanged -/

mutual
/-- **The drop leaves the BC view alone.** Every erased node is a *hidden*
    shared loan, which `toBC`'s hidden-SL case erases anyway, and every other
    clause is a congruence for `Value.toBC`. -/
theorem Value.toBC_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.toBC = v.toBC
  | .lit .. => rfl
  | .fnPtr .. => rfl
  | .resLoan res _ _ _ _ c vis _ _ _ _ => by
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.dropDeadHidden, Value.toBC]
          | true => simp only [Value.dropDeadHidden, Value.toBC]
      | true => simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden c]
  | .resBorrow .. => rfl
  | .activatedResLoan .. | .activatedResBorrow .. => by simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicResLoan vis .. => by
      cases vis with
      | false | true => simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicResBorrow .. => rfl
  | .var _ _ => rfl
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Values.dropDeadHidden_eq_map, List.map_map]
      exact congrArg BC.Value.tuple (Values.toBC_dropDeadHidden vs)
  | .mutLoan _ _ _ _ _ _ => rfl
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden c]
  | .deadMutBorrow _ _ _ _ _ ηs => rfl
  | .cyclicMutLoan _ _ _ _ _ _ => rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => rfl
  | .virtualMutLoan _ _ _ _ _ => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .fakeMutLoan _ v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan false _ none v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan false _ (some _) v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan true _ _ v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrBorrow _ _ _ _ _ => rfl
  | .deadShrBorrow _ _ _ => rfl
  | .box v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .adt T n cons αs τs vs ηs => by
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.dropDeadHidden, Value.toBC]
          | some lfts => simp only [Value.dropDeadHidden, Value.toBC]
      | true =>
          simp only [Value.dropDeadHidden, Value.toBC,
            Values.dropDeadHidden_eq_map, List.map_map]
          exact congrArg (BC.Value.cons T n τs)
            (Values.toBC_dropDeadHidden vs)
  | .bot none _ => rfl
  | .bot (some _) _ => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .ifThenElse s b v τ_i_0 τ => by
      simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden v]
  | .ghost v _ => by
      simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden v]

theorem Values.toBC_dropDeadHidden :
    ∀ vs : List Value,
      vs.map (fun v => v.dropDeadHidden.toBC) = vs.map Value.toBC
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Value.toBC_dropDeadHidden v,
        Values.toBC_dropDeadHidden vs]
end

theorem Env.toBC_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.toBC = Ω.toBC := by
  unfold Env.toBC bindingsToBC
  rw [Env.curFrame_bindings_dropDeadHidden]
  refine congrArg BC.Env.mk ?_
  simp only [List.filterMap_map]
  refine List.filterMap_congr ?_
  intro p _
  cases hb : p.1 with
  | anon => simp [hb]
  | named x => simp [hb, Value.toBC_dropDeadHidden p.2]

/-- Dropping hidden empty-lifetime loans preserves the total functional image. -/
theorem ToBC.dropDeadHidden {v : Value} {τ : BC.Value} (h : v.toBC = τ) :
    v.dropDeadHidden.toBC = τ :=
  (Value.toBC_dropDeadHidden v).trans h

/-! ### Hidden lifetimes -/

mutual
/-- The drop keeps the hidden lifetimes: an erased hidden shared loan has the
    hidden lifetimes of its content. -/
theorem Value.hiddenAdt_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.hiddenAdt = v.hiddenAdt
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .cyclicResLoan ..
  | .var _ _ | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .shrBorrow .. | .deadShrBorrow .. | .bot none _ => by
      simp only [Value.dropDeadHidden]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c _
  | .activatedResBorrow _ _ _ _ c | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _
  | .fakeMutLoan _ c | .shrLoan false _ (some _) c | .shrLoan true _ _ c | .box c
  | .bot (some c) _ | .ifThenElse _ _ c _ _ | .ghost c _ => by
      simp only [Value.dropDeadHidden, Value.hiddenAdt]
      exact Value.hiddenAdt_dropDeadHidden c
  | .shrLoan false _ none c => by
      simp only [Value.dropDeadHidden, Value.hiddenAdt]
      exact Value.hiddenAdt_dropDeadHidden c
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.hiddenAdt]
      exact Values.hiddenAdt_dropDeadHidden vs ∅
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Value.hiddenAdt]
      rw [Values.hiddenAdt_dropDeadHidden vs ∅]

/-- `Value.hiddenAdt_dropDeadHidden`, folded over a list of values. -/
theorem Values.hiddenAdt_dropDeadHidden :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (Values.dropDeadHidden vs).foldl (fun acc v => acc ∪ v.hiddenAdt) acc =
        vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.dropDeadHidden, List.foldl_cons]
      rw [Value.hiddenAdt_dropDeadHidden v]
      exact Values.hiddenAdt_dropDeadHidden vs _
end

mutual
/-- The drop keeps the retained lists. -/
theorem Value.retained_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.retained = v.retained
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .cyclicResLoan ..
  | .var _ _ | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .shrBorrow .. | .deadShrBorrow .. | .bot none _ => by
      simp only [Value.dropDeadHidden]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c _
  | .activatedResBorrow _ _ _ _ c | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _
  | .fakeMutLoan _ c | .shrLoan false _ (some _) c | .shrLoan true _ _ c | .box c
  | .bot (some c) _ | .ifThenElse _ _ c _ _ | .ghost c _ => by
      simp only [Value.dropDeadHidden, Value.retained]
      rw [Value.retained_dropDeadHidden c]
  | .shrLoan false _ none c => by
      simp only [Value.dropDeadHidden, Value.retained]
      exact Value.retained_dropDeadHidden c
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.retained]
      exact Values.retained_dropDeadHidden vs 0
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Value.retained]
      exact Values.retained_dropDeadHidden vs 0

/-- `Value.retained_dropDeadHidden`, folded over a list of values. -/
theorem Values.retained_dropDeadHidden :
    ∀ (vs : List Value) (acc : Multiset Lifetime),
      (Values.dropDeadHidden vs).foldl (fun acc v => acc + v.retained) acc =
        vs.foldl (fun acc v => acc + v.retained) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.dropDeadHidden, List.foldl_cons]
      rw [Value.retained_dropDeadHidden v]
      exact Values.retained_dropDeadHidden vs _
end

/-- The drop keeps the hidden lifetimes (ADT hidden lists and retained lists). -/
theorem Value.hiddenOf_dropDeadHidden (v : Value) : v.dropDeadHidden.hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, Value.hiddenAdt_dropDeadHidden, Value.retained_dropDeadHidden]

/-! ### Typing and compatibility transport -/

theorem CompatType.dropDeadHidden {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : CompatType D v.dropDeadHidden τ := by
  simpa only [CompatType, Value.toBC_dropDeadHidden] using h

/-! ### Lifetime validity -/

mutual
theorem Value.AllValidLifetimes.dropDeadHidden {Γ : LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.dropDeadHidden.AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c _, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, h => h
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrLoan false _ none w, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h.2
  | .shrLoan false _ (some _) w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .adt _ _ _ αs _ vs _, h => by
      cases αs with
      | none => exact ⟨Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1,
            Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.2.2.1, h.2.2.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .ifThenElse s b v τ_i_0 τ, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1, h.2⟩
  | .ghost w _, h => Value.AllValidLifetimes.dropDeadHidden (v := w) h

theorem Values.AllValidLifetimes.dropDeadHidden {Γ : LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.dropDeadHidden (vs := vs) h.2⟩
end

mutual
/-- The drop keeps the lifetimes of the erased view valid: it only removes
    hidden loans, whose lifetimes the erasure ignores anyway. -/
theorem Value.AllValidLifetimes.erase_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ →
      v.dropDeadHidden.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c _, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, h => h
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrLoan false _ none w, h =>
      Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2
  | .shrLoan false _ (some _) w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h
  | .adt _ _ _ αs _ vs _, h => by
      cases αs with
      | none =>
          exact ⟨Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1,
            Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.2.2.1, h.2.2.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h
  | .ifThenElse s b v τ_i_0 τ, h =>
      ⟨Value.AllValidLifetimes.erase_dropDeadHidden (v := v) h.1, h.2⟩
  | .ghost w _, h => Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h

theorem Values.AllValidLifetimes.erase_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value},
      Values.AllValidLifetimes Γ
        (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)) →
      Values.AllValidLifetimes Γ
        (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes (Values.dropDeadHidden vs)))
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.erase_dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.erase_dropDeadHidden (vs := vs) h.2⟩
end

theorem Env.AllValidLifetimes.dropDeadHidden {Γ : LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ Ω.dropDeadHidden := by
  intro p hp
  simp only [Env.bindings_dropDeadHidden, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact Value.AllValidLifetimes.dropDeadHidden (h q hq)

/-! ### Forgettability -/

mutual
/-- **Forgettability survives the drop.** Every clause is a congruence except
    `Forgettable-SharedLoan`, which puts no side condition on a *hidden* loan, so
    forgetting the erased node is exactly forgetting its content.

    `Forgettable` sits in a mutual block with `Subtype`, so `induction` is not
    available: the transport descends the *value* and inverts the derivation at
    each node. -/
theorem ForgettableU.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} :
    ∀ (v : Value) {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool},
      ForgettableU D Δ Γ μ Α Y U inside v →
      ForgettableU D Δ Γ μ Α Y U inside v.dropDeadHidden
  | .lit .., _, _, _, _, h => h
  | .fnPtr .., _, _, _, _, h => h
  | .resBorrow .., _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, Y, U, inside, h => by
      cases h with
      | resLoan hv hY hcs ht hnf hc hf =>
          cases hv
          exact .resLoan rfl hY hcs
            (by simpa only [Value.toBC_dropDeadHidden] using ht)
            (by simpa only [Value.toBC_dropDeadHidden] using hnf)
            (ForgettableU.dropDeadHidden c hc) hf
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan _ _ _ _ _ c _, Α, Y, U, inside, h => by
      cases h with
      | activatedResLoan hv hnf hloan hc =>
          cases hv
          exact .activatedResLoan rfl hnf hloan (ForgettableU.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .ghost c _, Α, Y, U, inside, h => by
      cases h with
      | ghost hv hc =>
          cases hv
          exact .ghost rfl (ForgettableU.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow _ _ _ _ c, Α, Y, U, inside, h => by
      cases h with
      | activatedResBorrow hv hf hc =>
          cases hv
          exact .activatedResBorrow rfl hf (ForgettableU.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .cyclicResLoan .., Α, Y, U, inside, h => by
      cases h with
      | cyclicResLoan hv hf => cases hv; exact .cyclicResLoan rfl hf
      | _ => simp only [reduceCtorEq] at *
  | .var _ _, _, _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, h => h
  | .deadMutBorrow .., _, _, _, _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, h => h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _ => .shrBorrow rfl
  | .deadShrBorrow _ _ _, _, _, _, _, _ => .deadShrBorrow rfl
  | .bot none _, _, _, _, _, h => h
  | .bot (some _) _, _, _, _, _, _ => .bot rfl
  | .tuple vs, Α, Y, U, inside, h => by
      cases h with
      | tuple hv hlenY hsumY hfund hlenU hsumU hUs hall =>
          cases hv
          exact .tuple (vs := Values.dropDeadHidden vs) rfl
            (by rw [hlenY]; simp) hsumY
            (fun k hk hk' => by
              have hk₀ : k < vs.length := by simpa using hk
              rw [Values.dropDeadHidden_getElem hk₀, Value.hiddenOf_dropDeadHidden]
              exact hfund k hk₀ hk')
            (by rw [hlenU]; simp) hsumU hUs
            (Forgettables.dropDeadHidden
              (G := fun _ => Γ)
              vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .mutBorrow _ _ _ _ _ c, Α, Y, U, inside, h => by
      cases h with
      | mutBorrow hv hY hcs hsub hnf hinner =>
          cases hv
          exact .mutBorrow rfl hY hcs
            (by simpa only [Value.toBC_dropDeadHidden] using hsub)
            (by simpa only [Value.toBC_dropDeadHidden] using hnf)
            (ForgettableU.dropDeadHidden c hinner)
      | _ => simp only [reduceCtorEq] at *
  | .virtualMutLoan _ _ w _ _, Α, Y, U, inside, h => by
      cases h with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          exact .virtualMutLoan rfl hbc (ForgettableU.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Α, Y, U, inside, h => by
      cases h with
      | fakeMutLoan hv hguard hinner =>
          cases hv
          exact .fakeMutLoan rfl hguard (ForgettableU.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Α, Y, U, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          simpa only [Value.dropDeadHidden]
            using ForgettableU.dropDeadHidden w (hinner.of_shrLoan_alpha (fun h => nomatch h))
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ (some _) w, Α, Y, U, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (ForgettableU.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Α, Y, U, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (ForgettableU.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .box w, Α, Y, U, inside, h => by
      cases h with
      | box hv hinner =>
          cases hv
          exact .box rfl (ForgettableU.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs _, Α, Y, U, inside, h => by
      cases h with
      | adt hv hd hlenα hlenτ hm hlenvs hcons hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs
          hall =>
          cases hv
          exact .adt (vs := Values.dropDeadHidden vs) rfl hd hlenα hlenτ hm
            (by simpa using hlenvs) hcons hnil hγ hγcs hΓ' (by rw [hlenY]; simp) (by rw [hlenU]; simp)
            (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, fun k hk hk' => by
              have hk₀ : k < vs.length := by simpa using hk
              rw [Values.dropDeadHidden_getElem hk₀, Value.hiddenOf_dropDeadHidden]
              exact (hconsY hc).2.2 k hk₀ hk'⟩)
            (fun hc k hk hk' => by
              have hk₀ : k < vs.length := by simpa using hk
              rw [hnconsY hc k hk₀ hk', Values.dropDeadHidden_getElem hk₀,
                Value.hiddenOf_dropDeadHidden]) hUs
            (Forgettables.dropDeadHidden
              (G := fun i => _ ) vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b v τ_i_0 τ, Α, Y, U, inside, h => by
      cases h with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl (ForgettableU.dropDeadHidden v hc) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | box hv | adt hv | bot hv | fnPtr hv | ghost hv => cases hv

/-- The budget HasType-Exact needs after dropping the dead hidden shared loans is at most the
    one of the value: removing a hidden shared loan may expose the list held by its content. -/
theorem Value.dropDeadHidden_exactBudget (v : Value) :
    v.dropDeadHidden.hiddenOf - (v.dropDeadHidden.own : Multiset Lifetime) ≤
      v.hiddenOf - (v.own : Multiset Lifetime) := by
  rw [Value.hiddenOf_dropDeadHidden]
  cases v with
  | shrLoan vis ℓ α w =>
    cases vis with
    | false =>
      cases α with
      | none =>
        have h0 : ((Value.shrLoan false ℓ none w).own : Multiset Lifetime) = 0 := rfl
        rw [h0, tsub_zero]
        exact Multiset.sub_le_self _ _
      | some a => simp only [Value.dropDeadHidden, Value.own, le_refl]
    | true => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | adt T n cons αs τs vs ηs =>
    cases cons with
    | false => simp only [Value.dropDeadHidden, Value.own, le_refl]
    | true => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | bot w τ =>
    cases w with
    | none => simp only [Value.dropDeadHidden, Value.own, le_refl]
    | some w => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | lit => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | var => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | tuple => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | mutLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | mutBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | deadMutBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | cyclicMutLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | cyclicMutBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | virtualMutLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | fakeMutLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | shrBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | deadShrBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | resBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | activatedResBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | cyclicResBorrow => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | resLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | activatedResLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | ghost => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | cyclicResLoan => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | box => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | fnPtr => simp only [Value.dropDeadHidden, Value.own, le_refl]
  | ifThenElse => simp only [Value.dropDeadHidden, Value.own, le_refl]

/-- Dropping the dead hidden shared loans keeps the list held by a dead mutable borrow or an
    activated reserved loan. -/
private theorem Value.Bindable.dropDeadHidden {v : Value} {ηs : List Lifetime}
    (h : v.Bindable ηs) : v.dropDeadHidden.Bindable ηs := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    exact .deadMutBorrow (by simp only [Value.dropDeadHidden]; rfl)
  | activatedResLoan hv =>
    subst hv
    exact .activatedResLoan (by simp only [Value.dropDeadHidden]; rfl)

/-- **Dropping the dead hidden shared loans keeps the positional typings**: a dropped
    `SL(false, ℓ, ∅, w)` is HasType-SharedLoan-Hidden, whose premise types `w`; every other node
    keeps its structure, BC image, hidden lifetimes and list `own(·)`. -/
theorem HasTypeY.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) : HasTypeY D Δ Γ Α Y U v.dropDeadHidden τ := by
  induction h with
  | @exact Γ _ Y _ v _ htgt hY hnf =>
    refine .exact (by rw [htgt, Value.toBC_dropDeadHidden])
      ((Value.dropDeadHidden_exactBudget v).trans hY)
      (by rw [Value.toBC_dropDeadHidden]; exact hnf)
  | tail _ hch hY hU hU₁ hbind hcons hnfτ ih =>
    refine .tail ih hch hY hU hU₁ (fun hne => ?_) hcons hnfτ
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, hb.dropDeadHidden, hle⟩
  | @tuple Γ _ Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    subst hsrc
    refine .tuple (vs := vs.map Value.dropDeadHidden)
      (by simp only [Value.dropDeadHidden, Values.dropDeadHidden_eq_map]) htgt
      (by simpa using hlen) (by simpa using hlenY) hsum (fun i hi hi' => ?_)
      (by simpa using hlenU) hsumU hUs (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.hiddenOf_dropDeadHidden] using hfund i (by simpa using hi) hi'
    · simpa using ih i (by simpa using hi) hi' hi'' hi'''
  | @cons Γ _ Y U _ _ T n αs τs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      _ ih =>
    subst hsrc
    have hdd : (Value.adt T n true αs τs υs ηs).dropDeadHidden =
        .adt T n true αs τs (υs.map Value.dropDeadHidden) ηs := by
      simp only [Value.dropDeadHidden, Values.dropDeadHidden_eq_map]
    refine .cons hdd htgt
      (by simpa using hlen) (by simpa using hlenY) hsum (fun i hi hi' => ?_)
      (by simpa using hlenU) hsumU hUs (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.hiddenOf_dropDeadHidden] using hfund i (by simpa using hi) hi'
    · simpa using ih i (by simpa using hi) hi' hi'' hi'''
  | @fold Γ _ Y U _ _ T T_d n αs αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund hlenU hsumU hUs hdisjU _ ih =>
    subst hsrc
    have hdd : (Value.adt T n true αs τs υs ηs).dropDeadHidden =
        .adt T n true αs τs (υs.map Value.dropDeadHidden) ηs := by
      simp only [Value.dropDeadHidden, Values.dropDeadHidden_eq_map]
    refine .fold hdd htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ
      (by simpa using hlen) (by simpa using hlenY) hsum (fun i hi hi' => ?_)
      (by simpa using hlenU) hsumU hUs hdisjU (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.hiddenOf_dropDeadHidden] using hfund i (by simpa using hi) hi'
    · simpa using ih i (by simpa using hi) hi' hi'' hi'''
  | @cyclicMutBorrow _ _ _ _ _ _ _ ℓ Α_c α _ τ_p_0 τ_p τ_c_0 τ_c _ _ v_c hsrc htgt hge hnf hp hnfp
      hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hcont _ =>
    subst hsrc
    have hdd : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).dropDeadHidden =
        .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c := by
      simp only [Value.dropDeadHidden]
    exact .cyclicMutBorrow hdd htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hcont
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj _ ih =>
    subst hsrc
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj ih
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    subst hsrc
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj ih
  | @shrLoanHidden Γ _ Y _ _ v _ ℓ α hsrc _ ih =>
    subst hsrc
    cases α with
    | none => simpa only [Value.dropDeadHidden] using ih
    | some a => exact .shrLoanHidden rfl ih
  | ghost hsrc _ ih =>
    subst hsrc
    exact .ghost rfl ih
  | box hsrc htgt _ ih =>
    subst hsrc
    exact .box rfl htgt ih
  | @bot _ _ _ _ _ v _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnfv =>
    refine .bot htgt hY (by rw [Value.hiddenOf_dropDeadHidden]; exact hYh) hc
      (by rw [Value.toBC_dropDeadHidden]; exact hch) hxf hcompat ?_
      (CompatType.dropDeadHidden hct) (by rw [Value.toBC_dropDeadHidden]; exact hnfv)
    show ForgettableU D Δ _ none _ v.dropDeadHidden.hiddenOf v.dropDeadHidden.hiddenOf false
      v.dropDeadHidden
    rw [Value.hiddenOf_dropDeadHidden]
    exact ForgettableU.dropDeadHidden v hf
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    subst hsrc
    exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj hnf ih
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    subst hsrc
    exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj hnf ih

theorem HasType.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v.dropDeadHidden τ := by
  unfold HasType
  rw [Value.hiddenOf_dropDeadHidden]
  exact HasTypeY.dropDeadHidden h

/-- The list companion of `Forgettable.dropDeadHidden`. -/
theorem Forgettables.dropDeadHidden {Δ : TyVarCtx} {G : Nat → BC.ExtLftCtx}
    {μ : Option Lifetime} :
    ∀ (vs : List Value) {Α : BC.LftSet} {Ys Us : List (Multiset Lifetime)} {inside : Bool},
      (∀ i (hi : i < vs.length) (hi' : i < Ys.length) (hi'' : i < Us.length),
        ForgettableU D Δ (G i) μ Α Ys[i] Us[i] inside vs[i]) →
      ∀ i (hi : i < (Values.dropDeadHidden vs).length) (hi' : i < Ys.length)
        (hi'' : i < Us.length),
        ForgettableU D Δ (G i) μ Α Ys[i] Us[i] inside (Values.dropDeadHidden vs)[i]
  | [], _, _, _, _, _, i, hi, _, _ => absurd hi (by simp [Values.dropDeadHidden])
  | _ :: _, _, [], _, _, _, _, _, hi', _ => absurd hi' (by simp)
  | _ :: _, _, _ :: _, [], _, _, _, _, _, hi'' => absurd hi'' (by simp)
  | v :: vs, Α, _ :: Ys, _ :: Us, inside, hall, 0, _, _, _ =>
      ForgettableU.dropDeadHidden v (hall 0 (by simp) (by simp) (by simp))
  | v :: vs, Α, _ :: Ys, _ :: Us, inside, hall, (i + 1), hi, hi', hi'' =>
      Forgettables.dropDeadHidden (G := fun j => G (j + 1)) vs (Ys := Ys) (Us := Us)
        (fun j hj hj' hj'' => hall (j + 1) (by simpa using hj) (by simpa using hj')
          (by simpa using hj'')) i
        (by simpa using hi) (by simpa using hi') (by simpa using hi'')
end

/-- `ForgettableU.dropDeadHidden` at `U = Y`. -/
theorem Forgettable.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    (v : Value) {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    (h : Forgettable D Δ Γ μ Α Y inside v) :
    Forgettable D Δ Γ μ Α Y inside v.dropDeadHidden :=
  ForgettableU.dropDeadHidden v h

/-! ### Well-formedness: the permissive mode becomes the strict one -/

/-- A function pointer that is permissively well formed, and whose lifetimes are
    valid, is strictly well formed: the conditions (*) of the permissive mode are
    stated for the instantiation whose dead lifetimes are replaced by `∅`, which
    is the instantiation itself when its lifetimes are valid. -/
theorem Value.WellFormed.fnPtr_strict_of_permissive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {f : String} {τs : List BC.Value}
    {τ_fn τ_fn_0 : BC.Value}
    (hall : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α false :=
  h.fnPtr_toStrict hD hall

mutual
/-- **The drop is exactly the difference between the two well-formedness
    modes.**

    `allowDead` reaches `Value.WellFormed` only through the hidden shared-loan
    clause, whose permissive disjunct is `Γ ⊢ dead(α?)`. `Env.AllValidLifetimes`
    forces every hidden shared loan that the drop *keeps* to carry `some a` with
    `a` live, so that disjunct is unavailable there and the justification is
    already the strict one; every loan for which it is available carries `∅` and
    is erased.

    The five BC-invisible payloads are checked at the permissive mode in either
    mode, so leaving them untouched is exactly right. -/
theorem Value.WellFormed.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    :
    ∀ (v : Value) {Α : BC.LftSet},
      v.AllValidLifetimes Γ →
      v.WellFormed D Δ Γ Α true →
      v.dropDeadHidden.WellFormed D Δ Γ Α false
  | .lit .., _, _, h => h
  | .fnPtr .., _, hall, h => Value.WellFormed.fnPtr_strict_of_permissive hD hall h
  | .resBorrow .., _, _, h => h
  | .cyclicResBorrow .., _, hall, h => ⟨h.1, CyclicCover.of_live h.2.1 hall.2.2.1, h.2.2⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, hall, h => by
      refine ⟨h.1, h.2.1, h.2.2.1,
        Value.WellFormed.dropDeadHidden hD c hall.2.2.2.2.1 h.2.2.2.1,
        CompatType.dropDeadHidden h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        ?_, h.2.2.2.2.2.2.2.2⟩
      intro hv
      obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 hv
      exact ⟨hd, HasType.dropDeadHidden ht, (Forgettable.dropDeadHidden c hf).of_hiddenOf_eq
        (Value.hiddenOf_dropDeadHidden c)⟩
  | .activatedResLoan _ _ _ _ _ c _, Α, hall, h =>
      ⟨h.1, h.2.1, Value.WellFormed.dropDeadHidden hD c hall.2.2.1 h.2.2.1,
        HasType.dropDeadHidden h.2.2.2⟩
  | .activatedResBorrow _ _ _ _ c, Α, hall, h =>
      ⟨h.1, Value.WellFormed.dropDeadHidden hD c hall.2.2.1 h.2.1, HasType.dropDeadHidden h.2.2⟩
  | .cyclicResLoan .., _, _, h => h
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ _ _ _, _, _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, _, hall, h => ⟨h.1, CyclicCover.of_live h.2.1 hall.2.1, h.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _, _, _, h => h
  | .deadShrBorrow _ _ _, _, _, h => h
  | .bot none _, _, _, h => h
  | .tuple vs, Α, hall, h =>
      Values.WellFormed.dropDeadHidden hD vs hall h
  | .mutBorrow _ _ _ _ _ c, Α, hall, h =>
      ⟨h.1, CompatType.dropDeadHidden h.2.1, h.2.2.1,
        Value.WellFormed.dropDeadHidden hD c hall.2.2.2.2 h.2.2.2.1,
        h.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD w hall.2.2.1 h.1,
        h.2.1, HasType.dropDeadHidden h.2.2.1, h.2.2.2.1,
        (Forgettable.dropDeadHidden w h.2.2.2.2.1).of_hiddenOf_eq
          (Value.hiddenOf_dropDeadHidden w), h.2.2.2.2.2⟩
  | .fakeMutLoan _ w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall.2 h
  | .box w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall h
  | .bot (some w) _, Α, hall, h =>
      ⟨(Forgettable.dropDeadHidden w h.1).of_hiddenOf_eq (Value.hiddenOf_dropDeadHidden w),
        CompatType.dropDeadHidden h.2.1,
        Value.WellFormed.dropDeadHidden hD w hall h.2.2.1, h.2.2.2⟩
  | .shrLoan false _ none w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall.2 h.2
  | .shrLoan false _ (some a) w, Α, hall, h => by
      refine ⟨fun _ => ?_,
        Value.WellFormed.dropDeadHidden hD w hall.2 h.2⟩
      rcases h.1 rfl with ⟨_, hdead⟩ | hjust
      · exact absurd hall.1 hdead.not_live
      · exact Or.inr hjust
  | .shrLoan true _ _ w, Α, hall, h =>
      ⟨by simp, Value.WellFormed.dropDeadHidden hD w hall.2 h.2⟩
  | .adt _ _ _ αs _ vs _, _Α, hall, h => by
      obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hlt, hηs, hfields⟩ := h.1
      have hfieldsLive : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact hall.1
        | some lfts => exact hall.2.2.1
      refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hlt, hηs, ?_⟩,
        Values.WellFormed.dropDeadHidden hD vs hfieldsLive h.2.1, h.2.2⟩
      dsimp only
      intro τf hτf
      obtain ⟨hlen, hcompat, htyped⟩ := hfields τf hτf
      refine ⟨by simpa using hlen, fun k hk hk' => ?_, fun hcons => ?_⟩
      · have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact CompatType.dropDeadHidden (hcompat k hk₀ hk')
      · obtain ⟨hsome, hlenη, htyped⟩ := htyped hcons
        refine ⟨hsome, hlenη, fun k hk hk' => ?_⟩
        have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact HasType.dropDeadHidden (htyped k hk₀ hk')
  | .ifThenElse s b v τ_i_0 τ, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD v hall.1 h.1, h.2.1, CompatType.dropDeadHidden h.2.2.1,
        h.2.2.2⟩
  | .ghost w _, Α, hall, h => Value.WellFormed.dropDeadHidden hD w hall h

/-- The list companion of `Value.WellFormed.dropDeadHidden`. -/
theorem Values.WellFormed.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.AllValidLifetimes Γ vs →
      Values.WellFormed D Δ Γ Α vs true →
      Values.WellFormed D Δ Γ Α (Values.dropDeadHidden vs) false
  | [], _, _, _ => trivial
  | v :: vs, _, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD v hall.1 h.1,
        Values.WellFormed.dropDeadHidden hD vs hall.2 h.2⟩
end

/-! ### The subtyping derivation -/

mutual
/-- The one-step subtype certificate. Each erased node is discharged by
    `Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`; every other node is the
    congruence rule for its own shape, and the five BC-invisible payloads are
    reached by `Subtype-Refl`.

    The guard of `Subtype-SharedLoan` — `vis' = false → dead(β?) ∨ ∃ γ ∈ Α,
    β? ≤ γ` — is the permissive well-formedness clause with its liveness
    requirement forgotten. -/
theorem Subtype.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {Λ : Finset LoanId},
      v.WellFormed D Δ Γ Α true →
      Subtype D Δ (.ext Γ) Α Λ v v.dropDeadHidden
  | .lit .., _, _, _ => .refl rfl
  | .fnPtr .., _, _, _ => .refl rfl
  | .resBorrow .., _, _, _ | .cyclicResBorrow .., _, _, _ => .refl rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, Λ, h =>
      .resLoan rfl rfl (.refl rfl) (.refl rfl) (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)
        (Subtype.dropDeadHidden c h.2.2.2.1) ⟨[], by simp⟩ h.2.2.2.2.2.2.1
        (fun hv => (h.2.2.2.2.2.2.2.1 hv).1)
        (fun hv => (Forgettable.dropDeadHidden c (h.2.2.2.2.2.2.2.1 hv).2.2).of_hiddenOf_eq
          (Value.hiddenOf_dropDeadHidden c))
        (fun hv => HasType.dropDeadHidden (h.2.2.2.2.2.2.2.1 hv).2.1)
        h.2.2.2.2.2.2.2.2.1
  | .activatedResLoan _ _ _ _ _ c _, Α, Λ, h =>
      .activatedResLoan rfl rfl (Chain.refl _) h.1
        (Subtype.dropDeadHidden c h.2.2.1) (HasType.dropDeadHidden h.2.2.2)
  | .activatedResBorrow _ _ _ _ c, Α, Λ, h =>
      .activatedResBorrow rfl rfl (BC.ExtSubtype.refl_ext _)
        (Subtype.dropDeadHidden c h.2.1) (HasType.dropDeadHidden h.2.2)
  | .cyclicResLoan .., _, _, _ => .refl rfl
  | .ghost w _, Α, Λ, h => .ghost rfl rfl (Subtype.dropDeadHidden w h)
  | .var _ _, _, _, _ => .refl rfl
  | .mutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .deadMutBorrow .., _, _, _ => .refl rfl
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _ => .refl rfl
  | .shrBorrow _ _ _ _ _, _, _, _ => .refl rfl
  | .deadShrBorrow _ _ _, _, _, _ => .refl rfl
  | .bot none _, _, _, _ => .refl rfl
  | .mutBorrow _ _ _ _ _ c, Α, Λ, h =>
      .mutBorrow rfl rfl (.refl rfl) (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)
        (Subtype.dropDeadHidden c h.2.2.2.1)
  | .fakeMutLoan _ w, Α, Λ, h =>
      .fakeMutLoan rfl rfl (.refl rfl) (Subtype.dropDeadHidden w h)
  | .box w, Α, Λ, h =>
      .box rfl rfl (Subtype.dropDeadHidden w h)
  | .shrLoan false _ none w, Α, Λ, h =>
      .shrLoanDeadLeft rfl .empty (Subtype.dropDeadHidden w h.2)
  | .shrLoan false _ (some a) w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl rfl) (fun h => nomatch h)
        (fun _ => Or.inl ⟨rfl, rfl⟩)
        (Subtype.dropDeadHidden w h.2)
  | .shrLoan true _ _ w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl rfl) (fun _ => Or.inl rfl) (by simp)
        (Subtype.dropDeadHidden w h.2)
  | .bot (some w) _, Α, Λ, h =>
      .botBotValue rfl rfl (.refl rfl) (Subtype.dropDeadHidden w h.2.2.1)
        ((Forgettable.dropDeadHidden w h.1).of_hiddenOf_eq (Value.hiddenOf_dropDeadHidden w))
        (CompatType.dropDeadHidden h.2.1)
  | .virtualMutLoan a₀ _ w _ _, Α, Λ, h => by
      exact .virtualMutLoan rfl rfl (.refl rfl) (List.prefix_rfl)
        (Subtype.dropDeadHidden w h.1) h.2.2.2.1
        (HasType.kill_ctx (Γ₀ := Γ.toLftCtx) (α := some a₀) (HasType.dropDeadHidden h.2.2.1))
        ((Forgettable.dropDeadHidden w h.2.2.2.2.1).of_hiddenOf_eq
          (Value.hiddenOf_dropDeadHidden w))
  | .tuple vs, Α, Λ, h => by
      refine .tuple (vs' := Values.dropDeadHidden vs) rfl rfl
        (by simp) (fun i hi => ?_)
      rw [Values.dropDeadHidden_getElem hi]
      exact Subtypes.dropDeadHidden vs h i hi _
  | .adt T n cons αs τs vs ηs, Α, Λ, h => by
      obtain ⟨T_d, hd, hshape, hα, hτ, hlt, -, hfields⟩ := h.1
      refine .adt (vs' := Values.dropDeadHidden vs) rfl rfl hshape hshape
        rfl (fun _ _ => .refl rfl) ?_ (by simp) (fun k hk => ?_) (fun hcons => ?_)
      · intro lfts lfts' hleft hright
        have he := Option.some.inj (hleft.symm.trans hright)
        subst lfts'
        exact BC.ExtSubtype.refl_ext _
      · rw [Values.dropDeadHidden_getElem hk]
        exact Subtypes.dropDeadHidden vs h.2.1 k hk _
      · subst cons
        cases αs with
        | none => simp at hshape
        | some lfts =>
            simp only [Option.getD_some] at hfields
            have hlenη := ((hfields _ rfl).2.2 trivial).2.1
            refine ⟨T_d, lfts, rfl, hd, hα lfts rfl, hlt, hlenη, ?_, ?_⟩
            · -- TODO(exadt-w3): the folding branch of Subtype-Adt needs
              -- `{η⃗} ∩ ({α⃗'} ∪ ⋃_j lifetimes_nl(τ'_j)) = ∅` (6c6e320f) at this already folded value
              -- (same `α⃗'`, `τ⃗'`, `η⃗`); the well-formedness of folded ADT values does not state it (see
              -- `Value.strictify`). Missing: that disjointness in the well-formedness of folded ADT
              -- values (invariant change, owner decision).
              sorry
            intro τf hτf k hk hk'
            obtain ⟨_, _, htyped⟩ := hfields τf hτf
            have hk₀ : k < vs.length := by simpa using hk
            rw [Values.dropDeadHidden_getElem hk₀]
            exact HasType.dropDeadHidden ((htyped trivial).2.2 k hk₀ hk')
  | .ifThenElse s b v τ_i_0 τ, Α, Λ, h =>
      .ifThenElse rfl rfl (Subtype.dropDeadHidden v h.1) (BC.ExtSubtype.refl_ext _)

/-- The list companion of `Subtype.dropDeadHidden`. -/
theorem Subtypes.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.WellFormed D Δ Γ Α vs true →
      ∀ (i : Nat) (hi : i < vs.length) (Λ : Finset LoanId),
        Subtype D Δ (.ext Γ) Α Λ vs[i] vs[i].dropDeadHidden
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | v :: vs, Α, h, 0, _, Λ => Subtype.dropDeadHidden v h.1
  | v :: vs, Α, h, (i + 1), hi, Λ =>
      Subtypes.dropDeadHidden vs h.2 i (by simpa using hi) Λ
end

/-! ### Reflecting reads back across the drop

The drop deletes `PathElem.loan` steps, so a read into the image has to be
traced back to a read into the source. The correspondence carries an
**unavoidable disjunction**: at the five BC-invisible payloads the drop is the
identity on the *whole* subtree, so the reached value is the source node itself
rather than its image. -/

theorem Values.dropDeadHidden_getElem?_inv {vs : List Value} {i : Nat}
    {u : Value} (hget : (Values.dropDeadHidden vs)[i]? = some u) :
    ∃ w : Value, vs[i]? = some w ∧ u = w.dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp [Values.dropDeadHidden] at hget
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [Values.dropDeadHidden, List.getElem?_cons_zero,
            Option.some.injEq] at hget
          exact ⟨v, rfl, hget.symm⟩
      | succ i =>
          simp only [Values.dropDeadHidden, List.getElem?_cons_succ] at hget
          obtain ⟨w, hw, hu⟩ := ih hget
          exact ⟨w, by simpa using hw, hu⟩

mutual
/-- Every read into the dropped value comes from a read into the source. -/
theorem Read.dropDeadHidden_reflect :
    ∀ (v : Value) {Q : PathElems} {u : Value},
      Read v.dropDeadHidden Q u →
      ∃ (Q' : PathElems) (u' : Value),
        Read v Q' u' ∧ (u = u'.dropDeadHidden ∨ u = u')
  | .lit .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .fnPtr .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .resBorrow .., Q, u, h | .cyclicResBorrow .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | resLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .resLoan rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan _ _ _ _ _ c _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | activatedResLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResLoan rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | activatedResBorrow hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResBorrow rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .ghost c _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | ghost hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .ghost rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .cyclicResLoan .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .var _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadMutBorrow _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .shrBorrow _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadShrBorrow _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .bot none _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutBorrow _ _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | derefMutBorrow hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect c hinner
          exact ⟨.deref :: Q', u', .derefMutBorrow rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .virtualMutLoan _ _ w _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | virtualMutLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .virtualMutLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fakeMutLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .fakeMutLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .box w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | derefBox hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.deref :: Q', u', .derefBox rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .bot (some w) _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | bot hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.bot :: Q', u', .bot rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Q, u, h => by
      obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w h
      exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
  | .shrLoan false _ (some _) w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | shrLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | shrLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .tuple vs, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldTuple hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldTuple rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldAdt hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldAdt rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b v τ_i_0 τ, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | ifThenElse hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect v hi
          exact ⟨.ifThenElse :: Q', u', .ifThenElse rfl rfl hr, hd⟩
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv | ghost hv => cases hv

/-- The list companion of `Read.dropDeadHidden_reflect`. -/
theorem Reads.dropDeadHidden_reflect :
    ∀ (vs : List Value) {i : Nat} {w : Value}, vs[i]? = some w →
      ∀ {Q : PathElems} {u : Value},
        Read w.dropDeadHidden Q u →
        ∃ (Q' : PathElems) (u' : Value),
          Read w Q' u' ∧ (u = u'.dropDeadHidden ∨ u = u')
  | [], i, w, hget, _, _, _ => absurd hget (by simp)
  | v :: vs, 0, w, hget, Q, u, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact Read.dropDeadHidden_reflect v h
  | _ :: vs, (i + 1), w, hget, Q, u, h =>
      Reads.dropDeadHidden_reflect vs
        (by simpa using hget) h
end

/-! ### Peeling a dropped stack off a recovered head

The source node whose image is a `MB` / `SB` need not be that node itself: the
drop may have erased a stack of hidden shared loans above it. Those are recovered
by extending the path with `PathElem.loan` steps. -/

theorem Value.dropDeadHidden_eq_mutBorrow :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {c : Value},
      v.dropDeadHidden = .mutBorrow ℓ α₀ α τ_p_0 τ_p c →
      ∃ (Q : PathElems) (c' : Value),
        Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')
  | .resLoan .., _, _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _ c', _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], c', .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, _, h => by
      obtain ⟨Q, c', hread⟩ := Value.dropDeadHidden_eq_mutBorrow w h
      exact ⟨.loan :: Q, c', .shrLoan rfl rfl hread⟩
  | .lit .., _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .fnPtr .., _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .ifThenElse .., _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h

theorem Value.dropDeadHidden_eq_shrBorrow :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      v.dropDeadHidden = .shrBorrow ℓ α₀ τ₀ α τ →
      ∃ Q : PathElems, Read v Q (.shrBorrow ℓ α₀ τ₀ α τ)
  | .resLoan .., _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_shrBorrow w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .lit .., _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .fnPtr .., _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .ifThenElse .., _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h

/-- A mutable borrow found in the image is a mutable borrow of the source, up to
    a stack of erased hidden shared loans. -/
theorem Read.dropDeadHidden_mutBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {c : Value} (h : Read v.dropDeadHidden Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c)) :
    ∃ (Q' : PathElems) (c' : Value),
      Read v Q' (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, c', hpeel⟩ := Value.dropDeadHidden_eq_mutBorrow u' hd.symm
    exact ⟨Q' ++ Qp, c', hread.append hpeel⟩
  · exact ⟨Q', c, by rw [← hd] at hread; exact hread⟩

/-- The same for a shared borrow, which the drop leaves untouched. -/
theorem Read.dropDeadHidden_shrBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (h : Read v.dropDeadHidden Q (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ Q' : PathElems, Read v Q' (.shrBorrow ℓ α₀ τ₀ α τ) := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, hpeel⟩ := Value.dropDeadHidden_eq_shrBorrow u' hd.symm
    exact ⟨Q' ++ Qp, hread.append hpeel⟩
  · exact ⟨Q', by rw [← hd] at hread; exact hread⟩

theorem Value.MutBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v : Value} (h : v.MutBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hread
  obtain ⟨Q', c', hsource⟩ := Read.dropDeadHidden_mutBorrow hread
  exact h hsource

theorem Value.SharedBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v : Value} (h : v.SharedBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ τ₀ α τ hread
  obtain ⟨Q', hsource⟩ := Read.dropDeadHidden_shrBorrow hread
  exact h hsource

/-- A cyclic mutable borrow of the dropped value is one of the source, below a stack of erased
    hidden shared loans: the drop leaves cyclic values unchanged. -/
theorem Value.dropDeadHidden_eq_cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value} :
    ∀ (v : Value),
      v.dropDeadHidden = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c →
      ∃ Q : PathElems, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c)
  | .cyclicMutBorrow .., h => by
      cases h
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_cyclicMutBorrow w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .lit .., h | .fnPtr .., h | .var .., h | .tuple _, h | .mutLoan .., h | .mutBorrow .., h
  | .deadMutBorrow .., h | .cyclicMutLoan .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan false _ (some _) _, h | .shrLoan true _ _ _, h | .shrBorrow .., h
  | .deadShrBorrow .., h | .box _, h | .adt .., h | .bot none _, h | .bot (some _) _, h
  | .ifThenElse .., h | .resLoan .., h | .resBorrow .., h | .activatedResLoan .., h
  | .activatedResBorrow .., h | .ghost .., h | .cyclicResBorrow .., h | .cyclicResLoan .., h => by
      simp [Value.dropDeadHidden] at h

/-- The same for a cyclic reserved loan. -/
theorem Value.dropDeadHidden_eq_cyclicResLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {c : Value} :
    ∀ (v : Value),
      v.dropDeadHidden = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c →
      ∃ Q : PathElems, Read v Q (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)
  | .cyclicResLoan .., h => by
      cases h
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_cyclicResLoan w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .lit .., h | .fnPtr .., h | .var .., h | .tuple _, h | .mutLoan .., h | .mutBorrow .., h
  | .deadMutBorrow .., h | .cyclicMutLoan .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan false _ (some _) _, h | .shrLoan true _ _ _, h | .shrBorrow .., h
  | .deadShrBorrow .., h | .box _, h | .adt .., h | .bot none _, h | .bot (some _) _, h
  | .ifThenElse .., h | .resLoan .., h | .resBorrow .., h | .activatedResLoan .., h
  | .activatedResBorrow .., h | .ghost .., h | .cyclicResBorrow .., h
  | .cyclicMutBorrow .., h => by
      simp [Value.dropDeadHidden] at h

/-- The drop keeps the retained values of the cyclic families. -/
theorem Value.dropDeadHidden_cyclicContentsKept {Δ : TyVarCtx} {Γ : LftCtx} (v : Value) :
    Value.CyclicContentsKept D Δ Γ v v.dropDeadHidden := by
  constructor
  case left =>
    intro R ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c' hr
    obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v hr
    rcases hd with hd | hd
    case inl =>
      obtain ⟨Qp, hpeel⟩ := Value.dropDeadHidden_eq_cyclicMutBorrow u' hd.symm
      exact ⟨Q' ++ Qp, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hread.append hpeel, id⟩
    case inr =>
      refine ⟨Q', β, τ_p_0, τ_p, τ_c_0, τ_c, c', ?_, id⟩
      rw [hd]
      exact hread
  case right =>
    intro R vis ℓ Α_c β₀ β τ_f τs c' hr
    obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v hr
    rcases hd with hd | hd
    case inl =>
      obtain ⟨Qp, hpeel⟩ := Value.dropDeadHidden_eq_cyclicResLoan u' hd.symm
      exact ⟨Q' ++ Qp, vis, β, τ_f, τs, c', hread.append hpeel, id⟩
    case inr =>
      refine ⟨Q', vis, β, τ_f, τs, c', ?_, id⟩
      rw [hd]
      exact hread

/-! ### The environment-level step

The drop is one `Reorg-Subtype`. Every field of `Env.WellFormed` beyond
`bindingsWf` is cross-value and is re-established by the existing
`RetargetedBindings` machinery, which the drop instantiates binding by binding.
Only `bindingsWf`, `allLive`, the three `Linked` obligations and the per-binding
`Subtype` derivation are specific to the drop. -/

private theorem dropBindingsAux {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    ∀ (pre suffix : List (Binder × Value)) (Λ : Finset LoanId),
      Ω.bindings = pre ++ suffix →
      RetargetedBindings D Δ Γ Ω Λ suffix
        (suffix.map fun p => (p.1, p.2.dropDeadHidden)) := by
  intro pre suffix
  induction suffix generalizing pre with
  | nil => intro Λ _; exact .nil
  | cons head tail ih =>
      intro Λ hbindings
      obtain ⟨b, v⟩ := head
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by
          unfold Env.lookup
          rw [hget]
          rfl) (Read.base rfl rfl)
      have hal_v : Value.AllValidLifetimes Γ v :=
        hwf.allLive_read hread
      have hwt_v : Value.WellFormed D Δ Γ ∅ v true :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hwt_out : Value.WellFormed D Δ Γ ∅ v.dropDeadHidden :=
        Value.WellFormed.dropDeadHidden hwf.declsWf v hal_v hwt_v
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω := by
        intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
        exact hwf.mbToMl (hread.append hr)
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω := by
        intro Q ℓ α₀ τ₀ α τ hr
        exact hwf.sbToSl (hread.append hr)
      have hbindings_tail :
          Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      exact .cons
        ⟨rfl,
          fun _ hforget => (Forgettable.dropDeadHidden v hforget).of_hiddenOf_eq
            (Value.hiddenOf_dropDeadHidden v),
          Subtype.dropDeadHidden v hwt_v,
          Value.AllValidLifetimes.dropDeadHidden hal_v,
          hwt_out, hwt_out.mutLoanLinked (hD := hwf.declsWf),
          hborrow_v.dropDeadHidden, hshared_v.dropDeadHidden⟩
        (Value.dropDeadHidden_cyclicContentsKept v)
        (Subtype.dropDeadHidden v hwt_v)
        (ih (pre ++ [(b, v)]) _ hbindings_tail)

/-- The drop, as a `RetargetedBindings` bundle over the whole environment. -/
theorem Env.dropDeadHidden_retargets {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω.dropDeadHidden.bindings := by
  rw [Env.bindings_dropDeadHidden]
  exact dropBindingsAux hwf [] Ω.bindings Ω.loanSet (by simp)

/-- **The closing step of `Reorg-EndLifetimes`.**

    One `Reorg-Subtype` that drops every hidden shared loan of the empty
    lifetime. It lands at the *strict* well-formedness mode and leaves the BC
    view untouched, which is what `Env.ReorgInvariant`'s pinned
    `Ω.toBC = Ω'_r` needs. -/
theorem Env.dropDeadHidden_sim (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hshc : ShcClosed Γ Ω) (hhcv : HiddenConstraintsValid Γ Ω) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  have hbindings := Env.dropDeadHidden_retargets hwf
  refine ⟨Ω.dropDeadHidden,
    Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_dropDeadHidden Ω).symm)
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)),
    hbindings.simInvariant_of_permissive hD hwf hdrop hclosed hacyc
      (by
        intro p hp
        rw [Env.outFrames_bindings_dropDeadHidden] at hp
        obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
        subst hpq
        exact Value.AllValidLifetimes.erase_dropDeadHidden (hfrozen q hq)) hshc hhcv,
    Env.toBC_dropDeadHidden Ω⟩

end BorrowCheck.LLBCA

end
