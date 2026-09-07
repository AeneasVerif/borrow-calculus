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

This module supplies the missing last step of `Reorg-EndLifetimes`: one further
`Reorg-Subtype` that **drops every hidden shared loan whose lifetime is `∅`**.

* It is derivable: `Subtype-SharedLoan-Dead-Left` drops a shared loan of a dead
  lifetime irrespective of its visibility, and `Lft-Empty-Dead` gives
  `Γ ⊢ dead(∅)`.
* It leaves `Ω.toBC` **unchanged**: `ToBc-SharedLoan-Hidden` erases a hidden
  shared loan outright, so the dropped node had no BC image at all
  (`Value.toBC_dropDeadHidden`).
* It is exactly sufficient: `Env.AllValidLifetimes` forces every *remaining*
  hidden shared loan to carry `some a` with `a` live, hence not dead, hence its
  permissive-mode justification is already the live-justifier disjunct — which
  is the strict-mode one. The drop is precisely the difference between the two
  modes (`Value.WellFormed.dropDeadHidden`).

The four **BC-invisible payloads** — the value under a `.var` wrapper and the
values retained by `DMB`, `DSB` and `CMB` — are left untouched: `Value.toBC`
erases them and `Subtype` carries them *invariantly*
(`Subtype-DeadMutableBorrow`, `-DeadSharedBorrow`, `-CyclicMutableBorrow`), so
no `Reorg` step could reach them. They are exactly the payloads
`Value.WellFormed` checks at the permissive mode in either mode, so leaving them
alone is not merely allowed but required. -/

mutual
/-- Erase every hidden shared loan of the empty lifetime, structurally.

    The recursion deliberately stops at the four BC-invisible payloads. -/
noncomputable def Value.dropDeadHidden : Value → Value
  | .lit lv => .lit lv
  | .var name v => .var name v
  | .tuple vs => .tuple (Values.dropDeadHidden vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p c => .mutBorrow ℓ α₀ α τ_p c.dropDeadHidden
  | .deadMutBorrow α τ_p τ_c w => .deadMutBorrow α τ_p τ_c w
  | .cyclicMutLoan vis ℓ α τ_f τs => .cyclicMutLoan vis ℓ α τ_f τs
  | .cyclicMutBorrow ℓ β τ_p τ_c c => .cyclicMutBorrow ℓ β τ_p τ_c c
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.dropDeadHidden τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.dropDeadHidden
  | .shrLoan false _ none v => v.dropDeadHidden
  | .shrLoan false ℓ (some a) v => .shrLoan false ℓ (some a) v.dropDeadHidden
  | .shrLoan true ℓ α v => .shrLoan true ℓ α v.dropDeadHidden
  | .shrBorrow ℓ P α₀ τ₀ α τ => .shrBorrow ℓ P α₀ τ₀ α τ
  | .deadShrBorrow α τ w => .deadShrBorrow α τ w
  | .box v => .box v.dropDeadHidden
  | .adt T n? cons αs τs vs => .adt T n? cons αs τs (Values.dropDeadHidden vs)
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some v.dropDeadHidden) τ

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
    shared loan, which `ToBc-SharedLoan-Hidden` erases anyway, and every other
    clause is a congruence for `Value.toBC`. -/
theorem Value.toBC_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.toBC = v.toBC
  | .lit _ => rfl
  | .var _ _ => rfl
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Values.dropDeadHidden_eq_map, List.map_map]
      exact congrArg BC.Value.tuple (Values.toBC_dropDeadHidden vs)
  | .mutLoan _ _ _ _ _ _ => rfl
  | .mutBorrow _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden c]
  | .deadMutBorrow _ _ _ _ => rfl
  | .cyclicMutLoan _ _ _ _ _ => rfl
  | .cyclicMutBorrow _ _ _ _ _ => rfl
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
  | .shrBorrow _ _ _ _ _ _ => rfl
  | .deadShrBorrow _ _ _ => rfl
  | .box v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .adt T n? cons αs τs vs => by
      cases n? with
      | none => simp only [Value.dropDeadHidden, Value.toBC]
      | some n =>
          cases cons with
          | false => simp only [Value.dropDeadHidden, Value.toBC]
          | true =>
              simp only [Value.dropDeadHidden, Value.toBC,
                Values.dropDeadHidden_eq_map, List.map_map]
              exact congrArg (BC.Value.cons T n αs τs)
                (Values.toBC_dropDeadHidden vs)
  | .bot none _ => rfl
  | .bot (some _) _ => by
      simp only [Value.dropDeadHidden, Value.toBC]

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
  cases hb : p.1.binder with
  | anon => simp [hb]
  | named x => simp [hb, Value.toBC_dropDeadHidden p.2]

/-- The conversion judgement transports along the drop: the only clause that is
    not a congruence is `ToBc-SharedLoan-Hidden`, whose image is its content's,
    and that is exactly the node the drop erases. -/
theorem ToBC.dropDeadHidden {v : Value} {τ : BC.Value} (h : ToBC v τ) :
    ToBC v.dropDeadHidden τ := by
  induction h with
  | lit hv hτ => subst hv; exact .lit rfl hτ
  | var hv hτ => subst hv; exact .var rfl hτ
  | @tuple v τ vs τs hv hτ hlen hall ih =>
      subst hv
      refine .tuple (vs := Values.dropDeadHidden vs) rfl hτ ?_ ?_
      · simpa using hlen
      · intro i hi
        have hi' : i < vs.length := by simpa using hi
        rw [Values.dropDeadHidden_getElem hi']
        exact ih i hi'
  | mutLoanVisible hv hτ => subst hv; exact .mutLoanVisible rfl hτ
  | mutLoanHidden hv hτ => subst hv; exact .mutLoanHidden rfl hτ
  | mutBorrow hv hc hτ ih => subst hv; exact .mutBorrow rfl ih hτ
  | deadMutBorrow hv hτ => subst hv; exact .deadMutBorrow rfl hτ
  | virtualMutLoan hv hτ => subst hv; exact .virtualMutLoan rfl hτ
  | cyclicMutLoanVisible hv hτ => subst hv; exact .cyclicMutLoanVisible rfl hτ
  | cyclicMutLoanHidden hv hτ => subst hv; exact .cyclicMutLoanHidden rfl hτ
  | cyclicMutBorrow hv hτ => subst hv; exact .cyclicMutBorrow rfl hτ
  | fakeMutLoan hv hc hτ ih => subst hv; exact .fakeMutLoan rfl ih hτ
  | shrLoanVisible hv hc hτ ih => subst hv; exact .shrLoanVisible rfl ih hτ
  | @shrLoanHidden v τ ℓ α v_inner τ_inner hv hc hτ ih =>
      subst hv
      cases α with
      | none => simpa only [Value.dropDeadHidden, hτ] using ih
      | some a =>
          exact .shrLoanHidden (α := some a) rfl ih hτ
  | shrBorrow hv hτ => subst hv; exact .shrBorrow rfl hτ
  | deadShrBorrow hv hτ => subst hv; exact .deadShrBorrow rfl hτ
  | box hv hc hτ ih => subst hv; exact .box rfl ih hτ
  | bot hv hτ =>
      subst hv
      rename_i w τ_inner
      cases w with
      | none => exact .bot rfl hτ
      | some w => exact .bot (v_inner := some w.dropDeadHidden) rfl hτ
  | adt hv hτ => subst hv; exact .adt rfl hτ
  | @cons v τ T n αs τs vs μs hv hlen hall hτ ih =>
      subst hv
      refine .cons (vs := Values.dropDeadHidden vs) (μs := μs) rfl ?_ ?_ hτ
      · simpa using hlen
      · intro k hk
        have hk' : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk']
        exact ih k hk'

/-! ### Typing and compatibility transport -/

theorem CompatType.dropDeadHidden {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : CompatType D v.dropDeadHidden τ := by
  obtain ⟨μ, hto, hc⟩ := h
  exact ⟨μ, hto.dropDeadHidden, hc⟩

theorem HasType.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v.dropDeadHidden τ := by
  obtain ⟨μ, hto, hsub⟩ := h
  exact ⟨μ, hto.dropDeadHidden, hsub⟩

/-! ### Lifetime validity -/

mutual
theorem Value.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.dropDeadHidden.AllValidLifetimes Γ
  | .lit _, h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2⟩
  | .deadMutBorrow _ _ _ none, h => h
  | .deadMutBorrow _ _ _ (some _), h => h
  | .cyclicMutLoan _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _, h => h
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
  | .shrBorrow _ _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .adt _ _ _ _ _ vs, h =>
      ⟨h.1, h.2.1,
        Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.2.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h

theorem Values.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.dropDeadHidden (vs := vs) h.2⟩
end

theorem Env.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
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
theorem Forgettable.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γ Α inside v →
      Forgettable D Δ Γ Α inside v.dropDeadHidden
  | .lit _, _, _, h => h
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ _, _, _, h => h
  | .cyclicMutLoan _ _ _ _ _, _, _, h => h
  | .cyclicMutBorrow _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _ _, _, _, _ => .shrBorrow rfl
  | .deadShrBorrow _ _ _, _, _, _ => .deadShrBorrow rfl
  | .bot none _, _, _, h => h
  | .bot (some _) _, _, _, _ => .bot rfl
  | .tuple vs, Α, inside, h => by
      cases h with
      | tuple hv hall =>
          cases hv
          exact .tuple (vs := Values.dropDeadHidden vs) rfl
            (Forgettables.dropDeadHidden vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .mutBorrow _ _ _ _ c, Α, inside, h => by
      cases h with
      | mutBorrow hv hto hsub hinner =>
          cases hv
          exact .mutBorrow rfl hto.dropDeadHidden hsub
            (Forgettable.dropDeadHidden c hinner)
      | _ => simp only [reduceCtorEq] at *
  | .virtualMutLoan _ _ w _ _, Α, inside, h => by
      cases h with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          exact .virtualMutLoan rfl hbc (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Α, inside, h => by
      cases h with
      | fakeMutLoan hv hguard hinner =>
          cases hv
          exact .fakeMutLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          simpa only [Value.dropDeadHidden]
            using Forgettable.dropDeadHidden w hinner
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ (some _) w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .box w, Α, inside, h => by
      cases h with
      | box hv hinner =>
          cases hv
          exact .box rfl (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs, Α, inside, h => by
      cases h with
      | adt hv hd hlenα hlenτ hidx hm hlenvs hcons hall =>
          cases hv
          exact .adt (vs := Values.dropDeadHidden vs) rfl hd hlenα hlenτ hidx hm
            (by simpa using hlenvs) hcons
            (Forgettables.dropDeadHidden vs hall)
      | _ => simp only [reduceCtorEq] at *

/-- The list companion of `Forgettable.dropDeadHidden`. -/
theorem Forgettables.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet} {inside : Bool},
      (∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i]) →
      ∀ i (hi : i < (Values.dropDeadHidden vs).length),
        Forgettable D Δ Γ Α inside (Values.dropDeadHidden vs)[i]
  | [], _, _, _, i, hi => absurd hi (by simp [Values.dropDeadHidden])
  | v :: vs, Α, inside, hall, 0, _ =>
      Forgettable.dropDeadHidden v (hall 0 (by simp))
  | v :: vs, Α, inside, hall, (i + 1), hi =>
      Forgettables.dropDeadHidden vs
        (fun j hj => hall (j + 1) (by simpa using hj)) i
        (by simpa using hi)
end

/-! ### Well-formedness: the permissive mode becomes the strict one -/

mutual
/-- **The drop is exactly the difference between the two well-formedness
    modes.**

    `allowDead` reaches `Value.WellFormed` only through the hidden shared-loan
    clause, whose permissive disjunct is `Γ ⊢ dead(α?)`. `Env.AllValidLifetimes`
    forces every hidden shared loan that the drop *keeps* to carry `some a` with
    `a` live, so that disjunct is unavailable there and the justification is
    already the strict one; every loan for which it is available carries `∅` and
    is erased.

    The four BC-invisible payloads are checked at the permissive mode in either
    mode, so leaving them untouched is exactly right. -/
theorem Value.WellFormed.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hΓ : LftCtxWellFormed Γ) :
    ∀ (v : Value) {Α : BC.LftSet},
      v.AllValidLifetimes Γ →
      v.WellFormed D Δ Γ Α true →
      v.dropDeadHidden.WellFormed D Δ Γ Α false
  | .lit _, _, _, h => h
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ none, _, _, h => h
  | .deadMutBorrow _ _ _ (some _), _, _, h => h
  | .cyclicMutLoan _ _ _ _ _, _, _, h => h
  | .cyclicMutBorrow _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _ _, _, _, h => h
  | .deadShrBorrow _ _ none, _, _, h => h
  | .deadShrBorrow _ _ (some _), _, _, h => h
  | .bot none _, _, _, h => h
  | .tuple vs, Α, hall, h =>
      Values.WellFormed.dropDeadHidden hΓ vs hall h
  | .mutBorrow _ _ _ _ c, Α, hall, h =>
      ⟨h.1, CompatType.dropDeadHidden h.2.1,
        Value.WellFormed.dropDeadHidden hΓ c hall.2.2.2 h.2.2.1,
        h.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hΓ w hall.2.2.1 h.1,
        h.2.1, HasType.dropDeadHidden h.2.2.1, h.2.2.2.1,
        Forgettable.dropDeadHidden w h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .fakeMutLoan _ w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hΓ w hall.2 h
  | .box w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hΓ w hall h
  | .bot (some w) _, Α, hall, h =>
      ⟨Forgettable.dropDeadHidden w h.1, CompatType.dropDeadHidden h.2.1,
        Value.WellFormed.dropDeadHidden hΓ w hall h.2.2.1, h.2.2.2⟩
  | .shrLoan false _ none w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hΓ w hall.2 h.2
  | .shrLoan false _ (some a) w, Α, hall, h => by
      refine ⟨fun _ => ?_,
        Value.WellFormed.dropDeadHidden hΓ w hall.2 h.2⟩
      rcases h.1 rfl with ⟨_, hdead⟩ | hjust
      · exact absurd hall.1 (hΓ.not_live_of_dead hdead)
      · exact Or.inr hjust
  | .shrLoan true _ _ w, Α, hall, h =>
      ⟨by simp, Value.WellFormed.dropDeadHidden hΓ w hall.2 h.2⟩
  | .adt _ _ _ _ _ vs, _Α, hall, h => by
      obtain ⟨T_d, hd, hlenα, hlenτ, hmatch⟩ := h.1
      refine ⟨⟨T_d, hd, hlenα, hlenτ, ?_⟩,
        Values.WellFormed.dropDeadHidden hΓ vs hall.2.2 h.2.1, h.2.2⟩
      obtain ⟨n, hn, hlt, hfields⟩ := hmatch
      refine ⟨n, hn, hlt, fun τf hτf => ?_⟩
      obtain ⟨hlen, hcompat, htyped⟩ := hfields τf hτf
      refine ⟨by simpa using hlen, fun k hk hk' => ?_, fun hcons k hk hk' => ?_⟩
      · have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact CompatType.dropDeadHidden (hcompat k hk₀ hk')
      · have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact HasType.dropDeadHidden (htyped hcons k hk₀ hk')

/-- The list companion of `Value.WellFormed.dropDeadHidden`. -/
theorem Values.WellFormed.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hΓ : LftCtxWellFormed Γ) :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.AllValidLifetimes Γ vs →
      Values.WellFormed D Δ Γ Α vs true →
      Values.WellFormed D Δ Γ Α (Values.dropDeadHidden vs) false
  | [], _, _, _ => trivial
  | v :: vs, _, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hΓ v hall.1 h.1,
        Values.WellFormed.dropDeadHidden hΓ vs hall.2 h.2⟩
end

/-! ### The subtyping derivation -/

mutual
/-- **The drop is one `Reorg-Subtype` step.** Each erased node is discharged by
    `Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`; every other node is the
    congruence rule for its own shape, and the four BC-invisible payloads are
    reached by `Subtype-Refl`.

    The guard of `Subtype-SharedLoan` — `vis' = false → dead(β?) ∨ ∃ γ ∈ Α,
    β? ≤ γ` — is the permissive well-formedness clause with its liveness
    requirement forgotten. -/
theorem Subtype.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {Λ : Finset LoanId},
      v.WellFormed D Δ Γ Α true →
      Subtype D Δ Γ Α Λ v v.dropDeadHidden
  | .lit _, _, _, _ => .refl rfl
  | .var _ _, _, _, _ => .refl rfl
  | .mutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .deadMutBorrow _ _ _ _, _, _, _ => .refl rfl
  | .cyclicMutLoan _ _ _ _ _, _, _, _ => .refl rfl
  | .cyclicMutBorrow _ _ _ _ _, _, _, _ => .refl rfl
  | .shrBorrow _ _ _ _ _ _, _, _, _ => .refl rfl
  | .deadShrBorrow _ _ _, _, _, _ => .refl rfl
  | .bot none _, _, _, _ => .refl rfl
  | .mutBorrow _ _ _ _ c, Α, Λ, h =>
      .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (Subtype.dropDeadHidden c h.2.2.1)
  | .fakeMutLoan _ w, Α, Λ, h =>
      .fakeMutLoan rfl rfl (.refl rfl) (Subtype.dropDeadHidden w h)
  | .box w, Α, Λ, h =>
      .box rfl rfl (Subtype.dropDeadHidden w h)
  | .shrLoan false _ none w, Α, Λ, h =>
      .shrLoanDeadLeft rfl .empty (Subtype.dropDeadHidden w h.2)
  | .shrLoan false _ (some a) w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl rfl)
        (fun _ => ((h.1 rfl).imp And.right
          (fun hj => ⟨hj.choose, hj.choose_spec.1, hj.choose_spec.2.1⟩)))
        (Subtype.dropDeadHidden w h.2)
  | .shrLoan true _ _ w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl rfl) (by simp)
        (Subtype.dropDeadHidden w h.2)
  | .bot (some w) _, Α, Λ, h =>
      .botBotValue rfl rfl (.refl rfl) (Subtype.dropDeadHidden w h.2.2.1)
        (Forgettable.dropDeadHidden w h.1)
        (CompatType.dropDeadHidden h.2.1)
  | .virtualMutLoan _ _ w _ _, Α, Λ, h => by
      obtain ⟨μ, hto, hsub⟩ := h.2.2.1
      exact .virtualMutLoan rfl rfl (.refl rfl) (List.prefix_rfl)
        (Subtype.dropDeadHidden w h.1) h.2.2.2.1
        hto.dropDeadHidden hsub
        (Forgettable.of_empty_alpha
          (Forgettable.dropDeadHidden w h.2.2.2.2.1))
  | .tuple vs, Α, Λ, h => by
      refine .tuple (vs' := Values.dropDeadHidden vs) rfl rfl
        (by simp) (fun i hi => ?_)
      rw [Values.dropDeadHidden_getElem hi]
      exact Subtypes.dropDeadHidden vs h i hi _
  | .adt T n? cons αs τs vs, Α, Λ, h => by
      obtain ⟨T_d, hd, _, _, n, hn, hlt, hfields⟩ := h.1
      refine .adt (vs' := Values.dropDeadHidden vs) rfl rfl (.refl rfl)
        (by simp) (fun k hk => ?_) (fun m hcons hm => ?_) (fun _ => by simp [hn])
      · rw [Values.dropDeadHidden_getElem hk]
        exact Subtypes.dropDeadHidden vs h.2.1 k hk _
      · have hmn : m = n := by
          rw [hn] at hm
          exact (Option.some.injEq _ _ ▸ hm).symm
        subst hmn
        refine ⟨T_d, hd, hlt, fun τf hτf k hk hk' => ?_⟩
        obtain ⟨_, _, htyped⟩ := hfields τf hτf
        have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact HasType.dropDeadHidden (htyped hcons k hk₀ hk')

/-- The list companion of `Subtype.dropDeadHidden`. -/
theorem Subtypes.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.WellFormed D Δ Γ Α vs true →
      ∀ (i : Nat) (hi : i < vs.length) (Λ : Finset LoanId),
        Subtype D Δ Γ Α Λ vs[i] vs[i].dropDeadHidden
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | v :: vs, Α, h, 0, _, Λ => Subtype.dropDeadHidden v h.1
  | v :: vs, Α, h, (i + 1), hi, Λ =>
      Subtypes.dropDeadHidden vs h.2 i (by simpa using hi) Λ
end

/-! ### Reflecting reads back across the drop

The drop deletes `PathElem.loan` steps, so a read into the image has to be
traced back to a read into the source. The correspondence carries an
**unavoidable disjunction**: at the four BC-invisible payloads the drop is the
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
  | .lit _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .var _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadMutBorrow _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutLoan _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutBorrow _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .shrBorrow _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadShrBorrow _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .bot none _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutBorrow _ _ _ _ c, Q, u, h => by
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
  | .adt _ _ _ _ _ vs, Q, u, h => by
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
      {τ_p : BC.Value} {c : Value},
      v.dropDeadHidden = .mutBorrow ℓ α₀ α τ_p c →
      ∃ (Q : PathElems) (c' : Value),
        Read v Q (.mutBorrow ℓ α₀ α τ_p c')
  | .mutBorrow _ _ _ _ c', _, _, _, _, _, h => by
      cases h
      exact ⟨[], c', .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, h => by
      obtain ⟨Q, c', hread⟩ := Value.dropDeadHidden_eq_mutBorrow w h
      exact ⟨.loan :: Q, c', .shrLoan rfl rfl hread⟩
  | .lit _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h

theorem Value.dropDeadHidden_eq_shrBorrow :
    ∀ (v : Value) {ℓ : LoanId} {P : BC.Projs} {α₀ : Lifetime}
      {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      v.dropDeadHidden = .shrBorrow ℓ P α₀ τ₀ α τ →
      ∃ Q : PathElems, Read v Q (.shrBorrow ℓ P α₀ τ₀ α τ)
  | .shrBorrow _ _ _ _ _ _, _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, _, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_shrBorrow w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .lit _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h

/-- A mutable borrow found in the image is a mutable borrow of the source, up to
    a stack of erased hidden shared loans. -/
theorem Read.dropDeadHidden_mutBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {c : Value} (h : Read v.dropDeadHidden Q (.mutBorrow ℓ α₀ α τ_p c)) :
    ∃ (Q' : PathElems) (c' : Value),
      Read v Q' (.mutBorrow ℓ α₀ α τ_p c') := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, c', hpeel⟩ := Value.dropDeadHidden_eq_mutBorrow u' hd.symm
    exact ⟨Q' ++ Qp, c', hread.append hpeel⟩
  · exact ⟨Q', c, by rw [← hd] at hread; exact hread⟩

/-- The same for a shared borrow, which the drop leaves untouched. -/
theorem Read.dropDeadHidden_shrBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {P : BC.Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (h : Read v.dropDeadHidden Q (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ∃ Q' : PathElems, Read v Q' (.shrBorrow ℓ P α₀ τ₀ α τ) := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, hpeel⟩ := Value.dropDeadHidden_eq_shrBorrow u' hd.symm
    exact ⟨Q' ++ Qp, hread.append hpeel⟩
  · exact ⟨Q', by rw [← hd] at hread; exact hread⟩

theorem Value.MutBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : v.MutBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α_b₀ α_b τ_p v_c hread
  obtain ⟨Q', c', hsource⟩ := Read.dropDeadHidden_mutBorrow hread
  exact h hsource

theorem Value.SharedBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : v.SharedBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ P α₀ τ₀ α τ hread
  obtain ⟨Q', hsource⟩ := Read.dropDeadHidden_shrBorrow hread
  exact h hsource

/-! ### The environment-level step

The drop is one `Reorg-Subtype`. Every field of `Env.WellFormed` beyond
`bindingsWf` is cross-value and is re-established by the existing
`RetargetedBindings` machinery, which the drop instantiates binding by binding.
Only `bindingsWf`, `allLive`, the three `Linked` obligations and the per-binding
`Subtype` derivation are specific to the drop. -/

private theorem dropBindingsAux {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    ∀ (pre suffix : List (TypedBinder × Value)) (Λ : Finset LoanId),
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
        Value.WellFormed.dropDeadHidden hwf.lftWf v hal_v hwt_v
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω := by
        intro Q ℓ α_b₀ α_b τ_p v_c hr
        exact hwf.mbToMl (hread.append hr)
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω := by
        intro Q ℓ P α₀ τ₀ α τ hr
        exact hwf.sbToSl (hread.append hr)
      have hbindings_tail :
          Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      exact .cons
        ⟨rfl,
          fun _ hforget => Forgettable.dropDeadHidden v hforget,
          Subtype.dropDeadHidden v hwt_v,
          Value.AllValidLifetimes.dropDeadHidden hal_v,
          hwt_out, hwt_out.mutLoanLinked,
          hborrow_v.dropDeadHidden, hshared_v.dropDeadHidden⟩
        (Subtype.dropDeadHidden v hwt_v)
        (ih (pre ++ [(b, v)]) _ hbindings_tail)

/-- The drop, as a `RetargetedBindings` bundle over the whole environment. -/
theorem Env.dropDeadHidden_retargets {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
    {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hfrozen : Env.OuterFramesFrozen Γ Ω) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  have hbindings := Env.dropDeadHidden_retargets hwf
  refine ⟨Ω.dropDeadHidden,
    Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_dropDeadHidden Ω).symm)
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)),
    hbindings.simInvariant_of_permissive hD hwf hdrop hclosed
      (by
        intro p hp
        rw [Env.outFrames_bindings_dropDeadHidden] at hp
        obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
        subst hpq
        exact ⟨Value.AllValidLifetimes.dropDeadHidden (hfrozen q hq).1,
          (hfrozen q hq).2⟩),
    Env.toBC_dropDeadHidden Ω⟩

end BorrowCheck.LLBCA

end
