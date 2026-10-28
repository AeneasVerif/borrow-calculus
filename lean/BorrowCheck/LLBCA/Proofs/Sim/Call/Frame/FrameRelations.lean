module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The base of the call-framing payload provenance: the frozen lifetimes of the call base
    `Γ₀` together with a set `H` of lifetimes, the hidden lifetimes of the current context
    (as `frozen_value(Γ, w)` and the outer-frames invariant treat hidden lifetimes). A `var`
    payload may mention the hidden lifetimes of a folded ADT value it contains, which are not
    frozen in `Γ₀`. -/
def payloadBase (Γ₀ : BC.LftCtx) (H : Finset Lifetime) : BC.LftCtx where
  live := Γ₀.live ∪ H
  frozen := Γ₀.frozen ∪ H
  constraints := Γ₀.constraints
  frozenLive := Finset.union_subset_union Γ₀.frozenLive (subset_refl H)
  liveValid := fun c hc =>
    ⟨Finset.mem_union_left _ (Γ₀.liveValid c hc).1,
      Finset.mem_union_left _ (Γ₀.liveValid c hc).2⟩

theorem payloadBase_frozen_mono {Γ₀ Γ₁ : BC.LftCtx} {H H' : Finset Lifetime}
    (hf : Γ₀.frozen ⊆ Γ₁.frozen) (hH : H ⊆ H') :
    (payloadBase Γ₀ H).frozen ⊆ (payloadBase Γ₁ H').frozen :=
  Finset.union_subset_union hf hH

/-- The payload provenance is stable when hidden lifetimes are added. -/
theorem payloads_frozen_hidden_mono {Γ₀ : BC.LftCtx} {H H' : Finset Lifetime} {Ω : Env}
    (hH : H ⊆ H')
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ H)) :
    ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ H') :=
  fun b hb _ _ _ hr => Value.Frozen.mono (payloadBase_frozen_mono (subset_refl _) hH) (hv b hb hr)

/-- The payload provenance gives frozenness up to hidden lifetimes in a context whose frozen
    lifetimes contain those of the call base. -/
theorem _root_.BorrowCheck.LLBCA.Value.Frozen.payloadBase_frozenValue
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {w : Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (h : w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    w.FrozenValue Γ :=
  Value.Frozen.mono (Γ' := Γ.hiddenAsFrozen)
    (Finset.union_subset_union hf (subset_refl _)) h

/-- At the call base `toBC(Γ)`, the payload provenance is frozenness up to hidden lifetimes. -/
theorem _root_.BorrowCheck.LLBCA.Value.FrozenValue.payloadBase_toBC
    {Γ : LftCtx} {w : Value} (h : w.FrozenValue Γ) :
    w.Frozen (payloadBase Γ.toBC Γ.hidden) :=
  Value.Frozen.mono (Γ := Γ.hiddenAsFrozen) (subset_refl _) h

/-- Deep frozenness in two contexts gives deep frozenness in any context whose frozen
    lifetimes contain the common ones. -/
theorem bcDeep_frozen_inter_core :
    ∀ (τ : BC.Value) {A B C : BC.LftCtx}, A.frozen ∩ B.frozen ⊆ C.frozen →
      BCValueAllFrozenDeep A τ → BCValueAllFrozenDeep B τ → BCValueAllFrozenDeep C τ := by
  have hopt : ∀ {A B C : BC.LftCtx} {α : Option Lifetime}, A.frozen ∩ B.frozen ⊆ C.frozen →
      BC.LftFrozenOpt A α → BC.LftFrozenOpt B α → BC.LftFrozenOpt C α := by
    intro A B C α hABC hA hB
    rcases α with _ | a
    · exact hA.elim
    · exact hABC (Finset.mem_inter.mpr ⟨hA, hB⟩)
  refine BC.Value.induct_open (motive := fun τ => ∀ {A B C : BC.LftCtx},
      A.frozen ∩ B.frozen ⊆ C.frozen →
      BCValueAllFrozenDeep A τ → BCValueAllFrozenDeep B τ → BCValueAllFrozenDeep C τ)
    ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan ?resBorrow ?box ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [BCValueAllFrozenDeep]
  case var => intros; simp only [BCValueAllFrozenDeep]
  case bot => intros; simp only [BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BCValueAllFrozenDeep]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨ih₀ h hA.1 hB.1, ih₁ h hA.2 hB.2⟩
  case tuple =>
    intro τs ihs A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact fun τ hmem => ihs τ hmem h (hA τ hmem) (hB τ hmem)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨hopt h hA.1 hB.1, ihp h hA.2.1 hB.2.1, ihc h hA.2.2 hB.2.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨hopt h hA.1 hB.1, hopt h hA.2.1 hB.2.1, ihp h hA.2.2.1 hB.2.2.1,
      ihc h hA.2.2.2.1 hB.2.2.2.1, ihf h hA.2.2.2.2 hB.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨hopt h hA.1 hB.1, hopt h hA.2.1 hB.2.1, ihp h hA.2.2.1 hB.2.2.1,
      ihf h hA.2.2.2 hB.2.2.2⟩
  case shrBorrow =>
    intro α τ ih A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨hopt h hA.1 hB.1, ih h hA.2 hB.2⟩
  case mutLoan =>
    intro α τ ih A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨hopt h hA.1 hB.1, ih h hA.2 hB.2⟩
  case shrLoan =>
    intro α τ ih A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨hopt h hA.1 hB.1, ih h hA.2 hB.2⟩
  case box =>
    intro τ ih A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ih h hA hB
  case adt =>
    intro T αs τs ihs A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact ⟨fun α hα => hopt h (hA.1 α hα) (hB.1 α hα),
      fun τ hτ => ihs τ hτ h (hA.2 τ hτ) (hB.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ A B C h hA hB
    simp only [BCValueAllFrozenDeep] at hA hB ⊢
    exact fun υ hυ => ihυ υ hυ h (hA υ hυ) (hB υ hυ)
  case fnPtr =>
    intro n C₀ τs τ _ _ ihop A B C h hA hB
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists
      (A.lifetimes ∪ B.lifetimes ∪ C.lifetimes ∪
        (BC.Value.fnPtr n C₀ τs τ).allLifetimes) n
    obtain ⟨hCA, hfzA, hτsA, hτA⟩ := hA.fnPtr_forall (hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto))
    obtain ⟨-, -, hτsB, hτB⟩ := hB.fnPtr_forall (hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto))
    have hmono : (A.addFrozen βs).frozen ∩ (B.addFrozen βs).frozen ⊆
        (C.addFrozen βs).frozen := by
      intro x hx
      obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
      simp only [BC.LftCtx.addFrozen, Finset.mem_union] at hxA hxB ⊢
      rcases hxA with hxA | hxA
      · rcases hxB with hxB | hxB
        · exact Or.inl (h (Finset.mem_inter.mpr ⟨hxA, hxB⟩))
        · exact Or.inr hxB
      · exact Or.inr hxA
    simp only [BCValueAllFrozenDeep]
    refine ⟨βs, hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto), hCA, fun α hα => ?_, fun τ' hτ' => ?_, ?_⟩
    · have hαA := hfzA α hα
      simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at hαA ⊢
      rcases hαA with hαA | hαA
      · -- a free lifetime of the opened constraints is a lifetime of the pointer type,
        -- frozen in `B` as well
        obtain ⟨-, hfzB, -, -⟩ := hB.fnPtr_forall (hfr.mono (by
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          tauto))
        have hαB := hfzB α hα
        simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at hαB
        rcases hαB with hαB | hαB
        · exact Or.inl (h (Finset.mem_inter.mpr ⟨hαA, hαB⟩))
        · exact Or.inr hαB
      · exact Or.inr hαA
    · exact (ihop 0 (βs.map some)).1 τ' hτ' hmono (hτsA τ' hτ') (hτsB τ' hτ')
    · exact (ihop 0 (βs.map some)).2 hmono hτA hτB

theorem bcDeep_frozen_inter {A B C : BC.LftCtx} {τ : BC.Value}
    (h : A.frozen ∩ B.frozen ⊆ C.frozen)
    (hA : BCValueAllFrozenDeep A τ) (hB : BCValueAllFrozenDeep B τ) :
    BCValueAllFrozenDeep C τ :=
  bcDeep_frozen_inter_core τ h hA hB

/-- Frozenness of an LLBCα value in two contexts gives frozenness in any context whose frozen
    lifetimes contain the common ones. -/
theorem value_frozen_inter {A B C : BC.LftCtx} {v : Value}
    (hABC : A.frozen ∩ B.frozen ⊆ C.frozen) (hA : v.Frozen A) (hB : v.Frozen B) :
    v.Frozen C := by
  have hm : ∀ {a : Lifetime}, a ∈ A.frozen → a ∈ B.frozen → a ∈ C.frozen :=
    fun ha hb => hABC (Finset.mem_inter.mpr ⟨ha, hb⟩)
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt A α → BC.LftFrozenOpt B α → BC.LftFrozenOpt C α := by
    intro α ha hb
    cases α with
    | none => exact ha.elim
    | some α => exact hm ha hb
  have hd : ∀ {τ : BC.Value}, BCValueAllFrozenDeep A τ → BCValueAllFrozenDeep B τ →
      BCValueAllFrozenDeep C τ := fun ha hb => bcDeep_frozen_inter hABC ha hb
  have key : ∀ n, ∀ {v : Value}, v.Frozen A → v.Frozen B →
      sizeOf v < n → v.Frozen C := by
    intro n
    induction n with
    | zero =>
        intro v _ _ hsize
        omega
    | succ n ih =>
        intro v ha hb hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact ⟨fun τ hτ => hd (ha.1 τ hτ) (hb.1 τ hτ), hd ha.2.1 hb.2.1,
              hd ha.2.2 hb.2.2⟩
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih ha.1 hb.1 (by simp at hsize; omega), hd ha.2.1 hb.2.1,
              hd ha.2.2 hb.2.2⟩
        | var name v =>
            change v.Frozen A at ha
            change v.Frozen B at hb
            apply ih ha hb
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.var name v) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen A vs → Values.Frozen B vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.Frozen C vs := by
              intro vs
              induction vs with
              | nil =>
                  intro _ _ _
                  trivial
              | cons v vs ihTail =>
                  intro ha hb hsize
                  exact ⟨ih ha.1 hb.1 (by simp at hsize; omega),
                    ihTail ha.2 hb.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs ha hb hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hm ha.1 hb.1, hm ha.2.1 hb.2.1, hd ha.2.2.1 hb.2.2.1,
              fun τ hmem => hd (ha.2.2.2 τ hmem) (hb.2.2.2 τ hmem)⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hm ha.1 hb.1, hopt ha.2.1 hb.2.1, hd ha.2.2.1 hb.2.2.1,
              hd ha.2.2.2.1 hb.2.2.2.1, ih ha.2.2.2.2 hb.2.2.2.2 (by simp_all; omega)⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hopt ha.1 hb.1, hd ha.2.1 hb.2.1, hd ha.2.2.1 hb.2.2.1,
              hd ha.2.2.2.1 hb.2.2.2.1, hd ha.2.2.2.2 hb.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ => exact ha.elim
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hopt ha.1 hb.1, hd ha.2.1 hb.2.1, hd ha.2.2.1 hb.2.2.1,
              hd ha.2.2.2.1 hb.2.2.2.1, hd ha.2.2.2.2.1 hb.2.2.2.2.1,
              ih ha.2.2.2.2.2 hb.2.2.2.2.2 (by simp_all; omega)⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨hm ha.1 hb.1, hm ha.2.1 hb.2.1, ih ha.2.2.1 hb.2.2.1 (by simp_all; omega),
              hd ha.2.2.2.1 hb.2.2.2.1,
              fun τ hmem => hd (ha.2.2.2.2 τ hmem) (hb.2.2.2.2 τ hmem)⟩
        | fakeMutLoan _ v =>
            exact ⟨hopt ha.1 hb.1, ih ha.2 hb.2 (by simp_all; omega)⟩
        | shrLoan vis _ _ v =>
            refine ⟨?_, ih ha.2 hb.2 (by simp_all; omega)⟩
            rcases ha.1 with h | h
            · exact Or.inl h
            · rcases hb.1 with h' | h'
              · exact Or.inl h'
              · exact Or.inr (hopt h h')
        | resLoan =>
            obtain ⟨ha₀, ha', hb₀, hb', hc, hp, hf, hs⟩ := ha
            obtain ⟨ka₀, ka', kb₀, kb', kc, kp, kf, ks⟩ := hb
            exact ⟨hm ha₀ ka₀, hopt ha' ka', hm hb₀ kb₀, hopt hb' kb',
              ih hc kc (by simp at hsize; omega), hd hp kp, hd hf kf,
              fun τ hτ => hd (hs τ hτ) (ks τ hτ)⟩
        | resBorrow =>
            obtain ⟨ha₀, ha', hb₀, hb', hp, hf₀, hf, hs⟩ := ha
            obtain ⟨ka₀, ka', kb₀, kb', kp, kf₀, kf, ks⟩ := hb
            exact ⟨hm ha₀ ka₀, hm ha' ka', hm hb₀ kb₀, hopt hb' kb', hd hp kp,
              hd hf₀ kf₀, hd hf kf, fun τ hτ => hd (hs τ hτ) (ks τ hτ)⟩
        | activatedResLoan =>
            obtain ⟨ha', hb', hv, hp, hc, hf⟩ := ha
            obtain ⟨ka', kb', kv, kp, kc, kf⟩ := hb
            exact ⟨hopt ha' ka', hopt hb' kb', ih hv kv (by simp at hsize; omega),
              hd hp kp, hd hc kc, hd hf kf⟩
        | ghost w ηs =>
            exact ih (v := w) ha hb (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
        | activatedResBorrow =>
            obtain ⟨ha', hb', hv, hp, hf⟩ := ha
            obtain ⟨ka', kb', kv, kp, kf⟩ := hb
            exact ⟨hopt ha' ka', hopt hb' kb', ih hv kv (by simp at hsize; omega),
              hd hp kp, hd hf kf⟩
        | cyclicResLoan =>
            obtain ⟨hb₀, hb', hc, hf, hs⟩ := ha
            obtain ⟨kb₀, kb', kc, kf, ks⟩ := hb
            exact ⟨hm hb₀ kb₀, hm hb' kb', ih hc kc (by simp at hsize; omega), hd hf kf,
              fun τ hτ => hd (hs τ hτ) (ks τ hτ)⟩
        | cyclicResBorrow =>
            obtain ⟨hb₀, hb', hf₀, hf, hp, hs⟩ := ha
            obtain ⟨kb₀, kb', kf₀, kf, kp, ks⟩ := hb
            exact ⟨hm hb₀ kb₀, hopt hb' kb', hd hf₀ kf₀, hd hf kf, hd hp kp,
              fun τ hτ => hd (hs τ hτ) (ks τ hτ)⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hm ha.1 hb.1, hd ha.2.1 hb.2.1, hopt ha.2.2.1 hb.2.2.1,
              hd ha.2.2.2 hb.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hopt ha.1 hb.1, hd ha.2.1 hb.2.1, hd ha.2.2 hb.2.2⟩
        | box v =>
            change v.Frozen A at ha
            change v.Frozen B at hb
            apply ih ha hb
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot vopt τ =>
            cases vopt with
            | none => trivial
            | some v =>
                change v.Frozen A at ha
                change v.Frozen B at hb
                apply ih ha hb
                have hvBound :
                    sizeOf v + 1 ≤ sizeOf (Value.bot (some v) τ) := by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                  omega
                omega
        | adt _ _ _ αs τs vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen A vs → Values.Frozen B vs →
                sizeOf vs < n + 1 →
                Values.Frozen C vs := by
              intro vs
              induction vs with
              | nil =>
                  intro _ _ _
                  trivial
              | cons v vs ihTail =>
                  intro ha hb hsize
                  exact ⟨ih ha.1 hb.1 (by simp at hsize; omega),
                    ihTail ha.2 hb.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨listKey vs ha.1 hb.1 ?_, ?_⟩
            · simp only [Value.adt.sizeOf_spec] at hsize
              omega
            · intro hc
              obtain ⟨αs, hsome, hlfts, htypes⟩ := ha.2 hc
              obtain ⟨αs', hsome', hlfts', htypes'⟩ := hb.2 hc
              rw [hsome] at hsome'
              cases hsome'
              exact ⟨αs, hsome, fun α hα => hopt (hlfts α hα) (hlfts' α hα),
                fun τ hτ => hd (htypes τ hτ) (htypes' τ hτ)⟩
  exact key (sizeOf v + 1) hA hB (Nat.lt_succ_self _)

/-- **Transfer of the payload provenance** to a context `Γ'` with the same frozen lifetimes:
    the payloads are frozen up to hidden lifetimes in `Γ'` (`frozen_value`), and a hidden
    lifetime of `Γ` that is frozen up to hidden lifetimes in `Γ'` is hidden in `Γ'`. -/
theorem payloads_frozen_transfer {Γ₀ : BC.LftCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hfr : Γ'.frozen = Γ.frozen)
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hwf : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ') :
    ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ'.hidden) := by
  intro b hb P name w hr
  refine value_frozen_inter (A := payloadBase Γ₀ Γ.hidden) (B := Γ'.hiddenAsFrozen) ?_
    (hv b hb hr) (hwf b hb hr)
  intro x hx
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  change x ∈ Γ₀.frozen ∪ Γ.hidden at hxA
  change x ∈ Γ'.frozen ∪ Γ'.hidden at hxB
  change x ∈ Γ₀.frozen ∪ Γ'.hidden
  rcases Finset.mem_union.mp hxA with h₀ | hh
  · exact Finset.mem_union_left _ h₀
  · rcases Finset.mem_union.mp hxB with hf | hh'
    · rw [hfr] at hf
      have hm := Finset.mem_inter.mpr ⟨hh, hf⟩
      rw [Γ.hiddenFrozen] at hm
      exact absurd hm (Finset.notMem_empty x)
    · exact Finset.mem_union_right _ hh'

theorem related_outFrames {R : (Binder × Value) → (Binder × Value) → Prop}
    {Ω Ω' : Env} (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ R Ω.bindings Ω'.bindings) :
    Ω.outFrames.frames = Ω'.outFrames.frames ∧
      List.Forall₂ R Ω.outFrames.bindings Ω'.outFrames.bindings := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω' with
      | nil =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => exact ⟨rfl, .nil⟩
              | cons e es => simp [Env.frames] at hf
      | cons e es ih =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => simp [Env.frames] at hf
              | cons e' es' =>
                  cases e with
                  | frame =>
                      cases e' with
                      | frame =>
                          exact ⟨by simpa [Env.frames] using hf, hr⟩
                      | binding b' v' => simp [Env.frames] at hf
                  | binding b v =>
                      cases e' with
                      | frame => simp [Env.frames] at hf
                      | binding b' v' =>
                          cases hr with
                          | cons hhead htail =>
                              exact ih (Ω' := ⟨es'⟩) (by simpa [Env.frames] using hf) htail

private theorem related_forall {A : Type} {P : A → Prop} {xs ys : List A}
    (h : List.Forall₂ (fun x y => P x → P y) xs ys)
    (hx : ∀ x ∈ xs, P x) : ∀ y ∈ ys, P y := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy hrest ih =>
      intro z hz
      rcases List.mem_cons.mp hz with he | ht
      · subst z
        exact hxy (hx x (by simp))
      · exact ih (fun w hw => hx w (List.mem_cons_of_mem x hw)) z ht

/-- Caller bindings are related by transport of validity of their *erased*
views (`eraseHiddenLoanLifetimes`): hidden shared loans of caller frames may be
rewritten (reborrows, lifetime ending), only their visible lifetimes matter for
`Value.FrozenLifetimes`. -/
theorem binding_validity_outer_frozen {Ω Ω' : Env}
    (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) Ω.bindings Ω'.bindings)
    {Γ₀ : LftCtx} (h : Env.OuterFramesFrozen Γ₀ Ω) :
    Env.OuterFramesFrozen Γ₀ Ω' := by
  have houter := (related_outFrames hf hr).2
  exact related_forall (houter.imp (fun _ _ hpq hp => hpq _ hp)) h

theorem binding_validity_caller_frozen {Ω Ω' : Env}
    (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) Ω.bindings Ω'.bindings)
    {Γ₀ : LftCtx} (h : Env.OuterFramesFrozen Γ₀ Ω.outFrames) :
    Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  obtain ⟨hf', hr'⟩ := related_outFrames hf hr
  exact binding_validity_outer_frozen hf' hr' h

/-- A proof-only certificate for chosen endpoints, not a simulation invariant
or an operational rule. Representation may change, but every frame image and
every original binding-validity context of the erased view
(`eraseHiddenLoanLifetimes`, which exempts hidden shared loans, matching
`Value.FrozenLifetimes`) can be recovered. -/
structure FrameTransport (Ω Ω' : Env) : Prop where
  frames : Ω.frames = Ω'.frames
  bindings : List.Forall₂ (fun p q : Binder × Value =>
    p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    Ω.bindings Ω'.bindings

theorem FrameTransport.refl (Ω : Env) : FrameTransport Ω Ω := by
  refine ⟨rfl, ?_⟩
  have h : ∀ bs : List (Binder × Value),
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) bs bs := by
    intro bs
    induction bs with
    | nil => exact .nil
    | cons p ps ih => exact .cons ⟨rfl, rfl, fun _ h => h⟩ ih
  exact h Ω.bindings

private theorem forall₂_trans_of {A : Type} {R : A → A → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {xs ys zs : List A} (h : List.Forall₂ R xs ys) (h' : List.Forall₂ R ys zs) :
    List.Forall₂ R xs zs := by
  induction h generalizing zs with
  | nil =>
      cases h' with
      | nil => exact .nil
  | cons hp ht ih =>
      cases h' with
      | cons hq htail =>
          exact .cons (htrans _ _ _ hp hq) (ih htail)

theorem FrameTransport.trans {Ω Ω₁ Ω₂ : Env}
    (h₁ : FrameTransport Ω Ω₁) (h₂ : FrameTransport Ω₁ Ω₂) :
    FrameTransport Ω Ω₂ :=
  ⟨h₁.frames.trans h₂.frames,
    forall₂_trans_of (fun _ _ _ hp hq =>
      ⟨hp.1.trans hq.1, hq.2.1.trans hp.2.1,
        fun Ξ hv => hq.2.2 Ξ (hp.2.2 Ξ hv)⟩) h₁.bindings h₂.bindings⟩

theorem FrameTransport.outFrames {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames :=
  let ⟨hf, hb⟩ := related_outFrames h.frames h.bindings
  ⟨hf, hb⟩

theorem FrameTransport.of_outFrames_eq {Ω Ω' : Env} (h : Ω'.outFrames = Ω.outFrames) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.refl _

end BorrowCheck.LLBCA.Call
