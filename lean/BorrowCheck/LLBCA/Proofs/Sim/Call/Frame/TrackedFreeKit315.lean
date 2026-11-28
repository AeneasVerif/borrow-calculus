module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFree312
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EntryFresh
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The tracked-free fact: the transports of the statement producers (round m315B, T1 of
`reports/bc3-wA-m312.md`)

The `Env.TrackedFree_m312A` twins of the P3-N transports the statement producers read
(`Call/Frame/TrackedNotExposed.lean`, `TrackedNotExposedSubst252.lean`, `CarryR262Subst.lean`,
`Call/Framing/Operations/RvalueCarryN262.lean`, `MembersUnexposedWrite248.lean`):
* the frame combinators `outFrames_m315B`, `of_outFrames_m315B`, `union_m315B`,
  `callBodyReturn_m315B`, `callEntry_m315B` (the body's depth-`0` piece is in
  `Call/Frame/TrackedFreeCall315.lean`);
* lifetime substitutions: `Value.spineNames_substLifetimes_m315B`, `substLifetimes_m315B` (a
  pull-back), `substLifetimes_fix_m315B` (an injective renaming fixing the family),
  `collapse_m315B` (Reorg-CollapseLifetimes `α ↦ β`: the named hypothesis `hT3` — the fact for
  `{α}`, member freedom — when `β` is tracked; T3 (i));
* the rvalues: `of_cyclicSetsEq_m315B`, `slIns_m315B`, `hiddenWrap_m315B` (their `EvalRv` forms are
  in `Call/Framing/Operations/RvalueTF315.lean`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Frame combinators -/

/-- The fact of the outer frames. -/
theorem Env.TrackedFree_m312A.outFrames_m315B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames := by
  intro k π x root v a hout hb hr hn hL hΦ
  exact h (k + 1) π x root v a (by rw [Function.iterate_succ_apply]; exact hout)
    (by rw [Function.iterate_succ_apply]; exact hb) hr hn hL hΦ

/-- The fact from depth `0` and the outer frames' fact. -/
theorem Env.TrackedFree_m312A.of_outFrames_m315B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₀ : ∀ (π : Path) (x : String) (root v : Value) (a : Lifetime),
      Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs v → v.SpineNames_m312A a → a ∈ L 0 → a ∉ Φ 0 →
      ¬ root.ExposedMB D π.projs)
    (h : Env.TrackedFree_m312A D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames) :
    Env.TrackedFree_m312A D L Φ Ω := by
  intro k π x root v a hout hb hr hn hL hΦ
  cases k with
  | zero => exact h₀ π x root v a hout hb hr hn hL hΦ
  | succ k =>
      rw [Function.iterate_succ_apply] at hout hb
      exact h k π x root v a hout hb hr hn hL hΦ

/-- The fact at a union of families. -/
theorem Env.TrackedFree_m312A.union_m315B {L₁ L₂ Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₁ : Env.TrackedFree_m312A D L₁ Φ Ω) (h₂ : Env.TrackedFree_m312A D L₂ Φ Ω) :
    Env.TrackedFree_m312A D (fun k => L₁ k ∪ L₂ k) Φ Ω := by
  intro k π x root v a hout hb hr hn hL hΦ
  rcases Finset.mem_union.mp hL with h | h
  · exact h₁ k π x root v a hout hb hr hn h hΦ
  · exact h₂ k π x root v a hout hb hr hn h hΦ

/-- **The fact across the return of a call body** (twin of
    `Env.TrackedUnexposed.callBodyReturn`). -/
theorem Env.TrackedFree_m312A.callBodyReturn_m315B {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω_b₀ Ω'' : Env} (hbody : Env.TrackedFree_m312A D L_b Φ_b Ω_b₀)
    (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k) :
    Env.TrackedFree_m312A D L Φ Ω'' :=
  (hbody.outFrames_m315B.of_outFrames_eq hfin).tracked_mono fun k a ha hn =>
    ⟨hshift k ha, fun hb => hn ((hshiftΦ k a ha).mp hb)⟩

/-- **The fact at the entry of a call body, from depth 1 on** (depth 0 is the premise `h₀`; twin
    of `Env.TrackedUnexposed.callEntry`). -/
theorem Env.TrackedFree_m312A.callEntry_m315B {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e : Env} (hcaller : Env.TrackedFree_m312A D L Φ Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (h₀ : ∀ (π : Path) (x : String) (root v : Value) (a : Lifetime),
      Ω_e.OutsideCurFrame π → Ω_e.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs v → v.SpineNames_m312A a → a ∈ L_b 0 → a ∉ Φ_b 0 →
      ¬ root.ExposedMB D π.projs) :
    Env.TrackedFree_m312A D L_b Φ_b Ω_e := by
  refine Env.TrackedFree_m312A.of_outFrames_m315B h₀ ?_
  rw [he_out]
  exact (hcaller.of_outFrames_eq hargs_out).tracked_mono fun k a ha hn => hentry k a ha hn

/-! ### Lifetime substitutions -/

/-- **A renamed node names only images of its own names.** -/
theorem Value.spineNames_substLifetimes_m315B {σ : Lifetime → Lifetime} {v : Value}
    {b : Lifetime} (h : (v.substLifetimes σ).SpineNames_m312A b) :
    ∃ a, σ a = b ∧ v.SpineNames_m312A a := by
  cases v with
  | adt T n c hd τs vs ηs ζ φ =>
      cases hd with
      | none => simp [Value.substLifetimes, Value.SpineNames_m312A] at h
      | some p =>
          obtain ⟨αs, θ⟩ := p
          simp only [Value.substLifetimes, Option.map_some, Value.SpineNames_m312A] at h
          rcases h with hm | ⟨τ, hτ, hb⟩
          · obtain ⟨o, ho, he⟩ := List.mem_map.mp hm
            cases o with
            | none => simp at he
            | some a =>
                simp only [Option.map_some, Option.some.injEq] at he
                exact ⟨a, he, .inl ho⟩
          · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Ty.lifetimes_substLifetimes] at hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact ⟨a, rfl, .inr ⟨τ₀, hτ₀, ha⟩⟩
  | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f ts =>
      cases res with
      | false => simp [Value.substLifetimes, Value.SpineNames_m312A] at h
      | true =>
          simp only [Value.substLifetimes, Value.SpineNames_m312A] at h
          rcases h with rfl | rfl
          · exact ⟨α₀, rfl, .inl rfl⟩
          · exact ⟨β₀, rfl, .inr rfl⟩
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.substLifetimes, Value.SpineNames_m312A] at h
      | some u => simp [Value.substLifetimes, Value.SpineNames_m312A] at h
  | _ => simp [Value.substLifetimes, Value.SpineNames_m312A] at h

/-- **The fact across a lifetime substitution** (twin of
    `Env.TrackedUnexposed.substLifetimes_m262B`): the tracking pull-back `hσ` is asked at exposed
    naming nodes only. -/
theorem Env.TrackedFree_m312A.substLifetimes_m315B {L L' Φ Φ' : Nat → Finset Lifetime}
    {Ω : Env} (σ : Lifetime → Lifetime) (h : Env.TrackedFree_m312A D L Φ Ω)
    (hσ : ∀ (k : Nat) (π : Path) (x : String) (root v : Value) (a : Lifetime),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs v → v.SpineNames_m312A a → root.ExposedMB D π.projs →
      σ a ∈ L' k → σ a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedFree_m312A D L' Φ' (Ω.substLifetimes σ) := by
  intro d π x root' v' b ho hb hr hn hL hΦ hx
  rw [Call.Env.iterate_outFrames_substLifetimes] at ho hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.curFrame_bindings_substLifetimes, List.length_map] at ho
    exact ho
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨bd, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w₀, hr₀, rfl⟩ := Read.substLifetimes_inv σ π.projs hr
  obtain ⟨a, rfl, hna⟩ := Value.spineNames_substLifetimes_m315B hn
  have hx₀ := Value.ExposedMB.of_substLifetimes_m23 σ hx
  obtain ⟨hl, hnl⟩ := hσ d π x v w₀ a ho₀ hv hr₀ hna hx₀ hL hΦ
  exact h d π x v w₀ a ho₀ hv hr₀ hna hl hnl hx₀

/-- **The fact across an injective substitution fixing the tracked lifetimes** (twin of
    `Env.TrackedUnexposed.substLifetimes_fix_m262B`). -/
theorem Env.TrackedFree_m312A.substLifetimes_fix_m315B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (h : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ (Ω.substLifetimes σ) :=
  h.substLifetimes_m315B σ fun k _ _ _ _ a _ _ _ _ _ hl hn => by
    have he : σ a = a := hinj (hfix k (σ a) hl)
    rw [he] at hl hn
    exact ⟨hl, hn⟩

/-- **The fact across Reorg-CollapseLifetimes `α ↦ σ α`** (T3 (i) of `reports/bc3-wA-m312.md`): a
    node naming the tracked image `σ α` named `α` or `σ α`; for `α` the named hypothesis `hT3`
    (the fact for `{α}`, i.e. member freedom of `α`; owed only when `σ α` is tracked somewhere)
    excludes an exposed one. -/
theorem Env.TrackedFree_m312A.collapse_m315B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hT3 : (∃ k, σ α ∈ L k ∧ σ α ∉ Φ k) →
      Env.TrackedFree_m312A D (fun _ => {α}) (fun _ => ∅) Ω)
    (h : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ (Ω.substLifetimes σ) :=
  h.substLifetimes_m315B σ fun k π x root v a ho hb hr hn hx hl hnl => by
    by_cases ha : a = α
    · subst ha
      exact absurd hx (hT3 ⟨k, hl, hnl⟩ k π x root v a ho hb hr hn (Finset.mem_singleton_self a)
        (Finset.notMem_empty a))
    · rw [hfix a ha] at hl hnl
      exact ⟨hl, hnl⟩

/-! ### The rvalues -/

/-- The cyclic-set erasure keeps the spine-level names. -/
theorem Value.spineNames_eraseCyclicSets_m315B {v : Value} {a : Lifetime} :
    v.eraseCyclicSets.SpineNames_m312A a ↔ v.SpineNames_m312A a := by
  cases v with
  | adt T n c hd τs vs ηs ζ φ =>
      cases hd with
      | none => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]
      | some p => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]
  | resLoan res =>
      cases res with
      | false => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]
      | true => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]
      | some u => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]
  | _ => simp [Value.eraseCyclicSets, Value.SpineNames_m312A]

/-- **The fact across an enlargement of the cyclic sets** (twin of
    `Env.TrackedUnexposed.of_cyclicSetsEq_m262B`). -/
theorem Env.TrackedFree_m312A.of_cyclicSetsEq_m315B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hP : Env.TrackedFree_m312A D L Φ Ω) (h : Env.CyclicSetsEq Ω Ω') :
    Env.TrackedFree_m312A D L Φ Ω' := by
  intro d π x root' v' a ho hb hr hn hL hΦ hx
  have hd := h.iterate_outFrames_tu d
  unfold Env.CyclicSetsEq at hd
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hlen, hd, hlen]
    exact ho
  have hb' := congrArg (fun E : Env => E.bindings[π.pos]?) hd
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hb, Option.map_some] at hb'
  obtain ⟨⟨b₀, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hre⟩ := he
  have hr' := hr.eraseCyclicSets
  rw [← hre] at hr'
  obtain ⟨r, hr₀, hre'⟩ := Read.of_eraseCyclicSets hr'
  have hn₀ : r.SpineNames_m312A a := by
    rw [← Value.spineNames_eraseCyclicSets_m315B, ← hre', Value.spineNames_eraseCyclicSets_m315B]
    exact hn
  exact hP d π x root r a ho' hb₀ hr₀ hn₀ hL hΦ (Value.ExposedMB.of_eraseCyclicSets_eq_m23 hre hx)

/-- **The fact across the insertion of a shared loan node** (twin of
    `Env.TrackedUnexposed.slIns_m248B`): a node below the new node is read at the path without it
    (`Value.ExposedMB.slBack_m23`), the new node names nothing, a node elsewhere is read back. -/
theorem Env.TrackedFree_m312A.slIns_m315B {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {root new m : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new) :
    Env.TrackedFree_m312A D L Φ (Ω.update i new) := by
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root at hr₀
  subst hr₀
  refine h.update_m312A hget fun k x _ _ S v' a hrr hn _ _ hx => ?_
  by_cases hWS : Q <+: S
  · obtain ⟨X, rfl⟩ := hWS
    obtain ⟨m', hm', hmX⟩ := Read.split hrr
    obtain rfl := Read.det hm' hw.readback
    cases X with
    | nil =>
        obtain rfl := Read.det hmX (.base rfl rfl)
        simp [Value.SpineNames_m312A] at hn
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmX
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨Q ++ T, v', hr.append hcT, hn, hx.slBack_m23 hr hw⟩
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  · obtain ⟨v, hrv, hcase⟩ := Write.read_back_nonext hw hr (fun T he => hWS ⟨T, he.symm⟩) hrr
    refine ⟨S, v, hrv, ?_, hx.write_back_m23 hw hr hWS id⟩
    rcases hcase with rfl | ⟨T, hT, hwT, -⟩
    · exact hn
    · cases T with
      | nil => exact absurd ⟨[], by simpa using hT⟩ hWS
      | cons e T => exact Write.spineNames_back_m312A hwT hn

/-- **The fact across the hidden wrap of a shared reborrow** (twin of
    `Env.TrackedUnexposed.hiddenWrap_m262B`). -/
theorem Env.TrackedFree_m312A.hiddenWrap_m315B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {β : Option Lifetime}
    (hP : Env.TrackedFree_m312A D L Φ Ω)
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.TrackedFree_m312A D L Φ Ω' := by
  cases hw with
  | base hl hwr hΩ =>
      cases hr with
      | base hl' hrd =>
          rw [hl] at hl'
          cases hl'
          subst hΩ
          exact hP.slIns_m315B hl hrd hwr

end BorrowCheck.LLBCA


end
