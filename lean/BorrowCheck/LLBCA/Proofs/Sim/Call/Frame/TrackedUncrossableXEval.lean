module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftKit

/-!
# P3 at exposed borrows: node-wise maps, cyclic sets and insertions (round m23, w1)

The X twins of `TrackedUncrossableEval.lean`'s transports (`reports/bc3-w3-m28.md` §3):

* `Value.ExposedMB.map_back_m23`, `Value.ExposedMB.map_m23`: the exposure across a node-wise map
  (`Value.NodeMapTuD`; the `StructAtD` kit);
* `Env.TrackedUncrossableX.of_cyclicSetsEq_m23` (Reorg-EnlargeCyclicSets);
* `Env.TrackedUncrossableX.envWrite_insertT_m23`, `envWrite_insert_m23`: across the insertion of
  a spine-only node, given the exposure pull-back through the new node (`hX`);
* `Env.TrackedUncrossableX.hiddenWrap_m23`: the shared reborrow's hidden wrap, its pull-back by
  the shared-loan shift kit (`SlShiftKit.lean`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Node-wise maps -/

/-- **The exposure pulls back across a node-wise map**: the folded spines are the map's
    (`Value.NodeMapTuD.spine_iff`), and the deep-⊥ and activated-content positions are mapped
    (`Value.BelowBotD.map_tuD`, `Value.InArlArbContent.map_tuD`). -/
theorem Value.ExposedMB.map_back_m23 {F : Value → Value} {f : BC.Ty → BC.Ty}
    {g : Lifetime → Lifetime} (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    {v : Value} {S : PathElems} (h : (F v).ExposedMB D S) : v.ExposedMB D S :=
  ⟨hM.spine_iff.mp h.1, fun hb => h.2.1 (hb.map_tuD hM hH), fun ha => h.2.2 (ha.map_tuD hM hH)⟩

/-- **The exposure is mapped by a node-wise map reflecting types.** -/
theorem Value.ExposedMB.map_m23 {F : Value → Value} {f : BC.Ty → BC.Ty}
    {g : Lifetime → Lifetime} (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    (hr : BC.Ty.TyReflectTuD f) {v : Value} {S : PathElems} (h : v.ExposedMB D S) :
    (F v).ExposedMB D S :=
  ⟨hM.spine_iff.mpr h.1, fun hb => h.2.1 (hb.map_back_tuD hM hH hr),
    fun ha => h.2.2 (ha.map_back_tuD hM hH)⟩

/-- The exposure of values equal up to the sets of the cyclic values. -/
theorem Value.ExposedMB.of_eraseCyclicSets_eq_m23 {v v' : Value}
    (he : v.eraseCyclicSets = v'.eraseCyclicSets) {S : PathElems} (h : v'.ExposedMB D S) :
    v.ExposedMB D S := by
  have h₁ := Value.ExposedMB.map_m23 Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD BC.Ty.tyReflect_id_tuD h
  rw [← he] at h₁
  exact Value.ExposedMB.map_back_m23 Value.nodeMap_eraseCyclicSets_tuD
    Value.nodeHeads_eraseCyclicSets_tuD h₁

/-- **P3-X up to the sets of the cyclic values** (twin of
    `Env.TrackedUncrossable.of_cyclicSetsEq`). -/
theorem Env.TrackedUncrossableX.of_cyclicSetsEq_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) (h : Env.CyclicSetsEq Ω Ω') :
    Env.TrackedUncrossableX D L Φ Ω' := by
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w' ho hb hr htr hx hcr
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
  cases r with
  | mutBorrow ℓ' α₀' α' τ₁ τ₂ w =>
      simp only [Value.eraseCyclicSets, Value.mutBorrow.injEq] at hre'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hre'
      exact hP3 d π x root ℓ α₀ α τ_p_0 τ_p w ho' hb₀ hr₀ htr
        (Value.ExposedMB.of_eraseCyclicSets_eq_m23 hre hx)
        (Value.WrapCrossableAt.of_eraseCyclicSets_eq hre hcr)
  | bot o τ => cases o with | none | some _ => simp [Value.eraseCyclicSets] at hre'
  | _ => simp [Value.eraseCyclicSets] at hre'

/-! ### Across the insertion of a spine-only node -/

/-- **P3-X across the insertion of a spine-only node** (twin of
    `Env.TrackedUncrossable.envWrite_insertT`), given the exposure pull-back through the new node
    at the written binding (`hX`); off the new node the exposure pulls back off the written path. -/
theorem Env.TrackedUncrossableX.envWrite_insertT_m23 {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {n k : Value} {e₀ : PathElem}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π k Ω') (hk0 : k.childAt e₀ = some n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkS : ∀ e Y, k.FoldedSpineAlong (e :: Y) → e = e₀ ∧ n.FoldedSpineAlong Y)
    (hkB : ∀ e Y, k.BoxBorrowIteAlong (e :: Y) → e = e₀ ∧ n.BoxBorrowIteAlong Y ∧
      e₀ ≠ .deref ∧ ∀ T, PathElems.toBCI (e₀ :: T) = PathElems.toBCI T)
    (hkA : ∀ T m b h τs vs ηs ζ φ, k ≠ .adt T m b h τs vs ηs ζ φ)
    (hkM : ∀ ℓ α₀ α τ_p_0 τ_p w, k ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hX : ∀ (x : String) (v v' : Value) (T : PathElems),
      Ω.bindings[π.pos]? = some (.named x, v) → Ω'.bindings[π.pos]? = some (.named x, v') →
      v'.ExposedMB D (π.projs ++ e₀ :: T) → v.ExposedMB D (π.projs ++ T))
    (hkH : k.HoldsLiveRes → n.HoldsLiveRes := by intro h; simpa [Value.HoldsLiveRes] using h) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  cases hr with
  | base hl' hrd =>
  rw [hl] at hl'
  cases hl'
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  have hget' : (Ω.update p out).bindings[p]? = some (b, out) := by
    rw [Env.bindings_update Ω p out hget,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
  refine hP3.update_m23 hget fun kk x' hbx S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr => ?_
  subst hbx
  rcases Write.mutBorrow_insert_back hwr hrd hk hkM hrr with ⟨T, hS, hT⟩ | ⟨hne, w₀, hw₀⟩
  · rcases Value.WrapCrossableAt.insert_back hwr hrd hk0 hk hkS hkB hkA hcr with
      ⟨T', hS', hT'⟩ | ⟨hne', -⟩
    · rw [hS] at hS'
      have h₁ := List.append_cancel_left hS'
      simp only [List.cons.injEq, true_and] at h₁
      subst h₁
      subst hS
      exact ⟨W ++ T, ℓ, α₀, α, τ_p_0, τ_p, w, hT, htr,
        hX x' root₀ out T hget hget' hx, hT'⟩
    · exact absurd hS (hne' T)
  · rcases Value.WrapCrossableAt.insert_back hwr hrd hk0 hk hkS hkB hkA hcr with
      ⟨T', hS', -⟩ | ⟨-, hcr₀⟩
    · exact absurd hS' (hne T')
    · have hWS : ¬ W <+: S := by
        rintro ⟨Z, rfl⟩
        obtain ⟨K', hK', hKR⟩ := hrr.split
        obtain rfl := Read.det hK' hwr.readback
        cases Z with
        | nil => exact hkM _ _ _ _ _ _ (Read.det (.base rfl rfl) hKR)
        | cons e Y =>
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hKR
            obtain ⟨rfl, -⟩ := hk e c hc
            exact hne Y rfl
      exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hw₀, htr, hx.write_back_m23 hwr hrd hWS hkH, hcr₀⟩

/-- P3-X across the insertion of a spine-only node that no box/borrow path passes (twin of
    `Env.TrackedUncrossable.envWrite_insert`). -/
theorem Env.TrackedUncrossableX.envWrite_insert_m23 {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {n k : Value} {e₀ : PathElem}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π k Ω') (hk0 : k.childAt e₀ = some n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkS : ∀ e Y, k.FoldedSpineAlong (e :: Y) → e = e₀ ∧ n.FoldedSpineAlong Y)
    (hkB : ∀ e Y, ¬ k.BoxBorrowIteAlong (e :: Y))
    (hkA : ∀ T m b h τs vs ηs ζ φ, k ≠ .adt T m b h τs vs ηs ζ φ)
    (hkM : ∀ ℓ α₀ α τ_p_0 τ_p w, k ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hX : ∀ (x : String) (v v' : Value) (T : PathElems),
      Ω.bindings[π.pos]? = some (.named x, v) → Ω'.bindings[π.pos]? = some (.named x, v') →
      v'.ExposedMB D (π.projs ++ e₀ :: T) → v.ExposedMB D (π.projs ++ T))
    (hkH : k.HoldsLiveRes → n.HoldsLiveRes := by intro h; simpa [Value.HoldsLiveRes] using h) :
    Env.TrackedUncrossableX D L Φ Ω' :=
  hP3.envWrite_insertT_m23 hr hw hk0 hk hkS (fun e Y h => absurd h (hkB e Y)) hkA hkM hX hkH

/-- **P3-X across the insertion of a node no folded spine passes** (e.g. the virtual mutable loan
    of `Reorg/EndLifetimes/WrapV.lean`): no exposed borrow lies below the new node, so the exposure
    pull-back `hX` of `Env.TrackedUncrossableX.envWrite_insert_m23` is vacuous. -/
theorem Env.TrackedUncrossableX.envWrite_insert_noSpine_m23 {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {n k : Value} {e₀ : PathElem}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π k Ω') (hk0 : k.childAt e₀ = some n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkS : ∀ e Y, ¬ k.FoldedSpineAlong (e :: Y))
    (hkB : ∀ e Y, ¬ k.BoxBorrowIteAlong (e :: Y))
    (hkA : ∀ T m b h τs vs ηs ζ φ, k ≠ .adt T m b h τs vs ηs ζ φ)
    (hkM : ∀ ℓ α₀ α τ_p_0 τ_p w, k ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  refine hP3.envWrite_insert_m23 hr hw hk0 hk (fun e Y h => absurd h (hkS e Y)) hkB hkA hkM ?_
    (fun h => absurd h (Value.not_holds_of_noSpine_m284A hkS))
  intro x v v' T _ hv' hx
  obtain ⟨hl, hrd⟩ := hw.read_written
  have hl' : Ω'.lookup π.pos = some v' := by simp [Env.lookup, hv']
  rw [hl] at hl'
  cases hl'
  exact absurd (((Value.FoldedSpineAlong.append_iff_tuD hrd).mp hx.1).2) (hkS e₀ T)

/-- **The exposure pulls back through an inserted shared loan** (the shared-loan shift kit:
    `Value.FoldedSpineAlong.slBack_tuD`, `Value.BelowBotD.slFwd_tuD`,
    `Value.InArlArbContent.slFwd_tuD`). -/
theorem Value.ExposedMB.slBack_m23 {x x' m : Value} {W : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') {T : PathElems}
    (h : x'.ExposedMB D (W ++ .loan :: T)) : x.ExposedMB D (W ++ T) :=
  ⟨Value.FoldedSpineAlong.slBack_tuD hr hw h.1 (.thru T),
    fun hb => h.2.1 (hb.slFwd_tuD hr hw (.thru T)),
    fun ha => h.2.2 (ha.slFwd_tuD hr hw (.thru T))⟩

/-- **P3-X across the hidden wrap of a shared reborrow** (twin of
    `Env.TrackedUncrossable.hiddenWrap`). -/
theorem Env.TrackedUncrossableX.hiddenWrap_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {β : Option Lifetime}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.TrackedUncrossableX D L Φ Ω' := by
  refine hP3.envWrite_insertT_m23 (e₀ := .loan) hr hw rfl ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) ?_
  · intro e c hc
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact ⟨rfl, hc.symm⟩
    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  · intro e Y hY
    cases e with
    | loan => exact ⟨rfl, by simpa [Value.FoldedSpineAlong] using hY⟩
    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  · intro e Y hY
    cases e with
    | loan =>
        exact ⟨rfl, by simpa [Value.BoxBorrowIteAlong] using hY, by decide, fun _ => rfl⟩
    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  · intro x v v' T hv hv' hx
    obtain ⟨p, W⟩ := π
    cases hw with
    | @base root out hl hwr hΩ =>
    cases hr with
    | base hl' hrd =>
    rw [hl] at hl'
    cases hl'
    subst hΩ
    have hl₀ : Ω.lookup p = some v := by simp [Env.lookup, hv]
    rw [hl] at hl₀
    cases hl₀
    obtain ⟨⟨b, r₀⟩, hget, -⟩ := Option.map_eq_some_iff.mp hl
    rw [Env.bindings_update Ω p out hget,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq] at hv'
    obtain ⟨-, rfl⟩ := hv'
    exact Value.ExposedMB.slBack_m23 hrd hwr hx

end BorrowCheck.LLBCA

end
