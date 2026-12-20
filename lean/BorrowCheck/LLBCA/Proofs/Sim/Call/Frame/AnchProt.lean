module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProt
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryAnch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreAnch
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchCarryDef

/-!
# The anchor half of the caller carry of a call (plan 7c′ steps A–C, round m205B)

`reports/bc3-wI-m198.md` Checkpoint 4, `reports/bc3-wI-m201.md` Checkpoint 5. The per-root form of
`outer_anchor` (`Value.AnchStoredP_m155I`) of the named bindings of the caller, against the
caller's live lifetimes and what they reach (`Env.NamedAnchRooted_m201I`), holds at an invariant
state (step A, `Env.namedAnchRooted_of_inv_m201I`, an instance of `Env.outerAnch_entry_m151D`), as
does the rootedness of their BC views (`Env.NamedViewRooted_m201I`,
`Env.namedViewRooted_of_inv_m205B`). Both are kept by operand evaluation, which only moves values
out (step B, `NamedAnchShrink_m205B`, `EvalOp.namedAnchShrink_m205B`), and give the joint premise
of the field `anch` of `Env.KillCarry` at depth `0` at the callee's entry
(`Env.callerAnch_entry_m205B`). The anchor half of the caller facts of a call is
`CallerAnchProt_m201I` (step C).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-! ### Step A: the two rooted forms at an invariant state -/

theorem Env.outFrames_pushFrame_m201I (Ω : Env) : Ω.pushFrame.outFrames.bindings = Ω.bindings := by
  cases Ω
  simp [Env.pushFrame, Env.outFrames, Env.bindings]

theorem Env.hidden_pushFrame_m201I (Ω : Env) : Ω.pushFrame.hidden = Ω.hidden := by
  simp [Env.hidden]

theorem Env.anchors_pushFrame_m201I (Ω : Env) : Ω.pushFrame.anchors = Ω.anchors := by
  simp [Env.anchors, Env.folds]

/-- **Step A.** At an invariant state, every named binding (of every frame) satisfies the peeled
    per-root form against the live lifetimes and what they protect: `Env.outerAnch_entry_m151D` at
    `target := Ω.pushFrame` (m201I's scratch, ported). -/
theorem Env.namedAnchRooted_of_inv_m201I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) : Env.NamedAnchRooted_m201I Γ.live Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList] using hi.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList] using hi.hiddenWf
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList] using hi.closedCycles
  have hp2 : Env.HiddenPinned2 Γ Ω := by simpa only [Env.consAnonList] using hi.hiddenPinned2
  have hst : Env.OuterAnchStoredP_m155I Γ Ω := by
    simpa only [Env.consAnonList] using hi.core.outerAnch
  have hZ : Γ.live ∪ Γ.frozen ⊆ Γ.live :=
    Finset.union_subset subset_rfl (fun _ ha => Γ.frozenLive ha)
  have hup : Env.UpWf Γ Ω := by simpa only [Env.consAnonList] using hi.upWf
  have h := Env.outerAnch_entry_m151D (target := Ω.pushFrame) hwf.declsWf hwf hhw hup hcc hp2 hst
    (fun x root hm => by rwa [Env.outFrames_pushFrame_m201I] at hm)
    (fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    (fun a ha => Finset.mem_union_right _ (Env.reach_mono_of_anchors
      (fun _ h => Finset.mem_union_left _ h)
      (fun p hp => by rw [Env.anchors_pushFrame_m201I]; exact hp) ha))
    (Env.hctx_frozen_mono_of_sub (fun _ ha => Finset.mem_union_right _ ha)
      (fun a ha => by rw [Env.hidden_pushFrame_m201I]; exact ha)
      (fun p hp => by rw [Env.anchors_pushFrame_m201I]; exact hp))
  intro x root hm
  refine (h x root (by rwa [Env.outFrames_pushFrame_m201I])).mono ?_
  rw [Env.hctx_frozen]
  exact Finset.union_subset_union hZ (Env.reach_mono_of_anchors hZ
    (fun p hp => by rw [← Env.anchors_pushFrame_m201I]; exact hp))

/-- **The producer of `Env.NamedViewRooted_m201I`** at an invariant state: the BC view of a named
    binding (of any frame) has its lifetimes live in `Γ ∪ hidden(Ω)` (all-validity, `toBC_allLive`)
    and none hidden (`hidden_wf`, `Env.HiddenWf.not_mem_named`), so they are live in `Γ`. -/
theorem Env.namedViewRooted_of_inv_m205B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) : Env.NamedViewRooted_m201I Γ.live Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList] using hi.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList] using hi.hiddenWf
  intro x u hmem a ha
  have hσ := toBC_allLive ((hwf.bindingsWf (_, u) hmem).weak hwf.declsWf)
    (hwf.allLive (_, u) hmem) rfl
  have hlive := BC.Ty.lifetimes_allLive hσ a ha
  rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 (BC.LftLive.hctx_iff.mp hlive) with h | h
  · exact Finset.mem_union_left _ h
  · exact absurd h (hhw.not_mem_named hmem a ha)

/-! ### Step B: operand evaluation keeps the three rooted forms -/

/-- Proof-only: every named binding of `Ω'` (in any frame) comes from a named binding of `Ω` with
    no more BC-view lifetimes, no more initial lifetimes, and whose peeled per-root form, against
    any set, it keeps (the shrink relation of m201I's `Call.callerAnch_entry_m201I`). -/
def NamedAnchShrink_m205B (Ω Ω' : Env) : Prop :=
  ∀ {x : String} {u' : Value}, (BC.Binder.named x, u') ∈ Ω'.bindings →
    ∃ u, (BC.Binder.named x, u) ∈ Ω.bindings ∧ u'.toBC.lifetimes ⊆ u.toBC.lifetimes ∧
      u'.initLfts ⊆ u.initLfts ∧ ∀ G : Finset Lifetime, u.AnchStoredP_m155I G → u'.AnchStoredP_m155I G

theorem NamedAnchShrink_m205B.refl (Ω : Env) : NamedAnchShrink_m205B Ω Ω :=
  fun hmem => ⟨_, hmem, subset_rfl, subset_rfl, fun _ h => h⟩

theorem NamedAnchShrink_m205B.trans {Ω Ω₁ Ω₂ : Env} (h : NamedAnchShrink_m205B Ω Ω₁)
    (h' : NamedAnchShrink_m205B Ω₁ Ω₂) : NamedAnchShrink_m205B Ω Ω₂ := by
  intro x u' hmem
  obtain ⟨u₁, hm₁, hb₁, hs₁, ha₁⟩ := h' hmem
  obtain ⟨u, hm, hb, hs, ha⟩ := h hm₁
  exact ⟨u, hm, hb₁.trans hb, hs₁.trans hs, fun G hG => ha₁ G (ha G hG)⟩

theorem NamedAnchShrink_m205B.consAnonList {held held' : List Value} {Ω Ω' : Env}
    (h : NamedAnchShrink_m205B (Env.consAnonList held Ω) (Env.consAnonList held' Ω')) :
    NamedAnchShrink_m205B Ω Ω' := by
  intro x u' hmem
  obtain ⟨u, hm, hs⟩ := h (Env.consAnonList_named_mem_any.mpr hmem)
  exact ⟨u, Env.consAnonList_named_mem_any.mp hm, hs⟩

/-- Writing a moved-out bottom keeps the three rooted forms of the binding: the bottom's BC view
    has no lifetime, it adds no initial lifetime, and it is a leaf (`write_leaf_m158I`). -/
theorem Write.anchShrink_bot_m205B {u u' : Value} {P : PathElems} {τ : BC.Ty}
    (hw : Write u P (.bot none τ) u') :
    u'.toBC.lifetimes ⊆ u.toBC.lifetimes ∧ u'.initLfts ⊆ u.initLfts ∧
      ∀ G : Finset Lifetime, u.AnchStoredP_m155I G → u'.AnchStoredP_m155I G := by
  refine ⟨fun a ha => ?_, Write.initLfts_bot hw, fun G hG => ?_⟩
  · rcases Finset.mem_union.mp (hw.toBC_lifetimes_subset ha) with h | h
    · exact h
    · simp [Value.toBC, BC.Ty.lifetimes] at h
  · obtain ⟨old, -, hr, -, -⟩ := Write.split (π₀ := P) (π₁ := []) (by simpa using hw)
    refine hG.write_leaf_m158I hw hr (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he) trivial
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]

private theorem namedAnchShrink_chain_m205B {Ωs : List Env} {n : Nat} (hn : n < Ωs.length)
    (h : ∀ i (hi : i + 1 < Ωs.length), NamedAnchShrink_m205B Ωs[i] Ωs[i + 1]) :
    NamedAnchShrink_m205B Ωs[0] Ωs[n] := by
  induction n with
  | zero => exact NamedAnchShrink_m205B.refl _
  | succ k ih => exact NamedAnchShrink_m205B.trans (ih (by omega)) (h k hn)

/-- **Operand evaluation keeps the three rooted forms** (twin of `EvalOp.namedInitShrink`). -/
theorem EvalOp.namedAnchShrink_m205B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') : NamedAnchShrink_m205B Ω Ω' := by
  induction h with
  | move _ _ _ _ hw =>
      intro x u' hmem
      obtain ⟨u, hm, hu⟩ := EnvWrite.named_mem_any hw hmem
      rcases hu with rfl | ⟨P, hwr⟩
      · exact ⟨u', hm, subset_rfl, subset_rfl, fun _ h => h⟩
      · exact ⟨u, hm, Write.anchShrink_bot_m205B hwr⟩
  | copy _ _ _ hΩ =>
      subst hΩ
      exact NamedAnchShrink_m205B.refl _
  | lit _ _ hΩ =>
      subst hΩ
      exact NamedAnchShrink_m205B.refl _
  | literalValue _ _ hΩ =>
      subst hΩ
      exact NamedAnchShrink_m205B.refl _
  | tuple _ _ henvs h0 hlast _ _ ih =>
      subst h0 hlast
      exact namedAnchShrink_chain_m205B (by omega)
        (fun i hi => NamedAnchShrink_m205B.consAnonList (ih i (by omega)))
  | cons _ _ henvs h0 _ _ _ _ _ _ _ _ _ hlast ih =>
      subst h0 hlast
      exact namedAnchShrink_chain_m205B (by omega)
        (fun i hi => NamedAnchShrink_m205B.consAnonList (ih i (by omega)))

/-- The arguments of a call, evaluated in sequence and held, keep the three rooted forms (twin of
    `EvalOp.chain_namedInitShrink`). -/
theorem EvalOp.chain_namedAnchShrink_m205B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ ops.length, NamedAnchShrink_m205B Ω (Ωs k) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [h0]
      exact NamedAnchShrink_m205B.refl _
  | succ k ih =>
      intro hk
      exact NamedAnchShrink_m205B.trans (ih (by omega))
        (NamedAnchShrink_m205B.consAnonList (EvalOp.namedAnchShrink_m205B
          (hchain k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))))

/-- `Env.NamedAnchRooted_m201I` across a shrink keeping the anchor pairs. -/
theorem Env.NamedAnchRooted_m201I.of_shrink {Z : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.NamedAnchRooted_m201I Z Ω) (hs : NamedAnchShrink_m205B Ω Ω')
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.NamedAnchRooted_m201I Z Ω' := by
  intro x u' hmem
  obtain ⟨u, hm, -, -, hst⟩ := hs hmem
  exact (hst _ (h x u hm)).mono
    (Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha))

/-- `Env.NamedViewRooted_m201I` across a shrink keeping the anchor pairs. -/
theorem Env.NamedViewRooted_m201I.of_shrink {Z : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.NamedViewRooted_m201I Z Ω) (hs : NamedAnchShrink_m205B Ω Ω')
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.NamedViewRooted_m201I Z Ω' := by
  intro x u' hmem
  obtain ⟨u, hm, hb, -, -⟩ := hs hmem
  exact hb.trans ((h x u hm).trans
    (Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha)))

/-- **Step B, the function-pointer operand**: the BC-view and anchor rooted forms at the caller's
    environment `Ω` are kept across the evaluation of the function-pointer operand (it only moves
    values out, and a function pointer holds no folded value; twin of
    `Env.NamedInitRooted.of_fnPtr_operand`). -/
theorem Env.anchViewRooted_of_fnPtr_operand_m205B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω₁ : Env} {op : BC.Operand} {f : String} {τs : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty} (hi : Env.SimInvariant D Δ Γ [] Ω)
    (heop : EvalOp D Δ Γ' Ω op (.fnPtr f τs τ_fn τ_fn_0) Ω₁) :
    Env.NamedViewRooted_m201I Γ.live Ω₁ ∧ Env.NamedAnchRooted_m201I Γ.live Ω₁ := by
  have ha : ∀ p ∈ Ω.anchors, p ∈ Ω₁.anchors := by
    refine Env.anchors_mem_of_folds fun fd hfd => ?_
    have hm := (EvalOp.folds_perm_fnPtr heop rfl).mem_iff.mpr hfd
    rw [Env.folds_consAnon] at hm
    simpa [Value.folds] using hm
  exact ⟨(Env.namedViewRooted_of_inv_m205B hi).of_shrink (EvalOp.namedAnchShrink_m205B heop) ha,
    (Env.namedAnchRooted_of_inv_m201I hi).of_shrink (EvalOp.namedAnchShrink_m205B heop) ha⟩

/-! ### Step C: the joint premise of the field `anch` at the callee's entry -/

/-- **Step C, the entry premises** (m201I's `Call.callerAnch_entry_m201I`, with the shrink relation
    of step B): from the three rooted forms at the caller's environment `Ω`, whose named bindings
    shrink to those of the frames below the callee's at its entry `Ω_e`, the anchor pairs being
    kept. -/
theorem Env.callerAnch_entry_m205B {Z : Finset Lifetime} {Ω Ω_e : Env}
    (hinit : Env.NamedInitRooted Z Ω) (hview : Env.NamedViewRooted_m201I Z Ω)
    (hanch : Env.NamedAnchRooted_m201I Z Ω)
    (hshrink : NamedAnchShrink_m205B Ω Ω_e.outFrames)
    (hanc : ∀ q ∈ Ω.anchors, q ∈ Ω_e.anchors) :
    Env.OuterFrzB_m155I Z 0 Ω_e ∧ Env.OuterAnchFrzP_m155I Z 0 Ω_e := by
  have hmono : Z ∪ Ω.reach Z ⊆ Z ∪ Ω_e.reach Z :=
    Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl hanc)
  refine ⟨fun y v hm => ?_, fun y v hm => ?_⟩
  · obtain ⟨u, hu, ht, hin, -⟩ :=
      hshrink (by simpa only [zero_add, Function.iterate_one] using hm)
    exact (Finset.union_subset (ht.trans (hview y u hu)) (hin.trans (hinit y u hu))).trans hmono
  · obtain ⟨u, hu, -, -, hst⟩ :=
      hshrink (by simpa only [zero_add, Function.iterate_one] using hm)
    exact (hst _ (hanch y u hu)).mono hmono

/-- **Step C, the restore**: a binding kept by the callee (`KeptBinding`: `u` is `w` or its strict
    view, `w` of the erasure of the body's binding `r`) keeps the peeled per-root form, against any
    set (the body of `Value.AnchStep_m155I.layout_m166A`, whose target-set premise is not used). -/
theorem Value.AnchStoredP_m155I.layout_m205B {G : Finset Lifetime} {r w u : Value}
    (h : r.AnchStoredP_m155I G) (hew : w.eraseTypes = r.eraseTypes)
    (hu : u = w ∨ u = w.strictView) : u.AnchStoredP_m155I G := by
  have hw : w.AnchStoredP_m155I G := by
    unfold Value.AnchStoredP_m155I at h ⊢
    refine h.of_eraseTypes_m166A ?_
    rw [← Value.peelW_eraseTypes_m166A, ← Value.peelW_eraseTypes_m166A, hew]
  rcases hu with rfl | rfl
  · exact hw
  · unfold Value.AnchStoredP_m155I at hw ⊢
    rwa [Value.peelW_strictView_m155I]

end BorrowCheck.LLBCA.Call

end
