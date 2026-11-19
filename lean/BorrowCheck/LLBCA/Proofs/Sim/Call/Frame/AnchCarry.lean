module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchCarryDef

@[expose] public section

/-!
# The per-depth anchor carry (rounds m154D, m155I, m161I; ported in round m167B)

The return owes the caller's `outer_anchor` (`Env.OuterAnchStoredP_m155I`) in the caller's context
`Γ`, whose frozen set is smaller than the callee's: the callee's own stored conjunct reads the
caller's outer frames against the callee's frozen lifetimes and cannot give it. As for the
initial-lifetime half of `outer_frozen` (`Env.OuterFrz`, `Env.FrzCarry`), the fact is carried per
depth across the callee's run, jointly with the BC-view half of `outer_frozen` at the same depth
(m155I's joint form: the only reader of the BC-view half is the virtual-mutable-loan wrap, whose
new anchor lifetime lies in the root's BC view):
* `Env.OuterFrzB_m155I F k Ω`: the BC views and initial lifetimes of the named bindings of the
  frames below `Env.outFrames^[k] Ω` lie in `F` and the lifetimes reached from `F`;
* `Env.OuterAnchFrzP_m155I F k Ω`: those bindings satisfy the peeled per-root form of
  `outer_anchor` (`Value.AnchStoredP_m155I`) against the same set;
* `Env.AnchCarryP_m155I L Ω Ω'`: both halves are carried, at every depth, for every `F ⊆ L k`
  (the field `anch` of `Env.KillCarry`).

The definitions are in `Environment/AnchCarryDef.lean` (upstream of the invariant kit). This
file has the generic lemmas (`refl`, `trans`, `mono`, `of_outFrames_eq`,
`of_bindingsRel_m167B`, `of_envWrite_m167B`), the depth ↔ binding-index lemmas, the consumer at the
return (`Env.OuterAnchFrzP_m155I.toReturn_m167B`, `Env.ReturnAnchCarryP_m167B.outerAnch`) and the
seed at the call entry (`Env.anchSeed_m167B`). The End-step producer is in
`Call/Frame/AnchEndCarry.lean`.
-/

namespace BorrowCheck.LLBCA

/-- What a producer rewriting one outer named root `v` into `v'` owes for the carry: no new BC
    view or initial lifetime, and the peeled per-root form kept (`Value.AnchStep_m155I`). -/
def Value.AnchRootStep_m167B (v v' : Value) : Prop :=
  v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts ∧ v.AnchStep_m155I v'

theorem Value.AnchRootStep_m167B.refl (v : Value) : v.AnchRootStep_m167B v :=
  ⟨subset_rfl, Value.AnchStep_m155I.refl v⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

theorem Env.AnchCarryP_m155I.refl (L : Nat → Finset Lifetime) (Ω : Env) :
    Env.AnchCarryP_m155I L Ω Ω :=
  fun _ _ _ hb ha => ⟨hb, ha⟩

theorem Env.AnchCarryP_m155I.trans {L : Nat → Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.AnchCarryP_m155I L Ω Ω₁) (h₂ : Env.AnchCarryP_m155I L Ω₁ Ω₂) :
    Env.AnchCarryP_m155I L Ω Ω₂ := by
  intro k F hF hb ha
  obtain ⟨hb₁, ha₁⟩ := h₁ k F hF hb ha
  exact h₂ k F hF hb₁ ha₁

theorem Env.AnchCarryP_m155I.mono {L L' : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.AnchCarryP_m155I L Ω Ω') (hL : ∀ k, L' k ⊆ L k) : Env.AnchCarryP_m155I L' Ω Ω' :=
  fun k F hF => h k F (hF.trans (hL k))

/-- The carry across a step keeping the outer frames and the anchor pairs (twin of
    `Env.FrzCarry.of_outFrames_eq`). -/
theorem Env.AnchCarryP_m155I.of_outFrames_eq {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.AnchCarryP_m155I L Ω Ω' := by
  intro k F _ hb hA
  have hmono : F ∪ Ω.reach F ⊆ F ∪ Ω'.reach F :=
    Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha)
  refine ⟨fun x v hm => ?_, fun x root hm => ?_⟩
  · rw [Function.iterate_succ_apply, hout, ← Function.iterate_succ_apply] at hm
    exact (hb x v hm).trans hmono
  · rw [Function.iterate_succ_apply, hout, ← Function.iterate_succ_apply] at hm
    exact (hA x root hm).mono hmono

/-! ### Depths and binding indices -/

theorem Env.outOffset_of_frames_m167B : ∀ (k : Nat) {Ω Ω' : Env}, Ω.frames = Ω'.frames →
    Env.outOffset k Ω = Env.outOffset k Ω'
  | 0, _, _, _ => rfl
  | k + 1, Ω, Ω', h => by
      simp only [Env.outOffset, Env.curFrame_bindings_length_of_frames h,
        Env.outOffset_of_frames_m167B k (Env.outFrames_frames_of_frames h)]

theorem Env.curFrame_le_outOffset_m167B (k : Nat) (Ω : Env) :
    Ω.curFrame.bindings.length ≤ Env.outOffset (k + 1) Ω := by
  simp only [Env.outOffset]
  omega

/-- A binding of the frames below depth `k` is a binding of `Ω` at an index from the offset
    on. -/
theorem Env.mem_iterate_outFrames_iff_m167B {k : Nat} {Ω : Env} {p : Binder × Value} :
    p ∈ (Env.outFrames^[k] Ω).bindings ↔
      ∃ i, Env.outOffset k Ω ≤ i ∧ Ω.bindings[i]? = some p := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨Env.outOffset k Ω + j, Nat.le_add_right _ _,
      (Env.iterate_outFrames_getElem? k Ω j).symm.trans hj⟩
  · rintro ⟨i, hi, hget⟩
    refine ⟨i - Env.outOffset k Ω, ?_⟩
    have h := Env.iterate_outFrames_getElem? k Ω (i - Env.outOffset k Ω)
    rw [Nat.add_sub_cancel' hi] at h
    exact h.trans hget

/-! ### The generic producers -/

/-- **The generic producer for in-place rewrites of the outer bindings** (retargets, refinements,
    drops, renamings; twin of `Env.FrzCarry.of_bindings`): the frames keep their shape, each outer
    binding keeps its binder and its root takes a root step (`Value.AnchRootStep_m167B`), and the
    anchor pairs are kept. -/
theorem Env.AnchCarryP_m155I.of_bindingsRel_m167B {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Ω.curFrame.bindings.length ≤ i →
      Option.Rel (fun p q : Binder × Value => p.fst = q.fst ∧ p.snd.AnchRootStep_m167B q.snd)
        Ω.bindings[i]? Ω'.bindings[i]?)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.AnchCarryP_m155I L Ω Ω' := by
  intro k F _ hB hA
  have hmono : F ∪ Ω.reach F ⊆ F ∪ Ω'.reach F :=
    Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha)
  have key : ∀ x v', (BC.Binder.named x, v') ∈ (Env.outFrames^[k + 1] Ω').bindings →
      ∃ v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings ∧
        v.AnchRootStep_m167B v' := by
    intro x v' hm
    obtain ⟨i, hi, hget'⟩ := Env.mem_iterate_outFrames_iff_m167B.mp hm
    rw [← Env.outOffset_of_frames_m167B (k + 1) hfr] at hi
    have hr := hb i ((Env.curFrame_le_outOffset_m167B k Ω).trans hi)
    rw [hget'] at hr
    generalize hget : Ω.bindings[i]? = o at hr
    cases hr with
    | some hpq =>
        rename_i p
        obtain ⟨b, v⟩ := p
        obtain ⟨hb', hstep⟩ := hpq
        change b = BC.Binder.named x at hb'
        subst hb'
        exact ⟨v, Env.mem_iterate_outFrames_iff_m167B.mpr ⟨i, hi, hget⟩, hstep⟩
  refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
  · obtain ⟨v, hv, hsub, -⟩ := key x v' hm
    exact hsub.trans ((hB x v hv).trans hmono)
  · obtain ⟨v, hv, hsub, hstep⟩ := key x v' hm
    exact (hstep _ (hsub.trans (hB x v hv)) (hA x v hv)).mono hmono

/-- **The carry across one write** (twin of `Env.FrzCarry.of_write`): when the write lands in an
    outer frame, the written root takes a root step. -/
theorem Env.AnchCarryP_m155I.of_envWrite_m167B {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {old nt : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hroot : Ω.curFrame.bindings.length ≤ π.pos → ∀ root out, Ω.lookup π.pos = some root →
      Read root π.projs old → Write root π.projs nt out → root.AnchRootStep_m167B out)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.AnchCarryP_m155I L Ω Ω' := by
  cases hw with
  | @base root root' hlook hwr hΩ =>
  subst hΩ
  obtain ⟨hlook', hrd⟩ := hr
  have hroot0 := Option.some.inj (hlook.symm.trans hlook')
  subst hroot0
  obtain ⟨⟨b, root₀⟩, hget, hroot₀⟩ := Option.map_eq_some_iff.mp hlook
  change root₀ = root at hroot₀
  subst root₀
  refine Env.AnchCarryP_m155I.of_bindingsRel_m167B (Env.frames_update Ω π.pos root').symm
    (fun i hi => ?_) ha
  rw [Env.bindings_update Ω π.pos root' hget]
  have hπlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hiπ : i = π.pos
  · subst hiπ
    rw [List.getElem?_set_self hπlt, hget]
    exact Option.Rel.some ⟨rfl, hroot hi root root' hlook hrd hwr⟩
  · rw [List.getElem?_set_ne (Ne.symm hiπ)]
    cases Ω.bindings[i]? with
    | none => exact Option.Rel.none
    | some p => exact Option.Rel.some ⟨rfl, Value.AnchRootStep_m167B.refl p.snd⟩

/-- **The carry across one rewritten binding** `Ω.update p out` (the shape of the walk and exit
    producers): when the binding is in an outer frame, its root takes a root step. -/
theorem Env.AnchCarryP_m155I.of_update_m167B {L : Nat → Finset Lifetime} {Ω : Env} {p : Nat}
    {root out : Value} (hl : Ω.lookup p = some root)
    (hstep : Ω.curFrame.bindings.length ≤ p → root.AnchRootStep_m167B out)
    (ha : ∀ q ∈ Ω.anchors, q ∈ (Ω.update p out).anchors) :
    Env.AnchCarryP_m155I L Ω (Ω.update p out) := by
  obtain ⟨⟨b, root₀⟩, hget, hroot₀⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot₀
  subst root₀
  refine Env.AnchCarryP_m155I.of_bindingsRel_m167B (Env.frames_update Ω p out).symm
    (fun i hi => ?_) ha
  rw [Env.bindings_update Ω p out hget]
  have hplt : p < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hip : i = p
  · subst hip
    rw [List.getElem?_set_self hplt, hget]
    exact Option.Rel.some ⟨rfl, hstep hi⟩
  · rw [List.getElem?_set_ne (Ne.symm hip)]
    cases Ω.bindings[i]? with
    | none => exact Option.Rel.none
    | some q => exact Option.Rel.some ⟨rfl, Value.AnchRootStep_m167B.refl q.snd⟩

/-- A root step from a write that keeps the root's BC view and adds no initial lifetime at the
    written node. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchRootStep_m167B.of_write {root out old nt : Value}
    {W : PathElems} (hr : Read root W old) (hw : Write root W nt out)
    (hbc : out.toBC.lifetimes ⊆ root.toBC.lifetimes) (hinit : nt.initLfts ⊆ old.initLfts)
    (hstep : root.AnchStep_m155I out) : root.AnchRootStep_m167B out :=
  ⟨Finset.union_subset_union hbc (Write.initLfts_mono hw hr hinit), hstep⟩

/-- **The leaf class** as a root step: a node without visible children nor anchor, with no more
    BC lifetimes and initial lifetimes than the overwritten node. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchRootStep_m167B.leaf {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hdir : ∀ G : Finset Lifetime, out.toBC.lifetimes ∪ out.initLfts ⊆ G →
      nt.AnchChildOk_m148I (· ∈ G))
    (hbc : nt.toBC.lifetimes ⊆ old.toBC.lifetimes) (hinit : nt.initLfts ⊆ old.initLfts) :
    root.AnchRootStep_m167B out :=
  Value.AnchRootStep_m167B.of_write hr hw (Write.toBC_lifetimes_mono hw hr hbc) hinit
    (Value.AnchStep_m155I.leaf_m158I hr hw hv harl hdir)

/-- **The fold class** as a root step: a folded value rewritten in its fields only. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchRootStep_m167B.fold {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hr : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : Write root Q (.adt T n false h τs vs' ηs ζ φ) out) : root.AnchRootStep_m167B out :=
  Value.AnchRootStep_m167B.of_write hr hw
    (Write.toBC_lifetimes_mono hw hr (by
      show (Value.adt T n false h τs vs' ηs ζ φ).toBC.lifetimes ⊆
        (Value.adt T n false h τs vs ηs ζ φ).toBC.lifetimes
      cases h with
      | none => simp [Value.toBC]
      | some p =>
          obtain ⟨αs, θ⟩ := p
          simp [Value.toBC]))
    (by simp [Value.initLfts]) (Value.AnchStep_m155I.fold_m158I hr hw)

/-! ### The consumer at the return and the seed at the entry -/

/-- **The return carry of `outer_anchor`** (twin of `Env.ReturnFrzCarry`): the named bindings of
    the frames below the caller satisfy the peeled per-root form against the caller's frozen set
    and the lifetimes it reaches in the environment after the pop. -/
def Env.ReturnAnchCarryP_m167B (Γ : BC.LftCtx) (held : List Value) (Ω_r : Env) : Prop :=
  ∀ x v', (BC.Binder.named x, v') ∈ Ω_r.popFrame.outFrames.bindings →
    v'.AnchStoredP_m155I (Γ.frozen ∪ Env.frz Γ (Env.consAnonList held Ω_r.popFrame))

/-- The return carry is the caller's `outer_anchor` after the pop. -/
theorem Env.ReturnAnchCarryP_m167B.outerAnch {Γ : BC.LftCtx} {held : List Value} {Ω_r : Env}
    (h : Env.ReturnAnchCarryP_m167B Γ held Ω_r) :
    Env.OuterAnchStoredP_m155I Γ (Env.consAnonList held Ω_r.popFrame) := by
  intro x v hm
  rw [Env.outFrames_consAnonList_m151D] at hm
  rw [Env.hctx_frozen]
  exact h x v hm

/-- **The return carry from the carried anchor half at depth 1** (the frames below the caller,
    seen from the callee's body), when the pop leaves those frames and keeps the anchor pairs. -/
theorem Env.OuterAnchFrzP_m155I.toReturn_m167B {Γ : BC.LftCtx} {held : List Value}
    {Ω_b Ω_r : Env} (h : Env.OuterAnchFrzP_m155I Γ.frozen 1 Ω_b)
    (hout : Ω_r.popFrame.outFrames = Env.outFrames^[2] Ω_b)
    (ha : ∀ p ∈ Ω_b.anchors, p ∈ (Env.consAnonList held Ω_r.popFrame).anchors) :
    Env.ReturnAnchCarryP_m167B Γ held Ω_r := by
  intro x v hm
  rw [hout] at hm
  exact (h x v hm).mono
    (Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha))

/-- **The seed at the call entry**: both halves at depth 1 of the entry environment `Ω_e`, from
    the caller's stored `outer_frozen` and `outer_anchor` at the entry source `Ω_s`. -/
theorem Env.anchSeed_m167B {Γ : BC.LftCtx} {Ω_s Ω_e : Env}
    (hout : Ω_e.outFrames.outFrames = Ω_s.outFrames)
    (ha : ∀ p ∈ Ω_s.anchors, p ∈ Ω_e.anchors)
    (hF : Env.OuterFrozen Γ Ω_s) (hA : Env.OuterAnchStoredP_m155I Γ Ω_s) :
    Env.OuterFrzB_m155I Γ.frozen 1 Ω_e ∧ Env.OuterAnchFrzP_m155I Γ.frozen 1 Ω_e := by
  have hmono : (Env.hctx Γ Ω_s).frozen ⊆ Γ.frozen ∪ Ω_e.reach Γ.frozen := by
    rw [Env.hctx_frozen]
    exact Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha)
  refine ⟨fun x v hm => ?_, fun x v hm => ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hout] at hm
    exact (hF x v hm).trans hmono
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hout] at hm
    exact (hA x v hm).mono hmono

end BorrowCheck.LLBCA.Call

end
