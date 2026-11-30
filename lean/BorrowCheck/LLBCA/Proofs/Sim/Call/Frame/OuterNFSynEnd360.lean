module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKit360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersRun229
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndLand285

@[expose] public section

/-! # `outer_nf_syn` across the End's runtime cleanup, metadata End and dead-hidden cleanup (round m360A)

Proof-only (`reports/bc3-wA-m360.md`, goal 1). From `sim_inv`'s field `outer_nf_syn` at the End's
entry, the clause holds at the start of the post-phase walk
(`Env.OuterNFSyn_m349I.walkStart_m360A`), with no row:
* along the ending of the hard shared borrows and the checked End run the clause is carried with
  the chain read in the End's entry environment (`Env.OuterNFSynIn_m360A`), together with a
  companion fact for the soft slots (`Env.OuterSoftSyn_m360A`: every outer cyclic mutable loan,
  cyclic reserved borrow and reserved borrow with `res = false` is off the folded spines or in
  activated content; at the entry from `ClosedCycles` and validity);
* every rule of `DirectReorgEnd` (`DirectReorgEnd.runSyn_m360A`): the kill / keep / view resets are
  leaves or same-shape rewrites; every give-back writes the given-back content at a FREE slot
  (`Env.SlotFreeAt_m360A`): a hard or soft loan of a dying lifetime (not frozen, not hidden: the
  clause itself), a soft slot (the companion fact), carried across the step's first write when the
  two paths are disjoint; ReorgEnd-ReservedBorrow-Activate at `res = true` writes an activated
  reserved borrow (everything below it is activated content);
* the metadata End keeps subjects, spines, activated contents and hiding folds
  (`Value.LandSubjectAt.endBack_m58A`, `Value.EndLifetimes.foldedSpineAlong_back_tu`,
  `Value.InArlArbContent.endShape`, `Value.InsideFoldedHidingChainAlong.endShape`); the dead-hidden
  cleanup removes shared loans (`Value.dropDeadHidden_chain_tuD`), each removal keeping the three
  disjuncts at the shifted path (`Value.FoldedSpineAlong.slFwd_tuD`, `Value.InArlArbContent.slBack_tuD`,
  `Value.InsideFoldedHidingChainAlong.slBack_tuD`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The soft-slot companion fact -/

/-- Proof-only (round m360A): **the soft slots of the outer named bindings are free** (off the
    folded spines or in activated content). -/
def Env.OuterSoftSyn_m360A (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    n.SoftSlotC_m210C → root.SynFree_m360A P

/-- A soft slot has nothing strictly below it. -/
theorem Value.SoftSlotC_m210C.leaf_m360A {m y : Value} {Z : PathElems} (h : m.SoftSlotC_m210C)
    (hZ : Z ≠ []) (hr : Read m Z y) : False := by
  cases Z with
  | nil => exact hZ rfl
  | cons e T =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [h.childAt_none_m284A e] at hc
      cases hc

/-- **The companion fact across the update of one binding by a write**: a soft slot below the
    written node is free by `hxs`; any other one is an old one. -/
theorem Env.OuterSoftSyn_m360A.update_m360A {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.OuterSoftSyn_m360A Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      ∀ Y n, Read x Y n → n.SoftSlotC_m210C → out.SynFree_m360A (W ++ Y)) :
    Env.OuterSoftSyn_m360A (Ω.update i out) := by
  intro j x' r P n hj hb hr hn
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨w, hrw, hwn⟩ := Read.split hr
      obtain rfl := Read.det hrw hw.readback
      exact hxs hj x' rfl Y n hwn hn
    · obtain ⟨n', hrn', hk⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hm) hr hWP
      rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact (h j x' root P n' hj hget hrn' hn).write_m360A hm hw hWP
      · obtain ⟨y, hy⟩ := Write.read_source_tuD hwZ
        exact (hn.leaf_m360A hZ hy).elim
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P n hj hb hr hn

/-- **The companion fact across a write at a free slot.** -/
theorem Env.OuterSoftSyn_m360A.slotWrite_m360A {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.OuterSoftSyn_m360A Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' → root.SynFree_m360A W) :
    Env.OuterSoftSyn_m360A (Ω.update i out) :=
  h.update_m360A hget hm hw fun hi x' hx Y _ _ _ => (hs hi x' hx).arrival_m360A hm hw Y

/-- **The companion fact across a gated write**: the written node is a soft slot only if the old
    node is (`hat`), its deeper soft slots are off its folded spines or in its activated content. -/
theorem Env.OuterSoftSyn_m360A.writeGate_m360A {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.OuterSoftSyn_m360A Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y n, Read x (e :: Y) n → n.SoftSlotC_m210C →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : x.SoftSlotC_m210C → u.SoftSlotC_m210C) : Env.OuterSoftSyn_m360A (Ω.update i out) := by
  refine h.update_m360A hget hm hw fun hi x' hx Y n hr hn => ?_
  subst hx
  cases Y with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      rw [List.append_nil]
      exact (h i x' root W u hi hget hm (hat hn)).write_at_m360A hm hw
  | cons e Y =>
      rcases hbelow e Y n hr hn with hns | harl
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      · obtain ⟨Q₀, R, v, hEq, hru, hv⟩ := harl
        exact .inr ⟨W ++ Q₀, R, v, by rw [hEq, List.append_assoc], hw.readback.append hru, hv⟩

/-- **The companion fact across a same-shape rewrite** (the soft slots of the target are read in
    the source at the same path). -/
theorem Env.OuterSoftSyn_m360A.update_same_m360A {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out x n : Value} {W : PathElems}
    (h : Env.OuterSoftSyn_m360A Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hSo : x.SoftSlotC_m210C → n.SoftSlotC_m210C) :
    Env.OuterSoftSyn_m360A (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P m hj hb hrm hm
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hfree : root.SynFree_m360A P := by
      obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
      rcases hk with ⟨-, hmx, hmn⟩ | hmm | ⟨Z, -, hZ, hwZ⟩
      · rw [hmn] at hrm'
        rw [hmx] at hm
        exact h j x' root P n hj hget hrm' (hSo hm)
      · rw [hmm] at hrm'
        exact h j x' root P m hj hget hrm' hm
      · obtain ⟨y, hy⟩ := Write.read_source_tuD hwZ
        exact (hm.leaf_m360A hZ hy).elim
    rcases hfree with hns | harl
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (hArl P harl)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P m hj hb hrm hm

/-! ### Environment-level forms -/

/-- An environment write is a write of one binding. -/
theorem EnvWrite.decomp_m360A {Ω Ω' : Env} {π : Path} {x : Value} (hw : EnvWrite Ω π x Ω') :
    ∃ (b : BC.Binder) (root out u : Value), Ω.bindings[π.pos]? = some (b, root) ∧
      Read root π.projs u ∧ Write root π.projs x out ∧ Ω' = Ω.update π.pos out := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot
      obtain ⟨u, hu⟩ := Write.read_source_tuD hwr
      exact ⟨b, root₀, out, u, hget, hu, hwr, hΩ⟩

/-- An environment read and write at the same path read the written binding's old node. -/
theorem EnvWrite.decompR_m360A {Ω Ω' : Env} {π : Path} {x u : Value} (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') :
    ∃ (b : BC.Binder) (root out : Value), Ω.bindings[π.pos]? = some (b, root) ∧
      Read root π.projs u ∧ Write root π.projs x out ∧ Ω' = Ω.update π.pos out := by
  obtain ⟨b, root, out, u', hget, -, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      rw [hl'] at hl
      cases hl
      exact ⟨b, root, out, hget, hrd, hwr, rfl⟩

/-- Proof-only (round m360A): **the slot at `π` is free** (when it is a named binding outside the
    current frame). -/
def Env.SlotFreeAt_m360A (Ω : Env) (π : Path) : Prop :=
  ∀ (x : String) (root : Value), Ω.curFrame.bindings.length ≤ π.pos →
    Ω.bindings[π.pos]? = some (.named x, root) → root.SynFree_m360A π.projs

/-- A free slot stays free across a write at a disjoint path. -/
theorem Env.SlotFreeAt_m360A.envWrite_m360A {a Ω₁ : Env} {π_b π_l : Path} {x₁ : Value}
    (h : Env.SlotFreeAt_m360A a π_l) (hw : EnvWrite a π_b x₁ Ω₁)
    (hdisj : Path.Disjoint π_b π_l) : Env.SlotFreeAt_m360A Ω₁ π_l := by
  obtain ⟨b, root₀, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  intro x root hi hb
  rw [Env.curFrame_bindings_length_update] at hi
  have hlt : π_b.pos < a.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [Env.bindings_update a π_b.pos out hget] at hb
  by_cases hp : π_b.pos = π_l.pos
  · rw [← hp, List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact (h x root₀ hi (hp ▸ hget)).write_m360A hu hwr fun h' => hdisj.1 ⟨hp, h'⟩
  · rw [List.getElem?_set_ne hp] at hb
    exact h x root hi hb

/-- **A slot from the clause**: a landing subject of a lifetime neither frozen nor hidden. -/
theorem Env.OuterNFSynIn_m360A.slotAt_m360A {Γ : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) {π : Path} {u : Value} {a : Lifetime}
    (hr : EnvRead Ω π u) (hu : u.LandSubjectAt [] a) (hf : a ∉ Γ.frozen) (hh : a ∉ Ω.hidden)
    (hhE : a ∉ E.hidden) : Env.SlotFreeAt_m360A Ω π := by
  intro x root hi hb
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      exact h.slot_m360A hi hb (Value.LandSubjectAt.of_read_tuD hrd hu) hf hh hhE

/-- **A slot from the companion fact**: a soft slot. -/
theorem Env.OuterSoftSyn_m360A.slotAt_m360A {Ω : Env} (h : Env.OuterSoftSyn_m360A Ω)
    {π : Path} {u : Value} (hr : EnvRead Ω π u) (hu : u.SoftSlotC_m210C) :
    Env.SlotFreeAt_m360A Ω π := by
  intro x root hi hb
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      exact h π.pos x root π.projs u hi hb hrd hu

/-- Proof-only (round m360A): **the run fact**: the clause (chain read in `E`) and its soft-slot
    companion. -/
def Env.RunSyn_m360A (Γ : BC.LftCtx) (E Ω : Env) : Prop :=
  Env.OuterNFSynIn_m360A Γ E Ω ∧ Env.OuterSoftSyn_m360A Ω

/-- The run fact across a write at a free slot. -/
theorem Env.RunSyn_m360A.envSlot_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.RunSyn_m360A Γ E Ω) (hw : EnvWrite Ω π x Ω') (hs : Env.SlotFreeAt_m360A Ω π) :
    Env.RunSyn_m360A Γ E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  have hs' : Ω.curFrame.bindings.length ≤ π.pos → ∀ x', b = .named x' →
      root.SynFree_m360A π.projs := fun hi x' hx => by
    subst hx
    exact hs x' root hi hget
  exact ⟨h.1.slotWrite_m360A hget hu hwr hs', h.2.slotWrite_m360A hget hu hwr hs'⟩

/-- The run fact across the write of a leaf that is no landing subject and no soft slot. -/
theorem Env.RunSyn_m360A.envLeaf_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.RunSyn_m360A Γ E Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxs : ¬ x.SoftSlotC_m210C) : Env.RunSyn_m360A Γ E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact ⟨h.1.leaf_m360A hget hu hwr hxS hxL,
    h.2.writeGate_m360A hget hu hwr (fun e Y _ _ _ => .inl (hxS e Y)) fun hx => absurd hx hxs⟩

/-- The run fact across a gated write. -/
theorem Env.RunSyn_m360A.envGate_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.RunSyn_m360A Γ E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ a, x.LandSubjectAt [] a → u.LandSubjectAt [] a)
    (hbelowS : ∀ e Y n, Read x (e :: Y) n → n.SoftSlotC_m210C →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hatS : x.SoftSlotC_m210C → u.SoftSlotC_m210C) : Env.RunSyn_m360A Γ E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact ⟨h.1.writeGate_m360A hget hu hwr hbelow hat, h.2.writeGate_m360A hget hu hwr hbelowS hatS⟩

/-- The run fact across a same-shape rewrite. -/
theorem Env.RunSyn_m360A.envSame_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.RunSyn_m360A Γ E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u) (hA : Value.AnchorHeadEqTuD u x)
    (hL : ∀ a, x.HardLoanAt [] a → u.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → u.SoftNode a)
    (hSo : x.SoftSlotC_m210C → u.SoftSlotC_m210C) : Env.RunSyn_m360A Γ E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  have hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S :=
    fun S hS' => hS'.write_same_tuD hwr hu hH hA
  exact ⟨h.1.update_same_m360A hget hwr hu hH hH' hArl hL hS,
    h.2.update_same_m360A hget hwr hu hH' hArl hSo⟩

/-! ### Node facts -/

/-- A node of which every child is below an activated reserved borrow's `.loan` edge: everything
    below an activated reserved borrow is activated content. -/
theorem Value.arb_below_m360A {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value} {e : PathElem}
    {Y : PathElems} {n : Value} (hr : Read (.activatedResBorrow α τ_p β τ_f c) (e :: Y) n) :
    (Value.activatedResBorrow α τ_p β τ_f c).InArlArbContent (e :: Y) := by
  obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hr
  cases e with
  | loan => exact ⟨[], Y, _, rfl, .base rfl rfl, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hy

/-- A node with no child has no landing subject below it. -/
theorem Value.noChild_below_m360A {x : Value} (hc : ∀ e, x.childAt e = none) {e : PathElem}
    {Y : PathElems} {n : Value} (hr : Read x (e :: Y) n) : False := by
  obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hr
  rw [hc e] at hy
  cases hy

/-- `LftDead G (some α₀)` is `α₀ ∉ G.live`. -/
theorem Env.notLive_of_dead_m360A {G : BC.LftCtx} {α₀ : Lifetime}
    (h : BC.LftDead G (some α₀)) : α₀ ∉ G.live := by
  cases h with
  | dead he hn => cases he; exact hn
  | emptyDead he => cases he

/-- No landing subject, by the four node kinds. -/
theorem Value.noSubj_m360A {x : Value}
    (hML : ∀ vis ℓ α₀ α τ_f τs, x ≠ .mutLoan vis ℓ α₀ α τ_f τs)
    (hVML : ∀ α₀ α v τ_f τs, x ≠ .virtualMutLoan α₀ α v τ_f τs)
    (hRL : ∀ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, x ≠ .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
    (hCRL : ∀ vis ℓ Α_c a β τ_f τs v_c, x ≠ .cyclicResLoan vis ℓ Α_c a β τ_f τs v_c) :
    ∀ a, ¬ x.LandSubjectAt [] a :=
  Value.not_landSubjectAt_nil_m354A hML hVML hRL hCRL

/-- The node kinds that can be landing subjects. -/
def Value.isSubj_m360A : Value → Bool
  | .mutLoan .. | .virtualMutLoan .. | .resLoan .. | .cyclicResLoan .. => true
  | _ => false

/-- A node of another kind is no landing subject. -/
theorem Value.noSubj_of_m360A {x : Value} (hx : x.isSubj_m360A = false) :
    ∀ a, ¬ x.LandSubjectAt [] a := by
  intro a h
  rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | hsn
  · simp [Value.isSubj_m360A] at hx
  · simp [Value.isSubj_m360A] at hx
  · simp [Value.isSubj_m360A] at hx
  · cases x with
    | resLoan => simp [Value.isSubj_m360A] at hx
    | cyclicResLoan => simp [Value.isSubj_m360A] at hx
    | _ => simp [Value.SoftNode] at hsn

/-- The run fact across a same-shape rewrite whose new node is no landing subject. -/
theorem Env.RunSyn_m360A.envSameNo_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.RunSyn_m360A Γ E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u) (hA : Value.AnchorHeadEqTuD u x)
    (hx : x.isSubj_m360A = false) (hxs : x.isSoftC_m284A = false) : Env.RunSyn_m360A Γ E Ω' :=
  h.envSame_m360A hr hw hH hH' hA (fun a hl => absurd (.inl hl) (Value.noSubj_of_m360A hx a))
    (fun a hs => absurd (.inr (Value.softLoanAt_iff.mpr ⟨x, .base rfl rfl, hs⟩))
      (Value.noSubj_of_m360A hx a))
    fun hs => absurd hs (Value.not_softC_m284A hxs)

/-- The run fact across the write of a childless node that is no landing subject and that is a
    soft slot only if the old node is. -/
theorem Env.RunSyn_m360A.envBare_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.RunSyn_m360A Γ E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = none) (hx : x.isSubj_m360A = false)
    (hatS : x.SoftSlotC_m210C → u.SoftSlotC_m210C) : Env.RunSyn_m360A Γ E Ω' :=
  h.envGate_m360A hr hw
    (fun e Y a hl => by
      obtain ⟨n, hrn, -⟩ := hl.split_tuD
      exact (Value.noChild_below_m360A hc hrn).elim)
    (fun a hl => absurd hl (Value.noSubj_of_m360A hx a))
    (fun e Y n hrn _ => (Value.noChild_below_m360A hc hrn).elim) hatS

/-! ### One step of the End run -/

/-- **The run fact across ReorgEnd-EnlargeCyclicSets** (both writes keep the node kind; the cyclic
    borrow's content is off every folded spine). -/
theorem EnlargeCyclicSets.runSyn_m360A {Γ G : BC.LftCtx} {E Ω Ω' : Env}
    (h : EnlargeCyclicSets G Ω Ω') (hR : Env.RunSyn_m360A Γ E Ω) : Env.RunSyn_m360A Γ E Ω' := by
  induction h with
  | refl => exact hR
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.envLeaf_m360A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.noSubj_m360A (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he))
            (Value.not_softC_m284A rfl)).envGate_m360A hl₁ hw₂
            (fun e Y a hl' => by
              obtain ⟨n, hrn, -⟩ := hl'.split_tuD
              exact (Value.noChild_below_m360A (fun e' => by
                cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                hrn).elim)
            (fun a hl' => absurd hl' (Value.noSubj_m360A (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he) a))
            (fun e Y n hr _ => (Value.noChild_below_m360A (fun e' => by
              cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr).elim)
            fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩
      | @reserved π_l π_b vis ℓ Α_c Α'_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τ_s τ'_s v_c Ω₁ hl hb _ _ hw₁
          hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          have hc : ∀ e, (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).childAt e =
              (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).childAt e := fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
          have hsp : ∀ e, (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).FoldedSpineAlong [e] ↔
              (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).FoldedSpineAlong [e] := fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
          have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_cyclicResLoan_tuD
            Value.inert_cyclicResLoan_tuD Iff.rfl
          have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
            Value.inert_cyclicResLoan_tuD Value.inert_cyclicResLoan_tuD Iff.rfl
          refine (ih.envSame_m360A hl hw₁ hhe.1 hhe'.1 hhe.2 (fun a hl' => ?_) (fun a hs => hs)
            fun hs => absurd hs (Value.not_softC_m284A rfl)).envGate_m360A hb₁ hw₂
            (fun e Y a hl' => by
              obtain ⟨n, hrn, -⟩ := hl'.split_tuD
              exact (Value.noChild_below_m360A (fun e' => by
                cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                hrn).elim)
            (fun a hl' => absurd hl' (Value.noSubj_m360A (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he) a))
            (fun e Y n hr _ => (Value.noChild_below_m360A (fun e' => by
              cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr).elim)
            fun _ => .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
          rcases Value.HardLoanAt.nil_cases_tuD hl' with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩
          · cases he
          · cases he
          · cases he

/-- **The run fact across one step of the End run** (every rule of `DirectReorgEnd`): leaves and
    same-shape rewrites keep it; every give-back writes its content at a free slot (a hard or soft
    loan of a dying lifetime, which is neither frozen nor hidden: `hdy`; or a soft slot), carried
    across the step's first write at a disjoint path. -/
theorem DirectReorgEnd.runSyn_m360A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {E a b : Env}
    (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunSyn_m360A Γ E a) : Env.RunSyn_m360A Γ E b := by
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | deadShrBorrow _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | shrBorrowKill _ _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | @shrLoan π vis ℓ α v hr _ hw =>
      have hc : ∀ e, (Value.shrLoan vis ℓ none v).childAt e = (Value.shrLoan vis ℓ α v).childAt e :=
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      have hsp : ∀ e, (Value.shrLoan vis ℓ α v).FoldedSpineAlong [e] ↔
          (Value.shrLoan vis ℓ none v).FoldedSpineAlong [e] := fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD
        Iff.rfl
      have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD Iff.rfl
      exact hR.envSameNo_m360A hr hw hhe.1 hhe'.1 hhe.2 rfl rfl
  | mutBorrowKeep hr _ _ hw =>
      exact hR.envSameNo_m360A hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD rfl rfl
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hR.envLeaf_m360A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
      exact h₁.envSlot_m360A hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hR.envSlot_m360A hw (hR.1.slotAt_m360A hl
        (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | @fakeMutLoan π α v hr _ hw =>
      have hc : ∀ e, (Value.fakeMutLoan none v).childAt e = (Value.fakeMutLoan α v).childAt e :=
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      have hsp : ∀ e, (Value.fakeMutLoan α v).FoldedSpineAlong [e] ↔
          (Value.fakeMutLoan none v).FoldedSpineAlong [e] := fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_fakeMutLoan_tuD
        Value.inert_fakeMutLoan_tuD Iff.rfl
      have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD Iff.rfl
      exact hR.envSameNo_m360A hr hw hhe.1 hhe'.1 hhe.2 rfl rfl
  | cyclicMutBorrowKeep _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | cyclicMutLoan hr _ hw =>
      exact hR.envBare_m360A hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl
        fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hR.envLeaf_m360A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
      exact h₁.envSlot_m360A hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hR.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hR.envLeaf_m360A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)
      exact h₁.envSlot_m360A hw₂ ((hR.2.slotAt_m360A hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite_m360A
        hw₁ hdisj)
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr _ _ hw =>
      refine hR.envBare_m360A hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl
        fun hs => ?_
      cases res with
      | false => exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
      | true => exact absurd hs (Value.not_softC_m284A rfl)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      have h₁ := hR.envSlot_m360A hw₁ (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot_m360A hw₂ ((hR.2.slotAt_m360A hb
            (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b
          exact h₁.envGate_m360A ((EnvWrite.read_disjoint hw₁ hdisj).mpr hb) hw₂
            (fun e Y a hl' => by
              obtain ⟨n, hrn, -⟩ := hl'.split_tuD
              exact .inr (Value.arb_below_m360A hrn))
            (fun a hl' => absurd hl' (Value.noSubj_of_m360A rfl a))
            (fun e Y n hrn _ => .inr (Value.arb_below_m360A hrn))
            fun hs => absurd hs (Value.not_softC_m284A rfl)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      exact hR.envSlot_m360A hw (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hR.envGate_m360A hl hw₁
        (fun e Y a hl' => by
          obtain ⟨n, hrn, -⟩ := hl'.split_tuD
          exact (Value.noChild_below_m360A (fun e' => by
            cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hrn).elim)
        (fun a hl' => by
          rcases Value.LandSubjectAt.nil_cases hl' with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
          · cases he
            exact .inr (.inr ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, .base rfl rfl⟩)
          · cases he
          · cases he
          · simp [Value.SoftNode] at hsn)
        (fun e Y n hrn _ => (Value.noChild_below_m360A (fun e' => by
          cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hrn).elim)
        fun hs => absurd hs (Value.not_softC_m284A rfl)
      exact h₁.envSlot_m360A hw₂ ((hR.2.slotAt_m360A hb
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hR.envSlot_m360A hw (hR.1.slotAt_m360A hl
        (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hdead hβ₀).1 (hdead hβ₀).2.1
        (hdead hβ₀).2.2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hR.envBare_m360A hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl
        fun _ => .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
  | activatedResBorrow hr _ _ hw =>
      exact hR.envSameNo_m360A hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 Value.headEq_activatedResBorrow_tuD.2 rfl rfl
  | resLoanKeep hr _ _ hw =>
      exact hR.envSame_m360A hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        Value.headEq_resLoan_tuD.2.1 Value.headEq_resLoan_tuD.2.2.1 Value.headEq_resLoan_tuD.2.2.2
        fun hs => absurd hs (Value.not_softC_m284A rfl)
  | activatedResLoan hr _ _ hw =>
      exact hR.envSameNo_m360A hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 Value.headEq_activatedResLoan_tuD.2 rfl rfl
  | enlargeCyclicSets he => exact EnlargeCyclicSets.runSyn_m360A he hR

/-! ### The run, the batch, the entry -/

/-- **The run fact along the End's checked run.** -/
theorem ReorgEnd.Checked.runSyn_m360A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {E Ω Ω' : Env}
    (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a →
      ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunSyn_m360A Γ E Ω) : Env.RunSyn_m360A Γ E Ω' := by
  induction hc with
  | refl => exact hR
  | tail hprefix hlast ih => exact hlast.2.2.1.runSyn_m360A (hdy _ hprefix) ih

/-- The End's checked run keeps the anchor chains. -/
theorem ReorgEnd.Checked.chainSub_m360A {Δ : TyVarCtx} {G : BC.LftCtx} {Ω Ω' : Env}
    (hc : ReorgEnd.Checked D Δ G Ω Ω') : Env.ChainSubTuD Ω Ω' := by
  induction hc with
  | refl => exact fun _ _ h => h
  | tail _ hlast ih => exact fun x _ hx => hlast.2.2.1.chainSub_zero_m219A x (ih x hx)

/-- **The run fact across the ending of the hard shared borrows** (leaf writes). -/
theorem ShrEnvEnd.runSyn_m360A {G Γ : BC.LftCtx} {E Ω Ω' : Env} (hs : ShrEnvEnd G Ω Ω')
    (hR : Env.RunSyn_m360A Γ E Ω) : Env.RunSyn_m360A Γ E Ω' := by
  induction hs with
  | refl => exact hR
  | tail _ hst ih =>
      cases hst with
      | kill _ _ hw =>
          exact ih.envLeaf_m360A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.noSubj_of_m360A rfl) (Value.not_softC_m284A rfl)

/-- The ending of the hard shared borrows keeps the anchor chains. -/
theorem ShrEnvEnd.chainSub_m360A {G : BC.LftCtx} {Ω Ω' : Env} (hs : ShrEnvEnd G Ω Ω') :
    Env.ChainSubTuD Ω Ω' := by
  induction hs with
  | refl => exact fun _ _ h => h
  | tail _ hst ih =>
      cases hst with
      | kill hr _ hw =>
          exact fun x _ hx => Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl 0 x (ih x hx)

/-- **The companion fact at a state with closed cycles, well formed and valid**: a cyclic mutable
    loan lies in its cyclic borrow's content and a cyclic reserved borrow in its cyclic reserved
    loan's content (no folded spine enters them), and a reserved borrow with `res = false` has a
    dead view, which validity excludes. -/
theorem Env.OuterSoftSyn_m360A.entry_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hc : Ω.ClosedCycles) (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) :
    Env.OuterSoftSyn_m360A Ω := by
  intro i x root P n _ hb hr hn
  rcases hn with ⟨vis, ℓ, Α_c, α, τ_f, τs, rfl⟩ | ⟨ℓ, Α_c, β₀, β, τ₀, τ, τ_p, τs, rfl⟩ |
      ⟨ℓ, α₀, α, τ_p, τs, β₀, β, τ₀, τ_f, rfl⟩
  · exact .inl (hc.cml_offSpine_m210C hb hr)
  · exact .inl (hc.crb_offSpine_m210C hb hr)
  · exfalso
    have hE : EnvRead Ω ⟨i, P⟩ (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ₀ τ_f) :=
      EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
    have hv := hwf.allLive_read_hctx hE
    obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead_hctx hE
    simp only [Value.AllValidLifetimes] at hv
    simp only [Value.WellFormed] at hw
    obtain ⟨-, -, -, hdead, -⟩ := hw
    have hα : BC.LftDead (Env.hctx Γ Ω) (some α) := by simpa using hdead
    cases hα with
    | dead he hn => cases he; exact hn hv.2.1
    | emptyDead he => cases he

/-! ### The metadata End and the dead-hidden cleanup -/

/-- **The clause across the metadata End** (subjects pulled back at the same path, spines pulled
    back, activated contents and hiding folds carried forward). -/
theorem Env.OuterNFSynIn_m360A.endLifetimes_m360A {Γ G : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hE : Env.EndLifetimes D G Ω Ω') :
    Env.OuterNFSynIn_m360A Γ E Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    have h1 := Call.Env.outOffset_of_frames 1 hE.1
    simp only [Call.Env.outOffset] at h1
    omega
  refine h.of_forall₂_m360A hlen hE.2 fun v v' hv hsyn P a hs hf => ?_
  rcases hsyn P a (hs.endBack_m58A hv) hf with hns | harl | hfc
  · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
  · exact .inr (.inl (harl.endShape hv))
  · exact .inr (.inr (hfc.endShape hv fun _ _ h => h))

/-- **The three disjuncts across the removal of one shared loan node** (at the shifted path). -/
theorem Value.syn_slRemove_m360A {E : Env} {big small : Value} {G : Lifetime → Prop}
    (h : Value.SlRemoveTuD big small)
    (hb : ∀ P a, big.LandSubjectAt P a → G a →
      ¬ big.FoldedSpineAlong P ∨ big.InArlArbContent P ∨ big.InsideFoldedHidingChainAlong E P a) :
    ∀ P a, small.LandSubjectAt P a → G a →
      ¬ small.FoldedSpineAlong P ∨ small.InArlArbContent P ∨
        small.InsideFoldedHidingChainAlong E P a := by
  obtain ⟨W, m, vis, ℓ, α, hr, hw⟩ := h
  intro P a hl hg
  obtain ⟨P', hP, hl'⟩ := Value.LandSubjectAt.slFwd_tuD hr hw hl
  rcases hb P' a hl' hg with hns | harl | hfc
  · exact .inl fun hs => hns (Value.FoldedSpineAlong.slFwd_tuD hr hw hs hP)
  · exact .inr (.inl (Value.InArlArbContent.slBack_tuD hr hw harl hP))
  · exact .inr (.inr (Value.InsideFoldedHidingChainAlong.slBack_tuD hr hw hfc hP))

/-- **The three disjuncts across the dead-hidden cleanup of a value.** -/
theorem Value.syn_dropDeadHidden_m360A {E : Env} {G : Lifetime → Prop} (v : Value)
    (hv : ∀ P a, v.LandSubjectAt P a → G a →
      ¬ v.FoldedSpineAlong P ∨ v.InArlArbContent P ∨ v.InsideFoldedHidingChainAlong E P a) :
    ∀ P a, v.dropDeadHidden.LandSubjectAt P a → G a →
      ¬ v.dropDeadHidden.FoldedSpineAlong P ∨ v.dropDeadHidden.InArlArbContent P ∨
        v.dropDeadHidden.InsideFoldedHidingChainAlong E P a := by
  have key : ∀ {a b : Value}, Relation.ReflTransGen Value.SlRemoveTuD a b →
      (∀ P x, a.LandSubjectAt P x → G x →
        ¬ a.FoldedSpineAlong P ∨ a.InArlArbContent P ∨ a.InsideFoldedHidingChainAlong E P x) →
      ∀ P x, b.LandSubjectAt P x → G x →
        ¬ b.FoldedSpineAlong P ∨ b.InArlArbContent P ∨ b.InsideFoldedHidingChainAlong E P x := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | tail _ hs ih => exact fun h => Value.syn_slRemove_m360A hs (ih h)
  exact key (Value.dropDeadHidden_chain_tuD v) hv

/-- **The clause across the dead-hidden cleanup.** -/
theorem Env.OuterNFSynIn_m360A.dropDeadHidden_m360A {Γ : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) : Env.OuterNFSynIn_m360A Γ E Ω.dropDeadHidden := by
  change Env.OuterNFSynIn_m360A Γ E (Ω.mapValuesTuD Value.dropDeadHidden)
  have hlen : (Ω.mapValuesTuD Value.dropDeadHidden).curFrame.bindings.length =
      Ω.curFrame.bindings.length := by
    have h1 := Call.Env.outOffset_of_frames 1 (Env.mapValuesTuD_frames Value.dropDeadHidden Ω).symm
    simp only [Call.Env.outOffset] at h1
    omega
  refine h.of_forall₂_m360A (R := fun v v' => v' = v.dropDeadHidden) hlen
    ((Env.mapValuesTuD_forall₂ Value.dropDeadHidden Ω).imp fun _ _ h => h) ?_
  intro v v' hvv' hsyn
  subst hvv'
  exact Value.syn_dropDeadHidden_m360A v hsyn

/-! ### The walk start -/

/-- **`outer_nf_syn` at the start of the post-phase walk, from `sim_inv` at the End's entry**
    (round m360A): the field `outer_nf_syn` with its soft-slot companion (entry:
    `Env.OuterSoftSyn_m360A.entry_m360A`) across the ending of the hard shared borrows and the
    checked End run (`ReorgEnd.Checked.runSyn_m360A`: the dying lifetimes are neither frozen —
    `BC.NoOutliveFrozen` — nor hidden), the chain read in the End's entry environment; then the
    metadata End and the dead-hidden cleanup; the chain restored by the inclusions of every phase.
    No row. -/
theorem Env.OuterNFSyn_m349I.walkStart_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.OuterNFSyn_m349I (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  have hnf : Env.OuterNFSyn_m349I Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hR₁ : Env.RunSyn_m360A Γ Ω (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    hshr.runSyn_m360A ⟨hnf.toIn_m360A, Env.OuterSoftSyn_m360A.entry_m360A hinv.closedCycles hwf⟩
  have hR₂ : Env.RunSyn_m360A Γ Ω Ω_f := by
    refine hchecked.runSyn_m360A (fun a ha α₀ hα => ⟨fun hf => hα ?_, fun hh => hα ?_,
      fun hh => hα ?_⟩) hR₁
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup.frozen_live hf))
    · have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
        ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr hh)
  have hC : Env.ChainSubTuD Ω Ω'.dropDeadHidden := fun x _ hx =>
    Env.chainSub_dropDeadHidden_tuD Ω' 0 x (hmetadata.chainSub_tuD 0 x
      (hchecked.chainSub_m360A x (hshr.chainSub_m360A x hx)))
  have hfz : Γ.frozen ⊆ (Γ.endLifetimes Alpha).frozen := fun a ha => by
    rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
    exact ha
  exact (((hR₂.1.endLifetimes_m360A hmetadata).dropDeadHidden_m360A.chain_m360A hC).frozen_m360A
    hfz).toNF_m360A

end BorrowCheck.LLBCA

end
