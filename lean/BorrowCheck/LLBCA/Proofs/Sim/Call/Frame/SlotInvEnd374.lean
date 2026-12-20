module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynEnd366
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunNodeEq374
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkAL

@[expose] public section

/-! # The slot burial C1 at every state of the post-phase walk (round m374A, round C1)

Proof-only (`reports/bc3-wA-m374.md`; design `reports/bc3-wI-m370.md` cp. 4, adopted by
`reports/bc3-wC-m373.md`). Over C3's landing slots (`Env.LandingSlot`, coordinates faithful to the
closing drop, `Value.DropFaithful_m374A`), every mutable borrow at or below an outer landing slot of
the End is, at every reached state of B8's post-phase walk, off the binding's folded spine or in
activated content (`Env.OuterSlotSubjBuried_m355C`): `Env.OuterSlotSubjBuried_m355C.walkState_m374A`,
which replaces the row `Env.WalkOpen.slotBuried_m366A`.

**The slot invariant** (`Value.SlotInvG_m374A`): at every C3 pair `(P₀ ↦ P)` of an outer named
binding (entry value `r₀`, current value `r`), the node at `P` keeps the entry node's slot heads
(OLD), or `P` is free (`Value.SynFree_m360A`: off the folded spine or in activated content), or the
node is an activated reserved node. Along the End run (shared-borrow batch, the 26 rules, the
metadata End) it holds with OLD including the hidden-shared-loan identifier
(`Value.OldId_m374A`): leaves and in-place rewrites keep the old node's slot heads and identifier
(no step un-hides a hidden loan, `reports/bc3-wC-m373.md` A6), every give-back lands at a FREE slot
(m360A's run fact `Env.RunSyn_m360A`, carried alongside), an RB(true) activation writes an `ARB`.
The closing drop then maps the invariant to C3's dropped coordinates
(`Value.SlotInvR_m374A.drop_m374A`: identifiers plus the uniqueness of the hidden loans make each
erase of C3 the drop's), and the walk keeps it (W / AL / AW current-frame, DEAD-RIGHT-F writes a
dead borrow). Its last step `Env.SlotInv_m374A.buried_m374A` is m370I's `Env.SlotInvW.buried`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Node facts -/

/-- Proof-only (round m374A): **an activated reserved node** (ARB / ARL). -/
def Value.IsAct_m374A (n : Value) : Prop :=
  (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    n = .activatedResBorrow α τ_p β τ_f c) ∨
  (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    n = .activatedResLoan α τ_p τ_c β τ_f c)

/-- Proof-only (round m374A): **the node `n` keeps the slot heads of `n₀`**. -/
def Value.OldW_m374A (n₀ n : Value) : Prop :=
  ∀ κ, n₀.SlotHead_m48w3 κ → n.SlotHead_m48w3 κ

/-- Proof-only (round m374A): **`n` keeps the slot heads and the hidden-shared-loan identifier of
    `n₀`** (the run-level OLD). -/
def Value.OldId_m374A (n₀ n : Value) : Prop :=
  Value.OldW_m374A n₀ n ∧ Value.hidShrId_m374A n = Value.hidShrId_m374A n₀

/-- The node kinds that may be slot heads. -/
def Value.isSlotNode_m374A : Value → Bool
  | .mutLoan .. | .virtualMutLoan .. | .resLoan .. | .cyclicResLoan .. | .resBorrow .. => true
  | _ => false

/-- A node of another kind is no slot head. -/
theorem Value.noSlotHead_m374A {n : Value} (h : n.isSlotNode_m374A = false) (κ : Lifetime) :
    ¬ n.SlotHead_m48w3 κ := by
  intro hs
  rcases hs.cases_m359B with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · simp [Value.isSlotNode_m374A] at h
  · simp [Value.isSlotNode_m374A] at h
  · simp [Value.isSlotNode_m374A] at h
  · simp [Value.isSlotNode_m374A] at h
  · simp [Value.isSlotNode_m374A] at h

/-- The node kinds that are activated reserved nodes. -/
def Value.isActNode_m374A : Value → Bool
  | .activatedResBorrow .. | .activatedResLoan .. => true
  | _ => false

/-- A node of another kind is no activated reserved node. -/
theorem Value.notAct_m374A {n : Value} (h : n.isActNode_m374A = false) : ¬ n.IsAct_m374A := by
  rintro (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩)
  · simp [Value.isActNode_m374A] at h
  · simp [Value.isActNode_m374A] at h

/-- A slot head of a reserved loan is its reservation or borrow lifetime. -/
theorem Value.slotHead_resLoan_iff_m374A {res : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {κ : Lifetime} :
    (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).SlotHead_m48w3 κ ↔ κ = α₀ ∨ κ = β₀ := by
  constructor
  · intro h
    rcases h.cases_m359B with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, hκ⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h⟩
    · cases h
    · cases h
    · cases h
      exact hκ
    · cases h
    · cases h
  · intro hκ
    exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hκ⟩)

/-- A slot head of a reserved borrow is its reservation lifetime. -/
theorem Value.slotHead_resBorrow_iff_m374A {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p : BC.Ty} {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty}
    {κ : Lifetime} :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).SlotHead_m48w3 κ ↔ κ = α₀ := by
  constructor
  · intro h
    rcases h.cases_m359B with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
      rfl
  · rintro rfl
    exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))

/-- A slot head of a cyclic reserved loan is its borrow lifetime. -/
theorem Value.slotHead_cyclicResLoan_iff_m374A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {κ : Lifetime} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).SlotHead_m48w3 κ ↔ κ = β₀ := by
  constructor
  · intro h
    rcases h.cases_m359B with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
      rfl
    · cases h
  · rintro rfl
    exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))

/-- OLD at a node replaced by one keeping its slot heads and identifier. -/
theorem Value.OldId_m374A.trans_m374A {n₀ u x : Value} (h : Value.OldId_m374A n₀ u)
    (hs : Value.OldW_m374A u x) (hid : Value.hidShrId_m374A x = Value.hidShrId_m374A u) :
    Value.OldId_m374A n₀ x :=
  ⟨fun κ hκ => hs κ (h.1 κ hκ), hid.trans h.2⟩

/-- OLD at a node replaced by one keeping its slot heads. -/
theorem Value.OldW_m374A.trans_m374A {n₀ u x : Value} (h : Value.OldW_m374A n₀ u)
    (hs : Value.OldW_m374A u x) : Value.OldW_m374A n₀ x :=
  fun κ hκ => hs κ (h κ hκ)

/-- A node that is no slot head keeps (vacuously) the slot heads of every node of no slot head. -/
theorem Value.OldW_m374A.of_noSlot_m374A {u x : Value} (hu : u.isSlotNode_m374A = false) :
    Value.OldW_m374A u x :=
  fun κ hκ => absurd hκ (Value.noSlotHead_m374A hu κ)

/-- Writing strictly below a node keeps it an activated reserved node. -/
theorem Write.isAct_back_m374A {y₀ n y : Value} {Z : PathElems} (hw : Write y₀ Z n y)
    (hZ : Z ≠ []) (h : y.IsAct_m374A) : y₀.IsAct_m374A := by
  obtain ⟨o, ho⟩ := Write.read_source_tuD hw
  have hrev := Write.reverse_tuD hw ho
  rcases h with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hrev hZ
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hrev hZ
    exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- A folded spine through `P ++ S` is one through `P`. -/
theorem Value.FoldedSpineAlong.prefix_m374A : ∀ {v : Value} {P S : PathElems},
    v.FoldedSpineAlong (P ++ S) → v.FoldedSpineAlong P
  | _, [], _, _ => trivial
  | v, e :: P, S, h => by
      rw [List.cons_append, Value.foldedSpineAlong_cons_iff] at h
      obtain ⟨h1, c, hc, h2⟩ := h
      rw [Value.foldedSpineAlong_cons_iff]
      exact ⟨h1, c, hc, Value.FoldedSpineAlong.prefix_m374A h2⟩

/-- A free place stays free below. -/
theorem Value.SynFree_m360A.append_m374A {v : Value} {P : PathElems} (h : v.SynFree_m360A P)
    (S : PathElems) : v.SynFree_m360A (P ++ S) := by
  rcases h with hns | harl
  · exact .inl fun hs => hns (Value.FoldedSpineAlong.prefix_m374A hs)
  · exact .inr (harl.append_m208A S)

/-! ### The slot invariant of one binding -/

/-- Proof-only (round m374A): **the slot invariant of one binding** at the OLD relation `O`: at
    every C3 pair `(P₀ ↦ P)` from the entry value `r₀` to the current value `r`, OLD, or `P` free,
    or an activated reserved node at `P`. -/
def Value.SlotInvG_m374A (O : Value → Value → Prop) (r₀ r : Value) : Prop :=
  ∀ (P₀ P : PathElems) (n₀ n : Value), Value.DropFaithful_m374A r₀ r P₀ P → Read r₀ P₀ n₀ →
    Read r P n → O n₀ n ∨ r.SynFree_m360A P ∨ n.IsAct_m374A

/-- An OLD relation kept by writes strictly below the node. -/
def Value.OldStable_m374A (O : Value → Value → Prop) : Prop :=
  ∀ (n₀ m n u : Value) (Z : PathElems), O n₀ m → Write n Z u m → Z ≠ [] → O n₀ n

theorem Value.OldW_m374A.stable_m374A : Value.OldStable_m374A Value.OldW_m374A := by
  intro n₀ m n u Z h hw hZ κ hκ
  obtain ⟨e, R, rfl⟩ := List.exists_cons_of_ne_nil hZ
  exact hw.slotHead_back_m48w3 (h κ hκ)

theorem Value.OldId_m374A.stable_m374A : Value.OldStable_m374A Value.OldId_m374A :=
  fun n₀ m n u Z h hw hZ =>
    ⟨Value.OldW_m374A.stable_m374A n₀ m n u Z h.1 hw hZ, (hw.hidShrId_cons_m374A hZ).symm.trans h.2⟩

/-- At the End's entry: C3's coordinates of a value with itself are the identity. -/
theorem Value.SlotInvG_m374A.refl_m374A {O : Value → Value → Prop} (hO : ∀ n, O n n)
    (r : Value) : Value.SlotInvG_m374A O r r := by
  intro P₀ P n₀ n hdf hr₀ hr
  obtain rfl := hdf.self rfl
  obtain rfl := Read.det hr hr₀
  exact .inl (hO n)

/-- **Across a write**: a pair not below the written place is an old one, with the same node or
    the node written strictly below (`hO`); the pairs at or below the written place are handled by
    `hbelow`. -/
theorem Value.SlotInvG_m374A.write_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {r₀ root out x u : Value} {W : PathElems}
    (h : Value.SlotInvG_m374A O r₀ root) (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ (P₀ Y : PathElems) (n₀ n : Value), Value.DropFaithful_m374A r₀ out P₀ (W ++ Y) →
      Read r₀ P₀ n₀ → Read out (W ++ Y) n →
      O n₀ n ∨ out.SynFree_m360A (W ++ Y) ∨ n.IsAct_m374A) :
    Value.SlotInvG_m374A O r₀ out := by
  intro P₀ P n₀ n hdf hr₀ hr
  by_cases hWP : W <+: P
  · obtain ⟨Y, rfl⟩ := hWP
    exact hbelow P₀ Y n₀ n hdf hr₀ hr
  · have hrev := Write.reverse_tuD hw hm
    have hP : ∀ (e : PathElem) (S : PathElems), P ≠ W ++ e :: S :=
      fun e S he => hWP ⟨e :: S, he.symm⟩
    have hdf' := hdf.congr (Write.skelAgree_m374A hrev hw.readback hP fun he =>
      absurd (by rw [he]) hWP)
    obtain ⟨m, hrm, hk⟩ := Write.read_not_below_tuD hrev hr hWP
    rcases h P₀ P n₀ m hdf' hr₀ hrm with hold | hfree | hact
    · left
      rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hold
      · exact hO n₀ m n u Z hold hwZ hZ
    · right
      left
      rcases hfree with hns | harl
      · exact .inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs hrev hP)
      · exact .inr (harl.write_tuD hw hWP)
    · right
      right
      rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hact
      · exact hwZ.isAct_back_m374A hZ hact

/-- `W` is not strictly below itself. -/
theorem List.ne_append_cons_self_m374A {W S : PathElems} {e : PathElem} : W ≠ W ++ e :: S := by
  intro he
  have := congrArg List.length he
  simp at this

/-- **Across the write of a leaf** (no folded spine leaves the written node): at the written place
    the old pair is kept (`hid`: no identifier appears there), its OLD carried to the new node by
    `hOx`; below it everything is off the folded spines. -/
theorem Value.SlotInvG_m374A.leaf_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {r₀ root out x u : Value} {W : PathElems}
    (h : Value.SlotInvG_m374A O r₀ root) (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hid : Value.hidShrId_m374A u = Value.hidShrId_m374A x ∨ Value.hidShrId_m374A u = none)
    (hOx : ∀ n₀, O n₀ u → O n₀ x) (hact : u.IsAct_m374A → x.IsAct_m374A) :
    Value.SlotInvG_m374A O r₀ out := by
  refine h.write_m374A hO hm hw fun P₀ Y n₀ n hdf hr₀ hr => ?_
  cases Y with
  | nil =>
      rw [List.append_nil] at hdf hr ⊢
      obtain rfl := Read.det hr hw.readback
      have hdf' := hdf.congr (Write.skelAgree_m374A (Write.reverse_tuD hw hm) hw.readback
        (fun _ _ he => List.ne_append_cons_self_m374A he) fun _ => hid)
      rcases h P₀ W n₀ u hdf' hr₀ hm with hold | hfree | hact'
      · exact .inl (hOx n₀ hold)
      · right
        left
        rcases hfree with hns | harl
        · exact .inl fun hs => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs)
        · exact .inr (harl.write_at_m1w3 hw)
      · exact .inr (.inr (hact hact'))
  | cons e Y =>
      exact .inr (.inl (.inl fun hs =>
        hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2))

/-- **Across a same-shape rewrite** (an in-place rule): every node of the new value is the old
    one at the same place (the written node keeps the identifier, `hid`), so every pair is an old
    one; OLD carried to the new node by `hOx`; the folded spines are pulled back
    (`Value.FoldedSpineAlong.write_same_tuD`), the activated contents carried forward. -/
theorem Value.SlotInvG_m374A.same_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {r₀ root out x u : Value} {W : PathElems}
    (h : Value.SlotInvG_m374A O r₀ root) (hm : Read root W u) (hw : Write root W x out)
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x)
    (hid : Value.hidShrId_m374A x = Value.hidShrId_m374A u) (hOx : ∀ n₀, O n₀ u → O n₀ x)
    (hact : u.IsAct_m374A → x.IsAct_m374A) : Value.SlotInvG_m374A O r₀ out := by
  have hrev := Write.reverse_tuD hw hm
  have hrx := hw.readback
  refine h.write_m374A hO hm hw fun P₀ Y n₀ n hdf hr₀ hr => ?_
  have hsk : Value.SkelAgree_m374A out root (W ++ Y) := .ofFull fun Z m hZ hrm => by
    obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hrev hrx hH'.1 hrm
    refine ⟨m', hrm', ?_⟩
    rcases hk with ⟨-, rfl, rfl⟩ | rfl | ⟨Zs, -, hZs, hwZ⟩
    · exact hid.symm
    · rfl
    · exact Write.hidShrId_cons_m374A hwZ hZs
  have hdf' := hdf.congr hsk
  have hfree : root.SynFree_m360A (W ++ Y) → out.SynFree_m360A (W ++ Y) := by
    rintro (hns | harl)
    · exact .inl fun hs => hns (Value.FoldedSpineAlong.write_same_tuD hs hrev hrx hH')
    · exact .inr (harl.write_same_tuD hw hm hH hA)
  obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hrev hrx hH'.1 hr
  rcases hk with ⟨hWY, hnx, hmu⟩ | rfl | ⟨Zs, hWZ, hZs, -⟩
  · subst hnx hmu
    rcases h P₀ (W ++ Y) n₀ m' hdf' hr₀ hrm' with hold | hf | ha
    · exact .inl (hOx n₀ hold)
    · exact .inr (.inl (hfree hf))
    · exact .inr (.inr (hact ha))
  · rcases h P₀ (W ++ Y) n₀ m' hdf' hr₀ hrm' with hold | hf | ha
    · exact .inl hold
    · exact .inr (.inl (hfree hf))
    · exact .inr (.inr ha)
  · exfalso
    have := congrArg List.length hWZ
    have hZl : Zs.length ≠ 0 := fun h' => hZs (List.eq_nil_of_length_eq_zero h')
    simp only [List.length_append] at this
    omega

/-- **Across a write at a free slot** (a give-back's arrival): everything at or below it is free. -/
theorem Value.SlotInvG_m374A.slot_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {r₀ root out x u : Value} {W : PathElems}
    (h : Value.SlotInvG_m374A O r₀ root) (hm : Read root W u) (hw : Write root W x out)
    (hs : root.SynFree_m360A W) : Value.SlotInvG_m374A O r₀ out :=
  h.write_m374A hO hm hw fun _ Y _ _ _ _ _ => .inr (.inl (hs.arrival_m360A hm hw Y))

/-- **Across the write of an activated reserved borrow** (everything below it is activated
    content). -/
theorem Value.SlotInvG_m374A.arb_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {r₀ root out u : Value} {W : PathElems}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (h : Value.SlotInvG_m374A O r₀ root) (hm : Read root W u)
    (hw : Write root W (.activatedResBorrow α τ_p β τ_f c) out) :
    Value.SlotInvG_m374A O r₀ out := by
  refine h.write_m374A hO hm hw fun P₀ Y n₀ n hdf hr₀ hr => ?_
  cases Y with
  | nil =>
      rw [List.append_nil] at hr
      obtain rfl := Read.det hr hw.readback
      exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
  | cons e Y =>
      obtain ⟨m, hm', hmY⟩ := Read.split hr
      obtain rfl := Read.det hm' hw.readback
      obtain ⟨Q₀, R, v, hEq, hru, hv⟩ := Value.arb_below_m360A hmY
      exact .inr (.inl (.inr ⟨W ++ Q₀, R, v, by rw [hEq, List.append_assoc],
        hw.readback.append hru, hv⟩))

/-! ### The environment-level invariant -/

/-- Proof-only (round m374A): **the slot invariant of an environment** `Ω` relative to the End's
    entry `Ω₀`, at a binding-level invariant `I`: the current frame keeps its length, and every
    named binding outside `Ω₀`'s current frame satisfies `I` between its entry and current
    values. -/
def Env.SlotInv_m374A (I : Value → Value → Prop) (Ω₀ Ω : Env) : Prop :=
  Ω.curFrame.bindings.length = Ω₀.curFrame.bindings.length ∧
  ∀ (i : Nat) (x : String) (r₀ r : Value), Ω₀.curFrame.bindings.length ≤ i →
    Ω₀.bindings[i]? = some (.named x, r₀) → Ω.bindings[i]? = some (.named x, r) → I r₀ r

/-- At the End's entry. -/
theorem Env.SlotInv_m374A.refl_m374A {I : Value → Value → Prop} (hI : ∀ r, I r r) (Ω₀ : Env) :
    Env.SlotInv_m374A I Ω₀ Ω₀ := by
  refine ⟨rfl, fun i x r₀ r _ hb₀ hb => ?_⟩
  rw [hb₀] at hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  exact hI r₀

/-- **Across the update of one binding.** -/
theorem Env.SlotInv_m374A.update_m374A {I : Value → Value → Prop} {Ω₀ Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.SlotInv_m374A I Ω₀ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hI : Ω.curFrame.bindings.length ≤ i → ∀ (x : String) (r₀ : Value), b = .named x →
      Ω₀.bindings[i]? = some (.named x, r₀) → I r₀ root → I r₀ out) :
    Env.SlotInv_m374A I Ω₀ (Ω.update i out) := by
  refine ⟨by rw [Env.curFrame_bindings_length_update]; exact h.1,
    fun j x r₀ r hj hb₀ hb => ?_⟩
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact hI (by rw [h.1]; exact hj) x r₀ rfl hb₀ (h.2 j x r₀ root hj hb₀ hget)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h.2 j x r₀ r hj hb₀ hb

/-- Across an update of a binding inside the current frame. -/
theorem Env.SlotInv_m374A.cur_m374A {I : Value → Value → Prop} {Ω₀ Ω : Env} {i : Nat}
    {out : Value} (h : Env.SlotInv_m374A I Ω₀ Ω) (hi : i < Ω.curFrame.bindings.length) :
    Env.SlotInv_m374A I Ω₀ (Ω.update i out) := by
  cases hget : Ω.bindings[i]? with
  | none =>
      have hup : (Ω.update i out).bindings = Ω.bindings := Env.bindings_update_of_none Ω i out hget
      refine ⟨by rw [Env.curFrame_bindings_length_update]; exact h.1,
        fun j x r₀ r hj hb₀ hb => h.2 j x r₀ r hj hb₀ ?_⟩
      rw [← hup]
      exact hb
  | some p =>
      obtain ⟨b, root⟩ := p
      exact h.update_m374A hget fun hle => absurd hi (Nat.not_lt.mpr hle)

/-- Across an environment write of a leaf (the old node read at the place). -/
theorem Env.SlotInv_m374A.envLeaf_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {Ω₀ Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hid : Value.hidShrId_m374A u = Value.hidShrId_m374A x ∨ Value.hidShrId_m374A u = none)
    (hOx : ∀ n₀, O n₀ u → O n₀ x) (hact : u.IsAct_m374A → x.IsAct_m374A) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.update_m374A hget fun _ _ _ _ _ hI => hI.leaf_m374A hO hu hwr hxS hid hOx hact

/-- Across an environment same-shape rewrite. -/
theorem Env.SlotInv_m374A.envSame_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {Ω₀ Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x) (hid : Value.hidShrId_m374A x = Value.hidShrId_m374A u)
    (hOx : ∀ n₀, O n₀ u → O n₀ x) (hact : u.IsAct_m374A → x.IsAct_m374A) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.update_m374A hget fun _ _ _ _ _ hI => hI.same_m374A hO hu hwr hH hH' hA hid hOx hact

/-- Across an environment write at a free slot. -/
theorem Env.SlotInv_m374A.envSlot_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {Ω₀ Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω) (hw : EnvWrite Ω π x Ω')
    (hs : Env.SlotFreeAt_m360A Ω π) : Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  refine h.update_m374A hget fun hi x' _ hb _ hI => ?_
  subst hb
  exact hI.slot_m374A hO hu hwr (hs x' root hi hget)

/-- Across an environment write of an activated reserved borrow. -/
theorem Env.SlotInv_m374A.envArb_m374A {O : Value → Value → Prop}
    (hO : Value.OldStable_m374A O) {Ω₀ Ω Ω' : Env} {π : Path} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {c : Value} (h : Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω)
    (hw : EnvWrite Ω π (.activatedResBorrow α τ_p β τ_f c) Ω') :
    Env.SlotInv_m374A (Value.SlotInvG_m374A O) Ω₀ Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.update_m374A hget fun _ _ _ _ _ hI => hI.arb_m374A hO hu hwr

/-- A read at another place survives a same-children write when the read node has no child (it
    cannot lie strictly above the written place). -/
theorem EnvRead.after_inPlace_m374A {Ω Ω₁ : Env} {π q : Path} {x u m : Value}
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω₁) (hq : EnvRead Ω q m)
    (hc : ∀ e, x.childAt e = u.childAt e) (hne : q ≠ π) (hleaf : ∀ e, m.childAt e = none) :
    EnvRead Ω₁ q m := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  obtain ⟨b', r', hb', hrq⟩ := hq.binding_m47w3
  by_cases hp : q.pos = π.pos
  · rw [hp, hget] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hwr hu hc hrq
    have hb₁ : (Ω.update π.pos out).bindings[q.pos]? = some (b, out) := by
      rw [Env.bindings_update Ω π.pos out hget, hp,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
    rcases hk with ⟨hpq, -, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact absurd (by obtain ⟨qp, qP⟩ := q; obtain ⟨pp, pP⟩ := π; simp_all) hne
    · exact .of_binding_m47w3 hb₁ hrm'
    · obtain ⟨e, Z', rfl⟩ := List.exists_cons_of_ne_nil hZ
      obtain ⟨c, -, hc', -, -⟩ := Write.cons_tuD hwZ
      rw [hleaf e] at hc'
      cases hc'
  · have hb₁ : (Ω.update π.pos out).bindings[q.pos]? = some (b', r') := by
      rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (Ne.symm hp)]
      exact hb'
    exact .of_binding_m47w3 hb₁ hrq

/-! ### One step of the End run -/

theorem Value.OldId_m374A.refl_m374A (n : Value) : Value.OldId_m374A n n :=
  ⟨fun _ h => h, rfl⟩

/-- **The run-level invariant across ReorgEnd-EnlargeCyclicSets** (cyclic nodes rewritten with
    their children and keys: leaves of no folded spine). -/
theorem EnlargeCyclicSets.slotInv_m374A {G : BC.LftCtx} {Ω₀ Ω Ω' : Env}
    (h : EnlargeCyclicSets G Ω Ω')
    (hM : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω' := by
  induction h with
  | refl => exact hM
  | tail _ hs ih =>
      cases hs with
      | mutable hrb hrl _ _ hw₁ hw₂ =>
          have h₁ := ih.envLeaf_m374A Value.OldId_m374A.stable_m374A hrb hw₁
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (.inl rfl)
            (fun n₀ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
            (fun ha => absurd ha (Value.notAct_m374A rfl))
          have hrl₁ := EnvRead.after_inPlace_m374A hrb hw₁ hrl (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
            (fun he => by subst he; cases EnvRead.det hrb hrl) (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
          exact h₁.envLeaf_m374A Value.OldId_m374A.stable_m374A hrl₁ hw₂
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (.inl rfl)
            (fun n₀ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
            (fun ha => absurd ha (Value.notAct_m374A rfl))
      | reserved hrl hrb _ _ hw₁ hw₂ =>
          have h₁ := ih.envLeaf_m374A Value.OldId_m374A.stable_m374A hrl hw₁
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (.inl rfl)
            (fun n₀ hold => hold.trans_m374A (fun κ hκ =>
              Value.slotHead_cyclicResLoan_iff_m374A.mpr
                (Value.slotHead_cyclicResLoan_iff_m374A.mp hκ)) rfl)
            (fun ha => absurd ha (Value.notAct_m374A rfl))
          have hrb₁ := EnvRead.after_inPlace_m374A hrl hw₁ hrb (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
            (fun he => by subst he; cases EnvRead.det hrl hrb) (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
          exact h₁.envLeaf_m374A Value.OldId_m374A.stable_m374A hrb₁ hw₂
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (.inl rfl)
            (fun n₀ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
            (fun ha => absurd ha (Value.notAct_m374A rfl))

/-- Across an environment write of a leaf over a node that is no slot head and no activated node,
    with the same identifier (the run-level form). -/
theorem Env.SlotInv_m374A.envLeafNo_m374A {Ω₀ Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hu : u.isSlotNode_m374A = false) (hua : u.isActNode_m374A = false)
    (hid : Value.hidShrId_m374A x = Value.hidShrId_m374A u) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω' :=
  h.envLeaf_m374A Value.OldId_m374A.stable_m374A hr hw hxS (.inl hid.symm)
    (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A hu) hid)
    (fun ha => absurd ha (Value.notAct_m374A hua))

/-- **The run-level slot invariant across one step of the End run** (every rule of
    `DirectReorgEnd`), given m360A's run fact at the step's source for the free slots (the case
    split of `DirectReorgEnd.mbSyn_m366A`): leaves and in-place rewrites keep the old node's slot
    heads and identifier; every give-back writes at a free slot; ReorgEnd-ReservedBorrow-Activate
    writes an activated reserved borrow or, at `res = false`, a mutable borrow at a soft slot. -/
theorem DirectReorgEnd.slotInv_m374A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {E Ω₀ a b : Env}
    (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunSyn_m360A Γ E a)
    (hM : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ a) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ b := by
  have hO := Value.OldId_m374A.stable_m374A
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow hr hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | pinnedMutBorrowReset hr _ hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | deadShrBorrow hr hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | shrBorrowKeep hr _ _ hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | shrBorrowKill hr _ hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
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
      have hid : Value.hidShrId_m374A (.shrLoan vis ℓ none v) =
          Value.hidShrId_m374A (.shrLoan vis ℓ α v) := by
        simp only [Value.hidShrId_m374A_shrLoan]
      exact hM.envSame_m374A hO hr hw hhe.1 hhe'.1 hhe.2 hid
        (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) hid)
        (fun ha => absurd ha (Value.notAct_m374A rfl))
  | mutBorrowKeep hr _ _ hw =>
      exact hM.envSame_m374A hO hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD rfl
        (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
        (fun ha => absurd ha (Value.notAct_m374A rfl))
  | mutBorrowKill hrb hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeafNo_m374A hrb hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        rfl rfl rfl
      exact h₁.envSlot_m374A hO hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hM.envSlot_m374A hO hw (hR.1.slotAt_m360A hl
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
      exact hM.envSame_m374A hO hr hw hhe.1 hhe'.1 hhe.2 rfl
        (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
        (fun ha => absurd ha (Value.notAct_m374A rfl))
  | cyclicMutBorrowKeep hr hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | cyclicMutLoan hr _ hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | mutBorrowCyclic hrb _ _ _ _ hw =>
      exact hM.envLeafNo_m374A hrb hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | pinnedMutBorrowKill hrb hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeafNo_m374A hrb hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        rfl rfl rfl
      exact h₁.envSlot_m374A hO hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | pinnedMutBorrowCyclic hrb _ _ _ _ hw =>
      exact hM.envLeafNo_m374A hrb hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | cyclicMutBorrow hrb hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeafNo_m374A hrb hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        rfl rfl rfl
      exact h₁.envSlot_m374A hO hw₂
        ((hR.2.slotAt_m360A hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite_m360A hw₁ hdisj)
  | resBorrowKeep hr _ _ hw =>
      exact hM.envLeaf_m374A hO hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (.inl rfl)
        (fun _ hold => hold.trans_m374A (fun κ hκ => Value.slotHead_resBorrow_iff_m374A.mpr
          (Value.slotHead_resBorrow_iff_m374A.mp hκ)) rfl)
        (fun ha => absurd ha (Value.notAct_m374A rfl))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      have h₁ := hM.envSlot_m374A hO hw₁ (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot_m374A hO hw₂ ((hR.2.slotAt_m360A hb
            (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b
          exact h₁.envArb_m374A hO hw₂
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      exact hM.envSlot_m374A hO hw (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hM.envLeaf_m374A hO hl hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (.inl rfl)
        (fun _ hold => hold.trans_m374A (fun κ hκ => by
          obtain rfl := Value.slotHead_cyclicResLoan_iff_m374A.mp hκ
          exact .inl (Value.loanAt_nil_iff_m46w3.mpr (.inl ⟨_, _, _, _, _, rfl⟩))) rfl)
        (fun ha => absurd ha (Value.notAct_m374A rfl))
      exact h₁.envSlot_m374A hO hw₂ ((hR.2.slotAt_m360A hb
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hM.envSlot_m374A hO hw (hR.1.slotAt_m360A hl
        (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hdead hβ₀).1 (hdead hβ₀).2.1
        (hdead hβ₀).2.2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hM.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) rfl rfl rfl
  | activatedResBorrow hr _ _ hw =>
      exact hM.envSame_m374A hO hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 Value.headEq_activatedResBorrow_tuD.2 rfl
        (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
        (fun _ => .inl ⟨_, _, _, _, _, rfl⟩)
  | resLoanKeep hr _ _ hw =>
      exact hM.envSame_m374A hO hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        Value.headEq_resLoan_tuD.2.1 rfl
        (fun _ hold => hold.trans_m374A (fun κ hκ => Value.slotHead_resLoan_iff_m374A.mpr
          (Value.slotHead_resLoan_iff_m374A.mp hκ)) rfl)
        (fun ha => absurd ha (Value.notAct_m374A rfl))
  | activatedResLoan hr _ _ hw =>
      exact hM.envSame_m374A hO hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 Value.headEq_activatedResLoan_tuD.2 rfl
        (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl) rfl)
        (fun _ => .inr ⟨_, _, _, _, _, _, rfl⟩)
  | enlargeCyclicSets he => exact EnlargeCyclicSets.slotInv_m374A he hM

/-- **The run-level slot invariant with m360A's run fact along the End's checked run.** -/
theorem ReorgEnd.Checked.slotInv_m374A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {E Ω₀ Ω Ω' : Env}
    (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a →
      ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunSyn_m360A Γ E Ω)
    (hM : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω) :
    Env.RunSyn_m360A Γ E Ω' ∧
      Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω' := by
  induction hc with
  | refl => exact ⟨hR, hM⟩
  | tail hprefix hlast ih =>
      exact ⟨hlast.2.2.1.runSyn_m360A (hdy _ hprefix) ih.1,
        hlast.2.2.1.slotInv_m374A (hdy _ hprefix) ih.1 ih.2⟩

/-- **The run-level slot invariant across the ending of the hard shared borrows** (dead shared
    borrows written over shared borrows). -/
theorem ShrEnvEnd.slotInv_m374A {G : BC.LftCtx} {Ω₀ Ω Ω' : Env} (hs : ShrEnvEnd G Ω Ω')
    (hM : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω' := by
  induction hs with
  | refl => exact hM
  | tail _ hst ih =>
      cases hst with
      | kill hr _ hw =>
          exact ih.envLeafNo_m374A hr hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            rfl rfl rfl

/-! ### The metadata End -/

/-- The metadata End keeps a slot head and its key (every End rule keeps the constructor and the
    initial / reservation lifetimes). -/
theorem Value.EndLifetimes.slotHead_fwd_m374A {Γ : BC.LftCtx} {r r' : Value} {κ : Lifetime}
    (h : Value.EndLifetimes D Γ r r') (hs : r.SlotHead_m48w3 κ) : r'.SlotHead_m48w3 κ := by
  rcases hs.cases_m359B with ⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩ |
    ⟨res, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, hκ⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, rfl⟩ |
    ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl⟩
  · cases h with
    | mutLoan h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inl (Value.loanAt_nil_iff_m46w3.mpr (.inl ⟨_, _, _, _, _, rfl⟩))
    | _ => contradiction
  · cases h with
    | virtualMutLoan h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inl (Value.loanAt_nil_iff_m46w3.mpr (.inr ⟨_, _, _, _, rfl⟩))
    | _ => contradiction
  · cases h with
    | resLoan h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hκ⟩)
    | _ => contradiction
  · cases h with
    | cyclicResLoan h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))
    | _ => contradiction
  · cases h with
    | resBorrow h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))
    | _ => contradiction

/-- The metadata End keeps an activated reserved node. -/
theorem Value.EndLifetimes.isAct_m374A {Γ : BC.LftCtx} {r r' : Value}
    (h : Value.EndLifetimes D Γ r r') (ha : r.IsAct_m374A) : r'.IsAct_m374A := by
  rcases ha with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · cases h with
    | activatedResBorrow h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inl ⟨_, _, _, _, _, rfl⟩
    | _ => contradiction
  · cases h with
    | activatedResLoan h₁ h₂ =>
        cases h₁
        subst h₂
        exact .inr ⟨_, _, _, _, _, _, rfl⟩
    | _ => contradiction

/-- **The slot invariant of one binding across the metadata End** (same places, nodes related by
    `Value.EndLifetimes`: identifiers, slot heads and activated nodes kept forward, spines pulled
    back, activated contents carried forward). -/
theorem Value.SlotInvG_m374A.endLifetimes_m374A {Γ : BC.LftCtx} {r₀ v v' : Value}
    (h : Value.SlotInvG_m374A Value.OldId_m374A r₀ v) (hv : Value.EndLifetimes D Γ v v') :
    Value.SlotInvG_m374A Value.OldId_m374A r₀ v' := by
  intro P₀ P n₀ n' hdf hr₀ hr'
  have hsk : Value.SkelAgree_m374A v' v P := .ofFull fun Z m' _ hrm' => by
    obtain ⟨m, hrm, hrel⟩ := Value.EndLifetimes.read_back_tu Z hv hrm'
    exact ⟨m, hrm, hrel.hidShrId_m374A.symm⟩
  obtain ⟨m, hrm, hrel⟩ := Value.EndLifetimes.read_back_tu P hv hr'
  rcases h P₀ P n₀ m (hdf.congr hsk) hr₀ hrm with hold | hfree | hact
  · exact .inl ⟨fun κ hκ => hrel.slotHead_fwd_m374A (hold.1 κ hκ), hrel.hidShrId_m374A.trans hold.2⟩
  · right
    left
    rcases hfree with hns | harl
    · exact .inl fun hs => hns (hv.foldedSpineAlong_back_tu P hs)
    · exact .inr (harl.endShape hv)
  · exact .inr (.inr (hrel.isAct_m374A hact))

/-- **The run-level slot invariant across the metadata End.** -/
theorem Env.SlotInv_m374A.endLifetimes_m374A {G : BC.LftCtx} {Ω₀ Ω Ω' : Env}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω)
    (hE : Env.EndLifetimes D G Ω Ω') :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω' := by
  refine ⟨(Env.curFrame_bindings_length_of_frames hE.1).symm.trans h.1,
    fun i x r₀ r hi hb₀ hb => ?_⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hbb, hRv⟩ := List.Forall₂.exists_of_getElem?_right hE.2.1 hb
  simp only at hbb
  subst hbb
  exact (h.2 i x r₀ v hi hb₀ hsrc).endLifetimes_m374A hRv

/-! ### The closing drop -/

/-- The drop keeps every slot head (a dead hidden shared loan is no slot head). -/
theorem Value.slotHead_dropDeadHidden_m374A {x : Value} {κ : Lifetime}
    (h : x.SlotHead_m48w3 κ) : x.dropDeadHidden.SlotHead_m48w3 κ := by
  rcases h.cases_m359B with ⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩ |
    ⟨res, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, hκ⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, rfl⟩ |
    ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl⟩
  · simp only [Value.dropDeadHidden]
    exact .inl (Value.loanAt_nil_iff_m46w3.mpr (.inl ⟨_, _, _, _, _, rfl⟩))
  · simp only [Value.dropDeadHidden]
    exact .inl (Value.loanAt_nil_iff_m46w3.mpr (.inr ⟨_, _, _, _, rfl⟩))
  · simp only [Value.dropDeadHidden]
    exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hκ⟩)
  · simp only [Value.dropDeadHidden]
    exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))
  · simp only [Value.dropDeadHidden]
    exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))

/-- The drop keeps an activated reserved node. -/
theorem Value.isAct_dropDeadHidden_m374A {x : Value} (h : x.IsAct_m374A) :
    x.dropDeadHidden.IsAct_m374A := by
  rcases h with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · simp only [Value.dropDeadHidden]
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · simp only [Value.dropDeadHidden]
    exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **The drop keeps the folded-spine steps of a node it does not erase** (it keeps every
    constructor and the reservation flag). -/
theorem Value.foldedSpine1_dropDeadHidden_m374A {x : Value}
    (hx : ∀ ℓ w, x ≠ .shrLoan false ℓ none w) {e : PathElem}
    (h : x.dropDeadHidden.FoldedSpineAlong [e]) : x.FoldedSpineAlong [e] := by
  cases x with
  | shrLoan vis ℓ α w =>
      cases vis with
      | true =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢
      | false =>
          cases α with
          | none => exact absurd rfl (hx ℓ w)
          | some a =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢
  | resLoan res =>
      cases res with
      | true | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢
  | bot o =>
      cases o with
      | none | some =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
      cases e with
      | field i =>
          simp only [Value.dropDeadHidden, Value.FoldedSpineAlong, Values.dropDeadHidden_eq_map,
            List.getElem?_map, Option.map_eq_some_iff, and_true] at h ⊢
          obtain ⟨_, a, ha, -⟩ := h
          exact ⟨a, ha⟩
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h
  | lit | fnPtr | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | var | mutLoan | mutBorrow | pinnedMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | box | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h ⊢

/-- A path into the activated content of `X ++ [e]` enters it at a strict prefix or at `X`. -/
theorem Value.InArlArbContent.snoc_m374A {v : Value} {X : PathElems} {e : PathElem}
    (h : v.InArlArbContent (X ++ [e])) :
    v.InArlArbContent X ∨ (e = .loan ∧ ∃ u, Read v X u ∧ u.IsAct_m374A) := by
  obtain ⟨Q₀, R, u, hEq, hru, hu⟩ := h
  rcases List.eq_nil_or_concat R with rfl | ⟨L, b, rfl⟩
  · obtain ⟨rfl, he⟩ := List.append_inj' hEq rfl
    simp only [List.cons.injEq, and_true] at he
    exact .inr ⟨he, u, hru, hu⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hEq
    obtain ⟨rfl, -⟩ := List.append_inj' hEq rfl
    exact .inl ⟨Q₀, L, u, rfl, hru, hu⟩

/-- C3's coordinates compose with a derivation below their end. -/
theorem Value.DropFaithful_m374A.append_m374A {v₀ v : Value} {X₀ X : PathElems}
    (h : Value.DropFaithful_m374A v₀ v X₀ X) :
    ∀ {m₀ m : Value} {S₀ S : PathElems}, Read v₀ X₀ m₀ → Read v X m →
      Value.DropFaithful_m374A m₀ m S₀ S → Value.DropFaithful_m374A v₀ v (X₀ ++ S₀) (X ++ S) := by
  induction h with
  | nil =>
      intro m₀ m S₀ S hr₀ hr hs
      obtain rfl := Read.det hr₀ (.base rfl rfl)
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hs
  | keep hc₀ hc hk _ ih =>
      intro m₀ m S₀ S hr₀ hr hs
      obtain ⟨c₀', hc₀', hr₀'⟩ := Read.cons_iff.mp hr₀
      rw [hc₀] at hc₀'
      cases hc₀'
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      exact .keep hc₀ hc hk (ih hr₀' hr' hs)
  | erase hne _ ih =>
      intro m₀ m S₀ S hr₀ hr hs
      obtain ⟨c₀', hc₀', hr₀'⟩ := Read.cons_iff.mp hr₀
      simp only [Value.childAt, Option.some.injEq] at hc₀'
      subst hc₀'
      exact .erase hne (ih hr₀' hr hs)
  | cycleSwap hc₀ hc _ ih =>
      intro m₀ m S₀ S hr₀ hr hs
      obtain ⟨c₀', hc₀', hr₀'⟩ := Read.cons_iff.mp hr₀
      rw [hc₀] at hc₀'
      cases hc₀'
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      exact .cycleSwap hc₀ hc (ih hr₀' hr' hs)

/-- One step of the drop correspondence at a node the drop does not peel: the node of the dropped
    value at `e` comes from the source node's child at `e`, with the source's identifier, a
    folded-spine step of the dropped node is one of the source, and activated nodes are kept. -/
theorem Value.dropStep_m374A {m md cd : Value} {e : PathElem}
    (hrel : md = m ∨ (md = m.dropDeadHidden ∧ ∀ ℓ w, m ≠ .shrLoan false ℓ none w))
    (hcd : md.childAt e = some cd) :
    ∃ c, m.childAt e = some c ∧ (cd = c ∨ cd = c.dropDeadHidden) ∧
      Value.hidShrId_m374A md = Value.hidShrId_m374A m ∧
      (md.FoldedSpineAlong [e] → m.FoldedSpineAlong [e]) ∧
      (m.IsAct_m374A → md.IsAct_m374A) := by
  rcases hrel with rfl | ⟨rfl, hx⟩
  · exact ⟨cd, hcd, .inl rfl, rfl, id, id⟩
  · refine ?_
    have hid := Value.hidShrId_dropDeadHidden_m374A hx
    rcases Value.dropDeadHidden_childAt_cases hx with hd | hch
    · rw [hd] at hcd
      exact ⟨cd, hcd, .inl rfl, hid, Value.foldedSpine1_dropDeadHidden_m374A hx,
        Value.isAct_dropDeadHidden_m374A⟩
    · obtain ⟨c, hc, rfl⟩ := hch e cd hcd
      exact ⟨c, hc, .inr rfl, hid, Value.foldedSpine1_dropDeadHidden_m374A hx,
        Value.isAct_dropDeadHidden_m374A⟩

/-- **The key of the closing drop's inverse** (round m374A): a C3 derivation from a node `m₀` of
    the entry value to a node `md` of the DROPPED value, at a state where `md` is the node `m` of
    the pre-drop value or its drop, is followed by a C3 derivation of the PRE-DROP value: at a hidden
    shared loan of the entry the pre-drop node carries the same identifier (OLD with identifiers,
    the run-level invariant `h`), so an erase of the dropped coordinates is either an erase of the
    pre-drop coordinates (the loan is not there) or the drop's own erase of that very loan (the
    pre-drop coordinates keep it and step into its content, the loan's identifier is not at the
    root of the dropped content by uniqueness, `Value.erase_ne_m374A`). Free places stay free
    through the drop; slot heads and activated nodes are kept. -/
theorem Value.SlotInvG_m374A.dropKey_m374A {r₀ r : Value}
    (h : Value.SlotInvG_m374A Value.OldId_m374A r₀ r) :
    ∀ {m₀ md : Value} {S₀ Sd : PathElems}, Value.DropFaithful_m374A m₀ md S₀ Sd →
      ∀ {X₀ X Xd : PathElems} {m : Value}, Read r₀ X₀ m₀ → Read r X m →
        Read r.dropDeadHidden Xd md → Value.DropFaithful_m374A r₀ r X₀ X →
        (md = m ∨ md = m.dropDeadHidden) → Value.HidUnique_m374A m →
        (r.dropDeadHidden.FoldedSpineAlong Xd → r.FoldedSpineAlong X) →
        (r.InArlArbContent X → r.dropDeadHidden.InArlArbContent Xd) →
        ∀ {n₀ nd : Value}, Read m₀ S₀ n₀ → Read md Sd nd →
          Value.OldW_m374A n₀ nd ∨ r.dropDeadHidden.SynFree_m360A (Xd ++ Sd) ∨
            nd.IsAct_m374A := by
  intro m₀ md S₀ Sd hdf
  induction hdf with
  | nil =>
      intro X₀ X Xd m hr₀ hr hrd hdf₀ hrel hu hsp harl n₀ nd hn₀ hnd
      obtain rfl := Read.det hn₀ (.base rfl rfl)
      obtain rfl := Read.det hnd (.base rfl rfl)
      rw [List.append_nil]
      rcases h X₀ X n₀ m hdf₀ hr₀ hr with hold | hfree | hact
      · left
        intro κ hκ
        rcases hrel with rfl | rfl
        · exact hold.1 κ hκ
        · exact Value.slotHead_dropDeadHidden_m374A (hold.1 κ hκ)
      · right
        left
        rcases hfree with hns | ha
        · exact .inl fun hs => hns (hsp hs)
        · exact .inr (harl ha)
      · right
        right
        rcases hrel with rfl | rfl
        · exact hact
        · exact Value.isAct_dropDeadHidden_m374A hact
  | @keep m₀ md c₀ cd e S₀ Sd hc₀ hcd hk _ ih =>
      intro X₀ X Xd m hr₀ hr hrd hdf₀ hrel hu hsp harl n₀ nd hn₀ hnd
      obtain ⟨c₀', hc₀', hn₀'⟩ := Read.cons_iff.mp hn₀
      rw [hc₀] at hc₀'
      cases hc₀'
      obtain ⟨cd', hcd', hnd'⟩ := Read.cons_iff.mp hnd
      rw [hcd] at hcd'
      cases hcd'
      have hfree : r.SynFree_m360A X →
          r.dropDeadHidden.SynFree_m360A (Xd ++ e :: Sd) := fun hf => by
        have h' : r.dropDeadHidden.SynFree_m360A Xd := by
          rcases hf with hns | ha
          · exact .inl fun hs => hns (hsp hs)
          · exact .inr (harl ha)
        exact h'.append_m374A (e :: Sd)
      by_cases hpeel : md ≠ m ∧ ∃ ℓ w, m = .shrLoan false ℓ none w
      · obtain ⟨hne, ℓm, w, rfl⟩ := hpeel
        have hmd : md = w.dropDeadHidden := by
          rcases hrel with h' | h'
          · exact absurd h' hne
          · rw [h']
            rfl
        rcases h X₀ X m₀ _ hdf₀ hr₀ hr with hold | hf | hact
        · have h₂ : Value.hidShrId_m374A m₀ = some ℓm := by
            rw [← hold.2]
            rfl
          have := hk ℓm h₂
          rw [hmd] at this
          exact absurd this (Value.erase_ne_m374A hu)
        · exact .inr (.inl (hfree hf))
        · exact absurd hact (Value.notAct_m374A rfl)
      · have hrel' : md = m ∨ (md = m.dropDeadHidden ∧ ∀ ℓ w, m ≠ .shrLoan false ℓ none w) := by
          rcases hrel with h' | h'
          · exact .inl h'
          · by_cases hm : md = m
            · exact .inl hm
            · refine .inr ⟨h', fun ℓ w he => hpeel ⟨hm, ℓ, w, he⟩⟩
        obtain ⟨c, hmc, hcc, hid, hpass, hactd⟩ := Value.dropStep_m374A hrel' hcd
        have hk' : ∀ ℓ, Value.hidShrId_m374A m₀ = some ℓ → Value.hidShrId_m374A m = some ℓ :=
          fun ℓ hℓ => hid ▸ hk ℓ hℓ
        have hdf₁ := hdf₀.append_m374A hr₀ hr (.keep hc₀ hmc hk' .nil)
        have hr₀' : Read r₀ (X₀ ++ [e]) c₀ := hr₀.append (Read.cons_iff.mpr ⟨_, hc₀, .base rfl rfl⟩)
        have hr' : Read r (X ++ [e]) c := hr.append (Read.cons_iff.mpr ⟨_, hmc, .base rfl rfl⟩)
        have hrd' : Read r.dropDeadHidden (Xd ++ [e]) cd :=
          hrd.append (Read.cons_iff.mpr ⟨_, hcd, .base rfl rfl⟩)
        have hsp' : r.dropDeadHidden.FoldedSpineAlong (Xd ++ [e]) →
            r.FoldedSpineAlong (X ++ [e]) := fun hs => by
          obtain ⟨h₁, h₂⟩ := (Value.FoldedSpineAlong.append_iff_tuD hrd).mp hs
          exact (Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hsp h₁, hpass h₂⟩
        have harl' : r.InArlArbContent (X ++ [e]) →
            r.dropDeadHidden.InArlArbContent (Xd ++ [e]) := fun ha => by
          rcases ha.snoc_m374A with ha' | ⟨rfl, u, hru, hua⟩
          · exact (harl ha').append_m208A [e]
          · obtain rfl := Read.det hru hr
            exact ⟨Xd, [], md, rfl, hrd, hactd hua⟩
        have hres := ih hr₀' hr' hrd' hdf₁ hcc (hu.child hmc) hsp' harl' hn₀' hnd'
        rw [List.append_assoc, List.singleton_append] at hres
        exact hres
  | @erase ℓ α w md S₀ Sd hne _ ih =>
      intro X₀ X Xd m hr₀ hr hrd hdf₀ hrel hu hsp harl n₀ nd hn₀ hnd
      obtain ⟨w', hw', hn₀'⟩ := Read.cons_iff.mp hn₀
      simp only [Value.childAt, Option.some.injEq] at hw'
      subst hw'
      have hr₀' : Read r₀ (X₀ ++ [.loan]) w := hr₀.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      by_cases hpeel : md ≠ m ∧ ∃ ℓ' w'', m = .shrLoan false ℓ' none w''
      · obtain ⟨hne', ℓm, w'', rfl⟩ := hpeel
        have hmd : md = w''.dropDeadHidden := by
          rcases hrel with h' | h'
          · exact absurd h' hne'
          · rw [h']
            rfl
        rcases h X₀ X _ _ hdf₀ hr₀ hr with hold | hf | hact
        · have hid₀ : Value.hidShrId_m374A (.shrLoan false ℓm none w'') =
              Value.hidShrId_m374A (.shrLoan false ℓ α w) := hold.2
          simp only [Value.hidShrId_m374A, Option.some.injEq] at hid₀
          subst hid₀
          have hdf₁ := hdf₀.append_m374A hr₀ hr
            (.keep (e := .loan) rfl rfl (fun ℓ' hℓ' => hold.2 ▸ hℓ') .nil)
          have hr' : Read r (X ++ [.loan]) w'' := hr.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
          have hsp' : r.dropDeadHidden.FoldedSpineAlong Xd → r.FoldedSpineAlong (X ++ [.loan]) :=
            fun hs => (Value.FoldedSpineAlong.append_iff_tuD hr).mpr
              ⟨hsp hs, by simp [Value.FoldedSpineAlong]⟩
          have harl' : r.InArlArbContent (X ++ [.loan]) → r.dropDeadHidden.InArlArbContent Xd :=
            fun ha => by
              rcases ha.snoc_m374A with ha' | ⟨-, u, hru, hua⟩
              · exact harl ha'
              · obtain rfl := Read.det hru hr
                exact absurd hua (Value.notAct_m374A rfl)
          exact ih hr₀' hr' hrd hdf₁ (.inr hmd) (hu.child (e := .loan) rfl) hsp' harl' hn₀' hnd
        · have h' : r.dropDeadHidden.SynFree_m360A Xd := by
            rcases hf with hns | ha
            · exact .inl fun hs => hns (hsp hs)
            · exact .inr (harl ha)
          exact .inr (.inl (h'.append_m374A Sd))
        · exact absurd hact (Value.notAct_m374A rfl)
      · have hid : Value.hidShrId_m374A md = Value.hidShrId_m374A m := by
          rcases hrel with h' | h'
          · rw [h']
          · by_cases hm : md = m
            · rw [hm]
            · rw [h']
              exact Value.hidShrId_dropDeadHidden_m374A fun ℓ' w'' he => hpeel ⟨hm, ℓ', w'', he⟩
        have hdf₁ := hdf₀.append_m374A hr₀ hr (.erase (hid ▸ hne) .nil)
        rw [List.append_nil] at hdf₁
        exact ih hr₀' hr hrd hdf₁ hrel hu hsp harl hn₀' hnd
  | @cycleSwap m₀ md c₀ cd S₀ Sd hc₀ hcd _ ih =>
      intro X₀ X Xd m hr₀ hr hrd hdf₀ hrel hu hsp harl n₀ nd hn₀ hnd
      obtain ⟨c₀', hc₀', hn₀'⟩ := Read.cons_iff.mp hn₀
      rw [hc₀] at hc₀'
      cases hc₀'
      obtain ⟨cd', hcd', hnd'⟩ := Read.cons_iff.mp hnd
      rw [hcd] at hcd'
      cases hcd'
      by_cases hpeel : md ≠ m ∧ ∃ ℓ w, m = .shrLoan false ℓ none w
      · obtain ⟨hne, ℓm, w, rfl⟩ := hpeel
        rcases h X₀ X m₀ _ hdf₀ hr₀ hr with hold | hf | hact
        · have h₂ : Value.hidShrId_m374A m₀ = some ℓm := by
            rw [← hold.2]
            rfl
          cases m₀ with
          | shrLoan => simp [Value.childAt] at hc₀
          | _ => simp [Value.hidShrId_m374A] at h₂
        · have h' : r.dropDeadHidden.SynFree_m360A Xd := by
            rcases hf with hns | ha
            · exact .inl fun hs => hns (hsp hs)
            · exact .inr (harl ha)
          exact .inr (.inl (h'.append_m374A _))
        · exact absurd hact (Value.notAct_m374A rfl)
      · have hrel' : md = m ∨ (md = m.dropDeadHidden ∧ ∀ ℓ w, m ≠ .shrLoan false ℓ none w) := by
          rcases hrel with h' | h'
          · exact .inl h'
          · by_cases hm : md = m
            · exact .inl hm
            · refine .inr ⟨h', fun ℓ w he => hpeel ⟨hm, ℓ, w, he⟩⟩
        obtain ⟨c, hmc, hcc, -, hpass, -⟩ := Value.dropStep_m374A hrel' hcd
        have hdf₁ := hdf₀.append_m374A hr₀ hr (.cycleSwap hc₀ hmc .nil)
        have hr₀' : Read r₀ (X₀ ++ [.deref]) c₀ :=
          hr₀.append (Read.cons_iff.mpr ⟨_, hc₀, .base rfl rfl⟩)
        have hr' : Read r (X ++ [.cycle]) c := hr.append (Read.cons_iff.mpr ⟨_, hmc, .base rfl rfl⟩)
        have hrd' : Read r.dropDeadHidden (Xd ++ [.cycle]) cd :=
          hrd.append (Read.cons_iff.mpr ⟨_, hcd, .base rfl rfl⟩)
        have hsp' : r.dropDeadHidden.FoldedSpineAlong (Xd ++ [.cycle]) →
            r.FoldedSpineAlong (X ++ [.cycle]) := fun hs => by
          obtain ⟨h₁, h₂⟩ := (Value.FoldedSpineAlong.append_iff_tuD hrd).mp hs
          exact (Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hsp h₁, hpass h₂⟩
        have harl' : r.InArlArbContent (X ++ [.cycle]) →
            r.dropDeadHidden.InArlArbContent (Xd ++ [.cycle]) := fun ha => by
          rcases ha.snoc_m374A with ha' | ⟨he, -⟩
          · exact (harl ha').append_m208A [.cycle]
          · cases he
        have hres := ih hr₀' hr' hrd' hdf₁ hcc (hu.child hmc) hsp' harl' hn₀' hnd'
        rw [List.append_assoc, List.singleton_append] at hres
        exact hres

/-- **The slot invariant of one binding through the closing drop** (round m374A): from the
    run-level invariant with identifiers at the pre-drop value and the uniqueness of its hidden
    loans, the walk-level invariant at the dropped value (`Value.SlotInvG_m374A.dropKey_m374A`
    from the root). -/
theorem Value.SlotInvG_m374A.drop_m374A {r₀ r : Value}
    (h : Value.SlotInvG_m374A Value.OldId_m374A r₀ r) (hu : Value.HidUnique_m374A r) :
    Value.SlotInvG_m374A Value.OldW_m374A r₀ r.dropDeadHidden := by
  intro P₀ Pd n₀ nd hdf hr₀ hrd
  have hres := h.dropKey_m374A hdf (X₀ := []) (X := []) (Xd := []) (m := r) (.base rfl rfl)
    (.base rfl rfl) (.base rfl rfl) .nil (.inr rfl) hu (fun _ => trivial)
    (fun ⟨Q₀, R, _, hQ, _, _⟩ => by simp at hQ) hr₀ hrd
  rw [List.nil_append] at hres
  exact hres

/-- **The slot invariant through the closing drop** (environment level; the uniqueness of the
    hidden loans of the pre-drop state from its loan uniqueness). -/
theorem Env.SlotInv_m374A.drop_m374A {Ω₀ Ω : Env}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω)
    (hU : ∀ {q q' : Path} {n n' : Value} {ℓ : LoanId}, EnvRead Ω q n → EnvRead Ω q' n' →
      n.loanId = some ℓ → n'.loanId = some ℓ → q' = q) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω.dropDeadHidden := by
  refine ⟨(Env.curFrame_bindings_length_of_frames (Env.frames_dropDeadHidden Ω)).trans h.1,
    fun i x r₀ rd hi hb₀ hb => ?_⟩
  rw [Env.bindings_dropDeadHidden, List.getElem?_map] at hb
  obtain ⟨⟨b, r⟩, hbr, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (h.2 i x r₀ r hi hb₀ hbr).drop_m374A (Value.HidUnique_m374A.of_loanUnique hU hbr)

/-! ### The walk -/

/-- **The walk-level slot invariant across a DEAD-RIGHT-F step** (the written dead borrow, over a
    mutable borrow, is no folded spine and no slot head). -/
theorem Env.SlotInv_m374A.foldDeadRight_m374A {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω₀ Ω Ω' : Env} (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  exact h.update_m374A hget fun _ _ _ _ _ hI => hI.leaf_m374A Value.OldW_m374A.stable_m374A
    (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs) (.inl rfl)
    (fun _ hold => hold.trans_m374A (Value.OldW_m374A.of_noSlot_m374A rfl))
    (fun ha => absurd ha (Value.notAct_m374A rfl))

/-- **The walk-level slot invariant across a step of the post-phase walk**: W, ARL-LIFT and AW
    update a current-frame binding (round I1), DEAD-RIGHT-F writes a dead borrow. -/
theorem Env.SlotInv_m374A.postWalkStep_m374A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω₀ Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · obtain ⟨i, out, hi, rfl⟩ := hW.cur_m364A
    exact h.cur_m374A hi
  · exact h.foldDeadRight_m374A hfd
  · obtain ⟨i, out, hi, rfl⟩ := hAL.cur_m364A
    exact h.cur_m374A hi
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hAW.rootData
    exact h.cur_m374A hi
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hRD.rootData
    exact h.cur_m374A hi
  · obtain ⟨i, out, hi, rfl⟩ := hFF.update
    exact h.cur_m374A hi
  · obtain ⟨i, out, hi, rfl⟩ := hRC.update
    exact h.cur_m374A hi

/-- The walk-level slot invariant along the post-phase walk. -/
theorem Env.SlotInv_m374A.postWalk_m374A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω₀ Ω Ω' : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω')
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω) :
    Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω' := by
  induction hwalk with
  | refl => exact h
  | tail _ hstep ih => exact ih.postWalkStep_m374A hstep

/-! ### The slot burial C1 -/

/-- **C1 from the slot invariant** (m370I's `Env.SlotInvW.buried`, the route's last step): at a
    C3 landing slot the entry node's slot head is gone (no OLD), so the slot's place is free —
    and so is everything below it — or holds an activated node, whose only child edge is `loan`. -/
theorem Env.SlotInv_m374A.buried_m374A {Ω₀ Ω : Env}
    (h : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldW_m374A) Ω₀ Ω) :
    Env.OuterSlotSubjBuried_m355C Ω₀ Ω := by
  intro i P S α₁ x root ℓ a₀ a τ_p_0 τ_p w hs hb hr
  obtain ⟨hi, x', r₀, r, P₀, hb₀, hb', ⟨n₀, hn₀, hsh⟩, he, hgone⟩ := hs
  rw [hb] at hb'
  obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  cases hx
  obtain ⟨n, hn, hnS⟩ := Read.split hr
  rcases h.2 i x r₀ root hi hb₀ hb P₀ P n₀ n he hn₀ hn with hold | hfree | hact
  · exact absurd ⟨n, hn, hold α₁ hsh⟩ hgone
  · rcases hfree with hns | harl
    · exact .inl fun hsp => hns (Value.FoldedSpineAlong.prefix_m374A hsp)
    · exact .inr (harl.append_m208A S)
  · right
    cases S with
    | nil =>
        obtain rfl := Read.det hnS (.base rfl rfl)
        rcases hact with ⟨_, _, _, _, _, h'⟩ | ⟨_, _, _, _, _, _, h'⟩
        · cases h'
        · cases h'
    | cons e S' =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hnS
        rcases hact with ⟨α, τp, β, τf, c', rfl⟩ | ⟨α, τp, τc, β, τf, c', rfl⟩
        · cases e with
          | loan => exact ⟨P, S', _, rfl, hn, .inl ⟨α, τp, β, τf, c', rfl⟩⟩
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
        · cases e with
          | loan => exact ⟨P, S', _, rfl, hn, .inr ⟨α, τp, τc, β, τf, c', rfl⟩⟩
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **The slot burial C1 at every reached state of the post-phase walk, from `sim_inv` at the
    End's entry** (round m374A, round C1; replaces the row `Env.WalkOpen.slotBuried_m366A`): the
    slot invariant with identifiers holds at the End's entry (identity coordinates), is carried
    with m360A's run fact (for the free slots) across the ending of the hard shared borrows and
    the checked End run (the dying lifetimes are neither frozen — `BC.NoOutliveFrozen` — nor
    hidden) and the metadata End; the closing drop maps it to C3's dropped coordinates (uniqueness
    of the hidden loans at the pre-drop state, `hU`); the walk keeps it; its last step is C1. No
    row. -/
theorem Env.OuterSlotSubjBuried_m355C.walkState_m374A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Tr : Nat → Lifetime → Prop} {Ω₀ Ω_b Ω_f Ω Ω₁ : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hU : ∀ {q q' : Path} {n n' : Value} {ℓ : LoanId}, EnvRead Ω q n → EnvRead Ω q' n' →
      n.loanId = some ℓ → n'.loanId = some ℓ → q' = q)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω.dropDeadHidden Ω₁) :
    Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁ := by
  have hnf : Env.OuterNFSyn_m349I Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn
  have hwf : Env.WellFormedAndLive D Δ Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hR₁ : Env.RunSyn_m360A Γ Ω₀ Ω_b :=
    hbatch.runSyn_m360A ⟨hnf.toIn_m360A, Env.OuterSoftSyn_m360A.entry_m360A hinv.closedCycles hwf⟩
  have hM₀ : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω₀ :=
    .refl_m374A (Value.SlotInvG_m374A.refl_m374A Value.OldId_m374A.refl_m374A) Ω₀
  have hM₁ := hbatch.slotInv_m374A hM₀
  have hM₂ : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω_f := by
    refine (hsteps.slotInv_m374A (fun a ha α₀ hα => ⟨fun hf => hα ?_, fun hh' => hα ?_,
      fun hh' => hα ?_⟩) hR₁ hM₁).2
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup.frozen_live hf))
    · have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω₀ :=
        ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans ha.toReorgEnd)
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh'
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr hh')
  exact (((hM₂.endLifetimes_m374A hend).drop_m374A hU).postWalk_m374A hwalk).buried_m374A

/-- **The current frame's length at every reached state of the post-phase walk** (round m386B;
    port of m381I's `curLen_walkState_m381I`, `reports/bc3-wI-m381.md` cp. 3): the first conjunct
    of the slot invariant `Env.SlotInv_m374A`, carried exactly as in
    `Env.OuterSlotSubjBuried_m355C.walkState_m374A` (same premises). Read by the walk's dispatch
    (`Env.postWalk_progress_m7w3`): a current-frame trigger is no T3 subject
    (`Env.WalkTrigSubj_m140D.curNotT3_m386B`). -/
theorem Env.curLen_walkState_m386B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Tr : Nat → Lifetime → Prop} {Ω₀ Ω_b Ω_f Ω Ω₁ : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hU : ∀ {q q' : Path} {n n' : Value} {ℓ : LoanId}, EnvRead Ω q n → EnvRead Ω q' n' →
      n.loanId = some ℓ → n'.loanId = some ℓ → q' = q)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω.dropDeadHidden Ω₁) :
    Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
  have hnf : Env.OuterNFSyn_m349I Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn
  have hwf : Env.WellFormedAndLive D Δ Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hR₁ : Env.RunSyn_m360A Γ Ω₀ Ω_b :=
    hbatch.runSyn_m360A ⟨hnf.toIn_m360A, Env.OuterSoftSyn_m360A.entry_m360A hinv.closedCycles hwf⟩
  have hM₀ : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω₀ :=
    .refl_m374A (Value.SlotInvG_m374A.refl_m374A Value.OldId_m374A.refl_m374A) Ω₀
  have hM₁ := hbatch.slotInv_m374A hM₀
  have hM₂ : Env.SlotInv_m374A (Value.SlotInvG_m374A Value.OldId_m374A) Ω₀ Ω_f := by
    refine (hsteps.slotInv_m374A (fun a ha α₀ hα => ⟨fun hf => hα ?_, fun hh' => hα ?_,
      fun hh' => hα ?_⟩) hR₁ hM₁).2
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup.frozen_live hf))
    · have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω₀ :=
        ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans ha.toReorgEnd)
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh'
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr hh')
  exact (((hM₂.endLifetimes_m374A hend).drop_m374A hU).postWalk_m374A hwalk).1

end BorrowCheck.LLBCA

end
