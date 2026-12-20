module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynRun402
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynEnd360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchEndCarry

@[expose] public section

/-! # The V1 clauses across the End run (round m402A)

Proof-only (`reports/bc3-wA-m402.md`). Every rule of `DirectReorgEnd` keeps the V1 clauses in their
run form `Env.SynRunG_m402A` (pending exemption `Value.PendMb_m402A dy`, `dy` the dying lifetimes),
from any binding offset `n` at or above the current frame's length, any gate and chain environment,
for the subjects of `outer_nf_syn` (`Value.SubjA_m402A`) and of `outer_mb_syn` (`Value.MbAt_m402A`),
given the run fact `Env.RunP_m402A` of the End's own context (the free slots: the subjects of a
dying lifetime and the soft slots). Leaves and same-shape rewrites keep it; every give-back writes
at a free slot; ReorgEnd-ReservedBorrow-Activate at `res_b = true` writes at a free slot (the RB
part of `outer_nf_syn`: an outer reserved borrow on a folded spine with distinct lifetimes would be
a subject of its dying initial lifetime) or writes `ARB(MB(β₀ …))` with `β₀ = α₀` dying (all below
it pending). Along the checked run, from the End's entry; at the run's end the pending exemption is
discharged by `Ω_e.noLifetimeFor (Γ.kill Α)`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A write keeps the current frame's length. -/
theorem EnvWrite.curLen_m402A {Ω Ω' : Env} {π : Path} {x : Value} (hw : EnvWrite Ω π x Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.curFrame_bindings_length_update _ _ _

/-! ### Node heads -/

/-- Proof-only (round m402A): the mutable-borrow node kind. -/
def Value.isMb_m402A : Value → Bool
  | .mutBorrow .. => true
  | _ => false

/-- Proof-only (round m402A): **`x` has no more subjects at its root than `u`** (of landing,
    reserved-borrow, mutable-borrow initial, or mutable-borrow view kinds). -/
def Value.SameHead_m402A (x u : Value) : Prop :=
  (∀ a, x.LandSubjectAt [] a → u.LandSubjectAt [] a) ∧
    (∀ a, x.RbNeAt_m402A [] a → u.RbNeAt_m402A [] a) ∧
    (∀ a, x.MbAt_m402A [] a → u.MbAt_m402A [] a) ∧
    (∀ a, x.MbViewAt_m625A [] a → u.MbViewAt_m625A [] a)

/-- A node that is neither a subject node nor a mutable borrow has no subject at its root. -/
theorem Value.SameHead_m402A.of_none {x : Value} (u : Value) (hx : x.isSubjA_m402A = false)
    (hm : x.isMb_m402A = false) : Value.SameHead_m402A x u := by
  refine ⟨fun a h => absurd (.inl h) (Value.noSubjA_of_m402A hx a),
    fun a h => absurd (.inr h) (Value.noSubjA_of_m402A hx a), fun a h => ?_, fun a h => ?_⟩
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    obtain rfl := (Read.det hr (.base rfl rfl)).symm
    simp [Value.isMb_m402A] at hm
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    obtain rfl := (Read.det hr (.base rfl rfl)).symm
    simp [Value.isMb_m402A] at hm

/-- Proof-only (round m402A): **the node facts of a subject kind** used by the End run. -/
structure Env.SubjNode_m402A (S : Value → PathElems → Lifetime → Prop) : Prop where
  kit : Env.SubjKit_m402A S
  none : ∀ {x : Value} {a : Lifetime}, x.isSubjA_m402A = false → x.isMb_m402A = false →
    ¬ S x [] a
  head : ∀ {x u : Value} {a : Lifetime}, Value.SameHead_m402A x u → S x [] a → S u [] a

theorem Env.subjNodeLand_m402A : Env.SubjNode_m402A Value.LandSubjectAt where
  kit := Env.subjKitLand_m402A
  none hx _ h := Value.noSubjA_of_m402A hx _ (.inl h)
  head h := h.1 _

theorem Env.subjNodeRb_m402A : Env.SubjNode_m402A Value.RbNeAt_m402A where
  kit := Env.subjKitRb_m402A
  none hx _ h := Value.noSubjA_of_m402A hx _ (.inr h)
  head h := h.2.1 _

theorem Env.subjNodeA_m402A : Env.SubjNode_m402A Value.SubjA_m402A where
  kit := Env.subjKitA_m402A
  none hx _ := Value.noSubjA_of_m402A hx _
  head h := fun hs => hs.imp (h.1 _) (h.2.1 _)

theorem Env.subjNodeMb_m402A : Env.SubjNode_m402A Value.MbAt_m402A where
  kit := Env.subjKitMb_m402A
  none _ hm h := by
    obtain ⟨_, _, _, _, _, hr⟩ := h
    obtain rfl := (Read.det hr (.base rfl rfl)).symm
    simp [Value.isMb_m402A] at hm
  head h := h.2.2.1 _

/-- The node facts of `Value.MbViewAt_m625A` (the view twin of `Env.subjNodeMb_m402A`). -/
theorem Env.subjNodeMbView_m625A : Env.SubjNode_m402A Value.MbViewAt_m625A where
  kit := Env.subjKitMbView_m625A
  none _ hm h := by
    obtain ⟨_, _, _, _, _, hr⟩ := h
    obtain rfl := (Read.det hr (.base rfl rfl)).symm
    simp [Value.isMb_m402A] at hm
  head h := h.2.2.2 _

/-! ### The soft slots and the run fact -/

/-- Proof-only (round m402A): **the soft slots of the outer named bindings are free** (off the
    folded spines or pending). -/
def Env.SoftP_m402A (dy : Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    n.SoftSlotC_m210C → root.FreeP_m402A dy P

/-- Proof-only (round m402A): **the run fact**: `outer_nf_syn`'s run form at the End's own context
    and the soft-slot companion. -/
def Env.RunP_m402A (dy : Lifetime → Prop) (Γ : BC.LftCtx) (E Ω : Env) : Prop :=
  Env.SynRunG_m402A Ω.curFrame.bindings.length Value.SubjA_m402A
    (fun a => a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E) dy E Ω ∧
    Env.SoftP_m402A dy Ω

/-- Proof-only (round m402A): **the slot at `π` is free** (when it is a named binding outside the
    current frame). -/
def Env.SlotFreeP_m402A (dy : Lifetime → Prop) (Ω : Env) (π : Path) : Prop :=
  ∀ (x : String) (root : Value), Ω.curFrame.bindings.length ≤ π.pos →
    Ω.bindings[π.pos]? = some (.named x, root) → root.FreeP_m402A dy π.projs

/-- A free slot stays free across a write at a disjoint path. -/
theorem Env.SlotFreeP_m402A.envWrite {dy : Lifetime → Prop} {a Ω₁ : Env} {π_b π_l : Path}
    {x₁ : Value} (h : Env.SlotFreeP_m402A dy a π_l) (hw : EnvWrite a π_b x₁ Ω₁)
    (hdisj : Path.Disjoint π_b π_l) : Env.SlotFreeP_m402A dy Ω₁ π_l := by
  obtain ⟨b, root₀, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  intro x root hi hb
  rw [Env.curFrame_bindings_length_update] at hi
  have hlt : π_b.pos < a.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [Env.bindings_update a π_b.pos out hget] at hb
  by_cases hp : π_b.pos = π_l.pos
  · rw [← hp, List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact (h x root₀ hi (hp ▸ hget)).write hu hwr fun h' => hdisj.1 ⟨hp, h'⟩
  · rw [List.getElem?_set_ne hp] at hb
    exact h x root hi hb

/-- **A slot from the run fact**: a subject of a lifetime neither frozen nor hidden. -/
theorem Env.RunP_m402A.slotAt {dy : Lifetime → Prop} {Γ : BC.LftCtx} {E Ω : Env}
    (h : Env.RunP_m402A dy Γ E Ω) {π : Path} {u : Value} {a : Lifetime}
    (hr : EnvRead Ω π u) (hu : u.SubjA_m402A [] a) (hf : a ∉ Γ.frozen) (hh : a ∉ Ω.hidden)
    (hhE : a ∉ E.hidden) : Env.SlotFreeP_m402A dy Ω π := by
  intro x root hi hb
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      have hnfz : a ∉ Env.frz Γ E := fun hm =>
        hhE (List.mem_toFinset.mp (Env.frz_subset_hidden Γ E hm))
      rcases h.1 π.pos x root π.projs a hi hb (Value.SubjA_m402A.of_read hrd hu) ⟨hf, hnfz⟩ with
        h1 | h2
      · exact h1
      · exact ((h2.hiddenIn_m360A hb).elim hh hhE).elim

/-- **A slot from the companion fact**: a soft slot. -/
theorem Env.SoftP_m402A.slotAt {dy : Lifetime → Prop} {Ω : Env} (h : Env.SoftP_m402A dy Ω)
    {π : Path} {u : Value} (hr : EnvRead Ω π u) (hu : u.SoftSlotC_m210C) :
    Env.SlotFreeP_m402A dy Ω π := by
  intro x root hi hb
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      exact h π.pos x root π.projs u hi hb hrd hu

/-- **The companion fact across the update of one binding by a write**. -/
theorem Env.SoftP_m402A.update {dy : Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftP_m402A dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      ∀ Y n, Read x Y n → n.SoftSlotC_m210C → out.FreeP_m402A dy (W ++ Y)) :
    Env.SoftP_m402A dy (Ω.update i out) := by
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
      · exact (h j x' root P n' hj hget hrn' hn).write hm hw hWP
      · obtain ⟨y, -, hy, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
          (by rw [List.append_nil]; exact hwZ)
        exact (hn.leaf_m360A hZ hy).elim
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P n hj hb hr hn

/-- A node with no child has nothing read strictly below it. -/
theorem Value.noChild_read_m402A {x y : Value} (hc : ∀ e, x.childAt e = none) {Y : PathElems}
    (hr : Read x Y y) : Y = [] := by
  cases Y with
  | nil => rfl
  | cons e T =>
      obtain ⟨c, hcc, -⟩ := Read.cons_iff.mp hr
      rw [hc e] at hcc
      cases hcc

/-- **The companion fact across the write of a childless node** that is a soft slot only if the old
    node is, and if the old node is no mutable borrow (`hu`) or its freedom carries (`hum`). -/
theorem Env.SoftP_m402A.bare {dy : Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftP_m402A dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out) (hc : ∀ e, x.childAt e = none)
    (hat : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftP_m402A dy (Ω.update i out) := by
  refine h.update hget hm hw fun hi x' hx Y n hr hn => ?_
  subst hx
  obtain rfl := Value.noChild_read_m402A hc hr
  obtain rfl := Read.det hr (.base rfl rfl)
  rw [List.append_nil]
  exact (h i x' root W u hi hget hm (hat hn)).write_at hm hw hum

/-- **The companion fact across a write at a free slot holding no mutable borrow.** -/
theorem Env.SoftP_m402A.slotWrite {dy : Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftP_m402A dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w)
    (hs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' → root.FreeP_m402A dy W) :
    Env.SoftP_m402A dy (Ω.update i out) :=
  h.update hget hm hw fun hi x' hx Y _ _ _ => (hs hi x' hx).arrival hm hw hu Y

/-- **The companion fact across a write whose soft slots below its root are free in it**, its root
    a soft slot only if the old node is. -/
theorem Env.SoftP_m402A.writeGate {dy : Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftP_m402A dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y n, Read x (e :: Y) n → n.SoftSlotC_m210C → x.FreeP_m402A dy (e :: Y))
    (hat : ¬ x.SoftSlotC_m210C) : Env.SoftP_m402A dy (Ω.update i out) := by
  refine h.update hget hm hw fun hi x' hx Y n hr hn => ?_
  cases Y with
  | nil => exact absurd (Read.det hr (.base rfl rfl) ▸ hn) hat
  | cons e Y =>
      rcases hbelow e Y n hr hn with hns | hp
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      · exact .inr (hp.of_sub hw.readback)

/-- **The companion fact across a same-shape rewrite** (children kept, the new node a soft slot only
    if the old one is). -/
theorem Env.SoftP_m402A.same {dy : Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out x u : Value} {W : PathElems}
    (h : Env.SoftP_m402A dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W u)
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hSo : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftP_m402A dy (Ω.update i out) := by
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
    have hfree : root.FreeP_m402A dy P := by
      obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
      rcases hk with ⟨-, hmx, hmn⟩ | hmm | ⟨Z, -, hZ, hwZ⟩
      · rw [hmn] at hrm'
        rw [hmx] at hm
        exact h j x' root P u hj hget hrm' (hSo hm)
      · rw [hmm] at hrm'
        exact h j x' root P m hj hget hrm' hm
      · obtain ⟨y, -, hy, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
          (by rw [List.append_nil]; exact hwZ)
        exact (hm.leaf_m360A hZ hy).elim
    exact Value.FreeP_m402A.write_same hfree hw hr hH hH' hum
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P m hj hb hrm hm

/-! ### Environment-level forms -/

/-- Across an environment write at a free slot holding no mutable borrow. -/
theorem Env.SynRunG_m402A.envSlot {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g dy : Lifetime → Prop} {E Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x u : Value}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hn : Ω.curFrame.bindings.length ≤ n)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w) (hs : Env.SlotFreeP_m402A dy Ω π) :
    Env.SynRunG_m402A n S g dy E Ω' := by
  obtain ⟨b, root, out, hget, hu', hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.slotWrite K hget hu' hwr hu fun hi x' hx => by
    subst hx
    exact hs x' root (hn.trans hi) hget

/-- Across an environment write of a leaf that is no subject. -/
theorem Env.SynRunG_m402A.envLeaf {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g dy : Lifetime → Prop} {E Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x : Value}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ S x [] a) :
    Env.SynRunG_m402A n S g dy E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.leaf K hget hu hwr hxS hxL

/-- Across an environment gated write. -/
theorem Env.SynRunG_m402A.envGate {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g dy : Lifetime → Prop} {E Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x u : Value}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ e Y a, S x (e :: Y) a → x.FreeP_m402A dy (e :: Y))
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunG_m402A n S g dy E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.writeGate K hget hu hwr hbelow hat hum

/-- Across an environment same-shape rewrite. -/
theorem Env.SynRunG_m402A.envSame {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g dy : Lifetime → Prop} {E Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x u : Value}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunG_m402A n S g dy E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.same K hget hwr hu hH hH' hat hum

/-- The companion fact across an environment write at a free slot holding no mutable borrow. -/
theorem Env.SoftP_m402A.envSlot {dy : Lifetime → Prop} {Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SoftP_m402A dy Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w) (hs : Env.SlotFreeP_m402A dy Ω π) :
    Env.SoftP_m402A dy Ω' := by
  obtain ⟨b, root, out, hget, hu', hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.slotWrite hget hu' hwr hu fun hi x' hx => by
    subst hx
    exact hs x' root hi hget

/-- The companion fact across an environment write of a childless node. -/
theorem Env.SoftP_m402A.envBare {dy : Lifetime → Prop} {Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SoftP_m402A dy Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = none) (hat : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftP_m402A dy Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.bare hget hu hwr hc hat hum

/-- The companion fact across an environment write of a node with no spine below and no soft
    slot at its root. -/
theorem Env.SoftP_m402A.envLeaf {dy : Lifetime → Prop} {Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SoftP_m402A dy Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxs : ¬ x.SoftSlotC_m210C) :
    Env.SoftP_m402A dy Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.writeGate hget hu hwr (fun e Y _ _ _ => .inl (hxS e Y)) hxs

/-- The companion fact across an environment gated write. -/
theorem Env.SoftP_m402A.envGate {dy : Lifetime → Prop} {Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SoftP_m402A dy Ω) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ e Y n, Read x (e :: Y) n → n.SoftSlotC_m210C → x.FreeP_m402A dy (e :: Y))
    (hxs : ¬ x.SoftSlotC_m210C) : Env.SoftP_m402A dy Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.writeGate hget hu hwr hbelow hxs

/-- The companion fact across an environment same-shape rewrite. -/
theorem Env.SoftP_m402A.envSame {dy : Lifetime → Prop} {Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SoftP_m402A dy Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hSo : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftP_m402A dy Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.same hget hwr hu hH hH' hSo hum

/-! ### Node-head facts of the End's rewrites -/

/-- A mutable borrow whose view is reset to `none`, keeping its initial lifetime. -/
theorem Value.SameHead_m402A.mb {ℓ ℓ' : LoanId} {α₀ : Lifetime} {α' : Option Lifetime}
    {τ0 τ τ0' τ' : BC.Ty} {w w' : Value} :
    Value.SameHead_m402A (.mutBorrow ℓ α₀ none τ0 τ w) (.mutBorrow ℓ' α₀ α' τ0' τ' w') := by
  refine ⟨fun a h => absurd (.inl h) (Value.noSubjA_of_m402A rfl a),
    fun a h => absurd (.inr h) (Value.noSubjA_of_m402A rfl a), fun a h => ?_, fun a h => ?_⟩
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)
    exact ⟨ℓ', α', τ0', τ', w', .base rfl rfl⟩
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)

/-- A reserved borrow rewritten with the same lifetimes. -/
theorem Value.SameHead_m402A.rb {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β β' : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty} :
    Value.SameHead_m402A (.resBorrow res ℓ α₀ α τ_p τs β₀ β' τ_f_0 τ_f)
      (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) := by
  refine ⟨fun a h => absurd h (Value.noSubj_of_m360A rfl a), fun a h => ?_, fun a h => ?_,
    fun a h => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, he, hne⟩ := h.nil_cases
    simp only [Value.resBorrow.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, .base rfl rfl, hne⟩
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)

/-- A reserved loan rewritten with the same initial and borrow lifetimes. -/
theorem Value.SameHead_m402A.rl {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    Value.SameHead_m402A (.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs)
      (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  refine ⟨fun a h => ?_, fun a h => absurd h (Value.noRbNe_of_m402A rfl a), fun a h => ?_,
    fun a h => ?_⟩
  · rcases h with hh | hs
    · exact .inl (Value.headEq_resLoan_tuD.2.2.1 a hh)
    · obtain ⟨m, hm, hsn⟩ := Value.softLoanAt_iff.mp hs
      obtain rfl := Read.det hm (.base rfl rfl)
      exact .inr (Value.softLoanAt_iff.mpr ⟨_, .base rfl rfl,
        Value.headEq_resLoan_tuD.2.2.2 a hsn⟩)
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)

/-- A node with no child: nothing strictly below it is free-or-not, vacuously. -/
theorem Value.noChild_free_m402A {dy : Lifetime → Prop} {x : Value} (hc : ∀ e, x.childAt e = none)
    {S : Value → PathElems → Lifetime → Prop} :
    ∀ e Y a, S x (e :: Y) a → x.FreeP_m402A dy (e :: Y) := by
  intro e Y a _
  refine .inl fun hs => ?_
  obtain ⟨c, hcc, -⟩ := Value.foldedSpineAlong_cons_iff.mp hs |>.2
  rw [hc e] at hcc
  cases hcc

/-- Below an activated reserved borrow over a mutable borrow of a dying initial lifetime, every
    path is free (off the spine, or pending). -/
theorem Value.arbMb_free_m402A {dy : Lifetime → Prop} {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {ℓ : LoanId} {β₀ : Lifetime} {β' : Option Lifetime}
    {τ0 τ : BC.Ty} {w : Value} (hd : dy β₀) (e : PathElem) (Y : PathElems) :
    (Value.activatedResBorrow α τ_p β τ_f (.mutBorrow ℓ β₀ β' τ0 τ w)).FreeP_m402A dy (e :: Y) := by
  cases e with
  | loan => exact .inr ⟨[.loan], Y, ℓ, β₀, β', τ0, τ, w, rfl, Read.cons_iff.mpr
      ⟨_, rfl, .base rfl rfl⟩, hd⟩
  | var | deref | cycle | bot | field | ifThenElse =>
      exact .inl fun hs => by simp [Value.FoldedSpineAlong] at hs

/-- The C2-FD-free node facts of the inert rewrites (shared loan / fake mutable loan / cyclic
    reserved loan heads): the walk heads both ways. -/
theorem Value.headEq_shrLoan_m402A {vis : Bool} {ℓ : LoanId} {α α' : Option Lifetime} {v : Value} :
    Value.WalkHeadEqTuD (.shrLoan vis ℓ α v) (.shrLoan vis ℓ α' v) := by
  have hc : ∀ e, (Value.shrLoan vis ℓ α' v).childAt e = (Value.shrLoan vis ℓ α v).childAt e :=
    fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hsp : ∀ e, (Value.shrLoan vis ℓ α v).FoldedSpineAlong [e] ↔
      (Value.shrLoan vis ℓ α' v).FoldedSpineAlong [e] := fun e => by
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
  exact (Value.headEq_of_inert_m23 hc hsp Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD
    Iff.rfl).1

theorem Value.headEq_fakeMutLoan_m402A {α α' : Option Lifetime} {v : Value} :
    Value.WalkHeadEqTuD (.fakeMutLoan α v) (.fakeMutLoan α' v) := by
  have hc : ∀ e, (Value.fakeMutLoan α' v).childAt e = (Value.fakeMutLoan α v).childAt e :=
    fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hsp : ∀ e, (Value.fakeMutLoan α v).FoldedSpineAlong [e] ↔
      (Value.fakeMutLoan α' v).FoldedSpineAlong [e] := fun e => by
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
  exact (Value.headEq_of_inert_m23 hc hsp Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD
    Iff.rfl).1

theorem Value.headEq_cyclicResLoan_m402A {vis : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    Value.WalkHeadEqTuD (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
      (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τs v_c) := by
  have hc : ∀ e, (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τs v_c).childAt e =
      (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).childAt e := fun e => by
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hsp : ∀ e, (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).FoldedSpineAlong [e] ↔
      (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τs v_c).FoldedSpineAlong [e] := fun e => by
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  exact (Value.headEq_of_inert_m23 hc hsp Value.inert_cyclicResLoan_tuD
    Value.inert_cyclicResLoan_tuD Iff.rfl).1

/-- A cyclic reserved loan rewritten with its sets enlarged keeps its subject. -/
theorem Value.SameHead_m402A.crl {vis : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    Value.SameHead_m402A (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τs v_c)
      (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
  refine ⟨fun a h => ?_, fun a h => absurd h (Value.noRbNe_of_m402A rfl a), fun a h => ?_,
    fun a h => ?_⟩
  · rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
    · cases he
    · cases he
    · cases he
    · exact .inr (Value.softLoanAt_iff.mpr ⟨_, .base rfl rfl, hsn⟩)
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)

/-- A mutable loan written over a cyclic reserved loan of the same lifetime. -/
theorem Value.SameHead_m402A.ml_crl {vis vis' : Bool} {ℓ ℓ' : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β β' : Lifetime} {τ_f τ_f' : BC.Ty} {τs τs' : List BC.Ty} {v_c : Value} :
    Value.SameHead_m402A (.mutLoan vis' ℓ' β₀ β' τ_f' τs')
      (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
  refine ⟨fun a h => ?_, fun a h => absurd h (Value.noRbNe_of_m402A rfl a), fun a h => ?_,
    fun a h => ?_⟩
  · rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
    · simp only [Value.mutLoan.injEq] at he
      obtain ⟨-, -, rfl, -⟩ := he
      exact .inr (Value.softLoanAt_iff.mpr ⟨_, .base rfl rfl, rfl⟩)
    · cases he
    · cases he
    · simp [Value.SoftNode] at hsn
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)
  · obtain ⟨_, _, _, _, _, hr⟩ := h
    cases Read.det hr (.base rfl rfl)

/-! ### One step of the End run -/

/-- **The run clause across ReorgEnd-EnlargeCyclicSets** (any exemption; both writes keep the node
    kind, the cyclic borrow's content is off every folded spine). -/
theorem EnlargeCyclicSets.synRunG_m402A {G : BC.LftCtx} {n : Nat}
    {S : Value → PathElems → Lifetime → Prop} {g dy : Lifetime → Prop} {E Ω Ω' : Env}
    (N : Env.SubjNode_m402A S) (he : EnlargeCyclicSets G Ω Ω')
    (hN : Env.SynRunG_m402A n S g dy E Ω) : Env.SynRunG_m402A n S g dy E Ω' := by
  have K := N.kit
  induction he with
  | refl => exact hN
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          exact (ih.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            fun _ => N.none rfl rfl).envGate K hl₁ hw₂
            (Value.noChild_free_m402A (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
            (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
      | reserved hl hb _ _ hw₁ hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          exact (ih.envSame K hl hw₁ Value.headEq_cyclicResLoan_m402A
            Value.headEq_cyclicResLoan_m402A (fun _ hx => N.head Value.SameHead_m402A.crl hx)
            fun _ _ _ _ _ _ he => by cases he).envGate K hb₁ hw₂
            (Value.noChild_free_m402A (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
            (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he

/-- **One step of the End run keeps the V1 clauses in run form** (any subject kind with its node
    facts `N`, any offset from the current frame on, any gate and chain environment), given the run
    fact of the End's own context at the step's source (the free slots). -/
theorem DirectReorgEnd.synRunG_m402A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {n : Nat}
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E E' a b : Env}
    (N : Env.SubjNode_m402A S) (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hn : a.curFrame.bindings.length ≤ n)
    (hR : Env.RunP_m402A (· ∉ G.live) Γ E a)
    (hN : Env.SynRunG_m402A n S g (· ∉ G.live) E' a) :
    Env.SynRunG_m402A n S g (· ∉ G.live) E' b := by
  have K := N.kit
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | pinnedMutBorrowReset _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | deadShrBorrow _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | shrBorrowKeep _ _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | shrBorrowKill _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | shrLoan hr _ hw =>
      exact hN.envSame K hr hw Value.headEq_shrLoan_m402A Value.headEq_shrLoan_m402A
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowKeep hr _ _ hw =>
      exact hN.envSame K hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        (fun _ hx => N.head Value.SameHead_m402A.mb hx) fun _ _ _ _ _ _ he _ => by
          simp only [Value.mutBorrow.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact ⟨_, _, _, _, _, rfl⟩
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
      exact h₁.envSlot K (by rw [EnvWrite.curLen_m402A hw₁]; exact hn)
        ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂ (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2).envWrite hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hN.envSlot K hn hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))))
          (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2)
  | fakeMutLoan hr _ hw =>
      exact hN.envSame K hr hw Value.headEq_fakeMutLoan_m402A Value.headEq_fakeMutLoan_m402A
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | cyclicMutBorrowKeep _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | cyclicMutLoan hr _ hw =>
      exact hN.envGate K hr hw (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
      exact h₁.envSlot K (by rw [EnvWrite.curLen_m402A hw₁]; exact hn)
        ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂ (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2).envWrite hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
      exact h₁.envSlot K (by rw [EnvWrite.curLen_m402A hw₁]; exact hn)
        ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂ (fun _ _ _ _ _ _ he => by cases he)
        ((hR.2.slotAt hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite hw₁ hdisj)
  | resBorrowKeep hr _ _ hw =>
      exact hN.envGate K hr hw (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => N.head Value.SameHead_m402A.rb hx) fun _ _ _ _ _ _ he => by cases he
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      have h₁ := hN.envSlot K hn hl hw₁ (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2)
      have hn₁ : Ω₁.curFrame.bindings.length ≤ n := by rw [EnvWrite.curLen_m402A hw₁]; exact hn
      have hb₁ := (EnvWrite.read_disjoint hw₁ hdisj).mpr hb
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot K hn₁ hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
            ((hR.2.slotAt hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b hvb
          by_cases hβ : β₀ = α₀
          · subst hβ
            exact h₁.envGate K hb₁ hw₂
              (fun e Y _ _ => Value.arbMb_free_m402A (Env.notLive_of_dead_m360A hdα) e Y)
              (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
          · exact h₁.envSlot K hn₁ hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
              ((hR.slotAt hb (.inr ⟨true, ℓ, α_b, τ_p_b, τ_s_b, β₀, β_b, τ_f_b_0, τ_f_b,
                .base rfl rfl, hβ⟩) (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2).envWrite hw₁
                hdisj)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      exact hN.envSlot K hn hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hN.envGate K hl hw₁ (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => N.head Value.SameHead_m402A.ml_crl hx) fun _ _ _ _ _ _ he => by cases he
      exact h₁.envSlot K (by rw [EnvWrite.curLen_m402A hw₁]; exact hn)
        ((EnvWrite.read_disjoint hw₁ hdisj).mpr hb) hw₂ (fun _ _ _ _ _ _ he => by cases he)
        ((hR.2.slotAt hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hN.envSlot K hn hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)))
          (hdead hβ₀).1 (hdead hβ₀).2.1 (hdead hβ₀).2.2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hN.envGate K hr hw (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | activatedResBorrow hr _ _ hw =>
      exact hN.envSame K hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 (fun _ hx => absurd hx (N.none rfl rfl))
        fun _ _ _ _ _ _ he => by cases he
  | resLoanKeep hr _ _ hw =>
      exact hN.envSame K hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        (fun _ hx => N.head Value.SameHead_m402A.rl hx) fun _ _ _ _ _ _ he => by cases he
  | activatedResLoan hr _ _ hw =>
      exact hN.envSame K hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 (fun _ hx => absurd hx (N.none rfl rfl))
        fun _ _ _ _ _ _ he => by cases he
  | enlargeCyclicSets he => exact EnlargeCyclicSets.synRunG_m402A N he hN

/-- **One step of the End run keeps the soft-slot companion**, given the run fact at the step's
    source (the free slots). -/
theorem DirectReorgEnd.softP_m402A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {E a b : Env}
    (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunP_m402A (· ∉ G.live) Γ E a) : Env.SoftP_m402A (· ∉ G.live) b := by
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  have hS := hR.2
  cases h with
  | deadMutBorrow _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | deadShrBorrow _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | shrBorrowKill _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | shrLoan hr _ hw =>
      exact hS.envSame hr hw Value.headEq_shrLoan_m402A Value.headEq_shrLoan_m402A
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowKeep hr _ _ hw =>
      exact hS.envSame hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he _ => by
          simp only [Value.mutBorrow.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact ⟨_, _, _, _, _, rfl⟩
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hS.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2).envWrite hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hS.envSlot hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))))
          (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2)
  | fakeMutLoan hr _ hw =>
      exact hS.envSame hr hw Value.headEq_fakeMutLoan_m402A Value.headEq_fakeMutLoan_m402A
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he => by cases he
  | cyclicMutBorrowKeep _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | cyclicMutLoan hr _ hw =>
      exact hS.envBare hr hw (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hS.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2).envWrite hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hS.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hS.slotAt hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite hw₁ hdisj)
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr _ _ hw =>
      refine hS.envBare hr hw (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun hs => ?_) fun _ _ _ _ _ _ he => by cases he
      cases res with
      | false => exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
      | true => exact absurd hs (Value.not_softC_m284A rfl)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      have h₁ := hS.envSlot hl hw₁ (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2)
      have hb₁ := (EnvWrite.read_disjoint hw₁ hdisj).mpr hb
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
            ((hS.slotAt hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b hvb
          by_cases hβ : β₀ = α₀
          · subst hβ
            exact h₁.envGate hw₂
              (fun e Y _ _ _ => Value.arbMb_free_m402A (Env.notLive_of_dead_m360A hdα) e Y)
              (Value.not_softC_m284A rfl)
          · exact h₁.envSlot hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
              ((hR.slotAt hb (.inr ⟨true, ℓ, α_b, τ_p_b, τ_s_b, β₀, β_b, τ_f_b_0, τ_f_b,
                .base rfl rfl, hβ⟩) (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2).envWrite hw₁
                hdisj)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      exact hS.envSlot hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (hdead hdα).1 (hdead hdα).2.1 (hdead hdα).2.2)
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hS.envGate hw₁ (fun e Y n hr _ => absurd (Value.noChild_read_m402A (fun e' => by
          cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr)
          (List.cons_ne_nil e Y))
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot ((EnvWrite.read_disjoint hw₁ hdisj).mpr hb) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hS.slotAt hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hS.envSlot hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)))
          (hdead hβ₀).1 (hdead hβ₀).2.1 (hdead hβ₀).2.2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hS.envBare hr hw (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) fun _ _ _ _ _ _ he => by cases he
  | activatedResBorrow hr _ _ hw =>
      exact hS.envSame hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 (fun hx => absurd hx (Value.not_softC_m284A rfl))
        fun _ _ _ _ _ _ he => by cases he
  | resLoanKeep hr _ _ hw =>
      exact hS.envSame hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he => by cases he
  | activatedResLoan hr _ _ hw =>
      exact hS.envSame hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 (fun hx => absurd hx (Value.not_softC_m284A rfl))
        fun _ _ _ _ _ _ he => by cases he
  | enlargeCyclicSets he =>
      clear hR hdead hdy
      induction he with
      | refl => exact hS
      | tail _ hs ih =>
          cases hs with
          | mutable hb hl _ _ hw₁ hw₂ =>
              have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
              exact (ih.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
                (Value.not_softC_m284A rfl)).envBare hl₁ hw₂ (fun e => by
                  cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                (fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩) fun _ _ _ _ _ _ he => by cases he
          | reserved hl hb _ _ hw₁ hw₂ =>
              have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
              exact (ih.envSame hl hw₁ Value.headEq_cyclicResLoan_m402A
                Value.headEq_cyclicResLoan_m402A (fun hx => absurd hx (Value.not_softC_m284A rfl))
                fun _ _ _ _ _ _ he => by cases he).envBare hb₁ hw₂ (fun e => by
                  cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                (fun _ => .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) fun _ _ _ _ _ _ he => by
                  cases he

/-! ### The run, its entry and its exit -/

/-- The same frames give the same current frame's length. -/
theorem Env.curLen_of_frames_m402A {Ω Ω' : Env} (h : Ω.frames = Ω'.frames) :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  have h1 := Call.Env.outOffset_of_frames 1 h
  simp only [Call.Env.outOffset] at h1
  omega

/-- **One step of the End run keeps the run fact.** -/
theorem DirectReorgEnd.runP_m402A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {E a b : Env}
    (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunP_m402A (· ∉ G.live) Γ E a) : Env.RunP_m402A (· ∉ G.live) Γ E b := by
  refine ⟨?_, h.softP_m402A hdy hR⟩
  rw [Env.curLen_of_frames_m402A h.frames_eq_m167B]
  exact h.synRunG_m402A Env.subjNodeA_m402A hdy le_rfl hR hR.1

/-- **Along the End's checked run**: the run fact and the clauses in run form (any subject kind,
    offset, gate and chain environment); the current frame's length is kept. -/
theorem ReorgEnd.Checked.synRunG_m402A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {n : Nat}
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E E' Ω Ω' : Env}
    (N : Env.SubjNode_m402A S) (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a →
      ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hn : Ω.curFrame.bindings.length ≤ n)
    (hR : Env.RunP_m402A (· ∉ G.live) Γ E Ω) (hN : Env.SynRunG_m402A n S g (· ∉ G.live) E' Ω) :
    Env.RunP_m402A (· ∉ G.live) Γ E Ω' ∧ Env.SynRunG_m402A n S g (· ∉ G.live) E' Ω' ∧
      Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction hc with
  | refl => exact ⟨hR, hN, rfl⟩
  | tail hprefix hlast ih =>
      obtain ⟨hR₁, hN₁, hl₁⟩ := ih
      have hs := hlast.2.2.1
      exact ⟨hs.runP_m402A (hdy _ hprefix) hR₁,
        hs.synRunG_m402A N (hdy _ hprefix) (by rw [hl₁]; exact hn) hR₁ hN₁,
        (Env.curLen_of_frames_m402A hs.frames_eq_m167B).trans hl₁⟩

/-- **Across the ending of the hard shared borrows** (leaf writes). -/
theorem ShrEnvEnd.synRunG_m402A {G Γ : BC.LftCtx} {n : Nat}
    {S : Value → PathElems → Lifetime → Prop} {g dy : Lifetime → Prop} {E E' Ω Ω' : Env}
    (N : Env.SubjNode_m402A S) (hs : ShrEnvEnd G Ω Ω')
    (hR : Env.RunP_m402A dy Γ E Ω) (hN : Env.SynRunG_m402A n S g dy E' Ω) :
    Env.RunP_m402A dy Γ E Ω' ∧ Env.SynRunG_m402A n S g dy E' Ω' ∧
      Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction hs with
  | refl => exact ⟨hR, hN, rfl⟩
  | tail _ hst ih =>
      obtain ⟨hR₁, hN₁, hl₁⟩ := ih
      cases hst with
      | @kill π ℓ α₀ τ₀ α τ _ _ hw =>
          have hxS : ∀ e Y, ¬ (Value.deadShrBorrow none τ₀ τ none).FoldedSpineAlong (e :: Y) :=
            fun e _ h => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at h
          refine ⟨⟨?_, hR₁.2.envLeaf hw hxS (Value.not_softC_m284A rfl)⟩,
            hN₁.envLeaf N.kit hw hxS fun _ => N.none rfl rfl,
            (EnvWrite.curLen_m402A hw).trans hl₁⟩
          rw [EnvWrite.curLen_m402A hw]
          exact hR₁.1.envLeaf Env.subjKitA_m402A hw hxS fun _ => Env.subjNodeA_m402A.none rfl rfl

/-- **The companion fact at a state with closed cycles, well formed and valid**: a cyclic mutable
    loan lies in its cyclic borrow's content and a cyclic reserved borrow in its cyclic reserved
    loan's content (no folded spine enters them), and a reserved borrow with `res = false` has a
    dead view, which validity excludes. -/
theorem Env.SoftP_m402A.entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (dy : Lifetime → Prop) (hc : Ω.ClosedCycles) (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) :
    Env.SoftP_m402A dy Ω := by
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

/-- **The run fact at the End's entry**, from the stored clause `outer_nf_syn`. -/
theorem Env.RunP_m402A.entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (dy : Lifetime → Prop) (hnf : Env.OuterNFSyn_m349I Γ Ω) (hc : Ω.ClosedCycles)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) : Env.RunP_m402A dy Γ Ω Ω :=
  ⟨Env.SynRunG_m402A.of_plain dy fun i x root P a hi hb hs hg => by
      rcases hs with hl | hrb
      · exact hnf.land hi hb hl hg.1
      · exact hnf.rbNe hi hb hrb hg.1 hg.2,
    Env.SoftP_m402A.entry dy hc hwf⟩

/-- `noLifetimeFor` passes to every child (m365C's `Value.noLifetimeFor_child_m365C`, ported). -/
theorem Value.noLifetimeFor_child_m402A {Γ : BC.LftCtx} {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (h : v.noLifetimeFor Γ) : c.noLifetimeFor Γ := by
  cases v with
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => cases hc
      | some w =>
          cases e with
          | var | deref | loan | cycle | field | ifThenElse => cases hc
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              unfold Value.noLifetimeFor at h
              exact h.2
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => cases hc
      | some w =>
          cases e with
          | var | deref | loan | cycle | field | ifThenElse => cases hc
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              unfold Value.noLifetimeFor at h
              exact h.2
  | bot o _ =>
      cases o with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => cases hc
      | some w =>
          cases e with
          | var | deref | loan | cycle | field | ifThenElse => cases hc
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              unfold Value.noLifetimeFor at h
              exact h
  | tuple vs =>
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse => cases hc
      | field k =>
          unfold Value.noLifetimeFor at h
          exact h c (List.mem_of_getElem? hc)
  | adt _ _ _ _ _ vs _ _ _ =>
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse => cases hc
      | field k =>
          unfold Value.noLifetimeFor at h
          exact h c (List.mem_of_getElem? hc)
  | variants _ _ _ vs _ =>
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse => cases hc
      | field k =>
          unfold Value.noLifetimeFor at h
          exact h c (List.mem_of_getElem? hc)
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with | var | deref | loan | cycle | bot | field | ifThenElse => cases hc
  | var =>
      cases e with
      | deref | loan | cycle | bot | field | ifThenElse => cases hc
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h
  | box =>
      cases e with
      | var | loan | cycle | bot | field | ifThenElse => cases hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h
  | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field => cases hc
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h
  | fakeMutLoan | shrLoan =>
      cases e with
      | var | deref | cycle | bot | field | ifThenElse => cases hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h.2
  | cyclicMutBorrow =>
      cases e with
      | var | loan | deref | bot | field | ifThenElse => cases hc
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h.2
  | mutBorrow | pinnedMutBorrow =>
      cases e with
      | var | loan | cycle | bot | field | ifThenElse => cases hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h.2.2
  | virtualMutLoan | activatedResBorrow | activatedResLoan =>
      cases e with
      | var | deref | cycle | bot | field | ifThenElse => cases hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h.2.2
  | cyclicResLoan =>
      cases e with
      | var | deref | cycle | bot | field | ifThenElse => cases hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h.2.2
  | resLoan =>
      cases e with
      | var | deref | cycle | bot | field | ifThenElse => cases hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          unfold Value.noLifetimeFor at h
          exact h.2.2.2.2

/-- `noLifetimeFor` passes to every read node. -/
theorem Read.noLifetimeFor_m402A {Γ : BC.LftCtx} :
    ∀ {P : PathElems} {v u : Value}, Read v P u → v.noLifetimeFor Γ → u.noLifetimeFor Γ := by
  intro P
  induction P with
  | nil =>
      intro v u hr h
      cases hr.det (.base rfl rfl)
      exact h
  | cons e P ih =>
      intro v u hr h
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact ih hrc (Value.noLifetimeFor_child_m402A hc h)

/-- **No mutable borrow with a dead initial lifetime at an End's exit** (m365C's
    `Env.noLifetimeFor_mb_live_m365C`, ported): every mutable borrow of a binding has a live initial
    lifetime in `Γ^Ω`. -/
theorem Env.noLifetimeFor_mb_m402A {Γ : BC.LftCtx} {Ω : Env} (h : Ω.noLifetimeFor Γ) {i : Nat}
    {b : BC.Binder} {root : Value} {Q : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ0 τ : BC.Ty} {w : Value} (hb : Ω.bindings[i]? = some (b, root))
    (hr : Read root Q (.mutBorrow ℓ β₀ β τ0 τ w)) : β₀ ∈ (Env.hctx Γ Ω).live := by
  have hv := Read.noLifetimeFor_m402A hr (h _ (List.mem_of_getElem? hb))
  unfold Value.noLifetimeFor at hv
  exact hv.1

/-- Proof-only (round m402A): **the V1 clause from the binding position `n` on, plain** (no
    pending exemption): a subject `S` of a lifetime passing `g` is off the folded spine or
    chain-landed in `E`. -/
def Env.SynPlainG_m402A (n : Nat) (S : Value → PathElems → Lifetime → Prop) (g : Lifetime → Prop)
    (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    n ≤ i → Ω.bindings[i]? = some (.named x, root) → S root P a → g a →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a

/-- **The V1 clauses across the End's runtime part** (the hard shared-borrow batch and the
    checked run), from `sim_inv` at the End's entry: carried in run form with the pending
    exemption at the dying lifetimes, discharged at the run's end by `noLifetimeFor`; the current
    frame's length is kept. -/
theorem Env.endRunPlain_m402A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f : Env} {n : Nat} {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop}
    {E' : Env} (N : Env.SubjNode_m402A S)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hn : Ω.curFrame.bindings.length ≤ n) (hN : Env.SynPlainG_m402A n S g E' Ω) :
    Env.SynPlainG_m402A n S g E' Ω_f ∧
      Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  have hnf : Env.OuterNFSyn_m349I Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  obtain ⟨hR₁, hN₁, hl₁⟩ := hshr.synRunG_m402A N
    (Env.RunP_m402A.entry (· ∉ (Env.hctx (Γ.kill Alpha) Ω).live) hnf hinv.closedCycles hwf)
    (Env.SynRunG_m402A.of_plain _ hN)
  have hdy : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live →
        α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ Ω.hidden := fun a ha α₀ hα => by
    refine ⟨fun hf => hα ?_, fun hh' => hα ?_, fun hh' => hα ?_⟩
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup.frozen_live hf))
    · have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
        ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh'
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr hh')
  obtain ⟨-, hN₂, hl₂⟩ := hchecked.synRunG_m402A N hdy (by rw [hl₁]; exact hn) hR₁ hN₁
  have hctxf : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans hchecked.toReorgEnd)
  refine ⟨hN₂.to_plain fun i b root Q ℓ β₀ β τ0 τ w _ hb hr hd => hd ?_, hl₂.trans hl₁⟩
  rw [← hctxf]
  exact Env.noLifetimeFor_mb_m402A hnone hb hr

end BorrowCheck.LLBCA

end
