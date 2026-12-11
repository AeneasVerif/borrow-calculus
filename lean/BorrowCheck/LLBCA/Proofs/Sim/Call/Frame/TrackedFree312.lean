module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.TrackedFreeDef312
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

/-!
# The tracked-free fact: generic kit (round m312A, `reports/bc3-wA-m312.md`)

`Env.TrackedFree_m312A` (`Environment/TrackedFreeDef312.lean`) is P3-N's twin for fold headers and
live reservations. This file has its generic transports, the twins of P3-N's
(`Call/Frame/TrackedNotExposed.lean`, `MembersUnexposedWrite248.lean`):
* the spine-level names of a node are kept by a write below it (`Value.spineNames_setChildTuD_m312A`,
  `Write.spineNames_back_m312A`, `Write.spineNames_prefix_m312A`);
* `Env.TrackedFree_m312A.of_outFrames_eq`, `.tracked_mono`, `.of_untracked`, `.at_m312A` (a binding
  read by its position in the environment), `.update_m312A` (one binding rewritten, from a
  pull-back at it);
* `Value.exposedNames_back_m312A`, `Env.TrackedFree_m312A.directWrite_m312A`: across the write of a
  node naming nothing and burying what is below it (the leaves of the post-phase walk).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Spine-level names across a write -/

/-- Replacing a child keeps the spine-level names of a node. -/
theorem Value.spineNames_setChildTuD_m312A {v c : Value} {e : PathElem} {a : Lifetime} :
    (v.setChildTuD e c).SpineNames_m312A a ↔ v.SpineNames_m312A a := by
  cases v with
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
      | some u =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  | adt T n cn h τs vs ηs ζ φ =>
      cases h with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
      | some p =>
          obtain ⟨αs, θ⟩ := p
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  | resLoan res =>
      cases res with
      | true => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
      | false =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | fnPtr | ifThenElse | variants =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl

/-- A node written strictly below keeps its spine-level names. -/
theorem Write.spineNames_back_m312A {v x v' : Value} {e : PathElem} {W : PathElems}
    (hw : Write v (e :: W) x v') {a : Lifetime} (h : v'.SpineNames_m312A a) :
    v.SpineNames_m312A a := by
  obtain ⟨c, c', -, -, rfl⟩ := Write.cons_tuD hw
  exact Value.spineNames_setChildTuD_m312A.mp h

/-- **A write keeps the spine-level names strictly above the written position**: the node of the
    written value at a strict prefix `L₂` of the path names only what the node of the source at
    `L₂` names. -/
theorem Write.spineNames_prefix_m312A {root out x : Value} {W L₂ S₂ : PathElems}
    (hw : Write root W x out) (hW : W = L₂ ++ S₂) (hS : S₂ ≠ []) {v' : Value} {a : Lifetime}
    (hr : Read out L₂ v') (h : v'.SpineNames_m312A a) :
    ∃ v, Read root L₂ v ∧ v.SpineNames_m312A a := by
  subst hW
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  obtain rfl := Read.det hr hw₀.readback
  cases S₂ with
  | nil => exact absurd rfl hS
  | cons e S => exact ⟨v₁, hr₁, Write.spineNames_back_m312A hw₁ h⟩

/-! ### Generic transports -/

/-- The fact depends only on the frames below the current one. -/
theorem Env.TrackedFree_m312A.of_outFrames_eq {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  intro k π x root v a ho hb hr hn hL hΦ
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      have hge : Ω'.curFrame.bindings.length ≤ π.pos := ho
      have hb' := Env.outFrames_getElem?_of_ge hge
      rw [hb, hout] at hb'
      have hge₀ : Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length :=
        Nat.le_add_left _ _
      have hb₀ := Env.outFrames_getElem?_of_ge hge₀
      rw [Nat.add_sub_cancel, hb'] at hb₀
      exact h 0 ⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩
        x root v a hge₀ hb₀.symm hr hn hL hΦ
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root v a
        (by rw [Function.iterate_succ_apply]; exact ho)
        (by rw [Function.iterate_succ_apply]; exact hb) hr hn hL hΦ

/-- Fewer tracked lifetimes. -/
theorem Env.TrackedFree_m312A.tracked_mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedFree_m312A D L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) : Env.TrackedFree_m312A D L' Φ' Ω :=
  fun k π x root v a ho hb hr hn hL hΦ => by
    obtain ⟨h₁, h₂⟩ := hm k a hL hΦ
    exact h k π x root v a ho hb hr hn h₁ h₂

/-- Nothing tracked, nothing owed (the top-level family, `L ⊆ Φ`). -/
theorem Env.TrackedFree_m312A.of_untracked {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedFree_m312A D L Φ Ω :=
  fun k _ _ _ _ a _ _ _ _ hL hΦ => absurd (h k a hL) hΦ

/-- **The fact at a binding read by its position in the environment** (`outOffset (k + 1) Ω ≤ i`:
    a binding of the frames below the current one of `Env.outFrames^[k] Ω`). -/
theorem Env.TrackedFree_m312A.at_m312A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedFree_m312A D L Φ Ω) {k i : Nat} {x : String} {root v : Value}
    {P : PathElems} {a : Lifetime} (hk : Call.Env.outOffset (k + 1) Ω ≤ i)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hr : Read root P v) (hn : v.SpineNames_m312A a)
    (hL : a ∈ L k) (hΦ : a ∉ Φ k) : ¬ root.ExposedMB D P := by
  have hle : Call.Env.outOffset k Ω ≤ i := by
    have := Call.Env.outOffset_succ_iterate k Ω
    omega
  refine h k ⟨i - Call.Env.outOffset k Ω, P⟩ x root v a
    (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) (by simp only; omega)) ?_ hr hn hL hΦ
  rw [Call.Env.iterate_outFrames_getElem?]
  simp only
  rw [Nat.sub_add_cancel hle]
  exact hb

/-- **The fact across the update of one binding**, from a pull-back at that binding (`hback`):
    an exposed node naming a tracked lifetime in the new value is matched by one in the old. -/
theorem Env.TrackedFree_m312A.update_m312A {L Φ : Nat → Finset Lifetime} {Ω : Env} {p : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.TrackedFree_m312A D L Φ Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ (k : Nat) (x : String), b = .named x → Call.Env.outOffset (k + 1) Ω ≤ p →
      ∀ (S : PathElems) (v' : Value) (a : Lifetime), Read out S v' → v'.SpineNames_m312A a →
        a ∈ L k → a ∉ Φ k → out.ExposedMB D S →
        ∃ (S₀ : PathElems) (v : Value), Read root S₀ v ∧ v.SpineNames_m312A a ∧
          root.ExposedMB D S₀) :
    Env.TrackedFree_m312A D L Φ (Ω.update p out) := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hoff := Call.EnvWrite.outOffset_eq
    (EnvWrite.base (π := ⟨p, []⟩) hl (.base rfl rfl) rfl : EnvWrite Ω ⟨p, []⟩ out (Ω.update p out))
  intro k π x root' v' a ho hb hr hn hL hΦ hx
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, Env.bindings_update Ω p out hget] at hb
  by_cases hjp : π.pos + Call.Env.outOffset k Ω = p
  · rw [hjp, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨S₀, v, hr₀, hn₀, hx₀⟩ := hback k x rfl (by omega) π.projs v' a hr hn hL hΦ hx
    exact h.at_m312A (by omega) hget hr₀ hn₀ hL hΦ hx₀
  · rw [List.getElem?_set_ne (Ne.symm hjp)] at hb
    exact h.at_m312A (by omega) hb hr hn hL hΦ hx

/-! ### Across the write of a burying leaf -/

/-- Proof-only (round m312A): **a node whose exposed positions name nothing**: every node of `x`
    on a folded spine of `x` that names a lifetime at the spine level lies in the content of an
    activated reserved node of `x`; and `x` holds no live reservation. The leaves of the post-phase
    walk (`⊥(some c)`, `VML`, `RL(false)`, `ARL`, the ARL-LIFT wrapper `SL…SL(ARL(N))`, the dead
    borrow of DEAD-RIGHT-F). -/
def Value.BuryingLeaf_m312A (x : Value) : Prop :=
  (∀ (X : PathElems) (v : Value) (a : Lifetime), Read x X v → v.SpineNames_m312A a →
    x.FoldedSpineAlong X → x.InArlArbContent X) ∧ ¬ x.HoldsLiveRes

/-- Activated content of a node read at `W` is activated content of the root. -/
theorem Value.InArlArbContent.under_m312A {root x : Value} {W X : PathElems}
    (hr : Read root W x) (h : x.InArlArbContent X) : root.InArlArbContent (W ++ X) := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  exact ⟨W ++ Q₀, R, u, by rw [List.append_assoc], hr.append hru, hu⟩

/-- **The exposed nodes of a value after the write of a burying leaf pull back**: an exposed node
    of `out` naming `a` is, at the same path, an exposed node of `root` naming `a` (above or off
    the leaf: same node or a node written below; exposure by `Value.FoldedSpineAlong.write_tuD`,
    `Value.BelowBotD.write_tuD`, `Value.InArlArbContent.write_tuD`); at or below the leaf there is
    none (`Value.BuryingLeaf_m312A`). -/
theorem Value.exposedNames_back_m312A {root out x u : Value} {W S : PathElems}
    (hw : Write root W x out) (hr : Read root W u) (hx : x.BuryingLeaf_m312A) {v' : Value}
    {a : Lifetime} (hrd : Read out S v') (hn : v'.SpineNames_m312A a) (hexp : out.ExposedMB D S) :
    ∃ v, Read root S v ∧ v.SpineNames_m312A a ∧ root.ExposedMB D S := by
  obtain ⟨hxb, hxH⟩ := hx
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨X, rfl⟩ := hWS
    have hrW : Read out W x := hw.readback
    obtain ⟨m, hrm, hmX⟩ := Read.split hrd
    obtain rfl := Read.det hrm hrW
    have hsp := ((Value.FoldedSpineAlong.append_iff_tuD hrW).mp hexp.1).2
    exact hexp.2.2 ((hxb X v' a hmX hn hsp).under_m312A hrW)
  · have hS : ∀ T, S ≠ W ++ T := fun T he => hWS ⟨T, he.symm⟩
    obtain ⟨v, hrv, hcase⟩ := Write.read_back_nonext hw hr hS hrd
    refine ⟨v, hrv, ?_, ?_, fun hb => hexp.2.1 (hb.write_tuD hw hWS fun h => absurd h hxH),
      fun ha => hexp.2.2 (ha.write_tuD hw hWS)⟩
    · rcases hcase with rfl | ⟨T, hT, hwT, -⟩
      · exact hn
      · cases T with
        | nil => exact absurd ⟨[], by simpa using hT⟩ hWS
        | cons e T => exact Write.spineNames_back_m312A hwT hn
    · exact Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
        fun e Y he => hWS ⟨e :: Y, he.symm⟩

/-- **The fact across the write of a burying leaf in a binding** (the walk's direct leaves). -/
theorem Env.TrackedFree_m312A.directWrite_m312A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {b : BC.Binder} {root out x : Value} {W : PathElems}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hx : x.BuryingLeaf_m312A) :
    Env.TrackedFree_m312A D L Φ (Ω.update i out) := by
  obtain ⟨u, -, hr, -, -⟩ := Write.split (π₀ := W) (π₁ := []) (by rw [List.append_nil]; exact hw)
  refine h.update_m312A hget fun _ _ _ _ S v' a hrd hn _ _ hexp => ?_
  obtain ⟨v, hrv, hnv, hxv⟩ := Value.exposedNames_back_m312A hw hr hx hrd hn hexp
  exact ⟨S, v, hrv, hnv, hxv⟩

end BorrowCheck.LLBCA

end
