module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlotsRun284

/-!
# The slot fact along the End run (round m328B, G2)

`Env.DyingOuterSafe_m328B D G Ω` (every give-back slot of a named binding outside the current
frame is safe, `Value.SlotSafe_m310B`) carried along the End's checked run, step by step:

* the value core `Value.dyingSafe_write_m328B` (a write keeps the safe slots not at or below it,
  `Value.SlotSafe_m310B.write_off_m328B`) and its environment forms: a write of a node with no
  folded spine below it (`leafWrite_m328B`), a same-shape rewrite (`envWrite_same_m328B`);
* the arrivals at a give-back slot deep below `⊥` (`Value.SlotSafe_m310B.arrival_cut_m328B`).

Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The carried fact across one write -/

/-- **The carried fact across the update of one binding**, from the fact at the new value of that
    binding when it is a named binding outside the current frame (`hback`). -/
theorem Env.DyingOuterSafe_m328B.update_m328B {G : BC.LftCtx} {Ω : Env} {p : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.DyingOuterSafe_m328B D G Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ x, b = .named x → Ω.curFrame.bindings.length ≤ p →
      ∀ P n, Read out P n → n.GbSlot_m328B G → out.SlotSafe_m310B D P) :
    Env.DyingOuterSafe_m328B D G (Ω.update p out) := by
  intro i x root' P n hi hb hr hn
  rw [Env.curFrame_bindings_length_update] at hi
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hip : i = p
  · subst hip
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hback x rfl hi P n hr hn
  · rw [List.getElem?_set_ne (Ne.symm hip)] at hb
    exact h i x root' P n hi hb hr hn

/-- **The value-level core**: a write keeps the safe give-back slots not at or below it
    (`Value.SlotSafe_m310B.write_off_m328B`; a give-back slot is not a link, and a write strictly
    below it keeps it one), given the give-back slots of the written value (`hbelow`). -/
theorem Value.dyingSafe_write_m328B {G : BC.LftCtx} {root out x u : Value} {W : PathElems}
    (hfree : ∀ P n, Read root P n → n.GbSlot_m328B G → root.SlotSafe_m310B D P)
    (hw : Write root W x out) (hu : Read root W u)
    (hbelow : ∀ X n, Read x X n → n.GbSlot_m328B G → out.SlotSafe_m310B D (W ++ X)) :
    ∀ P n, Read out P n → n.GbSlot_m328B G → out.SlotSafe_m310B D P := by
  intro P n hr hn
  by_cases hWP : W <+: P
  · obtain ⟨X, rfl⟩ := hWP
    obtain ⟨m, hm, hmX⟩ := Read.split hr
    obtain rfl := Read.det hm hw.readback
    exact hbelow X n hmX hn
  · obtain ⟨n₀, hr₀, hk⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hu) hr hWP
    have hn₀ : n₀.GbSlot_m328B G := by
      rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hn
      · exact (Write.gbSlot_below_m328B hwZ hZ).mpr hn
    exact (hfree P n₀ hr₀ hn₀).write_off_m328B hw hu hWP hr₀ hn₀.not_link

/-- **The carried fact across an environment write**, given the give-back slots of the written
    value at the written binding (`hbelow`). -/
theorem Env.DyingOuterSafe_m328B.envWrite_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ (x' : String) (root out u : Value), Ω.curFrame.bindings.length ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x', root) → Write root π.projs x out →
      Read root π.projs u →
      (∀ P n, Read root P n → n.GbSlot_m328B G → root.SlotSafe_m310B D P) →
      ∀ X n, Read x X n → n.GbSlot_m328B G → out.SlotSafe_m310B D (π.projs ++ X)) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨u, hu⟩ := Write.read_source_tuD hwr
  refine h.update_m328B hget fun x' hb hi => ?_
  subst hb
  have hfree : ∀ P n, Read root₀ P n → n.GbSlot_m328B G → root₀.SlotSafe_m310B D P :=
    fun P n hr hn => h p x' root₀ P n hi hget hr hn
  exact Value.dyingSafe_write_m328B hfree hwr hu (hbelow x' root₀ out u hi hget hwr hu hfree)

/-- **Across the write of a node with no folded spine below it that is no give-back slot**: the
    give-back slots below it are off the folded spines. -/
theorem Env.DyingOuterSafe_m328B.leafWrite_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxg : ¬ x.GbSlot_m328B G) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun _ _ out _ _ _ hwr _ _ X n hr hn => ?_
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn hxg
  | cons e Y =>
      exact .of_offSpine fun hs =>
        hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2

/-- **Across a same-shape rewrite** (the End rules rewriting a node's lifetimes in place): a
    give-back slot at or below the rewritten node was one before (`hK` at the node, the same
    children below it), its safety is kept (`Value.SlotSafe_m310B.write_same_m328B`). -/
theorem Env.DyingOuterSafe_m328B.envWrite_same_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {u x : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x)
    (hH' : Value.WalkHeadEqTuD x u) (hA' : Value.AnchorHeadEqTuD x u)
    (hL : x.IsLink_m288I ↔ u.IsLink_m288I) (hK : x.GbSlot_m328B G → u.GbSlot_m328B G) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun x' root out u' _ hb hwr hu' hfree X n hrX hn => ?_
  obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
  obtain ⟨-, rfl⟩ := hb₀
  obtain rfl := Read.det hu' hrd
  have hold : ∃ n₀, Read root (π.projs ++ X) n₀ ∧ n₀.GbSlot_m328B G := by
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        exact ⟨_, by simpa using hrd, hK hn⟩
    | cons e Y =>
        obtain ⟨c, hce, hcY⟩ := Read.cons_iff.mp hrX
        rw [hH.1 e] at hce
        exact ⟨n, hrd.append (Read.cons_iff.mpr ⟨c, hce, hcY⟩), hn⟩
  obtain ⟨n₀, hr₀, hn₀⟩ := hold
  exact (hfree _ n₀ hr₀ hn₀).write_same_m328B hwr hrd hH hA hH' hA' hL

/-! ### Writes at a give-back slot -/

/-- **The slot fact across a write AT the slot over a non-holder** (round m328B):
    deep `⊥` at the slot pulls back (`Value.BelowBotD.write_at_m1w3`), the cut sits strictly
    above the slot and is kept. -/
theorem Value.SlotSafe_m310B.write_at_m328B {root root' x u : Value} {W : PathElems}
    (h : root.SlotSafe_m310B D W) (hw : Write root W x root') (hu : Read root W u)
    (huH : ¬ u.HoldsLiveRes) : root'.SlotSafe_m310B D W := by
  intro hsp' hna' hbb'
  have hrev := Write.reverse_tuD hw hu
  have hsp : root.FoldedSpineAlong W := Value.FoldedSpineAlong.write_tuD hsp' hrev
    fun e Y he => by simpa using congrArg List.length he
  have hna : ¬ root.InArlArbContent W := fun h' => hna' (h'.write_at_m1w3 hw)
  have hbb : root.BelowBotD D W := hbb'.write_at_m1w3 hrev hw.readback (fun _ _ => huH) huH
  obtain ⟨Q, hQW, hbQ, hlink⟩ := h hsp hna hbb
  have hWQ : ¬ W <+: Q := fun h' => by
    obtain rfl : Q = W := hQW.eq_of_length (le_antisymm hQW.length_le h'.length_le)
    exact hlink Q [] u (by simp) (List.prefix_refl _) hu Value.LinkAlong_m288I.nil
  refine ⟨Q, hQW, hbQ.write_link_m288I hw hWQ (fun h' => hna (h'.mono_m328B hQW)) hlink,
    fun Z Z' m hWZ hZQ hm hl => ?_⟩
  obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_m328B hrev hw.readback hm hl
    (fun h' => hWQ (h'.trans hZQ)) fun e T hT => by
      rw [← hWZ] at hT
      simpa using congrArg List.length hT
  exact hlink Z Z' m₀ hWZ hZQ hm₀ hl₀

/-- **The slot fact below a fake mutable loan written at a slot** (round m328B; the loan written by
    a reserved activation when the reservation's view is gone): deep `⊥` below the fake loan is
    deep `⊥` at it (`Value.BelowBotD.trunc_loan_tuD`), so at the old slot, whose cut covers it. -/
theorem Value.SlotSafe_m310B.write_fml_m328B {root root' u n : Value} {W : PathElems}
    {α : Option Lifetime} (h : root.SlotSafe_m310B D W)
    (hw : Write root W (.fakeMutLoan α n) root') (hu : Read root W u)
    (huH : ¬ u.HoldsLiveRes) :
    root'.SlotSafe_m310B D (W ++ [.loan]) := by
  intro hsp' hna' hbb'
  have hrev := Write.reverse_tuD hw hu
  have hbbW' : root'.BelowBotD D W := hbb'.trunc_loan_tuD hw.readback (fun h' => h'.elim)
    fun Z hZ ⟨α₁, τ_p, τ_c, β, τ_f, c, hrL⟩ =>
      hna' ⟨Z, [.loan], _, by rw [hZ]; simp, hrL, .inr ⟨α₁, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
  have hbbW : root.BelowBotD D W :=
    hbbW'.write_at_m1w3 hrev hw.readback (fun _ _ => huH) huH
  exact h.arrival_cut_m328B hw hu hbbW hsp' hna' hbb'

/-- **Across a write at a give-back slot of a non-holder with no folded spine below it** (a mutable
    loan, a cyclic reserved loan written by the reserved activations): the node itself by
    `Value.SlotSafe_m310B.write_at_m328B` (a give-back slot written is one replaced, `hK`), below it
    off the spines. -/
theorem Env.DyingOuterSafe_m328B.atSlot_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {u x : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hK : x.GbSlot_m328B G → u.GbSlot_m328B G)
    (huH : ¬ u.HoldsLiveRes) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun x' root out u' _ hb hwr hu' hfree X n hrX hn => ?_
  obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
  obtain ⟨-, rfl⟩ := hb₀
  obtain rfl := Read.det hu' hrd
  cases X with
  | nil =>
      obtain rfl := Read.det hrX (.base rfl rfl)
      rw [List.append_nil]
      exact (hfree _ _ hrd (hK hn)).write_at_m328B hwr hrd huH
  | cons e Y =>
      exact .of_offSpine fun hs =>
        hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2

/-- **Across a fake mutable loan written at a give-back slot over a non-holder** (the loan written
    by a reserved activation when the reservation's view is gone): the loan's node below it by
    `Value.SlotSafe_m310B.write_fml_m328B`, deeper nodes off the spines. -/
theorem Env.DyingOuterSafe_m328B.fml_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {u n : Value} {α : Option Lifetime} (h : Env.DyingOuterSafe_m328B D G Ω) (hr : EnvRead Ω π u)
    (hu : u.GbSlot_m328B G) (hw : EnvWrite Ω π (.fakeMutLoan α n) Ω')
    (huH : ¬ u.HoldsLiveRes) (hnS : ∀ e Y, ¬ n.FoldedSpineAlong (e :: Y)) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun x' root out u' _ hb hwr hu' hfree X m hrX hm => ?_
  obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
  obtain ⟨-, rfl⟩ := hb₀
  obtain rfl := Read.det hu' hrd
  cases X with
  | nil =>
      obtain rfl := Read.det hrX (.base rfl rfl)
      exact hm.elim
  | cons e Y =>
      obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp hrX
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases Y with
          | nil => exact (hfree _ _ hrd hu).write_fml_m328B hwr hrd huH
          | cons e' Y' =>
              exact .of_offSpine fun hs => hnS e' Y'
                (((Value.FoldedSpineAlong.append_iff_tuD (hwr.readback.append
                  (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩))).mp
                  (by simpa [List.append_assoc] using hs)).2)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **Across an activated reserved loan written at a path**: everything below it is in its
    activated content. -/
theorem Env.DyingOuterSafe_m328B.arl_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {α : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (h : Env.DyingOuterSafe_m328B D G Ω) (hw : EnvWrite Ω π (.activatedResLoan α τ_p τ_c β τ_f c) Ω') :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun _ _ out _ _ _ hwr _ _ X n hrX hn => ?_
  cases X with
  | nil =>
      obtain rfl := Read.det hrX (.base rfl rfl)
      exact hn.elim
  | cons e Y =>
      obtain ⟨c', hc, -⟩ := Read.cons_iff.mp hrX
      cases e with
      | loan =>
          exact .of_arl ⟨π.projs, Y, _, rfl, hwr.readback, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **Across an activated reserved borrow written at a path**: everything below it is in its
    activated content. -/
theorem Env.DyingOuterSafe_m328B.arb_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {α : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (h : Env.DyingOuterSafe_m328B D G Ω) (hw : EnvWrite Ω π (.activatedResBorrow α τ_p β τ_f c) Ω') :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun _ _ out _ _ _ hwr _ _ X n hrX hn => ?_
  cases X with
  | nil =>
      obtain rfl := Read.det hrX (.base rfl rfl)
      exact hn.elim
  | cons e Y =>
      obtain ⟨c', hc, -⟩ := Read.cons_iff.mp hrX
      cases e with
      | loan =>
          exact .of_arl ⟨π.projs, Y, _, rfl, hwr.readback, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **Across an arrival at a give-back slot landed chain-free** (round m333B, (1b)(i); the
    unexposedness argument of `reports/bc3-wI-m333.md` cp. 4, the chain-free landing being the fact
    the End run already carries at its give-back slots, `Env.DyingOuterLanded` /
    `Env.SoftSlotsC_m210C`): whatever arrives, a slot off the folded spine has every path through
    it off the spine, a slot in activated content has them in activated content (both decided at
    strict prefixes of the slot, kept by the write), and a slot deep below `⊥` is safe (a give-back
    slot) and so cut (`Value.SlotSafe_m310B.arrival_cut_m328B`). Replaces round m328B's
    `arrive_m328B`, whose open sub-case `Env.ArrivalSlotSafe_m328B` is deleted. -/
theorem Env.DyingOuterSafe_m328B.arriveL_m333B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {x n : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hw : EnvWrite Ω π x Ω')
    (hr : EnvRead Ω π n) (hng : n.GbSlot_m328B G)
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun x' root out u hi hb hwr hu hfree X m _ _ => ?_
  have hi' : Call.Env.outOffset (0 + 1) Ω ≤ π.pos := by
    simpa [Call.Env.outOffset] using hi
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
  have hrn : Read root π.projs n := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  obtain rfl := Read.det hu hrn
  rcases hslot 0 x' root hi' hb with hoff | hbb | harl
  · exact .of_offSpine fun hs => hoff (Value.FoldedSpineAlong.write_tuD
      (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwr hu)
      fun e T he => by simpa using congrArg List.length he)
  · exact (hfree _ _ hu hng).arrival_cut_m328B hwr hu hbb
  · exact .of_arl ((harl.write_at_m1w3 hwr).mono_m328B (List.prefix_append _ X))

/-! ### A non-link node written at a landed soft slot (round m333B, (1b)(ii)) -/

/-- A link chain along `R ++ X` from `v` continues, from the node read at `R`, along `X`. -/
theorem Value.LinkAlong_m288I.drop_m333B : ∀ {R X : PathElems} {v c : Value},
    v.LinkAlong_m288I (R ++ X) → Read v R c → c.LinkAlong_m288I X
  | [], _, v, c, h, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      simpa using h
  | e :: R, X, v, c, h, hr => by
      obtain ⟨-, c₁, hc₁, hl⟩ := Value.LinkAlong_m288I.cons_iff.mp h
      obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr
      rw [hc₁] at hc₂
      obtain rfl := Option.some.inj hc₂
      exact Value.LinkAlong_m288I.drop_m333B hl hr₂

/-- **A non-link, non-holder node written at a chain-free landed slot over a non-holder**
    (round m333B; the new borrow written at a reserved borrow's slot by
    ReorgEnd-ReservedBorrow-Activate at `res = false` / ReorgEnd-CyclicReservedBorrow): every path
    strictly below the slot is safe in the new root — off the spines or in activated content as
    the slot was, or, when the slot is deep below `⊥`, cut at the slot itself (no link chain
    passes the written non-link). -/
theorem Value.SlotSafe_m310B.of_landedFree_nonLink_m333B {root root' x u : Value}
    {W X : PathElems} (hlf : root.LandedFreeD D W) (hw : Write root W x root')
    (hu : Read root W u) (hxH : ¬ x.HoldsLiveRes) (hxL : ¬ x.IsLink_m288I) (hX : X ≠ []) :
    root'.SlotSafe_m310B D (W ++ X) := by
  have hrev := Write.reverse_tuD hw hu
  rcases hlf with hoff | hbb | harl
  · refine .of_offSpine fun hs => hoff ?_
    have hsW : root'.FoldedSpineAlong W :=
      ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).1
    exact Value.FoldedSpineAlong.write_tuD hsW hrev fun e Y he => by
      simpa using congrArg List.length he
  · intro _ _ _
    have hbb' : root'.BelowBotD D W := hbb.write_at_m1w3 hw hu (fun _ _ => hxH) hxH
    refine ⟨W, List.prefix_append W X, hbb', fun Z Z' m hWZ hZ hm hl => ?_⟩
    obtain ⟨R, rfl⟩ := hZ
    have hZ' : Z' = R ++ X := by
      rw [List.append_assoc] at hWZ
      exact (List.append_cancel_left hWZ).symm
    subst hZ'
    obtain ⟨m', hm', hR⟩ := Read.split hw.readback
    obtain rfl := Read.det hm' hm
    have hlx := Value.LinkAlong_m288I.drop_m333B hl hR
    cases X with
    | nil => exact hX rfl
    | cons e X => exact hxL (Value.LinkAlong_m288I.cons_iff.mp hlx).1
  · exact .of_arl ((harl.write_at_m1w3 hw).mono_m328B (List.prefix_append W X))

/-- **Across a non-link node written at a landed soft slot** (round m333B, (1b)(ii)): the written
    node is no give-back slot (`hxg`), the give-back slots below it are safe by
    `Value.SlotSafe_m310B.of_landedFree_nonLink_m333B`, given the slot landed chain-free at the
    written path (`hslot`, the carried soft-slot fact `Env.SoftSlotsC_m210C`). -/
theorem Env.DyingOuterSafe_m328B.softArrive_m333B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hw : EnvWrite Ω π x Ω')
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs)
    (hxH : ¬ x.HoldsLiveRes) (hxL : ¬ x.IsLink_m288I) (hxg : ¬ x.GbSlot_m328B G) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  refine h.envWrite_m328B hw fun x' root out u hi hb hwr hu _ X n hrX hn => ?_
  have hi' : Call.Env.outOffset (0 + 1) Ω ≤ π.pos := by
    simpa [Call.Env.outOffset] using hi
  cases X with
  | nil =>
      obtain rfl := Read.det hrX (.base rfl rfl)
      exact absurd hn hxg
  | cons e Y =>
      exact Value.SlotSafe_m310B.of_landedFree_nonLink_m333B (hslot 0 x' root hi' hb) hwr hu hxH
        hxL (List.cons_ne_nil e Y)

/-! ### The give-backs -/

/-- A dead mutable borrow has no folded spine below it. -/
theorem Value.deadMutBorrow_noSpine_m328B {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
    {o : Option Value} (e : PathElem) (Y : PathElems) :
    ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ o).FoldedSpineAlong (e :: Y) := fun hs => by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- A mutable loan has no folded spine below it. -/
theorem Value.mutLoan_noSpine_m328B {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} (e : PathElem) (Y : PathElems) :
    ¬ (Value.mutLoan vis ℓ α₀ α τ_f τs).FoldedSpineAlong (e :: Y) := fun hs => by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- A cyclic reserved loan has no folded spine below it. -/
theorem Value.cyclicResLoan_noSpine_m328B {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (e : PathElem) (Y : PathElems) :
    ¬ (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).FoldedSpineAlong (e :: Y) := fun hs => by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- A dead lifetime is not live. -/
theorem BC.LftDead.not_live_m328B {G : BC.LftCtx} {a : Lifetime} (h : BC.LftDead G (some a)) :
    a ∉ G.live := by
  cases h with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn

/-- **The carried fact across a give-back** (round m328B, G2): the borrow kills are writes of dead
    ends; the reserved activations' loan writes are activated loans, mutable or cyclic reserved
    loans over the reservation (`atSlot_m328B`), or a fake loan over one (`fml_m328B`); the
    activated borrows bury their content (`arb_m328B`). Round m333B: **no open arrival left** —
    the borrowed values arrive at a give-back slot landed chain-free (`arriveL_m333B`; the dying
    hard slots and the dying cyclic reserved loans by the carried dying outer loans `hdl`, the cyclic
    mutable loans by the carried soft slots `hsl`), and the new borrow written at a reserved
    borrow's slot (ReorgEnd-ReservedBorrow-Activate at `res = false`, ReorgEnd-CyclicReservedBorrow)
    at a soft slot landed chain-free, no link (`softArrive_m333B`). -/
theorem DirectReorgEnd.GiveBack.dyingSafe_m328B {Δ : TyVarCtx} {G : BC.LftCtx} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b) (h : Env.DyingOuterSafe_m328B D G a)
    (hsl : Env.SoftSlotsC_m210C D a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) :
    Env.DyingOuterSafe_m328B D G b := by
  cases hg with
  | mutBorrowKill _ h2 h3 h4 _ h6 _ _ _ h10 =>
      exact (h.leafWrite_m328B h6 Value.deadMutBorrow_noSpine_m328B (fun h => h)).arriveL_m333B h10
        ((h6.read_disjoint h3).mpr h2) (BC.LftDead.not_live_m328B h4)
        (Env.slot_envWrite_tuD h6 h3 (hdl.slot_tuD hG h2
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) h4))
  | virtualMutLoan h1 h2 _ _ _ _ h7 =>
      exact h.arriveL_m333B h7 h1 (BC.LftDead.not_live_m328B h2)
        (hdl.slot_tuD hG h1 (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) h2)
  | pinnedMutBorrowKill _ h2 h3 h4 _ h6 _ _ _ h10 =>
      exact (h.leafWrite_m328B h6 Value.deadMutBorrow_noSpine_m328B (fun h => h)).arriveL_m333B h10
        ((h6.read_disjoint h3).mpr h2) (BC.LftDead.not_live_m328B h4)
        (Env.slot_envWrite_tuD h6 h3 (hdl.slot_tuD hG h2
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) h4))
  | cyclicMutBorrow _ h2 h3 h4 _ _ _ h8 =>
      exact (h.leafWrite_m328B h4 Value.deadMutBorrow_noSpine_m328B (fun h => h)).arriveL_m333B h8
        ((h4.read_disjoint h3).mpr h2) trivial
        (Env.slot_envWrite_tuD h4 h3 (hsl.slot h2 (.inl ⟨_, _, _, _, _, _, rfl⟩)))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      have hα := BC.LftDead.not_live_m328B h3
      have hl'' : ¬ v''_l.HoldsLiveRes := by
        subst h12 h13 h14
        exact Value.not_holds_ite_m284A (fun h => h)
          (Value.not_holds_ite_m284A (fun h => h) (fun h => h))
      have h₁ : Env.DyingOuterSafe_m328B D G Ω₁ := by
        subst h12 h13 h14
        cases res_l with
        | true => exact h.arl_m328B h15
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h15
            split at h15
            · exact h.fml_m328B h1 hα h15 (fun h => h) Value.mutLoan_noSpine_m328B
            · exact h.atSlot_m328B h1 h15 (fun _ => hα) (fun h => h) Value.mutLoan_noSpine_m328B
      subst h9
      cases res_b with
      | true => exact h₁.arb_m328B h16
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h16
          subst h8
          exact h₁.softArrive_m333B h16 (Env.slot_envWrite_tuD h15 h4
            (hsl.slot h2 (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))) hl'')
            (fun h => h) (fun h => h) (fun h => h)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      h1 _ h3 _ _ _ _ _ h9 h10 h11 h12 =>
      have hα := BC.LftDead.not_live_m328B h3
      subst h9 h10 h11
      cases res_l with
      | true => exact h.arl_m328B h12
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h12
          split at h12
          · exact h.fml_m328B h1 hα h12 (fun h => h) Value.cyclicResLoan_noSpine_m328B
          · exact h.atSlot_m328B h1 h12 (fun _ => hα) (fun h => h)
              Value.cyclicResLoan_noSpine_m328B
  | cyclicResBorrow h1 h2 h3 _ _ _ h7 h8 =>
      exact (h.atSlot_m328B h1 h7 (fun h => h) (fun h => h) Value.mutLoan_noSpine_m328B).softArrive_m333B
        h8 (Env.slot_envWrite_tuD h7 h3 (hsl.slot h2 (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))
        (fun h => h) (fun h => h) (fun h => h)
  | cyclicResBorrowMutReturn h1 _ h3 _ _ _ _ _ _ _ h11 =>
      exact h.arriveL_m333B h11 h1 (BC.LftDead.not_live_m328B h3)
        (hdl.softSlot_m130I hG h1 rfl h3)

/-! ### One step, the run, the entry -/

/-- **Across a rewrite of an inert node by an inert node with the same children** (the in-place
    End rules on shared, fake mutable and cyclic mutable loans, cyclic reserved loans): both
    directions are same-shape (`Value.headEq_of_inert_m23`). -/
theorem Env.DyingOuterSafe_m328B.envWrite_inert_m328B {G : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {u x : Value} (h : Env.DyingOuterSafe_m328B D G Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hs : ∀ e, u.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e])
    (hu : u.InertTuD) (hx : x.InertTuD) (hhold : x.HoldsLiveRes ↔ u.HoldsLiveRes)
    (hL : x.IsLink_m288I ↔ u.IsLink_m288I) (hK : x.GbSlot_m328B G → u.GbSlot_m328B G) :
    Env.DyingOuterSafe_m328B D G Ω' := by
  obtain ⟨hH, hA⟩ := Value.headEq_of_inert_m23 hc hs hu hx hhold
  obtain ⟨hH', hA'⟩ := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hs e).symm)
    hx hu hhold.symm
  exact h.envWrite_same_m328B hr hw hH hA hH' hA' hL hK

/-- A cyclic reserved loan is inert. -/
theorem Value.inert_cyclicResLoan_m328B {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).InertTuD :=
  ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    (fun _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ h => by cases h),
    (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
    fun h => h,
    fun _ _ _ _ _ h => by cases h⟩

/-- **Across the ending of the hard shared borrows**: leaf writes. -/
theorem Env.DyingOuterSafe_m328B.shrEnvEnd_m328B {G Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.DyingOuterSafe_m328B D G Ω) (hs : ShrEnvEnd Γ Ω Ω') : Env.DyingOuterSafe_m328B D G Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          exact ih.leafWrite_m328B hw (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs) (fun h => h)

/-- **Across `ReorgEnd-EnlargeCyclicSets`**: the borrow (resp. loan) half is a node with no folded
    spine below it, the other half an inert node rewritten with the same children. -/
theorem Env.DyingOuterSafe_m328B.enlargeCyclicSets_m328B {G Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.DyingOuterSafe_m328B D G Ω) (he : EnlargeCyclicSets Γ Ω Ω') :
    Env.DyingOuterSafe_m328B D G Ω' := by
  induction he with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.leafWrite_m328B hw₁ (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs) (fun h => h)).envWrite_inert_m328B hl₁ hw₂
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => ?_)
            (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩))
            (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩)) Iff.rfl Iff.rfl
            fun h => h
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      | reserved hl hb _ _ hw₁ hw₂ =>
          refine (ih.envWrite_inert_m328B hl hw₁
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => ?_)
            Value.inert_cyclicResLoan_m328B Value.inert_cyclicResLoan_m328B Iff.rfl Iff.rfl
            fun h => h).leafWrite_m328B hw₂ (fun e Y hs => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs) (fun h => h)
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]

/-- **The carried fact across one End-phase step** (twin of `DirectReorgEnd.softSlotsC_m284A`),
    given it across the step when it is a give-back (`hgb`). -/
theorem DirectReorgEnd.dyingSafe_m328B {Δ : TyVarCtx} {G : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ G Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ G Ω Ω' →
      Env.DyingOuterSafe_m328B D G Ω → Env.DyingOuterSafe_m328B D G Ω')
    (hs : Env.DyingOuterSafe_m328B D G Ω) : Env.DyingOuterSafe_m328B D G Ω' := by
  cases h with
  | deadMutBorrow _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | pinnedMutBorrowReset _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | deadShrBorrow _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | shrBorrowKeep _ _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | shrBorrowKill _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | shrLoan hr _ hw =>
      exact hs.envWrite_inert_m328B hr hw
        (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD Iff.rfl Iff.rfl fun h => h
  | mutBorrowKeep hr _ _ hw =>
      exact hs.envWrite_same_m328B hr hw Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Iff.rfl fun h => h
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hs
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hs
  | fakeMutLoan hr _ hw =>
      exact hs.envWrite_inert_m328B hr hw
        (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD Iff.rfl Iff.rfl fun h => h
  | cyclicMutBorrowKeep _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | cyclicMutLoan hr _ hw =>
      exact hs.envWrite_inert_m328B hr hw
        (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩))
        (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩)) Iff.rfl Iff.rfl
        fun h => h
  | mutBorrowCyclic _ _ _ _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hs
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hs
  | resBorrowKeep _ _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hs
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hs
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hs
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hs
  | cyclicResBorrowKeep _ _ _ hw => exact hs.leafWrite_m328B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun h => h)
  | activatedResBorrow hr _ _ hw =>
      exact hs.envWrite_same_m328B hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.2 Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.2 Iff.rfl fun h => h
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      cases res with
      | false =>
          exact hs.envWrite_same_m328B hr hw Value.headEq_resLoan_tuD.1
            Value.headEq_resLoan_tuD.2.1 Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
            Iff.rfl fun h => h
      | true =>
          exact hs.envWrite_same_m328B hr hw Value.headEq_resLoan_tuD.1
            Value.headEq_resLoan_tuD.2.1 Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
            Iff.rfl fun h => h
  | activatedResLoan hr _ _ hw =>
      exact hs.envWrite_same_m328B hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.2 Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.2 Iff.rfl fun h => h
  | enlargeCyclicSets he => exact hs.enlargeCyclicSets_m328B he

/-- **The carried fact along a checked run** (round m328B, G2). Round m333B: carried jointly with
    the dying outer loans and the soft-slot fact (`Env.DyingOuterLanded`, `Env.SoftSlotsC_m210C`,
    the two halves of `ReorgEnd.Checked.dyingSoftC_m284A`), whose chain-free landings close every
    arrival of the give-backs; no open hypothesis. -/
theorem ReorgEnd.Checked.dyingSafe_m328B {Δ : TyVarCtx} {G : BC.LftCtx} {Ω Ω' : Env}
    (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    (h : Env.DyingOuterSafe_m328B D G Ω ∧ Env.DyingOuterLanded D G Ω ∧ Env.SoftSlotsC_m210C D Ω) :
    Env.DyingOuterSafe_m328B D G Ω' ∧ Env.DyingOuterLanded D G Ω' ∧
      Env.SoftSlotsC_m210C D Ω' := by
  induction hc with
  | refl => exact h
  | @tail a b hprefix hlast ih =>
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact ⟨hs.dyingSafe_m328B (fun hg ha => hg.dyingSafe_m328B ha ih.2.2 ih.2.1 hGh) ih.1,
        (hs.p3D (fun hg hP => Env.P3D.of_landing_tuD
          (hP.2.giveBackC_m284A hg hP.2 hGh ih.2.2 (hC _ _ hprefix hs) ih.1))
          (hC _ _ hprefix hs) (Env.P3D.of_landing_tuD ih.2.1)).2,
        hs.softSlotsC_m284A (fun hg hsc => hsc.giveBack_m284A hg ih.2.1 hGh ih.1) ih.2.2⟩

/-- **The slot fact at every state of the End's checked run, from its entry** (round m328B, G2):
    the give-back slots of the End (dying in `(Γ.kill Alpha)^Ω`) safe at the End's entry (`h0`),
    across the ending of the hard shared borrows and the run. Round m333B: the dying outer loans
    and the soft slots at the run's start from the invariant (as `Env.TrackedUnexposed.endRun_m229B`);
    no open arrival. -/
theorem Env.EndRunSafe_m328B.of_entry_m328B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h0 : Env.DyingOuterSafe_m328B D (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.EndRunSafe_m328B D Δ Γ Alpha Ω := by
  intro a ha
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b :=
    fun _ _ _ hs => hs.chainSub_zero_m219A
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  exact (ha.dyingSafe_m328B hC ⟨h0.shrEnvEnd_m328B hshr, hdl₀,
    Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩).1

/-- **The End run's carried fact at its entry from the slot fact of OSC-2** (round m328B, G3): a
    give-back slot of the End is a landing subject of a lifetime dead in `(Γ.kill Alpha)^Ω`,
    hence neither frozen (`BC.NoOutliveFrozen`) nor hidden, or a cyclic mutable loan, off every
    folded spine at a state with closed cycles. -/
theorem Env.OuterSlotSafeL_m328B.toDying_m328B {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (h : Env.OuterSlotSafeL_m328B D Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hcc : Ω.ClosedCycles) : Env.DyingOuterSafe_m328B D (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  intro i x root P n hi hb hr hn
  have hdead : ∀ a, a ∉ (Env.hctx (Γ.kill Alpha) Ω).live → a ∉ Γ.frozen ∧ a ∉ Ω.hidden :=
    fun a ha => ⟨fun hf => ha ((Env.hctx_live_mem_iff _ _ a).2 (.inl (hgroup a hf))),
      fun hh => ha ((Env.hctx_live_mem_iff _ _ a).2 (.inr hh))⟩
  cases n with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact h i x root P _ α₀ hi hb hr (.inl (.inl (.inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩)))
        (hdead α₀ hn).1 (hdead α₀ hn).2
  | virtualMutLoan α₀ α v τ_f τs =>
      exact h i x root P _ α₀ hi hb hr (.inl (.inl (.inr ⟨α, v, τ_f, τs, .base rfl rfl⟩)))
        (hdead α₀ hn).1 (hdead α₀ hn).2
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          rcases hn with hn | hn
          · exact h i x root P _ α₀ hi hb hr
              (.inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, .base rfl rfl, .inl rfl⟩))
              (hdead α₀ hn).1 (hdead α₀ hn).2
          · exact h i x root P _ β₀ hi hb hr
              (.inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, .base rfl rfl, .inr rfl⟩))
              (hdead β₀ hn).1 (hdead β₀ hn).2
      | false =>
          exact h i x root P _ α₀ hi hb hr (.inr rfl) (hdead α₀ hn).1 (hdead α₀ hn).2
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      exact h i x root P _ β₀ hi hb hr (.inr rfl) (hdead β₀ hn).1 (hdead β₀ hn).2
  | cyclicMutLoan => exact .of_offSpine (hcc.cml_offSpine_m210C hb hr)
  | _ => exact hn.elim

end BorrowCheck.LLBCA

end
