module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotSafeBase328

/-!
# The slot fact of OSC-2, low in the import graph (round m328B)

`Value.SlotSafe_m310B` (round m310B / m325B; moved here from `SlotSafe325.lean` so that the
arrival transports of the End run, which sit below it, can read it) and the arrival form the
seven former users of the row `Env.P3DTransportOpen.outerSlotRobust` take instead of the row:

* `Value.TopHolds_m328B x`: some node of `x`, reached through conditionals only, holds a live
  reservation — the only case in which an arrival can expose what lies below a slot deep below
  `⊥` (otherwise `Value.BelowBotD.write_slot_tuD` applies);
* `Value.BelowBotD.arrivalT_m328B` (in `GiveBackLanding.lean`, next to
  `Value.BelowBotD.write_slot_tuD`): the arrival's deep `⊥` from the slot fact, asked only when
  the arrival is a top holder (the former row's conclusion, row-free);
* `Value.not_topHolds_m328B`: a node that is neither a conditional nor a holder is no top
  holder (the borrows, loans and activated nodes the in-place End rules write).

Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A node that is neither a conditional nor a holder is no top holder. -/
theorem Value.not_topHolds_m328B {x : Value} (hx : ¬ x.HoldsLiveRes)
    (hite : x.childAt .ifThenElse = none) : ¬ x.TopHolds_m328B := by
  rintro ⟨Z, z, hr, hh, hall⟩
  cases Z with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hx hh
  | cons e Z => exact hall [] x List.nil_prefix (by simp) (.base rfl rfl) hite


/-- A conditional choice of two values that are no top holders is no top holder. -/
theorem Value.not_topHolds_ite_m328B {c : Bool} {a b : Value} (ha : ¬ a.TopHolds_m328B)
    (hb : ¬ b.TopHolds_m328B) : ¬ (if c then a else b).TopHolds_m328B := by
  cases c with
  | true => exact ha
  | false => exact hb

/-! ### Link chains across writes -/

/-- Replacing a child keeps being a link or not. -/
theorem Value.isLink_setChildTuD_m328B {v c : Value} {e : PathElem} :
    (v.setChildTuD e c).IsLink_m288I ↔ v.IsLink_m288I := by
  cases v with
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | _ => simp only [Value.setChildTuD, Value.IsLink_m288I]
      | some u => cases e with | _ => simp only [Value.setChildTuD, Value.IsLink_m288I]
  | _ => cases e with | _ => simp only [Value.setChildTuD, Value.IsLink_m288I]

/-- A write strictly below a node keeps it a link or not. -/
theorem Write.isLink_below_m328B {n x n' : Value} {Z : PathElems} (hw : Write n Z x n')
    (hZ : Z ≠ []) : n'.IsLink_m288I ↔ n.IsLink_m288I := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c, c', -, -, rfl⟩ := Write.cons_tuD hw
      exact Value.isLink_setChildTuD_m328B

/-- A link chain of a prefix. -/
theorem Value.LinkAlong_m288I.of_append_m328B : ∀ {A B : PathElems} {v : Value},
    v.LinkAlong_m288I (A ++ B) → v.LinkAlong_m288I A
  | [], _, _, _ => Value.LinkAlong_m288I.nil
  | e :: A, B, v, h => by
      obtain ⟨hv, c, hc, hl⟩ := Value.LinkAlong_m288I.cons_iff.mp h
      exact Value.LinkAlong_m288I.cons_iff.mpr ⟨hv, c, hc, Value.LinkAlong_m288I.of_append_m328B hl⟩

/-- **Link chains across a write**: a chain is kept unless it passes through the written node, in
    which case the written node must be a link with the replaced node's child there (`hx`). -/
theorem Write.linkAlong_m328B : ∀ {Z' : PathElems} {v x v' u : Value} {W : PathElems},
    Write v W x v' → Read v W u →
    (∀ e T, Z' = W ++ e :: T → (u.IsLink_m288I → x.IsLink_m288I) ∧ x.childAt e = u.childAt e) →
    v.LinkAlong_m288I Z' → v'.LinkAlong_m288I Z'
  | [], _, _, _, _, _, _, _, _, _ => Value.LinkAlong_m288I.nil
  | e :: Z', v, x, v', u, W, hw, hu, hx, hl => by
      obtain ⟨hv, c, hc, hl'⟩ := Value.LinkAlong_m288I.cons_iff.mp hl
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hu (.base rfl rfl)
          obtain ⟨hxl, hxc⟩ := hx e Z' rfl
          exact Value.LinkAlong_m288I.cons_iff.mpr ⟨hxl hv, c, by rw [hxc]; exact hc, hl'⟩
      | cons e' W =>
          obtain ⟨c₀, c₀', hc₀, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨rfl, rfl⟩ := hv.childAt_unique hc hc₀
          refine Value.LinkAlong_m288I.cons_iff.mpr
            ⟨Value.isLink_setChildTuD_m328B.mpr hv, c₀', Value.childAt_setChildTuD_self hc, ?_⟩
          exact Write.linkAlong_m328B hw' (Read.after_child hu hc)
            (fun e₂ T hT => hx e₂ T (by rw [hT]; rfl)) hl'

/-- **A link chain read below a write's path is kept**, at a node not at or below the write. -/
theorem Write.linkAlong_read_m328B {root root' x u m : Value} {W Z Z' : PathElems}
    (hw : Write root W x root') (hu : Read root W u) (hZ : Read root Z m)
    (hl : m.LinkAlong_m288I Z') (hWZ : ¬ W <+: Z)
    (hx : ∀ e T, Z ++ Z' = W ++ e :: T → (u.IsLink_m288I → x.IsLink_m288I) ∧
      x.childAt e = u.childAt e) :
    ∃ m', Read root' Z m' ∧ m'.LinkAlong_m288I Z' := by
  obtain ⟨m', hm', hk⟩ := Write.read_not_below_tuD hw hZ hWZ
  refine ⟨m', hm', ?_⟩
  rcases hk with rfl | ⟨Y, rfl, -, hwY⟩
  · exact hl
  · obtain ⟨u', hu', huY⟩ := Read.split hu
    obtain rfl := Read.det hu' hZ
    exact Write.linkAlong_m328B hwY huY
      (fun e T hT => hx e T (by rw [hT, List.append_assoc])) hl

/-! ### The slot fact across writes -/

/-- Activated content of a prefix is activated content of the path. -/
theorem Value.InArlArbContent.mono_m328B {root : Value} {Q P : PathElems}
    (h : root.InArlArbContent Q) (hQP : Q <+: P) : root.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨T, rfl⟩ := hQP
  exact ⟨Q₀, R ++ T, u, by simp [List.append_assoc], hru, hu⟩

/-- **The slot fact across a write not at or above the slot** (round m328B), at a non-link node:
    the spine and deep `⊥` pull back (`Value.BelowBotD.write_link_m288I` on the reversed write,
    no node above a non-link subject reaches the write through links), the cut's `⊥` is kept,
    and its link-freeness pulls back (link chains change only along the written path). -/
theorem Value.SlotSafe_m310B.write_off_m328B {root root' x u s : Value} {W P : PathElems}
    (h : root.SlotSafe_m310B D P) (hw : Write root W x root') (hu : Read root W u)
    (hWP : ¬ W <+: P) (hs : Read root P s) (hsl : ¬ s.IsLink_m288I) :
    root'.SlotSafe_m310B D P := by
  intro hsp' hna' hbb'
  have hrev := Write.reverse_tuD hw hu
  have hsp : root.FoldedSpineAlong P :=
    Value.FoldedSpineAlong.write_tuD hsp' hrev fun e Y he => hWP ⟨e :: Y, he.symm⟩
  have hna : ¬ root.InArlArbContent P := fun h' => hna' (h'.write_tuD hw hWP)
  obtain ⟨s', hs', hsl'⟩ : ∃ s', Read root' P s' ∧ ¬ s'.IsLink_m288I := by
    obtain ⟨s', hs', hk⟩ := Write.read_not_below_tuD hw hs hWP
    refine ⟨s', hs', ?_⟩
    rcases hk with rfl | ⟨Y, -, hY, hwY⟩
    · exact hsl
    · exact fun h' => hsl ((Write.isLink_below_m328B hwY hY).mp h')
  have hbb : root.BelowBotD D P :=
    hbb'.write_link_m288I hrev hWP hna' (Value.noLink_of_nonLink_m288I hWP hs' hsl')
  obtain ⟨Q, hQP, hbQ, hlink⟩ := h hsp hna hbb
  have hWQ : ¬ W <+: Q := fun h' => hWP (h'.trans hQP)
  refine ⟨Q, hQP, ?_, fun Z Z' m hPZ hZQ hm hl => ?_⟩
  · exact hbQ.write_link_m288I hw hWQ (fun h' => hna (h'.mono_m328B hQP))
      fun Z Z' m hWZ hZ hm hl =>
        Value.noLink_of_nonLink_m288I hWP hs hsl Z Z' m hWZ (hZ.trans hQP) hm hl
  · obtain ⟨u', hu'⟩ := Write.read_source_tuD hrev
    obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_m328B hrev hu' hm hl
      (fun h' => hWP (h'.trans (by rw [hPZ]; exact List.prefix_append Z Z')))
      (fun e T hT => absurd ⟨e :: T, by rw [← hT, ← hPZ]⟩ hWP)
    exact hlink Z Z' m₀ hPZ hZQ hm₀ hl₀

/-- **The slot fact below an arrival at a safe slot deep below `⊥`** (round m328B): the slot's
    cut sits strictly above the slot (a link chain of length zero ends at the slot itself), so it
    is kept by the arrival and cuts every path through the arrived value. -/
theorem Value.SlotSafe_m310B.arrival_cut_m328B {root root' x u : Value} {W X : PathElems}
    (h : root.SlotSafe_m310B D W) (hw : Write root W x root') (hu : Read root W u)
    (hbb : root.BelowBotD D W) : root'.SlotSafe_m310B D (W ++ X) := by
  intro hsp' hna' _
  have hrev := Write.reverse_tuD hw hu
  have hspW : root.FoldedSpineAlong W :=
    Value.FoldedSpineAlong.write_tuD
      ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hsp').1 hrev
      fun e Y he => by simpa using congrArg List.length he
  have hnaW : ¬ root.InArlArbContent W := by
    intro ⟨Q₀, R, u₀, hW, hru, hu₀⟩
    have hWQ : ¬ W <+: Q₀ := fun h' => by
      have := h'.length_le
      rw [hW] at this
      simp at this
      omega
    obtain ⟨u', hru', hk⟩ := Write.read_not_below_tuD hw hru hWQ
    refine hna' ⟨Q₀, R ++ X, u', by simp [hW], hru', ?_⟩
    rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact hu₀
    · rcases hu₀ with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
      · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
        exact .inl ⟨α, τ_p, β, τ_f, c', rfl⟩
      · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
        exact .inr ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩
  obtain ⟨Q, hQW, hbQ, hlink⟩ := h hspW hnaW hbb
  have hWQ : ¬ W <+: Q := fun h' => by
    obtain rfl : Q = W := hQW.eq_of_length (le_antisymm hQW.length_le h'.length_le)
    exact hlink Q [] u (by simp) (List.prefix_refl _) hu Value.LinkAlong_m288I.nil
  refine ⟨Q, hQW.trans (List.prefix_append W X), ?_, fun Z Z'' m' hWX hZQ hm' hl' => ?_⟩
  · exact hbQ.write_link_m288I hw hWQ (fun h' => hnaW (h'.mono_m328B hQW)) hlink
  · obtain ⟨Z', hZ'⟩ := hZQ.trans hQW
    have hZ'' : Z'' = Z' ++ X := by
      rw [← hZ', List.append_assoc] at hWX
      exact (List.append_cancel_left hWX).symm
    subst hZ''
    have hWZ : ¬ W <+: Z := fun h' => hWQ (h'.trans hZQ)
    obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_m328B hrev hw.readback hm'
      (Value.LinkAlong_m288I.of_append_m328B hl') hWZ
      (fun e T hT => by
        rw [hZ'] at hT
        simpa using congrArg List.length hT)
    exact hlink Z Z' m₀ hZ'.symm hZQ hm₀ hl₀

/-- **A link chain read across a same-shape rewrite** (same children, the link kept). -/
theorem Write.linkAlong_read_same_m328B {root root' x u m : Value} {W Z Z' : PathElems}
    (hw : Write root W x root') (hu : Read root W u)
    (hc : ∀ e, x.childAt e = u.childAt e) (hL : u.IsLink_m288I → x.IsLink_m288I)
    (hZ : Read root Z m) (hl : m.LinkAlong_m288I Z') :
    ∃ m', Read root' Z m' ∧ m'.LinkAlong_m288I Z' := by
  by_cases hWZ : W <+: Z
  · obtain ⟨Y, rfl⟩ := hWZ
    obtain ⟨u', hu', huY⟩ := Read.split hZ
    obtain rfl := Read.det hu' hu
    cases Y with
    | nil =>
        obtain rfl := Read.det huY (.base rfl rfl)
        refine ⟨x, by simpa using hw.readback, ?_⟩
        cases Z' with
        | nil => exact Value.LinkAlong_m288I.nil
        | cons e T =>
            obtain ⟨hv, c, hcc, hT⟩ := Value.LinkAlong_m288I.cons_iff.mp hl
            exact Value.LinkAlong_m288I.cons_iff.mpr ⟨hL hv, c, by rw [hc]; exact hcc, hT⟩
    | cons e Y =>
        obtain ⟨c, hcc, hcY⟩ := Read.cons_iff.mp huY
        exact ⟨m, hw.readback.append (Read.cons_iff.mpr ⟨c, by rw [hc]; exact hcc, hcY⟩), hl⟩
  · exact Write.linkAlong_read_m328B hw hu hZ hl hWZ fun e _ _ => ⟨hL, hc e⟩

/-- **The slot fact across a same-shape rewrite** (round m328B; the End rules rewriting a node's
    lifetimes in place): spines, activated content and deep `⊥` are kept both ways (the rewrite and
    its reverse are same-shape), link chains too. -/
theorem Value.SlotSafe_m310B.write_same_m328B {root root' x u : Value} {W P : PathElems}
    (h : root.SlotSafe_m310B D P) (hw : Write root W x root') (hu : Read root W u)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x)
    (hH' : Value.WalkHeadEqTuD x u) (hA' : Value.AnchorHeadEqTuD x u)
    (hL : x.IsLink_m288I ↔ u.IsLink_m288I) : root'.SlotSafe_m310B D P := by
  intro hsp' hna' hbb'
  have hrev := Write.reverse_tuD hw hu
  have hsp := Value.FoldedSpineAlong.write_same_tuD hsp' hrev hw.readback hH'
  have hna : ¬ root.InArlArbContent P := fun h' => hna' (h'.write_same_tuD hw hu hH hA)
  obtain ⟨Q, hQP, hbQ, hlink⟩ := h hsp hna (hbb'.write_same_tuD hrev hw.readback hH' hA')
  refine ⟨Q, hQP, hbQ.write_same_tuD hw hu hH hA, fun Z Z' m hPZ hZQ hm hl => ?_⟩
  obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_same_m328B hrev hw.readback
    (fun e => (hH.1 e).symm) hL.mp hm hl
  exact hlink Z Z' m₀ hPZ hZQ hm₀ hl₀

/-! ### The give-back slots and the carried fact of the End run -/

/-- A give-back slot is not a link. -/
theorem Value.GbSlot_m328B.not_link {G : BC.LftCtx} {n : Value} (h : n.GbSlot_m328B G) :
    ¬ n.IsLink_m288I := by
  cases n with
  | shrLoan | fakeMutLoan | ifThenElse => exact h.elim
  | _ => exact fun h' => h'.elim

/-- Replacing a child keeps being a give-back slot or not. -/
theorem Value.gbSlot_setChildTuD_m328B {G : BC.LftCtx} {v c : Value} {e : PathElem} :
    (v.setChildTuD e c).GbSlot_m328B G ↔ v.GbSlot_m328B G := by
  cases v with
  | resLoan res =>
      cases res with
      | true => cases e with | _ => simp only [Value.setChildTuD, Value.GbSlot_m328B]
      | false => cases e with | _ => simp only [Value.setChildTuD, Value.GbSlot_m328B]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | _ => simp only [Value.setChildTuD, Value.GbSlot_m328B]
      | some u => cases e with | _ => simp only [Value.setChildTuD, Value.GbSlot_m328B]
  | _ => cases e with | _ => simp only [Value.setChildTuD, Value.GbSlot_m328B]

/-- A write strictly below a node keeps it a give-back slot or not. -/
theorem Write.gbSlot_below_m328B {G : BC.LftCtx} {n x n' : Value} {Z : PathElems}
    (hw : Write n Z x n') (hZ : Z ≠ []) : n'.GbSlot_m328B G ↔ n.GbSlot_m328B G := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c, c', -, -, rfl⟩ := Write.cons_tuD hw
      exact Value.gbSlot_setChildTuD_m328B

/-- A hard loan node of a dead lifetime is a give-back slot. -/
theorem Value.HardLoanAt.gbSlot_m328B {G : BC.LftCtx} {u : Value} {a : Lifetime}
    (h : u.HardLoanAt [] a) (ha : a ∉ G.live) : u.GbSlot_m328B G := by
  rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha'⟩
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact ha
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact ha
  · obtain rfl := Read.det hr (.base rfl rfl)
    rcases ha' with rfl | rfl
    · exact .inl ha
    · exact .inr ha

/-- A soft node of a dead lifetime is a give-back slot. -/
theorem Value.SoftNode.gbSlot_m328B {G : BC.LftCtx} {u : Value} {a : Lifetime}
    (h : u.SoftNode a) (ha : a ∉ G.live) : u.GbSlot_m328B G := by
  cases u with
  | resLoan res =>
      cases res with
      | false =>
          change _ = a at h
          subst h
          exact ha
      | true => exact h.elim
  | cyclicResLoan =>
      change _ = a at h
      subst h
      exact ha
  | _ => exact h.elim

/-- The slot premise is vacuous for an arrival that is no top holder. -/
theorem Env.SlotSafeAt_m328B.of_not_topHolds {Ω : Env} {π_l : Path} {x : Value}
    (hx : ¬ x.TopHolds_m328B) : Env.SlotSafeAt_m328B D Ω π_l x :=
  fun _ _ _ _ _ h => absurd h hx

/-- **The slot premise across a first write at a disjoint path** (the twin of
    `Env.slot_envWrite_tuD`), at a non-link slot. -/
theorem Env.SlotSafeAt_m328B.envWrite_m328B {a Ω₁ : Env} {π_b π_l : Path} {x₁ x : Value}
    {s : Value} (hw : EnvWrite a π_b x₁ Ω₁) (hdisj : Path.Disjoint π_b π_l)
    (h : Env.SlotSafeAt_m328B D a π_l x) (hs : EnvRead a π_l s) (hsl : ¬ s.IsLink_m288I) :
    Env.SlotSafeAt_m328B D Ω₁ π_l x := by
  have hoff := Call.EnvWrite.outOffset_eq hw
  intro k x' root hk hb hx
  rw [hoff] at hk
  cases hw with
  | @base root_b out hl hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root_b at hroot
      subst hroot
      have hlt : π_b.pos < a.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [Env.bindings_update a π_b.pos out hget] at hb
      by_cases hp : π_b.pos = π_l.pos
      · rw [← hp, List.getElem?_set_self hlt] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨u, hru⟩ := Write.read_source_tuD hwr
        have hrs : Read root₀ π_l.projs s := by
          cases hs with
          | base hls hrs =>
              have hla : a.lookup π_l.pos = some root₀ := by simp [Env.lookup, ← hp, hget]
              rw [hla] at hls
              cases hls
              exact hrs
        exact (h k x' root₀ hk (hp ▸ hget) hx).write_off_m328B hwr hru
          (fun h' => hdisj.1 ⟨hp, h'⟩) hrs hsl
      · rw [List.getElem?_set_ne hp] at hb
        exact h k x' root hk hb hx

/-! ### The promise twins (round m333B) -/

/-- **The promise cut covers every path through an arrival at the slot** (round m333B; the promise
    twin of `Value.BelowBotD.outerSlotRobust_of_cut_m288I`): the cut's `⊥` sits strictly above the
    slot, the write reaches it through no link chain, so the walk (or the deep `⊥`) is kept. -/
theorem Value.PromCut_m333B.arrival_m333B {w₀ w x n : Value} {Y Z : PathElems} {τ : BC.Ty}
    (hc : Value.PromCut_m333B D w₀ τ Y) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hna : ¬ w₀.InArlArbContent Y) :
    Value.PromiseCovers D w τ (Y ++ Z) ∨ w.BelowBotD D (Y ++ Z) := by
  obtain ⟨P, ⟨T, rfl⟩, hcov, hlink⟩ := hc
  have hYP : ¬ P ++ T <+: P := fun h' => by
    have hT : T = [] := by
      have := h'.length_le
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hT
    exact hlink (P ++ []) [] n (by simp) (by simp) hrv Value.LinkAlong_m288I.nil
  rcases hcov with ⟨B, hst⟩ | hbb
  · refine .inl ⟨P, T ++ Z, B, by simp [List.append_assoc], ?_⟩
    refine hst.write_link_m288I hwv (fun e Y' he => hYP ⟨e :: Y', he.symm⟩)
      (fun he => absurd ⟨[], by rw [List.append_nil, he]⟩ hYP) ?_
    intro _ _ Z₁ Z' m _ hW hZ hm hl _
    exact (hlink Z₁ Z' m hW hZ hm hl).elim
  · have hnaP : ¬ w₀.InArlArbContent P := fun h' => hna (h'.mono_m328B ⟨T, rfl⟩)
    exact .inr ((hbb.write_link_m288I hwv hYP hnaP hlink).mono_m288I
      (by simp [List.append_assoc]))

/-- **The promise slot fact across a write not at or above the slot** (round m333B; the promise
    twin of `Value.SlotSafe_m310B.write_off_m328B`), at a non-link slot: the spine, the promise's
    walk and the deep `⊥` pull back (no node above the non-link slot reaches the write through
    links), the cut's `⊥` is kept and its link-freeness pulls back. -/
theorem Value.PromSlotSafe_m333B.write_off_m333B {w₀ w x u s : Value} {W Y : PathElems}
    {τ : BC.Ty} (h : Value.PromSlotSafe_m333B D w₀ τ Y) (hw : Write w₀ W x w)
    (hu : Read w₀ W u) (hWY : ¬ W <+: Y) (hs : Read w₀ Y s) (hsl : ¬ s.IsLink_m288I) :
    Value.PromSlotSafe_m333B D w τ Y := by
  intro hsp' hna' hcb'
  have hrev := Write.reverse_tuD hw hu
  have hsp : w₀.FoldedSpineAlong Y :=
    Value.FoldedSpineAlong.write_tuD hsp' hrev fun e T he => hWY ⟨e :: T, he.symm⟩
  have hna : ¬ w₀.InArlArbContent Y := fun h' => hna' (h'.write_tuD hw hWY)
  obtain ⟨s', hs', hsl'⟩ : ∃ s', Read w Y s' ∧ ¬ s'.IsLink_m288I := by
    obtain ⟨s', hs', hk⟩ := Write.read_not_below_tuD hw hs hWY
    refine ⟨s', hs', ?_⟩
    rcases hk with rfl | ⟨Y', -, hY', hwY'⟩
    · exact hsl
    · exact fun h' => hsl ((Write.isLink_below_m328B hwY' hY').mp h')
  have hnl' := Value.noLink_of_nonLink_m288I hWY hs' hsl'
  have hnl := Value.noLink_of_nonLink_m288I hWY hs hsl
  have hcb : Value.PromiseCovers D w₀ τ Y ∨ w₀.BelowBotD D Y := by
    rcases hcb' with ⟨S₁, S₂, B, rfl, hst⟩ | hbb'
    · refine .inl ⟨S₁, S₂, B, rfl, ?_⟩
      have hWS : ¬ W <+: S₁ := fun h' => hWY (h'.trans (List.prefix_append S₁ S₂))
      refine hst.write_link_m288I hrev (fun e T he => hWS ⟨e :: T, he.symm⟩)
        (fun he => absurd ⟨[], by rw [List.append_nil, he]⟩ hWS) ?_
      intro _ _ Z Z' m _ hW hZ hm hl _
      exact (hnl' Z Z' m hW (hZ.trans (List.prefix_append S₁ S₂)) hm hl).elim
    · exact .inr (hbb'.write_link_m288I hrev hWY hna' hnl')
  obtain ⟨P, hPY, hbP, hlink⟩ := h hsp hna hcb
  have hWP : ¬ W <+: P := fun h' => hWY (h'.trans hPY)
  refine ⟨P, hPY, ?_, fun Z Z' m hYZ hZP hm hl => ?_⟩
  · rcases hbP with ⟨B, hst⟩ | hbb
    · refine .inl ⟨B, hst.write_link_m288I hw (fun e T he => hWP ⟨e :: T, he.symm⟩)
        (fun he => absurd ⟨[], by rw [List.append_nil, he]⟩ hWP) ?_⟩
      intro _ _ Z₁ Z₁' m₁ _ hW hZ hm₁ hl₁ _
      exact (hnl Z₁ Z₁' m₁ hW (hZ.trans hPY) hm₁ hl₁).elim
    · exact .inr (hbb.write_link_m288I hw hWP (fun h' => hna (h'.mono_m328B hPY))
        fun Z₁ Z₁' m₁ hWZ hZ hm₁ hl₁ => hnl Z₁ Z₁' m₁ hWZ (hZ.trans hPY) hm₁ hl₁)
  · obtain ⟨u', hu'⟩ := Write.read_source_tuD hrev
    obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_m328B hrev hu' hm hl
      (fun h' => hWY (h'.trans (by rw [hYZ]; exact List.prefix_append Z Z')))
      (fun e T hT => absurd ⟨e :: T, by rw [← hT, ← hYZ]⟩ hWY)
    exact hlink Z Z' m₀ hYZ hZP hm₀ hl₀

/-- A node that is no top holder holds no live reservation. -/
theorem Value.not_holds_of_noTop_m333B {x : Value} (h : ¬ x.TopHolds_m328B) :
    ¬ x.HoldsLiveRes :=
  fun hx => h ⟨[], x, .base rfl rfl, hx, fun _ _ hZ hne _ =>
    absurd (List.eq_nil_of_prefix_nil hZ) hne⟩

/-- A node that is no top holder: every live reservation in it is below a node with no
    conditional child (the premise of `Value.BelowBotD.write_slot_tuD`). -/
theorem Value.noTop_chain_m333B {x : Value} (h : ¬ x.TopHolds_m328B) (Z : PathElems) :
    ∀ Z' z, Z' <+: Z → Read x Z' z → z.HoldsLiveRes →
      ∃ Z'' z', Z'' <+: Z' ∧ Z'' ≠ Z' ∧ Read x Z'' z' ∧ z'.childAt .ifThenElse = none := by
  intro Z' z _ hz hzl
  refine Classical.byContradiction fun hne => h ⟨Z', z, hz, hzl, fun Z'' z' h₁ h₂ h₃ h₄ => ?_⟩
  exact hne ⟨Z'', z', h₁, h₂, h₃, h₄⟩

end BorrowCheck.LLBCA

end
