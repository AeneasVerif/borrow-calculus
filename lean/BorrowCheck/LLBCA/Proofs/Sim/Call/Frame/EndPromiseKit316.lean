module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlotsRun284

/-!
# The soft-slot promise fact along the End run (round m316A, EL-3)

The parked field `Env.P3DParked_m132D.tcpGiveBackSoft_m55A` (TCP-S across the five give-backs at
a soft slot or with a reserved node) is UNKNOWN as stated: at a give-back writing at a soft slot
that is not a landing subject (a cyclic mutable loan, a cyclic reserved borrow, a reserved borrow
`res = false`) inside the content of a tracked exposed borrow, TCP-S says nothing about the slot,
and the slot's chain-free landing at the ROOT (`Env.SoftSlotsC_m210C`) does not give the
promise's cover when the `⊥` comes from an anchor above the borrow (m285I cp. 6).

Round m316A carries the missing fact along the run instead: **`Env.SoftPromC_m316A`** — every soft
slot of `Value.SoftSlotC_m210C` in the content of a tracked exposed borrow outside the current
frame is promise-landed chain-free (`Value.PromiseLandedFree_m316A`: the four disjuncts of
`Value.PromiseLanded` that do not read the hiding chains). This file holds its value-level kit:
the chain-free promise landing across writes, the tracking-aware pull-backs
(`Value.SPBackT_m316A`, and `Value.TCPBackT_m316A` for TCP-S), the environment forms, and the
pull-backs across the arrivals of a give-back (`.arrive`). The steps and the run are in
`Call/Frame/EndPromise316.lean`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Chain-free promise landing -/

/-- Proof-only (round m316A): **chain-free promise landing** of the path `X` of the content `w` of a
    borrow of promise `τ_p`: the four disjuncts of `Value.PromiseLanded` that read only `w` (the
    promise's cover, off `w`'s spine, deep below a `⊥` of an anchor inside `w`, in activated
    content inside `w`). -/
def Value.PromiseLandedFree_m316A (D : BC.DeclCtx) (w : Value) (τ_p : BC.Ty) (X : PathElems) :
    Prop :=
  Value.PromiseCovers D w τ_p X ∨ ¬ w.FoldedSpineAlong X ∨ w.BelowBotD D X ∨
    w.InArlArbContent X

/-- Chain-free promise landing is promise landing. -/
theorem Value.PromiseLandedFree_m316A.toLanded {E : Env} {root w : Value} {S X : PathElems}
    {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLandedFree_m316A D w τ X) :
    Value.PromiseLanded D E root S w τ X a := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- Promise landing not by the hiding chain is chain-free. -/
theorem Value.PromiseLanded.toFree_m316A {E : Env} {root w : Value} {S X : PathElems}
    {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w τ X a)
    (hnc : ¬ root.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a) :
    Value.PromiseLandedFree_m316A D w τ X := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact absurd h hnc

/-- **Across a write in the content, not at or above the path** (the chain-free part of
    `Value.PromiseLanded.write_in_m55A`; the node at the path is not a link). -/
theorem Value.PromiseLandedFree_m316A.write_in {w₀ w x u : Value} {Y X : PathElems} {τ : BC.Ty}
    (h : Value.PromiseLandedFree_m316A D w₀ τ X) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y u)
    (hY : ¬ Y <+: X) (hX : ∃ s, Read w₀ X s ∧ ¬ s.IsLink_m288I) :
    Value.PromiseLandedFree_m316A D w τ X := by
  obtain ⟨s, hrs, hs⟩ := hX
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl
  · exact .inl ⟨S₁, S₂, B, rfl, hst.coversHolder_below_m292A hwv hY hrs hs⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hwv hrv)
      fun e Z he => hY ⟨e :: Z, he.symm⟩))
  · by_cases hna : w₀.InArlArbContent X
    · exact .inr (.inr (.inr (hna.write_tuD hwv hY)))
    · exact .inr (.inr (.inl (hbb.writeHolder_closed_m288I hwv hY hna hrs hs)))
  · exact .inr (.inr (.inr (harl.write_tuD hwv hY)))

/-- **Across a same-shape rewrite in the content** (any position; the chain-free part of
    `Value.PromiseLanded.write_same_in_m55A`). -/
theorem Value.PromiseLandedFree_m316A.write_same {w₀ w x n : Value} {Y X : PathElems}
    {τ : BC.Ty} (h : Value.PromiseLandedFree_m316A D w₀ τ X) (hwv : Write w₀ Y x w)
    (hrv : Read w₀ Y n) (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) : Value.PromiseLandedFree_m316A D w τ X := by
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl
  · exact .inl ⟨S₁, S₂, B, rfl, hst.write_same_tuD hwv hrv hH⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_same_tuD hs
      (Write.reverse_tuD hwv hrv) hwv.readback hH'))
  · exact .inr (.inr (.inl (hbb.write_same_tuD hwv hrv hH hA)))
  · exact .inr (.inr (.inr (harl.write_same_tuD hwv hrv hH hA)))

/-- **An arrival below a chain-free landed slot is chain-free landed** (the chain-free part of
    `Value.PromiseLanded.slot_m55A`): at a live reservation through the named propositions `hcov`
    (the walk ends at a link above the slot) and `hlive` (G-SLOT at a live reservation). -/
theorem Value.PromiseLandedFree_m316A.slot {w₀ w x n : Value} {Y Z : PathElems} {τ : BC.Ty}
    (hcov : Env.CoversHolderLink_m316A D) (hlive : Env.TcpSlotLive_m316A D)
    (h : Value.PromiseLandedFree_m316A D w₀ τ Y) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hX : ∃ y, Read x Z y) : Value.PromiseLandedFree_m316A D w τ (Y ++ Z) := by
  rcases h with ⟨S₁, S₂, B, hY, hst⟩ | hns | hbb | harl
  · by_cases hS₂ : S₂ = []
    · subst hS₂
      rw [List.append_nil] at hY
      subst hY
      rcases Value.slotCover_m55A hlive hwv hX (.inl ⟨B, hst⟩) with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inl h'))
    · have hnp : ¬ Y <+: S₁ := fun hp => hS₂ (by
        have h1 := hp.length_le
        rw [hY, List.length_append] at h1
        exact List.eq_nil_of_length_eq_zero (by omega))
      exact .inl ⟨S₁, S₂ ++ Z, B, by rw [hY, List.append_assoc], hst.write_res_m55A hcov hwv hrv
        ⟨S₂, hY.symm⟩ hnp⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD
      (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwv hrv)
      fun e T he => by simpa using congrArg List.length he))
  · rcases Value.slotCover_m55A hlive hwv hX (.inr hbb) with h' | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr (harl.arrival_m55A hwv)))

/-- A node holding no live reservation and with no conditional child: no live reservation on
    any path below it is the first node of a conditional-free chain. -/
theorem Value.noLiveChain_m316A {x : Value} {Z : PathElems} (hxH : ¬ x.HoldsLiveRes)
    (hxi : x.childAt .ifThenElse = none) :
    ∀ Z' z, Z' <+: Z → Read x Z' z → z.HoldsLiveRes →
      ∃ Z'' z', Z'' <+: Z' ∧ Z'' ≠ Z' ∧ Read x Z'' z' ∧ z'.childAt .ifThenElse = none := by
  intro Z' z _ hz hzl
  cases Z' with
  | nil =>
      obtain rfl := Read.det hz (.base rfl rfl)
      exact absurd hzl hxH
  | cons e T => exact ⟨[], x, List.nil_prefix, by simp, .base rfl rfl, hxi⟩

/-- **The arrival of a node holding no live reservation and with no conditional child** below a
    chain-free landed slot (no named proposition needed). -/
theorem Value.PromiseLandedFree_m316A.slotNH {w₀ w x n : Value} {Y Z : PathElems} {τ : BC.Ty}
    (h : Value.PromiseLandedFree_m316A D w₀ τ Y) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hX : ∃ y, Read x Z y) (hxH : ¬ x.HoldsLiveRes) (hxi : x.childAt .ifThenElse = none) :
    Value.PromiseLandedFree_m316A D w τ (Y ++ Z) := by
  have hnl := Value.noLiveChain_m316A (Z := Z) hxH hxi
  rcases h with ⟨S₁, S₂, B, hY, hst⟩ | hns | hbb | harl
  · by_cases hS₂ : S₂ = []
    · subst hS₂
      rw [List.append_nil] at hY
      subst hY
      obtain ⟨B', hst'⟩ := hst.write_end_tuD (X := Z)
        (fun _ _ _ hn₀ => hn₀.reroute_tuD Z x hX hnl) hxH rfl hwv
      exact .inl ⟨Y ++ Z, [], B', by simp, hst'⟩
    · have hnp : ¬ Y <+: S₁ := fun hp => hS₂ (by
        have h1 := hp.length_le
        rw [hY, List.length_append] at h1
        exact List.eq_nil_of_length_eq_zero (by omega))
      refine .inl ⟨S₁, S₂ ++ Z, B, by rw [hY, List.append_assoc], ?_⟩
      refine hst.write_tuD hwv (fun e T he => hnp ⟨e :: T, he.symm⟩)
        (fun hWP => absurd ⟨[], by rw [List.append_nil, hWP]⟩ hnp)
        (fun _ hx _ _ => absurd hx hxH)
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD
      (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwv hrv)
      fun e T he => by simpa using congrArg List.length he))
  · exact .inr (.inr (.inl (hbb.write_slot_tuD hwv hX hnl)))
  · exact .inr (.inr (.inr (harl.arrival_m55A hwv)))

/-- **The arrival of a node that is no top holder** below a chain-free landed slot (round m333B;
    `Value.PromiseLandedFree_m316A.slotNH` at the condition of `Value.BelowBotD.write_slot_tuD`,
    `Value.noTop_chain_m333B`). -/
theorem Value.PromiseLandedFree_m316A.slotNT_m333B {w₀ w x n : Value} {Y Z : PathElems}
    {τ : BC.Ty} (h : Value.PromiseLandedFree_m316A D w₀ τ Y) (hwv : Write w₀ Y x w)
    (hrv : Read w₀ Y n) (hX : ∃ y, Read x Z y) (hT : ¬ x.TopHolds_m328B) :
    Value.PromiseLandedFree_m316A D w τ (Y ++ Z) := by
  have hnl := Value.noTop_chain_m333B hT Z
  have hxH := Value.not_holds_of_noTop_m333B hT
  rcases h with ⟨S₁, S₂, B, hY, hst⟩ | hns | hbb | harl
  · by_cases hS₂ : S₂ = []
    · subst hS₂
      rw [List.append_nil] at hY
      subst hY
      obtain ⟨B', hst'⟩ := hst.write_end_tuD (X := Z)
        (fun _ _ _ hn₀ => hn₀.reroute_tuD Z x hX hnl) hxH rfl hwv
      exact .inl ⟨Y ++ Z, [], B', by simp, hst'⟩
    · have hnp : ¬ Y <+: S₁ := fun hp => hS₂ (by
        have h1 := hp.length_le
        rw [hY, List.length_append] at h1
        exact List.eq_nil_of_length_eq_zero (by omega))
      refine .inl ⟨S₁, S₂ ++ Z, B, by rw [hY, List.append_assoc], ?_⟩
      refine hst.write_tuD hwv (fun e T he => hnp ⟨e :: T, he.symm⟩)
        (fun hWP => absurd ⟨[], by rw [List.append_nil, hWP]⟩ hnp)
        (fun _ hx _ _ => absurd hx hxH)
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD
      (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwv hrv)
      fun e T he => by simpa using congrArg List.length he))
  · exact .inr (.inr (.inl (hbb.write_slot_tuD hwv hX hnl)))
  · exact .inr (.inr (.inr (harl.arrival_m55A hwv)))

/-- **An arrival below a chain-free landed slot is chain-free landed, given the slot's promise
    fact** (round m333B; `Value.PromiseLandedFree_m316A.slot` without the named propositions
    `Env.CoversHolderLink_m316A` / `Env.TcpSlotLive_m316A`): a top holder arriving at a slot on the
    content's spine, off activated content, covered or deep below `⊥`, is below the slot's promise
    cut (`Value.PromCut_m333B.arrival_m333B`); any other arrival by `slotNT_m333B`. -/
theorem Value.PromiseLandedFree_m316A.slotS_m333B {w₀ w x n : Value} {Y Z : PathElems}
    {τ : BC.Ty} (h : Value.PromiseLandedFree_m316A D w₀ τ Y)
    (hps : x.TopHolds_m328B → Value.PromSlotSafe_m333B D w₀ τ Y)
    (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n) (hX : ∃ y, Read x Z y) :
    Value.PromiseLandedFree_m316A D w τ (Y ++ Z) := by
  by_cases hT : x.TopHolds_m328B
  · by_cases hsp : w₀.FoldedSpineAlong Y
    · by_cases hna : w₀.InArlArbContent Y
      · exact .inr (.inr (.inr (hna.arrival_m55A hwv)))
      · have hcb : Value.PromiseCovers D w₀ τ Y ∨ w₀.BelowBotD D Y := by
          rcases h with h | h | h | h
          · exact .inl h
          · exact absurd hsp h
          · exact .inr h
          · exact absurd h hna
        rcases (hps hT hsp hna hcb).arrival_m333B (Z := Z) hwv hrv hna with h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inl h'))
    · exact .inr (.inl fun hs => hsp (Value.FoldedSpineAlong.write_tuD
        (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwv hrv)
        fun e T he => by simpa using congrArg List.length he))
  · exact h.slotNT_m333B hwv hrv hX hT

/-- Activated contents of a node read at `Y` are activated contents of the root. -/
theorem Value.InArlArbContent.prefix_m316A {w x : Value} {Y Z : PathElems} (hr : Read w Y x)
    (h : x.InArlArbContent Z) : w.InArlArbContent (Y ++ Z) := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  exact ⟨Y ++ Q₀, R, u, by simp, hr.append hru, hu⟩

/-- A soft slot of `Value.SoftSlotC_m210C` is a leaf: nothing is strictly below it. -/
theorem Value.SoftSlotC_m210C.not_above_m316A {m y : Value} {Z : PathElems}
    (h : m.SoftSlotC_m210C) (hZ : Z ≠ []) (hr : Read m Z y) : False := by
  cases Z with
  | nil => exact hZ rfl
  | cons e T =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [h.childAt_none_m284A e] at hc
      cases hc

/-- A soft slot read after a write not at or above it was there before. -/
theorem Write.softSlot_back_m316A {w₀ w x u m : Value} {Y X : PathElems}
    (hwv : Write w₀ Y x w) (hrv : Read w₀ Y u) (hr : Read w X m) (hm : m.SoftSlotC_m210C)
    (hYX : ¬ Y <+: X) : Read w₀ X m := by
  obtain ⟨m', hm', hk⟩ := Write.read_not_below_tuD (Write.reverse_tuD hwv hrv) hr hYX
  rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact hm'
  · obtain ⟨y, hy⟩ := Write.read_source_tuD hwZ
    exact (hm.not_above_m316A hZ hy).elim

/-! ### The soft-slot promise fact and the tracking-aware pull-backs -/

/-- Proof-only (round m316A): **the soft-slot promise fact** — at every depth `k`, every soft slot
    of `Value.SoftSlotC_m210C` (a cyclic mutable loan, a cyclic reserved borrow, a reserved
    borrow `res = false`) in the content of an exposed borrow of a named binding of the frames below
    the current one, tracked against `(L k, Φ k)`, is promise-landed chain-free. The soft-slot
    twin of `Env.TrackedCrossPromise` (whose subjects are the landing subjects), carried with it
    along the End's checked run. -/
def Env.SoftPromC_m316A (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (m : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.TrackedAtD L Φ k α₀ α →
    root.ExposedMB D π.projs → Read w X m → m.SoftSlotC_m210C →
    Value.PromiseLandedFree_m316A D w τ_p X

/-- Proof-only (round m316A): **the soft slots of `v'` pull back to `v`**, for the borrows tracked
    at `(L k, Φ k)`: every soft slot in the content of a tracked exposed borrow of `v'` is
    chain-free promise-landed, or is the image of a soft slot of a tracked exposed borrow of `v`
    (same initial lifetime, same view or the new view `none`) whose landing carries over. -/
def Value.SPBackT_m316A (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (k : Nat)
    (v v' : Value) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (X : PathElems) (m : Value),
    Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Env.TrackedAtD L Φ k α₀ α →
    v'.ExposedMB D S → Read w X m → m.SoftSlotC_m210C →
    Value.PromiseLandedFree_m316A D w τ_p X ∨
    ∃ (S₀ : PathElems) (ℓ' : LoanId) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value)
      (X₀ : PathElems) (m₀ : Value),
      Read v S₀ (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀ α' ∧
      v.ExposedMB D S₀ ∧ Read w₀ X₀ m₀ ∧ m₀.SoftSlotC_m210C ∧
      (Value.PromiseLandedFree_m316A D w₀ τ₂ X₀ → Value.PromiseLandedFree_m316A D w τ_p X)

/-- Proof-only (round m316A): **the tracking-aware pull-back of the promise subjects** (the twin of
    `Value.TCPBack_m55A` restricted to the borrows tracked at `(L k, Φ k)` and the subjects
    untracked against `Φ k`): what a give-back's arrival at a soft slot needs, since its slot fact
    (`Env.SoftPromC_m316A`) speaks of tracked borrows only. -/
def Value.TCPBackT_m316A (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (k : Nat) (E E' : Env)
    (v v' : Value) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (X : PathElems) (a : Lifetime),
    Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Env.TrackedAtD L Φ k α₀ α →
    v'.ExposedMB D S → w.LandSubjectAt X a → a ∉ Φ k →
    Value.PromiseLanded D E' v' S w τ_p X a ∨
    ∃ (S₀ : PathElems) (ℓ' : LoanId) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value)
      (X₀ : PathElems) (a₀ : Lifetime),
      Read v S₀ (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀ α' ∧
      v.ExposedMB D S₀ ∧ w₀.LandSubjectAt X₀ a₀ ∧ a₀ ∉ Φ k ∧
      (Value.PromiseLanded D E v S₀ w₀ τ₂ X₀ a₀ → Value.PromiseLanded D E' v' S w τ_p X a)

/-- The untracked pull-back gives the tracking-aware one. -/
theorem Value.TCPBack_m55A.toT_m316A {N : Lifetime → Prop} {L Φ : Nat → Finset Lifetime}
    {k : Nat} {E E' : Env} {v v' : Value} (h : Value.TCPBack_m55A D N E E' v v')
    (hN : ∀ b, N b → b ∉ Φ k) : Value.TCPBackT_m316A D L Φ k E E' v v' := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm htr hx hl ha
  rcases h S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl with hP |
      ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hr₀, hα, hx₀, hl₀, ha₀, hlift⟩
  · exact .inl hP
  · refine .inr ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hr₀, htr.back_m55A hα, hx₀, hl₀, ?_, hlift⟩
    rcases ha₀ with rfl | hN₀
    · exact ha
    · exact hN a₀ hN₀

/-- A binding outside the current frame at depth `k`, read at its position in the whole
    environment. -/
theorem Env.atDepth_m316A {Ω : Env} {k i : Nat} {b : BC.Binder × Value}
    (hk : Call.Env.outOffset (k + 1) Ω ≤ i) (hb : Ω.bindings[i]? = some b) (S : PathElems) :
    (Env.outFrames^[k] Ω).OutsideCurFrame ⟨i - Call.Env.outOffset k Ω, S⟩ ∧
      (Env.outFrames^[k] Ω).bindings[i - Call.Env.outOffset k Ω]? = some b := by
  have h := Call.Env.outOffset_succ_iterate k Ω
  refine ⟨?_, ?_⟩
  · unfold Env.OutsideCurFrame
    simp only
    omega
  · rw [Call.Env.iterate_outFrames_getElem?, Nat.sub_add_cancel (by omega)]
    exact hb

/-- **The soft-slot fact at a binding of the whole environment** outside the current frame at
    depth `k`. -/
theorem Env.SoftPromC_m316A.at_m316A {L Φ : Nat → Finset Lifetime} {Ω : Env} {k i : Nat}
    {xn : String} {root : Value} (h : Env.SoftPromC_m316A D L Φ Ω)
    (hk : Call.Env.outOffset (k + 1) Ω ≤ i) (hb : Ω.bindings[i]? = some (.named xn, root))
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {X : PathElems} {m : Value}
    (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (htr : Env.TrackedAtD L Φ k α₀ α)
    (hx : root.ExposedMB D S) (hm : Read w X m) (hms : m.SoftSlotC_m210C) :
    Value.PromiseLandedFree_m316A D w τ_p X := by
  obtain ⟨ho, hb'⟩ := Env.atDepth_m316A hk hb S
  exact h k ⟨i - Call.Env.outOffset k Ω, S⟩ xn root ℓ α₀ α τ_p_0 τ_p w X m ho hb' hr htr hx hm hms

/-- **TCP-S (fixed-environment form) at a binding of the whole environment** outside the current
    frame at depth `k`. -/
theorem Env.TrackedCrossPromiseIn_m55A.at_m316A {L Φ : Nat → Finset Lifetime} {Ω E : Env}
    {k i : Nat} {xn : String} {root : Value} (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E)
    (hk : Call.Env.outOffset (k + 1) Ω ≤ i) (hb : Ω.bindings[i]? = some (.named xn, root))
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {X : PathElems} {a : Lifetime}
    (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (htr : Env.TrackedAtD L Φ k α₀ α)
    (hx : root.ExposedMB D S) (hl : w.LandSubjectAt X a) (ha : a ∉ Φ k) :
    Value.PromiseLanded D E root S w τ_p X a := by
  obtain ⟨ho, hb'⟩ := Env.atDepth_m316A hk hb S
  exact h k ⟨i - Call.Env.outOffset k Ω, S⟩ xn root ℓ α₀ α τ_p_0 τ_p w X a ho hb' hr htr hx hl ha

/-- **The soft-slot fact across the update of one binding**, given the tracking-aware pull-back
    at that binding where it is a named binding outside the current frame at depth `k`. -/
theorem Env.SoftPromC_m316A.update_m316A {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.SoftPromC_m316A D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hback : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ xn, b = .named xn →
      Value.SPBackT_m316A D L Φ k root out) :
    Env.SoftPromC_m316A D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w X m ho hb hr htr hx hm hms
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hback d (by omega) x rfl π.projs ℓ α₀ α τ_p_0 τ_p w X m hr htr hx hm hms with hP |
        ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, m₀, hr₀, htr₀, hx₀, hm₀, hms₀, hlift⟩
    · exact hP
    · refine hlift (h d ⟨π.pos, S₀⟩ x root ℓ' α₀ α' τ₁ τ₂ w₀ X₀ m₀
        (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hx₀ hm₀ hms₀)
      rw [Call.Env.iterate_outFrames_getElem?, hji]
      exact hget
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    refine h d π x root' ℓ α₀ α τ_p_0 τ_p w X m
      (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr htr hx hm hms
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-- **The soft-slot fact across an environment write**, given the tracking-aware pull-back at the
    written binding (every depth). -/
theorem Env.SoftPromC_m316A.envWrite_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (h : Env.SoftPromC_m316A D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hback : ∀ root out, Ω.lookup π.pos = some root → Write root π.projs x out →
      ∀ k, Call.Env.outOffset (k + 1) Ω ≤ π.pos → ∀ xn,
        Ω.bindings[π.pos]? = some (.named xn, root) → Value.SPBackT_m316A D L Φ k root out) :
    Env.SoftPromC_m316A D L Φ Ω' := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      exact h.update_m316A hget fun k hk xn hbx => hback _ _ hl hwr k hk xn (hbx ▸ hget)

/-- **The fixed-environment form of TCP-S across the update of one binding**, given the
    tracking-aware pull-back at that binding (the twin of
    `Env.TrackedCrossPromiseIn_m55A.update_outer`). -/
theorem Env.TrackedCrossPromiseIn_m55A.updateT_m316A {L Φ : Nat → Finset Lifetime}
    {Ω E E' : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E) (hget : Ω.bindings[i]? = some (b, root))
    (hback : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ xn, b = .named xn →
      Value.TCPBackT_m316A D L Φ k E E' root out)
    (hC : Env.ChainSubTuD E E') :
    Env.TrackedCrossPromiseIn_m55A D L Φ (Ω.update i out) E' := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hx hl' ha
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hback d (by omega) x rfl π.projs ℓ α₀ α τ_p_0 τ_p w X a hr htr hx hl' ha with hP |
        ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hr₀, htr₀, hx₀, hl₀, ha₀, hlift⟩
    · exact hP
    · refine hlift (h d ⟨π.pos, S₀⟩ x root ℓ' α₀ α' τ₁ τ₂ w₀ X₀ a₀
        (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hx₀ hl₀ ha₀)
      rw [Call.Env.iterate_outFrames_getElem?, hji]
      exact hget
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    refine (h d π x root' ℓ α₀ α τ_p_0 τ_p w X a
      (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr htr hx hl' ha).of_chain_m55A hC
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-! ### Pull-backs across the writes of the End run that are not arrivals -/

/-- **The soft slots pull back across the write of a dead end** (no folded spine below it, no
    mutable borrow): a slot below it is off-spine; a slot at it is the written node, a soft slot
    only where the replaced node was one (`hxs`), whose chain-free landing carries over; the others
    are kept. -/
theorem Value.SPBackT_m316A.deadEnd {L Φ : Nat → Finset Lifetime} {k : Nat}
    {root out x u : Value} {W : PathElems}
    (hw : Write root W x out) (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hxs : x.SoftSlotC_m210C → u.SoftSlotC_m210C) :
    Value.SPBackT_m316A D L Φ k root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X m hm htr hx hrX hms
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨T, rfl⟩ := hWS
    cases T with
    | nil =>
        rw [List.append_nil] at hm
        exact hxM _ _ _ _ _ _ (Read.det hw.readback hm)
    | cons e Y =>
        exact hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hx.1).2)
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_m55A hw hr hWS
      fun h => absurd h (Value.not_holds_of_noSpine_m284A hxS)
    rcases hk with ⟨-, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, m, hm₀, htr, hx₀, hrX, hms, id⟩
    · by_cases hYX : Y <+: X
      · obtain ⟨T, rfl⟩ := hYX
        cases T with
        | nil =>
            rw [List.append_nil] at hrX
            obtain rfl := Read.det hrX hwv.readback
            refine .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, Y, u, hm₀, htr, hx₀, hrv, hxs hms, fun h => ?_⟩
            simpa using h.slotNH hwv hrv ⟨m, .base rfl rfl⟩ hms.not_holds_m284A
              (hms.childAt_none_m284A _)
        | cons e T =>
            exact .inl (.inr (.inl fun hs =>
              hxS e T (((Value.FoldedSpineAlong.append_iff_tuD hwv.readback).mp hs).2)))
      · have hr₀ := Write.softSlot_back_m316A hwv hrv hrX hms hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, m, hm₀, htr, hx₀, hr₀, hms,
          fun h => h.write_in hwv hrv hYX ⟨m, hr₀, hms.not_link_m292A⟩⟩

/-- **The soft slots pull back across a same-shape rewrite** (the twin of
    `Value.TCPBack_m55A.same`; the rewritten node is a soft slot only where the replaced one was,
    `hSC`). -/
theorem Value.SPBackT_m316A.same {L Φ : Nat → Finset Lifetime} {k : Nat}
    {root out x n : Value} {W : PathElems} (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hSC : x.SoftSlotC_m210C → n.SoftSlotC_m210C) :
    Value.SPBackT_m316A D L Φ k root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X m hm htr hx hrX hms
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hx₀ : root.ExposedMB D S :=
    ⟨Value.FoldedSpineAlong.write_same_tuD hx.1 hwr hrx hH',
      fun hb => hx.2.1 (hb.write_same_tuD hw hr hH hA),
      fun hi => hx.2.2 (hi.write_same_tuD hw hr hH hA)⟩
  obtain ⟨m', hrm, hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hm
  rcases hk with ⟨-, hxe, hmn⟩ | rfl | ⟨Z, hWZ, hZ, hwZ⟩
  · obtain ⟨α', hn, hα⟩ := hmb ℓ α₀ α τ_p_0 τ_p w hxe.symm
    rw [hmn, hn] at hrm
    exact .inr ⟨S, ℓ, α', τ_p_0, τ_p, w, X, m, hrm, htr.back_m55A hα, hx₀, hrX, hms, id⟩
  · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w, X, m, hrm, htr, hx₀, hrX, hms, id⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    subst hWZ
    cases Z with
    | nil => exact absurd rfl hZ
    | cons e Y =>
        obtain ⟨c, c', hc, hwc, he⟩ := Write.cons_tuD hwZ
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            simp only [Value.setChildTuD, Value.mutBorrow.injEq] at he
            obtain ⟨-, -, -, -, -, rfl⟩ := he
            obtain ⟨d, hd, hdx⟩ := Read.split hrx
            obtain rfl := Read.det hd hm
            obtain ⟨c₂, hc₂, hrwx⟩ := Read.cons_iff.mp hdx
            simp only [Value.childAt, Option.some.injEq] at hc₂
            subst hc₂
            have hwv := Write.reverse_tuD hwc hrwx
            have hrv := hwc.readback
            obtain ⟨m₀, hrm₀, hk₀⟩ := Write.read_same_tuD hwc hrwx hH'.1 hrX
            have hm₀s : m₀.SoftSlotC_m210C := by
              rcases hk₀ with ⟨-, hmx, rfl⟩ | rfl | ⟨Z', -, hZ', hwZ'⟩
              · exact hSC (hmx ▸ hms)
              · exact hms
              · obtain ⟨y, hy⟩ := Write.read_source_tuD hwZ'
                exact (hms.not_above_m316A hZ' hy).elim
            exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, _, X, m₀, hrm, htr, hx₀, hrm₀, hm₀s,
              fun h => h.write_same hwv hrv hH hA hH'⟩
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The soft-slot fact across an environment write of a dead end.** -/
theorem Env.SoftPromC_m316A.envWrite_deadEnd_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (h : Env.SoftPromC_m316A D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hxs : ∀ u, EnvRead Ω π u → x.SoftSlotC_m210C → u.SoftSlotC_m210C) :
    Env.SoftPromC_m316A D L Φ Ω' :=
  h.envWrite_m316A hw fun _ _ hl hwr _ _ _ _ => by
    obtain ⟨u, hr⟩ := Write.read_source_tuD hwr
    exact Value.SPBackT_m316A.deadEnd hwr hr hxS hxM (hxs u (.base hl hr))

/-- **The soft-slot fact across the write of a node no folded spine step leaves** (the twin of
    `Env.TrackedCrossPromise.envWrite_kill_m55A`). -/
theorem Env.SoftPromC_m316A.envWrite_kill_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (h : Env.SoftPromC_m316A D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hS : ∀ e, ¬ x.FoldedSpineAlong [e])
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hxs : ∀ u, EnvRead Ω π u → x.SoftSlotC_m210C → u.SoftSlotC_m210C) :
    Env.SoftPromC_m316A D L Φ Ω' :=
  h.envWrite_deadEnd_m316A hw (Value.noSpine_tuD fun e _ _ => hS e) hxM hxs

/-- **The soft-slot fact across a same-shape rewrite at an environment path.** -/
theorem Env.SoftPromC_m316A.envWrite_same_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {n x : Value} (h : Env.SoftPromC_m316A D L Φ Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hSC : x.SoftSlotC_m210C → n.SoftSlotC_m210C) :
    Env.SoftPromC_m316A D L Φ Ω' :=
  h.envWrite_m316A hw fun root _ hl hwr _ _ _ _ => by
    cases hr with
    | base hl' hrd =>
        rw [hl] at hl'
        cases hl'
        exact Value.SPBackT_m316A.same hwr hrd hH hA hH' hA' hmb hSC

/-- **The soft-slot fact across a same-shape rewrite of an inert node** (the twin of
    `Env.TrackedCrossPromise.envWrite_inert_m55A`). -/
theorem Env.SoftPromC_m316A.envWrite_inert_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {n x : Value} (h : Env.SoftPromC_m316A D L Φ Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = n.childAt e)
    (hs : ∀ e, n.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e]) (hn : n.InertTuD)
    (hx : x.InertTuD) (hSC : x.SoftSlotC_m210C → n.SoftSlotC_m210C)
    (hhold : x.HoldsLiveRes ↔ n.HoldsLiveRes := by exact Iff.rfl) :
    Env.SoftPromC_m316A D L Φ Ω' := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, -, n₉, n₁₀⟩ := hn
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, -, x₉, x₁₀⟩ := hx
  exact h.envWrite_same_m316A hr hw
    (Value.WalkHeadEqTuD.of_not_tuD hc (fun e he => (hs e).mp he) n₁ n₂ n₃ n₄ n₅ n₉ x₉ hhold.mp n₁₀)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => n₅ T k false (some (αs, θ₀))) n₆ n₇)
    (Value.WalkHeadEqTuD.of_not_tuD (fun e => (hc e).symm) (fun e he => (hs e).mpr he)
      x₁ x₂ x₃ x₄ x₅ x₉ n₉ hhold.mpr x₁₀)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => x₅ T k false (some (αs, θ₀))) x₆ x₇)
    (fun _ _ _ _ _ _ he => absurd he (x₃ _ _ _ _ _ _)) hSC

/-! ### Pull-backs across the arrivals of a give-back -/

/-- The content of a borrow read at `S`, read at `Y`. -/
theorem Read.content_m316A {root w n : Value} {S Y : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} (hr : Read root (S ++ .deref :: Y) n)
    (hm : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : Read w Y n := by
  obtain ⟨d, hd, hdY⟩ := Read.split hr
  obtain rfl := Read.det hd hm
  obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp hdY
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  exact hcY

/-- A mutable borrow arrived inside a value burying its borrows is not exposed. -/
theorem Value.MBBuried_m53A.notExposed_m316A {root out x : Value} {W Z : PathElems}
    (hns : x.MBBuried_m53A) (hw : Write root W x out) {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hZ : Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : ¬ out.ExposedMB D (W ++ Z) := by
  intro hx
  rcases hns Z ℓ α₀ α τ_p_0 τ_p w hZ with hsp | hi
  · exact hsp ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hx.1).2
  · exact hx.2.2 (Value.InArlArbContent.prefix_m316A hw.readback hi)

/-- **An arrived mutable borrow below a slot landed chain-free is not exposed** (G-SLOT at the
    root, `Value.LandedFreeD.arrival_tuD`; at a live reservation on the way through the former
    row `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A) until round m328B, now the slot premise `hsafe`, as
    `Env.TrackedCrossPromiseIn_m55A.slotWrite`). -/
theorem Env.arrFree_m316A {Ω : Env} {p : Nat} {W : PathElems} {x : Value}
    (hfree : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ p →
      Ω.bindings[p]? = some (.named xn, root) → root.LandedFreeD D W)
    (hsafe : Env.SlotSafeAt_m328B D Ω ⟨p, W⟩ x) :
    ∀ k xn root out, Call.Env.outOffset (k + 1) Ω ≤ p →
      Ω.bindings[p]? = some (.named xn, root) → Write root W x out →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (W ++ Z) := by
  intro k xn root out hk hget hwr Z ℓ α₀ α τ_p_0 τ_p w hZ hx
  obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
  have hbbW : root.FoldedSpineAlong W → ¬ root.InArlArbContent W → root.BelowBotD D W →
      out.BelowBotD D (W ++ Z) := by
    intro hsp hna hbb
    exact Value.BelowBotD.arrivalT_m328B (hsafe k xn root hk hget) hwr ⟨_, hZ⟩ hsp hna hbb
  rcases (hfree k xn root hk hget).arrival_tuD (X := Z) hwr hrn hbbW with h | h | h
  · exact h hx.1
  · exact hx.2.1 h
  · exact hx.2.2 h

/-- A dead lifetime that is hidden neither at the state nor in `E` is in no hiding chain read in
    `E` (the argument of `Env.TrackedCrossPromiseIn_m55A.slotWrite`). -/
theorem Value.noChain_m316A {Ω E : Env} {p : Nat} {root : Value} {a : Lifetime}
    (hl : Ω.lookup p = some root) (hah : a ∉ Ω.hidden) (haE : a ∉ E.hidden) (P : PathElems) :
    ¬ root.InsideFoldedHidingChainAlong E P a := by
  intro hP
  obtain ⟨Q, e, R, T, m, αs, τs, υs, ηs, ζ, φ, -, hrQ, hη⟩ := hP
  rcases hη with hη | ⟨η, -, hc⟩
  · exact hah (Env.mem_hidden_of_lookup hl a
      (hrQ.hidden_subset a (by simp [Value.hidden, hη])))
  · rw [Env.mem_chain] at hc
    cases hc with
    | single hs => exact haE (Env.mem_hidden_of_mem_anchors hs.1)
    | tail _ hs => exact haE (Env.mem_hidden_of_mem_anchors hs.1)

/-- **The slot fact at a landing subject slot**, from TCP-S (fixed-environment form): the slot, a
    landing subject of a lifetime untracked everywhere and hidden neither at the state nor in
    `E`, is chain-free promise-landed in the content of every tracked exposed borrow above it. -/
theorem Env.TrackedCrossPromiseIn_m55A.hslotSubj_m316A {L Φ : Nat → Finset Lifetime}
    {Ω E : Env} {π_l : Path} {n : Value} {a_s : Lifetime}
    (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E) (hr : EnvRead Ω π_l n)
    (hn : n.LandSubjectAt [] a_s) (haΦ : ∀ k, a_s ∉ Φ k) (hah : a_s ∉ Ω.hidden)
    (haE : a_s ∉ E.hidden) :
    ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
        root.ExposedMB D S → Value.PromiseLandedFree_m316A D w₀ τ_p Y := by
  intro k xn root hk hget S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx
  have hl : Ω.lookup π_l.pos = some root := by simp [Env.lookup, hget]
  have hrn : Read root π_l.projs n := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  rw [hY] at hrn
  exact (h.at_m316A hk hget hm htr hx
    (Value.LandSubjectAt.of_read_tuD (Read.content_m316A hrn hm) hn) (haΦ k)).toFree_m316A
    (Value.noChain_m316A hl hah haE _)

/-- **The slot fact at a soft slot**, from the soft-slot promise fact. -/
theorem Env.SoftPromC_m316A.hslotSoft_m316A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {π_l : Path} {n : Value} (h : Env.SoftPromC_m316A D L Φ Ω) (hr : EnvRead Ω π_l n)
    (hn : n.SoftSlotC_m210C) :
    ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
        root.ExposedMB D S → Value.PromiseLandedFree_m316A D w₀ τ_p Y := by
  intro k xn root hk hget S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx
  have hl : Ω.lookup π_l.pos = some root := by simp [Env.lookup, hget]
  have hrn : Read root π_l.projs n := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  rw [hY] at hrn
  exact h.at_m316A hk hget hm htr hx (Read.content_m316A hrn hm) hn

/-! ### The promise-slot premise of an arrival (round m333B) -/

/-- The promise-slot premise is vacuous for an arrival that is no top holder. -/
theorem Env.PromSafeAt_m333B.of_not_topHolds {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {π_l : Path} {x : Value} (hx : ¬ x.TopHolds_m328B) : Env.PromSafeAt_m333B D L Φ Ω π_l x :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT => absurd hT hx

/-- **The promise-slot premise at a give-back slot, from the carried fact**
    (`Env.DyingPromSafe_m333B`). -/
theorem Env.DyingPromSafe_m333B.at_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω : Env} {π_l : Path} {n x : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hr : EnvRead Ω π_l n) (hn : n.GbSlot_m328B G) : Env.PromSafeAt_m333B D L Φ Ω π_l x := by
  intro k xn root hk hget S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx _
  have hl : Ω.lookup π_l.pos = some root := by simp [Env.lookup, hget]
  have hrn : Read root π_l.projs n := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  rw [hY] at hrn
  exact h k π_l.pos xn root S ℓ α₀ α τ_p_0 τ_p w₀ Y n hk hget hm htr hx
    (Read.content_m316A hrn hm) hn

/-- **The promise-slot premise across a first write at a disjoint path** (round m333B; the twin of
    `Env.SlotSafeAt_m328B.envWrite_m328B`), at a non-link slot: a tracked exposed borrow above the
    slot after the write was one before (`Write.mutBorrow_back_m55A`,
    `Value.ExposedMB.write_back_nl_m292A`), its content changed at most away from the slot
    (`Value.PromSlotSafe_m333B.write_off_m333B`). -/
theorem Env.PromSafeAt_m333B.envWrite_m333B {L Φ : Nat → Finset Lifetime} {a Ω₁ : Env}
    {π_b π_l : Path} {x₁ x s : Value} (hw : EnvWrite a π_b x₁ Ω₁)
    (hdisj : Path.Disjoint π_b π_l) (h : Env.PromSafeAt_m333B D L Φ a π_l x)
    (hs : EnvRead a π_l s) (hsl : ¬ s.IsLink_m288I) : Env.PromSafeAt_m333B D L Φ Ω₁ π_l x := by
  have hoff := Call.EnvWrite.outOffset_eq hw
  intro k x' root hk hb S ℓ α₀ α τ_p_0 τ_p w₁ Y hY hm htr hx hT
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
        have hSl : S <+: π_l.projs := ⟨.deref :: Y, hY.symm⟩
        have hWS : ¬ π_b.projs <+: S := fun h' => hdisj.1 ⟨hp, h'.trans hSl⟩
        obtain ⟨w₀, hm₀, hk'⟩ := Write.mutBorrow_back_m55A hwr hru hm hWS
        have hx₀ := hx.write_back_nl_m292A hwr hru hWS ⟨_, hm₀, fun h => h.elim⟩
        have h₀ := h k x' root₀ hk (hp ▸ hget) S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm₀ htr hx₀ hT
        rcases hk' with ⟨-, rfl⟩ | ⟨Yb, hYb, hwv, hrv⟩
        · exact h₀
        · rw [hY] at hrs
          refine h₀.write_off_m333B hwv hrv (fun h' => hdisj.1 ⟨hp, ?_⟩)
            (Read.content_m316A hrs hm₀) hsl
          rw [hYb, hY]
          exact List.prefix_append_right_inj (S ++ [.deref]) |>.mpr h' |> fun h'' => by
            simpa [List.append_assoc] using h''
      · rw [List.getElem?_set_ne hp] at hb
        exact h k x' root hk hb S ℓ α₀ α τ_p_0 τ_p w₁ Y hY hm htr hx hT

/-- **The soft slots pull back across an arrival** (a write of `x` at `W`): a slot inside `x`
    below the content of a tracked exposed borrow above `W` inherits the chain-free landing of the
    slot `W` there (`hslot`; or lies in activated content of `x`), an arrived borrow is not exposed
    (`harr`), the others are kept. -/
theorem Value.SPBackT_m316A.arrive {L Φ : Nat → Finset Lifetime} {k : Nat}
    {root out x n : Value} {W : PathElems}
    (hw : Write root W x out) (hr : Read root W n)
    (hslot : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ : Value) (Y : PathElems), W = S ++ .deref :: Y →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
      root.ExposedMB D S →
      Value.PromiseLandedFree_m316A D w₀ τ_p Y ∨
        ∀ Z m, Read x Z m → m.SoftSlotC_m210C → x.InArlArbContent Z)
    (hprom : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ : Value) (Y : PathElems), W = S ++ .deref :: Y →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
      root.ExposedMB D S → x.TopHolds_m328B → Value.PromSlotSafe_m333B D w₀ τ_p Y)
    (harr : ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (W ++ Z)) :
    Value.SPBackT_m316A D L Φ k root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X m hm htr hx hrX hms
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨Z, rfl⟩ := hWS
    obtain ⟨m', hm₁, hm₂⟩ := Read.split hm
    obtain rfl := Read.det hm₁ hw.readback
    exact harr Z ℓ α₀ α τ_p_0 τ_p w hm₂ hx
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_nl_m292A hw hr hWS ⟨_, hm₀, fun h => h.elim⟩
    rcases hk with ⟨-, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, m, hm₀, htr, hx₀, hrX, hms, id⟩
    · by_cases hYX : Y <+: X
      · obtain ⟨Z, rfl⟩ := hYX
        obtain ⟨y, hy, hyZ⟩ := Read.split hrX
        obtain rfl := Read.det hy hwv.readback
        rcases hslot S ℓ α₀ α τ_p_0 τ_p w₀ Y rfl hm₀ htr hx₀ with hP | hA
        · exact .inl (hP.slotS_m333B (hprom S ℓ α₀ α τ_p_0 τ_p w₀ Y rfl hm₀ htr hx₀) hwv hrv
            ⟨m, hyZ⟩)
        · exact .inl (.inr (.inr (.inr
            (Value.InArlArbContent.prefix_m316A hwv.readback (hA Z m hyZ hms)))))
      · have hr₀ := Write.softSlot_back_m316A hwv hrv hrX hms hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, m, hm₀, htr, hx₀, hr₀, hms,
          fun h => h.write_in hwv hrv hYX ⟨m, hr₀, hms.not_link_m292A⟩⟩

/-- **The promise subjects pull back across an arrival** (tracking-aware; the twin of
    `Value.TCPBack_m55A.slot` with the slot's chain-free landing given by `hslot` instead of the
    slot as a subject). -/
theorem Value.TCPBackT_m316A.arrive {L Φ : Nat → Finset Lifetime} {k : Nat} {E : Env}
    {root out x n : Value} {W : PathElems}
    (hw : Write root W x out) (hr : Read root W n)
    (hslot : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ : Value) (Y : PathElems), W = S ++ .deref :: Y →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
      root.ExposedMB D S →
      Value.PromiseLandedFree_m316A D w₀ τ_p Y ∨
        ∀ Z y a, Read x Z y → y.LandSubjectAt [] a → x.InArlArbContent Z)
    (hprom : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ : Value) (Y : PathElems), W = S ++ .deref :: Y →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
      root.ExposedMB D S → x.TopHolds_m328B → Value.PromSlotSafe_m333B D w₀ τ_p Y)
    (harr : ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (W ++ Z)) :
    Value.TCPBackT_m316A D L Φ k E E root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm htr hx hl ha
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨Z, rfl⟩ := hWS
    obtain ⟨m', hm₁, hm₂⟩ := Read.split hm
    obtain rfl := Read.det hm₁ hw.readback
    exact harr Z ℓ α₀ α τ_p_0 τ_p w hm₂ hx
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_nl_m292A hw hr hWS ⟨_, hm₀, fun h => h.elim⟩
    rcases hk with ⟨hSW, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, htr, hx₀, hl, ha,
        fun h => h.write_out_m55A hw (PathElems.not_prefix_content_m55A hWS hSW)
          (fun _ _ hc => hc)⟩
    · by_cases hYX : Y <+: X
      · obtain ⟨Z, rfl⟩ := hYX
        obtain ⟨y₁, hy₁, hy₁s⟩ := Value.LandSubjectAt.split_tuD hl
        obtain ⟨y, hy, hyZ⟩ := Read.split hy₁
        obtain rfl := Read.det hy hwv.readback
        rcases hslot S ℓ α₀ α τ_p_0 τ_p w₀ Y rfl hm₀ htr hx₀ with hP | hA
        · exact .inl (hP.slotS_m333B (hprom S ℓ α₀ α τ_p_0 τ_p w₀ Y rfl hm₀ htr hx₀) hwv hrv
            ⟨y₁, hyZ⟩).toLanded
        · exact .inl (.inr (.inr (.inr (.inl
            (Value.InArlArbContent.prefix_m316A hwv.readback (hA Z y₁ a hyZ hy₁s))))))
      · have hl₀ : w₀.LandSubjectAt X a := hl.write_tuD (Write.reverse_tuD hwv hrv) hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, htr, hx₀, hl₀, ha,
          fun h => h.write_in_m55A hw hwv hrv hYX hl₀.nonLink_m292A (fun _ _ hc => hc)⟩

/-- **TCP-S (fixed-environment form) across an arrival** (environment form of
    `Value.TCPBackT_m316A.arrive`). -/
theorem Env.TrackedCrossPromiseIn_m55A.arrive_m316A {L Φ : Nat → Finset Lifetime}
    {Ω Ω' E : Env} {π_l : Path} {x n : Value}
    (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E) (hw : EnvWrite Ω π_l x Ω')
    (hr : EnvRead Ω π_l n)
    (hslot : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
        root.ExposedMB D S →
        Value.PromiseLandedFree_m316A D w₀ τ_p Y ∨
          ∀ Z y a, Read x Z y → y.LandSubjectAt [] a → x.InArlArbContent Z)
    (hprom : Env.PromSafeAt_m333B D L Φ Ω π_l x)
    (harr : ∀ k xn root out, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) → Write root π_l.projs x out →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (π_l.projs ++ Z)) :
    Env.TrackedCrossPromiseIn_m55A D L Φ Ω' E := by
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      have hrn : Read root₀ W n := by
        cases hr with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      refine h.updateT_m316A hget (fun k hk xn hbx => ?_) fun _ _ hc => hc
      subst hbx
      exact Value.TCPBackT_m316A.arrive hwr hrn (hslot k xn root₀ hk hget)
        (hprom k xn root₀ hk hget) (harr k xn root₀ out hk hget hwr)

/-- **The soft-slot fact across an arrival** (environment form of `Value.SPBackT_m316A.arrive`). -/
theorem Env.SoftPromC_m316A.arrive_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x n : Value}
    (h : Env.SoftPromC_m316A D L Φ Ω) (hw : EnvWrite Ω π_l x Ω') (hr : EnvRead Ω π_l n)
    (hslot : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
        root.ExposedMB D S →
        Value.PromiseLandedFree_m316A D w₀ τ_p Y ∨
          ∀ Z m, Read x Z m → m.SoftSlotC_m210C → x.InArlArbContent Z)
    (hprom : Env.PromSafeAt_m333B D L Φ Ω π_l x)
    (harr : ∀ k xn root out, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) → Write root π_l.projs x out →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (π_l.projs ++ Z)) :
    Env.SoftPromC_m316A D L Φ Ω' := by
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      have hrn : Read root₀ W n := by
        cases hr with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      refine h.update_m316A hget fun k hk xn hbx => ?_
      subst hbx
      exact Value.SPBackT_m316A.arrive hwr hrn (hslot k xn root₀ hk hget)
        (hprom k xn root₀ hk hget) (harr k xn root₀ out hk hget hwr)

/-- **The promise subjects pull back across the write of a leaf at a subject of the same
    lifetime** (ReorgEnd-CyclicReservedBorrow's loan write: a cyclic reserved loan of `β₀` becomes
    a mutable loan of `β₀`): a subject at the written node is the replaced subject at the same
    path, whose landing carries over (the walks by `Value.PromiseLandedFree_m316A.slotNH`, the
    hiding chain by `write_at_m1w3`); the others are kept. -/
theorem Value.TCPBack_m55A.leafSubj_m316A {N : Lifetime → Prop} {E : Env}
    {root out x n : Value} {W : PathElems} (hw : Write root W x out) (hr : Read root W n)
    (hxL : ∀ e, x.childAt e = none) (hxH : ¬ x.HoldsLiveRes)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a) :
    Value.TCPBack_m55A D N E E root out := by
  have hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y) := fun e Y hs => by
    obtain ⟨-, c, hc, -⟩ := Value.foldedSpineAlong_cons_iff.mp hs
    rw [hxL e] at hc
    cases hc
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨T, rfl⟩ := hWS
    cases T with
    | nil =>
        rw [List.append_nil] at hm
        exact hxM _ _ _ _ _ _ (Read.det hw.readback hm)
    | cons e Y =>
        exact hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hx.1).2)
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_m55A hw hr hWS fun h => absurd h hxH
    rcases hk with ⟨hSW, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx₀, hl, .inl rfl,
        fun h => h.write_out_m55A hw (PathElems.not_prefix_content_m55A hWS hSW)
          (fun _ _ hc => hc)⟩
    · by_cases hYX : Y <+: X
      · obtain ⟨T, rfl⟩ := hYX
        cases T with
        | nil =>
            rw [List.append_nil] at hl
            obtain ⟨y, hy, hys⟩ := Value.LandSubjectAt.split_tuD hl
            obtain rfl := Read.det hy hwv.readback
            refine .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, Y, a, hm₀, .inl rfl, hx₀,
              Value.LandSubjectAt.of_read_tuD hrv (hsub a hys), .inl rfl, fun h => ?_⟩
            rw [List.append_nil]
            rcases h with h | h | h | h | hc
            · have h' : Value.PromiseLandedFree_m316A D w τ_p (Y ++ []) :=
                Value.PromiseLandedFree_m316A.slotNH (.inl h) hwv hrv ⟨y, .base rfl rfl⟩ hxH
                  (hxL _)
              rw [List.append_nil] at h'
              exact h'.toLanded
            · have h' : Value.PromiseLandedFree_m316A D w τ_p (Y ++ []) :=
                Value.PromiseLandedFree_m316A.slotNH (.inr (.inl h)) hwv hrv ⟨y, .base rfl rfl⟩
                  hxH (hxL _)
              rw [List.append_nil] at h'
              exact h'.toLanded
            · have h' : Value.PromiseLandedFree_m316A D w τ_p (Y ++ []) :=
                Value.PromiseLandedFree_m316A.slotNH (.inr (.inr (.inl h))) hwv hrv
                  ⟨y, .base rfl rfl⟩ hxH (hxL _)
              rw [List.append_nil] at h'
              exact h'.toLanded
            · have h' : Value.PromiseLandedFree_m316A D w τ_p (Y ++ []) :=
                Value.PromiseLandedFree_m316A.slotNH (.inr (.inr (.inr h))) hwv hrv
                  ⟨y, .base rfl rfl⟩ hxH (hxL _)
              rw [List.append_nil] at h'
              exact h'.toLanded
            · exact .inr (.inr (.inr (.inr (hc.write_at_m1w3 hw))))
        | cons e T =>
            exfalso
            obtain ⟨y, hy, -⟩ := Value.LandSubjectAt.split_tuD hl
            obtain ⟨y', hy', hyT⟩ := Read.split hy
            obtain rfl := Read.det hy' hwv.readback
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hyT
            rw [hxL e] at hc
            cases hc
      · have hl₀ : w₀.LandSubjectAt X a := hl.write_tuD (Write.reverse_tuD hwv hrv) hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx₀, hl₀, .inl rfl,
          fun h => h.write_in_m55A hw hwv hrv hYX hl₀.nonLink_m292A (fun _ _ hc => hc)⟩

end BorrowCheck.LLBCA

end
