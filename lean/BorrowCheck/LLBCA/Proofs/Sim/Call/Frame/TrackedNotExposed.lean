module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DResidue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenUnprotBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActTUDef118
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# P3-N: a tracked outer borrow is not exposed (round m159D, plan round N1 of `bc3-wC-m156.md`)

`Env.TrackedUncrossableX D L Φ Ω` (P3-X) asks every tracked mutable borrow of a named binding of
the frames below the current one not to be wrap-crossable when it is exposed. Every truth argument
given for P3-X proves the stronger **P3-N** (`Env.TrackedUnexposed`): a tracked outer borrow is
not exposed (`Value.ExposedMB`) at all. P3-N gives P3-X (`Env.TrackedUnexposed.toX`), and its
transports are the exposure pull-backs alone: the crossability half of each P3-X transport is not
needed (in particular the row `Env.P3DTransportOpen.p3xSlotCross_m50B` is not used by the slot
write twin `Env.TrackedUnexposed.slotWrite`). **P3-NL** (`Env.TrackedUnexposedL`) is P3-N at the
current context's live set with the gate `Φ k ⊆ Ξ.frozen`.

Contents (additive; no consumer is switched in this round):
* the definitions, `toX`, and the family combinators (`mono`, `tracked_mono`, `union`,
  `of_outFrames_eq`, `outFrames`, `of_outFrames`, `callBodyReturn`, `callEntry`,
  `depth0_avoids`, `callEntry_ofLive`, `entry_ofLive`, `liftFrozen_ofLive`);
* the binding-wise combinators `of_pointwise`, `update` (pull-back of (tracked, exposed));
* the write twins: same-children rewrite, leaf, `⊥` insertion, and the lifetime-agnostic
  transports for arrivals and in-place reserved changes (`slotWrite`, `selfWrite`, `giveBack`);
* the substitution twins (`substLifetimes`, `substLifetimes_fix`, `collapse`, `insert_fresh`,
  `substLifetimes_live`, `collapse_live`, `collapse_ofLive`);
* `Value.actCrossed_notExposed_m156C` (P3 is silent on borrows in activated content);
* **the reveal lemma**: a mutable borrow of a named binding whose initial lifetime or view is
  hidden by an unanchored fold of another binding is not on a folded spine — the initial-lifetime
  half (`Env.SimInvariant.revealed_notOnSpine_m156C`, m156C) and the view half
  (`Env.SimInvariant.revealedView_notOnSpine_m159D`: the anchor chain of the borrow's initial
  lifetime is linear, its bottom is the view, so the initial lifetime is hidden and unprotected
  and `hidden_pinned` 2 blocks it);
* the unfold transport `Env.TrackedUnexposed.reveal_m159D`: P3-N at `Γ.live` before a reveal
  gives P3-N at `(Γ.extend γs []).live` after the normalization, policy P and the plain unfold.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The definitions -/

/-- Proof-only (round m159D; m156C's `Env.TrackedUnexposed_m156C`): **P3-N** —
    `Env.TrackedUncrossableX` with the conclusion "not wrap-crossable" dropped: a tracked mutable
    borrow of a named binding of the frames below the current one is not exposed. -/
def Env.TrackedUnexposed (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.ExposedMB D π.projs

/-- Proof-only (round m159D): **P3-NL** — P3-N at the live set of the current context `Ξ`, with
    the gate `Φ k ⊆ Ξ.frozen`. -/
def Env.TrackedUnexposedL (D : BC.DeclCtx) (Ξ : BC.LftCtx) (Φ : Nat → Finset Lifetime)
    (Ω : Env) : Prop :=
  (∀ k, Φ k ⊆ Ξ.frozen) ∧ Env.TrackedUnexposed D (fun _ => Ξ.live) Φ Ω

/-- P3-N gives P3-X. -/
theorem Env.TrackedUnexposed.toX {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω :=
  fun k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx _ =>
    h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx

/-- P3-NL gives P3-X at the live family. -/
theorem Env.TrackedUnexposedL.toX {Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUnexposedL D Ξ Φ Ω) :
    Env.TrackedUncrossableX D (fun _ => Ξ.live) Φ Ω :=
  h.2.toX

/-! ### Family transports -/

/-- P3-N for a family with fewer tracked lifetimes. -/
theorem Env.TrackedUnexposed.tracked_mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUnexposed D L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUnexposed D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ?_
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · exact .inl (hm k α₀ hl₀ hn)
  · exact .inr ⟨a, ha, hm k a hla hn⟩

/-- P3-N for a smaller family. -/
theorem Env.TrackedUnexposed.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUnexposed D L Φ Ω) (hl : ∀ k, L' k ⊆ L k) (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.TrackedUnexposed D L' Φ' Ω :=
  h.tracked_mono fun k _ ha hn => ⟨hl k ha, fun hm => hn (hΦ k hm)⟩

/-- P3-NL for a context with fewer live and more frozen lifetimes (a fold, a forget, an End). -/
theorem Env.TrackedUnexposedL.mono {Ξ Ξ' : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUnexposedL D Ξ Φ Ω) (hl : Ξ'.live ⊆ Ξ.live) (hf : Ξ.frozen ⊆ Ξ'.frozen) :
    Env.TrackedUnexposedL D Ξ' Φ Ω :=
  ⟨fun k => (h.1 k).trans hf, h.2.mono (fun _ => hl) fun _ => subset_rfl⟩

/-- P3-N for a family tracking nothing. -/
theorem Env.TrackedUnexposed.of_untracked {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedUnexposed D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  rcases htr with ⟨hl, hn⟩ | ⟨a, -, hl, hn⟩
  · exact absurd (h k α₀ hl) hn
  · exact absurd (h k a hl) hn

/-- **P3-N for the union of two families.** -/
theorem Env.TrackedUnexposed.union {L₁ L₂ Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₁ : Env.TrackedUnexposed D L₁ Φ Ω) (h₂ : Env.TrackedUnexposed D L₂ Φ Ω) :
    Env.TrackedUnexposed D (fun k => L₁ k ∪ L₂ k) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · rcases Finset.mem_union.mp hl₀ with h | h
    · exact h₁ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inl ⟨h, hn⟩)
    · exact h₂ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inl ⟨h, hn⟩)
  · rcases Finset.mem_union.mp hla with h | h
    · exact h₁ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inr ⟨a, ha, h, hn⟩)
    · exact h₂ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inr ⟨a, ha, h, hn⟩)

/-- P3-N depends only on the frames below the current one. -/
theorem Env.TrackedUnexposed.of_outFrames_eq {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedUnexposed D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedUnexposed D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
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
        x root ℓ α₀ α τ_p_0 τ_p w hge₀ hb₀.symm hr htr
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
        (by rw [Function.iterate_succ_apply]; exact ho)
        (by rw [Function.iterate_succ_apply]; exact hb) hr htr

/-- P3-N of the outer frames. -/
theorem Env.TrackedUnexposed.outFrames {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
    (by rw [Function.iterate_succ_apply]; exact hout)
    (by rw [Function.iterate_succ_apply]; exact hb) hr htr

/-- P3-N from depth 0 and the outer frames' P3-N. -/
theorem Env.TrackedUnexposed.of_outFrames {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∈ L 0 ∧ α₀ ∉ Φ 0) ∨ ∃ a, α = some a ∧ a ∈ L 0 ∧ a ∉ Φ 0) →
      ¬ root.ExposedMB D π.projs)
    (h : Env.TrackedUnexposed D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames) :
    Env.TrackedUnexposed D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  cases k with
  | zero => exact h₀ π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  | succ k =>
      rw [Function.iterate_succ_apply] at hout hb
      exact h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr

/-- P3-N across the return of a call body. -/
theorem Env.TrackedUnexposed.callBodyReturn {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω_b₀ Ω'' : Env} (hbody : Env.TrackedUnexposed D L_b Φ_b Ω_b₀)
    (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k) :
    Env.TrackedUnexposed D L Φ Ω'' :=
  (hbody.outFrames.of_outFrames_eq hfin).tracked_mono fun k a ha hn =>
    ⟨hshift k ha, fun hb => hn ((hshiftΦ k a ha).mp hb)⟩

/-- P3-N at the entry of a call body, from depth 1 on (depth 0 is the premise `h₀`). -/
theorem Env.TrackedUnexposed.callEntry {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e : Env} (hcaller : Env.TrackedUnexposed D L Φ Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω_e.OutsideCurFrame π → Ω_e.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∈ L_b 0 ∧ α₀ ∉ Φ_b 0) ∨ ∃ a, α = some a ∧ a ∈ L_b 0 ∧ a ∉ Φ_b 0) →
      ¬ root.ExposedMB D π.projs) :
    Env.TrackedUnexposed D L_b Φ_b Ω_e := by
  refine Env.TrackedUnexposed.of_outFrames h₀ ?_
  rw [he_out]
  exact (hcaller.of_outFrames_eq hargs_out).tracked_mono fun k a ha hn => hentry k a ha hn

/-- **P3-N at depth `0` of a call body's entry**: as in
    `Env.TrackedUncrossable.depth0_avoids_m39w3`, no borrow is tracked at all (port of m156C's
    `Env.TrackedUnexposed_m156C.depth0_avoids`). -/
theorem Env.TrackedUnexposed.depth0_avoids {L₀ : Finset Lifetime}
    {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ a ∈ L₀, a ∉ Φ 0 → Ω.outFrames.AvoidsHard a ∧ Ω.outFrames.AvoidsViewB a) :
    Env.TrackedUnexposed D (fun k => if k = 0 then L₀ else ∅) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  cases k with
  | succ k =>
      simp only [Nat.add_one_ne_zero, if_false, Finset.notMem_empty, false_and, and_false,
        exists_false, or_false] at htr
  | zero =>
      simp only [if_true, Function.iterate_zero, id] at htr hout hb
      rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
      have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
        rw [Env.outFrames_bindings]
        exact List.mem_of_getElem? hb
      rcases htr with ⟨hl, hn⟩ | ⟨a, rfl, hl, hn⟩
      · exact absurd rfl (((h α₀ hl hn).1 _ hmem π.projs _ hr).2 ℓ α τ_p_0 τ_p w)
      · exact absurd rfl ((h a hl hn).2 _ hmem π.projs _ hr ℓ α₀ τ_p_0 τ_p w)

/-- `p3LiftFrozen` from P3-NL's live family (`mono`; twin of m156C's
    `Env.TrackedUncrossableX.liftFrozen_ofLive_m156C`). -/
theorem Env.TrackedUnexposed.liftFrozen_ofLive {Γ Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {E : Env} {Φ : Nat → Finset Lifetime}
    (hP3 : Env.TrackedUnexposed D (fun _ => (Call.liftContext Γ Ξ σ).live) Φ E) :
    Env.TrackedUnexposed D (fun _ => (Call.liftContext Γ Ξ σ).frozen) Φ E :=
  hP3.mono (fun _ _ ha => (Call.liftContext Γ Ξ σ).frozenLive ha) fun _ => subset_rfl

/-- `p3CallEntry` and the deeper piece of the entry family together, from P3-N at the caller's
    live set (twin of m156C's `Env.TrackedUncrossableX.callEntry_ofLive_m156C`). -/
theorem Env.TrackedUnexposed.callEntry_ofLive {Γ Γ₀ : BC.LftCtx} {Ω Ω_args Ω_e : Env}
    {Φ Φ_b : Nat → Finset Lifetime}
    (hX : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) (hΦ : ∀ k, Φ k ⊆ Γ.frozen)
    (hΦ_bs : ∀ k, Φ_b (k + 1) = Φ k ∩ Γ.frozen ∪ Γ₀.frozen)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args) :
    Env.TrackedUnexposed D (fun k => if k = 0 then ∅ else Γ.live) Φ_b Ω_e :=
  Env.TrackedUnexposed.callEntry hX hargs_out he_out
    (fun k a ha hn => by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] at ha
      refine ⟨ha, fun hk => hn ?_⟩
      rw [hΦ_bs]
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, hΦ k hk⟩))
    fun _ _ _ _ _ _ _ _ _ _ _ _ htr => by
      rcases htr with ⟨h, -⟩ | ⟨_, -, h, -⟩
      · simp at h
      · simp at h

/-- **The whole entry family from P3-N at the caller's live set and the depth-0 piece** (twin of
    m156C's `Env.TrackedUncrossableX.entry_ofLive_m156C`). -/
theorem Env.TrackedUnexposed.entry_ofLive {Γ Γ₀ : BC.LftCtx} {Ω Ω_args Ω_e : Env}
    {Φ Φ_b : Nat → Finset Lifetime}
    (hX : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) (hΦ : ∀ k, Φ k ⊆ Γ.frozen)
    (hΦ_bs : ∀ k, Φ_b (k + 1) = Φ k ∩ Γ.frozen ∪ Γ₀.frozen)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (h₀ : Env.TrackedUnexposed D (fun k => if k = 0 then Γ.live else ∅) Φ_b Ω_e) :
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ_b Ω_e :=
  ((Env.TrackedUnexposed.callEntry_ofLive hX hΦ hΦ_bs hargs_out he_out).union h₀).mono
    (fun k a ha => by
      by_cases hk : k = 0
      · simp only [hk, if_true]
        exact Finset.mem_union_right _ ha
      · simp only [hk, if_false]
        exact Finset.mem_union_left _ ha) fun _ => subset_rfl

/-! ### The binding-wise combinators -/

/-- **P3-N across a step keeping the frame offsets**: every exposed borrow of a named binding of
    the target outside the current frame at depth `k`, tracked there for `(L', Φ')`, pulls back to
    an exposed borrow of the same binding of the source, tracked at depth `k` for `(L, Φ)`. -/
theorem Env.TrackedUnexposed.of_pointwise {L Φ L' Φ' : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUnexposed D L Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hback : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L' Φ' k α₀ α → v'.ExposedMB D S →
        ∃ (v : Value) (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Ty) (w₀ : Value), Ω.bindings[j]? = some (.named x, v) ∧
          Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀' α' ∧
          v.ExposedMB D S₀) :
    Env.TrackedUnexposed D L' Φ' Ω' := by
  intro d π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨v, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hb₀, hr₀, htr₀, hx₀⟩ :=
    hback d _ x root hj hb π.projs ℓ α₀ α τ_p_0 τ_p w hr htr hx
  refine h d ⟨π.pos, S₀⟩ x v ℓ' α₀' α' τ₁ τ₂ w₀
    (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hx₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hb₀

/-- **P3-N across the update of one binding**, from a pull-back at that binding (`hback`). -/
theorem Env.TrackedUnexposed.update {L Φ : Nat → Finset Lifetime} {Ω : Env} {p : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.TrackedUnexposed D L Φ Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ (k : Nat) (x : String), b = .named x →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L Φ k α₀ α → out.ExposedMB D S →
        ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Ty) (w₀ : Value), Read root S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧
          Env.TrackedAtD L Φ k α₀' α' ∧ root.ExposedMB D S₀) :
    Env.TrackedUnexposed D L Φ (Ω.update p out) := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hoff := Call.EnvWrite.outOffset_eq
    (EnvWrite.base (π := ⟨p, []⟩) hl (.base rfl rfl) rfl : EnvWrite Ω ⟨p, []⟩ out (Ω.update p out))
  refine h.of_pointwise hoff fun k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hx => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hj : j = p
  · subst hj
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, h₁, h₂, h₃⟩ :=
      hback k x rfl S ℓ α₀ α τ_p_0 τ_p w hr htr hx
    exact ⟨root, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hget, h₁, h₂, h₃⟩
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w, hb, hr, htr, hx⟩

/-! ### Write twins -/

/-- **P3-N across a same-children node rewrite** (twin of
    `Env.TrackedUncrossableX.envWrite_sameH_m23` without its crossability premises `hB`, `hK`):
    the borrow's head reads back (`Write.mutBorrow_read_back_same`) and its exposure pulls back
    (`Value.ExposedMB.write_back_same_m23`). -/
theorem Env.TrackedUnexposed.envWrite_same {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {u x : Value} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    (hview : ∀ (k : Nat) (ℓ : LoanId) (α₀ : Lifetime) (α α₁ : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w → (∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) :
    Env.TrackedUnexposed D L Φ Ω' := by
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
  refine hP3.update hget fun k x' _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx => ?_
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr hc hM hrr
  refine ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, ?_, hx.write_back_same_m23 hrd hwr hS hH hA⟩
  rcases hα with rfl | rfl
  · exact htr
  · rcases htr with h₀ | ⟨a, ha, hla, hn⟩
    · exact .inl h₀
    · have hux : x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := Read.det hwr.readback hrr
      obtain ⟨α₂, hu⟩ := hM _ _ _ _ _ _ hux
      have h₂ : Value.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w₀ = u := Read.det hr₀ hrd
      rw [hu] at h₂
      simp only [Value.mutBorrow.injEq] at h₂
      obtain ⟨-, -, rfl, -, -, rfl⟩ := h₂
      exact hview k ℓ α₀ α α₁ τ_p_0 τ_p w₀ hux hu ⟨a, ha, hla, hn⟩

/-- **P3-N across a leaf write** (twin of `Env.TrackedUncrossableX.envWrite_leaf_m23`): an exposed
    borrow is never below the leaf (`Value.ExposedMB.not_below_leaf_m23`), so its head reads back
    (`Write.mutBorrow_back_m55A`) and its exposure pulls back off the written path. -/
theorem Env.TrackedUnexposed.envWrite_leaf {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨u, -, hru, -, -⟩ := Write.split (show Write root₀ (W ++ []) x out by simpa using hwr)
  refine hP3.update hget fun k x' _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx => ?_
  have hWS := hx.not_below_leaf_m23 hwr hxS hxM hrr
  obtain ⟨w₀, hr₀, -⟩ := Write.mutBorrow_back_m55A hwr hru hrr hWS
  exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hr₀, htr, hx.write_back_m23 hwr hru hWS⟩

/-- P3-N across a `⊥` insertion. -/
theorem Env.TrackedUnexposed.envWrite_bot {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {c : Value} {τ_b : BC.Ty} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') : Env.TrackedUnexposed D L Φ Ω' :=
  hP3.envWrite_leaf hw (fun e Y h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N across the write of a given-back value at a slot landed chain-free** (`hslot`; twin of
    `Env.TrackedUncrossableX.slotWrite_m50B`): an arrived borrow is landed chain-free
    (`Value.LandedFreeD.arrival_tuD`, with the residue `Env.P3DTransportOpen.outerSlotRobust` at
    a live reservation, as in the P3-X twin), so not exposed; a borrow outside the arrived value
    keeps its head (`Write.mutBorrow_back_m55A`) and its exposure pulls back
    (`Value.ExposedMB.write_back_m23`). No crossing is involved: the row
    `Env.P3DTransportOpen.p3xSlotCross_m50B` of the P3-X twin is not used. -/
theorem Env.TrackedUnexposed.slotWrite {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x : Value} (h : Env.TrackedUnexposed D L Φ Ω) (hw : EnvWrite Ω π_l x Ω')
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs) :
    Env.TrackedUnexposed D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
  refine h.of_pointwise hoff fun k j x' v' hj hb S ℓ α₀ α τ_p_0 τ_p w' hr htr hx => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hjp : j = p
  · subst hjp
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hfree := hslot k x' root₀ hj hget
    by_cases hWS : W <+: S
    · exfalso
      obtain ⟨X, rfl⟩ := hWS
      obtain ⟨m, hm, hmX⟩ := Read.split hr
      obtain rfl := Read.det hm hwr.readback
      have hbb : root₀.FoldedSpineAlong W → ¬ root₀.InArlArbContent W → root₀.BelowBotD D W →
          out.BelowBotD D (W ++ X) := fun hsp hna hbb₀ => by
        have hend : ∀ y', Read m X y' → y'.childAt .ifThenElse = none := fun y' hy' => by
          obtain rfl := Read.det hy' hmX
          rfl
        by_cases hnl : ∀ Z z, Z <+: X → Read m Z z → z.HoldsLiveRes →
            ∃ Z' z', Z' <+: Z ∧ Z' ≠ Z ∧ Read m Z' z' ∧ z'.childAt .ifThenElse = none
        · exact hbb₀.write_slot_tuD hwr ⟨_, hmX⟩ hend hnl
        · push Not at hnl
          exact Env.P3DTransportOpen.residue_TODO (.outerSlotRobust
            (le_trans (Env.curFrame_length_le_outOffset_tuD _ k) hj) hget hbb₀ hsp hna hwr ⟨_, hmX⟩
            hnl)
      rcases hfree.arrival_tuD hwr hrn hbb with hns | hbd | harl
      · exact hns hx.1
      · exact hx.2.1 hbd
      · exact hx.2.2 harl
    · obtain ⟨w₀, hr₀, -⟩ := Write.mutBorrow_back_m55A hwr hrn hr hWS
      exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx.write_back_m23 hwr hrn hWS⟩
  · rw [List.getElem?_set_ne (Ne.symm hjp)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w', hb, hr, htr, hx⟩

/-- **P3-N across a write of a node whose borrows are buried** (twin of
    `Env.TrackedUncrossableX.selfWrite_m53A`, without its premise on box/borrow paths, which only
    the crossing used): an arrived borrow is off the written node's folded spines or in its
    activated content, so not exposed; a borrow outside the written value keeps its head and its
    exposure pulls back. -/
theorem Env.TrackedUnexposed.selfWrite {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x : Value} (h : Env.TrackedUnexposed D L Φ Ω) (hw : EnvWrite Ω π_l x Ω')
    (hns : x.MBBuried_m53A) : Env.TrackedUnexposed D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
  refine h.of_pointwise hoff fun k j x' v' _ hb S ℓ α₀ α τ_p_0 τ_p w' hr htr hx => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hjp : j = p
  · subst hjp
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    by_cases hWS : W <+: S
    · exfalso
      obtain ⟨X, rfl⟩ := hWS
      obtain ⟨m, hm, hmX⟩ := Read.split hr
      obtain rfl := Read.det hm hwr.readback
      rcases hns X ℓ α₀ α τ_p_0 τ_p w' hmX with hsp | ⟨Q₀, R, u, hX, hru, hu⟩
      · exact hsp ((Value.FoldedSpineAlong.append_iff_tuD hm).mp hx.1).2
      · exact hx.2.2 ⟨W ++ Q₀, R, u, by rw [hX, List.append_assoc], hm.append hru, hu⟩
    · obtain ⟨w₀, hr₀, -⟩ := Write.mutBorrow_back_m55A hwr hrn hr hWS
      exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx.write_back_m23 hwr hrn hWS⟩
  · rw [List.getElem?_set_ne (Ne.symm hjp)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w', hb, hr, htr, hx⟩

/-- **P3-N across a give-back** (twin of `Env.TrackedUncrossableX.giveBack_m50B`, the same case
    split): the arrivals (the slot writes of ReorgEnd-MutableBorrow-Kill, -PinnedMutableBorrow-Kill,
    -CyclicMutableBorrow, -VirtualMutableLoan, the mutable return of a cyclic reserved borrow) by
    `Env.TrackedUnexposed.slotWrite`; ReorgEnd-ReservedBorrow-Cyclic and the loan writes of the
    in-place reserved changes (ReorgEnd-ReservedBorrow-Activate, ReorgEnd-CyclicReservedBorrow)
    by `Env.TrackedUnexposed.selfWrite`, their borrow writes at a soft slot by `slotWrite`. The
    transport is lifetime-agnostic: it holds for every family. -/
theorem Env.TrackedUnexposed.giveBack {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {F : Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (hP : Env.TrackedUnexposed D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hsl : Env.BorrowSlotsLanded_m130I D F a)
    (hFG : ∀ x ∈ F, x ∈ G.live) : Env.TrackedUnexposed D L Φ b := by
  have hleaf : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → Env.TrackedUnexposed D L Φ Ω₁ :=
    fun hw => hP.envWrite_leaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ h => by cases h)
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      exact hP.slotWrite hw (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))
        hdead)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩)))
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hP.slotWrite hw (hdl.softSlot_m130I hG hl rfl hβ₀)
  | resBorrowCyclic _ _ _ _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      exact hP.selfWrite hw
        (.ite Value.mbBuried_activatedResLoan_m53A
          (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_cyclicResLoan_m53A)
            Value.mbBuried_cyclicResLoan_m53A))
  | resBorrowActivate _ hb hdead hdisj _ _ _ _ _ _ _ hvl hv'l hv''l hw₁ hw₂ =>
      subst hvl hv'l hv''l
      have hP₁ := hP.selfWrite hw₁
        (.ite Value.mbBuried_activatedResLoan_m53A
          (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
            Value.mbBuried_mutLoan_m95D))
      exact hP₁.slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl,
          BC.LftDead.not_mem_tuD hdead hFG⟩))))
  | cyclicResBorrow _ hb hdisj _ _ _ hw₁ hw₂ =>
      exact (hP.selfWrite hw₁ Value.mbBuried_mutLoan_m95D).slotWrite hw₂
        (Env.slot_envWrite_tuD hw₁ hdisj (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))

/-! ### Substitution twins -/

/-- **P3-N across a lifetime substitution** (twin of `Env.TrackedUncrossableX.substLifetimes_m23`):
    the tracking pull-back `hσ` is asked at exposed borrows only, and receives the exposure of the
    borrow before the substitution (`Value.ExposedMB.of_substLifetimes_m23`). -/
theorem Env.TrackedUnexposed.substLifetimes {L L' Φ : Nat → Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.TrackedUnexposed D L Φ Ω)
    (hσ : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D π.projs →
      ((σ α₀ ∈ L' k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α.map σ = some a ∧ a ∈ L' k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUnexposed D L' Φ (Ω.substLifetimes σ) := by
  intro d π x root' ℓ α₀' α' τ_p_0' τ_p' w' ho hb hr htr hx
  rw [Call.Env.iterate_outFrames_substLifetimes] at ho hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.curFrame_bindings_substLifetimes, List.length_map] at ho
    exact ho
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w₀, hr₀, hw₀⟩ := Read.substLifetimes_inv σ π.projs hr
  cases w₀ with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hw₀
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw₀
      have hx₀ := Value.ExposedMB.of_substLifetimes_m23 σ hx
      exact h d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀
        (hσ d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀ hx₀ htr) hx₀
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw₀
      | some u => simp [Value.substLifetimes] at hw₀
  | _ => simp [Value.substLifetimes] at hw₀

/-- P3-N across an injective substitution fixing the tracked lifetimes. -/
theorem Env.TrackedUnexposed.substLifetimes_fix {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ L k → σ a = a := fun k a ha => hinj (hfix k (σ a) ha)
  refine h.substLifetimes σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · have he := hback k α₀ hl
    rw [he] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have he := hback k b hl
        rw [he] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

/-- P3-N across a collapse of lifetimes given `hnoα`. -/
theorem Env.TrackedUnexposed.collapse {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hnoα : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α' : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) → α₀ ≠ α ∧ α' ≠ some α)
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.substLifetimes σ) := by
  refine h.substLifetimes σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr _ htr => ?_
  obtain ⟨h₀, h₁⟩ := hnoα k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rw [hfix α₀ h₀] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α' with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have hb' : b ≠ α := fun he => h₁ (by rw [he])
        rw [hfix b hb'] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

/-- P3-N across a birth. -/
theorem Env.TrackedUnexposed.insert_fresh {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω : Env} {L : Finset Lifetime} {γ : Lifetime} (hval : Env.AllValidLifetimes Γ Ω)
    (hγl : γ ∉ Γ.live) (hγh : γ ∉ Ω.hidden)
    (h : Env.TrackedUnexposed D (fun _ => L) Φ Ω) :
    Env.TrackedUnexposed D (fun _ => insert γ L) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings :=
    Call.Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hb)
  have hv := (hval _ hmem).read hr
  have hne : ∀ a, BC.LftLive (Env.hctx Γ Ω) a → a ≠ γ := fun a ha he => by
    subst he
    rcases (Env.hctx_live_mem_iff Γ Ω a).mp ha with h' | h'
    · exact hγl h'
    · exact hγh h'
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne α₀ hv.1)
    · exact .inl ⟨hl, hn⟩
  · subst ha
    rcases Finset.mem_insert.mp hl with he | hl
    · exact absurd he (hne a (BC.LftValid_some.mp hv.2.1))
    · exact .inr ⟨a, rfl, hl, hn⟩

/-- P3-N across an injective renaming fixing the frozen lifetimes, for the live lifetimes. -/
theorem Env.TrackedUnexposed.substLifetimes_live {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ a ∈ Γ.frozen, σ a = a)
    (hP2 : ∀ k, Φ k ⊆ Γ.frozen) (h : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) :
    Env.TrackedUnexposed D (fun _ => Γ.live.image σ) Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ Γ.live.image σ → σ a ∉ Φ k → a ∈ Γ.live ∧ a ∉ Φ k :=
    fun k a hl hn => by
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hl
      exact ⟨hinj he ▸ hb, fun hm => hn (by rw [hfix a (hP2 k hm)]; exact hm)⟩
  refine h.substLifetimes σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · exact .inl (hback k α₀ hl hn)
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        exact .inr ⟨b, rfl, hback k b hl hn⟩

/-- P3-N across a collapse of lifetimes, in the live-family form. -/
theorem Env.TrackedUnexposed.collapse_live {Γ Γ' : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hα : α ∈ Γ.live) (hαf : α ∉ Γ.frozen)
    (hlive : ∀ a, a ≠ α → a ∈ Γ'.live → a ∈ Γ.live)
    (hfrz : ∀ a ∈ Γ.frozen, a ∈ Γ'.frozen)
    (h : Env.TrackedUnexposed D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω) :
    Env.TrackedUnexposed D (fun _ => Γ'.live) (fun _ => Γ'.frozen) (Ω.substLifetimes σ) := by
  have h' : Env.TrackedUnexposed D (fun _ => Γ'.live) (fun _ => Γ.frozen)
      (Ω.substLifetimes σ) := by
    refine h.substLifetimes σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w _ _ _ _ htr => ?_
    rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · by_cases hα₀ : α₀ = α
      · subst hα₀
        exact .inl ⟨hα, hαf⟩
      · rw [hfix α₀ hα₀] at hl hn
        exact .inl ⟨hlive α₀ hα₀ hl, hn⟩
    · cases α' with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          by_cases hb : b = α
          · subst hb
            exact .inr ⟨b, rfl, hα, hαf⟩
          · rw [hfix b hb] at hl hn
            exact .inr ⟨b, rfl, hlive b hb hl, hn⟩
  exact h'.tracked_mono fun _ a hl hn => ⟨hl, fun hf => hn (hfrz a hf)⟩

/-- **The collapse at the live family, any `Φ` avoiding the collapsed lifetime** (twin of m156C's
    `Env.TrackedUncrossableX.collapse_ofLive_m156C`): the live family already tracks the
    collapsed `α`, so no row `p3CollapseTracked_m55A` is needed. -/
theorem Env.TrackedUnexposed.collapse_ofLive {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime} {α : Lifetime}
    (h : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) (hα : α ∈ Γ.live)
    (hΦ : ∀ k, α ∉ Φ k) (hfix : ∀ a ≠ α, σ a = a) :
    Env.TrackedUnexposed D (fun _ => Γ.live) Φ (Ω.substLifetimes σ) := by
  refine Env.TrackedUnexposed.substLifetimes (L := fun _ => Γ.live) σ h
    fun k π x root ℓ α₀ α' τ_p_0 τ_p w _ _ _ _ htr => ?_
  by_cases h₀ : α₀ = α
  · exact .inl ⟨h₀ ▸ hα, h₀ ▸ hΦ k⟩
  · rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · rw [hfix α₀ h₀] at hl hn
      exact .inl ⟨hl, hn⟩
    · cases α' with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          by_cases h₁ : b = α
          · exact .inr ⟨b, rfl, h₁ ▸ hα, h₁ ▸ hΦ k⟩
          · rw [hfix b h₁] at ha
            subst ha
            exact .inr ⟨b, rfl, hl, hn⟩

/-! ### P3 is silent on activated content -/

/-- A borrow crossed by an activated rewrite (read in the content `c` of the activated node `u`,
    the data of the former row `crossGapTracked_m131A`, deleted in round m213A) is in activated content, hence not
    exposed: P3-X and P3-N say nothing about it (round m156C). -/
theorem Value.actCrossed_notExposed_m156C {root u : Value} {Q P₁ : PathElems} {τ_s : BC.Ty}
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) :
    ¬ root.ExposedMB D (Q ++ .loan :: P₁) := by
  intro hx
  refine hx.2.2 ⟨Q, P₁, u, rfl, hrK, ?_⟩
  cases u with
  | activatedResBorrow α τ_p β τ_f c => exact .inl ⟨α, τ_p, β, τ_f, c, rfl⟩
  | activatedResLoan α τ_p τ_c β τ_f c => exact .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  | _ => simp [Value.actStored] at hs

/-! ### The reveal lemma -/

/-- A folded spine does not enter the content of a node that blocks pinning unconditionally
    (round m156C). -/
theorem Value.FoldedSpineAlong.not_blocker_m156C {u c : Value} {e : PathElem} {P : PathElems}
    (hs : u.FoldedSpineAlong (e :: P))
    (hu : (∃ τ, u = .bot (some c) τ) ∨
      (∃ ℓ' α₀' β τ'_p_0 τ'_p τ_c, u = .pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c c) ∨
      (∃ ℓ' Α_c α' τ'_p_0 τ'_p τ_c_0 τ_c,
        u = .cyclicMutBorrow ℓ' Α_c α' τ'_p_0 τ'_p τ_c_0 τ_c c) ∨
      (∃ vis ℓ' Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ' Α_c β₀ β τ_f τs c) ∨
      (∃ α₀' α' τ_f τs, u = .virtualMutLoan α₀' α' c τ_f τs) ∨
      (∃ ℓ' α₀' α' τ'_p vis β₀ β τ_f τs,
        u = .resLoan false ℓ' α₀' α' τ'_p c vis β₀ β τ_f τs) ∨
      (∃ α' τ'_p_0 τ'_p τ_c_0 τ_c, u = .deadMutBorrow α' τ'_p_0 τ'_p τ_c_0 τ_c (some c)) ∨
      (∃ α' τ₀ τ, u = .deadShrBorrow α' τ₀ τ (some c))) : False := by
  rcases hu with ⟨τ, rfl⟩ | ⟨ℓ', α₀', β, a, b, d, rfl⟩ | ⟨ℓ', Α_c, α', a, b, d, f, rfl⟩ |
    ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨α₀', α', τ_f, τs, rfl⟩ |
    ⟨ℓ', α₀', α', a, vis, β₀, β, τ_f, τs, rfl⟩ | ⟨α', a, b, d, f, rfl⟩ | ⟨α', τ₀, τ, rfl⟩
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs
  · simp [Value.FoldedSpineAlong] at hs

/-- **The reveal lemma, initial-lifetime half** (round m156C). At a state of the simulation
    invariant, let `a` be hidden by an unanchored fold (`(γs, none) ∈ Ω.folds`, `a ∈ γs`: the fold a
    Reorg-Unfold opens, `Env.HiddenWf.foldAnchor_none_m139A`), and let `root` be a named binding
    none of whose folds hides `a` (any binding other than the one holding that fold, by
    `hidden_wf`'s `Nodup`). Then no mutable borrow of `root` on a folded spine has initial
    lifetime `a`: by `hidden_pinned` 2 (`Env.hiddenUnprot_blocked`) it would lie inside a fold of
    `root` hiding `a` or a lifetime of its (empty) anchor chain, or below a `⊥`, a pinned / cyclic
    / dead borrow, a virtual loan, a cyclic reserved loan or an ended reservation — none of which
    a folded spine enters. -/
theorem Env.SimInvariant.revealed_notOnSpine_m156C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds)
    {a : Lifetime} (ha : a ∈ γs) {π : Path} {x : String} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (haroot : a ∉ root.hidden)
    {ℓ : LoanId} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root π.projs (.mutBorrow ℓ a α τ_p_0 τ_p w)) :
    ¬ root.FoldedSpineAlong π.projs := by
  intro hsp
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hah : a ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, ha⟩
  have hprot : a ∉ Env.prot Γ Ω := hhw.notMem_prot_of_fold_none hf ha
  have hEr : EnvRead Ω π (.mutBorrow ℓ a α τ_p_0 τ_p w) :=
    EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
  have hblk := hinv.hiddenUnprot_blocked (held := []) (π := π) (x := x) (root := root)
    (by simpa only [Env.consAnonList_nil] using hb)
    (by simpa only [Env.consAnonList_nil] using hEr)
    (by
      simp only [Env.consAnonList_nil]
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hah, hprot⟩)
  simp only [Env.consAnonList_nil] at hblk
  rcases hblk with hif | ⟨P₁, e, P₂, u, c, hP, hru, -, -, hu⟩
  · obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, -, hrf, hη⟩ := hif
    rcases hη with hin | ⟨η, -, hch⟩
    · obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hrf
      rw [hpos, hb] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact haroot (hrd.hidden_subset a (by simp [Value.hidden, hin]))
    · exact Env.notMem_chain_of_not_target
        (fun p hp he => Env.not_anchor_target_of_fold_none hhw.1 hf ha p.1 (by
          rcases p with ⟨p1, p2⟩
          subst he
          exact hp)) η hch
  · rw [hP] at hsp
    exact Value.FoldedSpineAlong.not_blocker_m156C
      ((Value.FoldedSpineAlong.append_iff_tuD hru).mp hsp).2 hu

/-- An anchor pair's target has one anchor: the hidden lists have no duplicate, so the fold hiding
    the target is unique. -/
theorem Env.anchors_pred_unique_m159D {Ω : Env} (hnd : Ω.hidden.Nodup) {a b t : Lifetime}
    (ha : (a, t) ∈ Ω.anchors) (hb : (b, t) ∈ Ω.anchors) : a = b := by
  obtain ⟨ηs, hf, hη⟩ := Env.mem_anchors.mp ha
  obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp hb
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  by_cases hne : (ηs, some a) = (ηs', some b)
  · simp only [Prod.mk.injEq, Option.some.injEq] at hne
    exact hne.2
  · have : Std.Symm (Function.onFun List.Disjoint fun f : List Lifetime × Option Lifetime => f.1) :=
      ⟨fun _ _ h => List.disjoint_comm.mp h⟩
    exact absurd hη' (List.disjoint_left.mp (hnd.2.forall hf hf' hne) hη)

/-- Backward paths of a relation with unique predecessors are linearly ordered. -/
theorem Relation.reflTransGen_linear_m159D {α : Type} {r : α → α → Prop}
    (hu : ∀ a b c, r a c → r b c → a = b) {x y c : α}
    (hx : Relation.ReflTransGen r x c) (hy : Relation.ReflTransGen r y c) :
    Relation.ReflTransGen r x y ∨ Relation.ReflTransGen r y x := by
  induction hx generalizing y with
  | refl => exact .inr hy
  | @tail b c hxb hbc ih =>
      rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨b', hyb', hb'c⟩
      · exact .inl (hxb.tail hbc)
      · obtain rfl := hu b' b c hb'c hbc
        exact ih hyb'

/-- **The reveal lemma, view half** (round m159D; argued in m156C, Checkpoint 2 item 5). At a
    state of the simulation invariant, let `η` be hidden by an unanchored fold
    (`(γs, none) ∈ Ω.folds`, `η ∈ γs`), and let `root` be a named binding hiding no lifetime of
    `γs`. Then no mutable borrow of `root` with view `some η` is on a folded spine. The view is
    below the initial lifetime `α₀` in `Γ^Ω` (`Value.WellFormed`), so `η = α₀` (the initial-lifetime
    half) or `η` is in the anchor chain of `α₀` (`Env.hctx_lftLe_hidden_chain`). The anchor pairs
    have unique predecessors (`Env.anchors_pred_unique_m159D`), so the backward anchor paths from
    `α₀` are linearly ordered and all end at `η`, which has no predecessor; hence `α₀` is hidden
    and reached from no live lifetime (`α₀ ∉ prot`), and `hidden_pinned` 2
    (`Env.hiddenUnprot_blocked`) puts the borrow inside a fold of `root` hiding `α₀` or a chain
    member, or below a blocker. A blocker is off the folded spines; a fold on the spine has no
    anchor (`anchors_hidden`), so the lifetime it hides has no predecessor: it is `η`, which `root`
    does not hide. -/
theorem Env.SimInvariant.revealedView_notOnSpine_m159D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {γs : List Lifetime}
    (hf : (γs, none) ∈ Ω.folds) {η : Lifetime} (hη : η ∈ γs) {π : Path} {x : String}
    {root : Value} (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hroot : ∀ a ∈ γs, a ∉ root.hidden) {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root π.projs (.mutBorrow ℓ α₀ (some η) τ_p_0 τ_p w)) :
    ¬ root.FoldedSpineAlong π.projs := by
  intro hsp
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  obtain ⟨Α', hwfM⟩ := (hwf.bindingsWf _ hmem).read hr
  have hle : BC.LftLe (Env.hctx Γ Ω) (some η) (some α₀) := hwfM.1
  have hηh : η ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, hη⟩
  have hnoη : ∀ z, (z, η) ∉ Ω.anchors := Env.not_anchor_target_of_fold_none hhw.1 hf hη
  have huniq : ∀ a b c : Lifetime, (a, c) ∈ Ω.anchors → (b, c) ∈ Ω.anchors → a = b :=
    fun _ _ _ ha hb' => Env.anchors_pred_unique_m159D hhw.1 ha hb'
  rcases Env.hctx_lftLe_hidden_chain hhw.2.1 hle hηh with he | hch
  · subst he
    exact Env.SimInvariant.revealed_notOnSpine_m156C hinv hf hη hb (hroot η hη) hr hsp
  have hηα : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) η α₀ :=
    Relation.TransGen.mono (fun _ _ h => h.1) _ _ (Env.mem_chain.mp hch)
  obtain ⟨c, hηc, hcα⟩ := Relation.TransGen.tail'_iff.mp hηα
  have hαh : α₀ ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hcα
  /- the backward anchor paths into `α₀` end at `η`: `α₀` is not protected -/
  have hprot : α₀ ∉ Env.prot Γ Ω := by
    intro hp
    obtain ⟨ζ₀, hζ₀, hζr⟩ := Env.mem_reach.mp hp
    have hζα : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ₀ α₀ :=
      Relation.TransGen.mono (fun _ _ h => h.1) _ _ hζr
    obtain ⟨c', hζc', hc'α⟩ := Relation.TransGen.tail'_iff.mp hζα
    obtain rfl := huniq c' c α₀ hc'α hcα
    have hζh : ζ₀ ∈ Ω.hidden := by
      rcases Relation.reflTransGen_linear_m159D huniq hηc hζc' with h | h
      · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
        · rw [he]
          exact hηh
        · exact Env.mem_hidden_of_mem_anchors hd
      · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
        · rw [← he]
          exact hηh
        · exact absurd hd (hnoη d)
    have hm : ζ₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hζh, BC.LftCtx.live_sub_lifetimes _ _ hζ₀⟩
    rw [hhw.2.1] at hm
    simp at hm
  have hEr : EnvRead Ω π (.mutBorrow ℓ α₀ (some η) τ_p_0 τ_p w) :=
    EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
  have hblk := hinv.hiddenUnprot_blocked (held := []) (π := π) (x := x) (root := root)
    (by simpa only [Env.consAnonList_nil] using hb)
    (by simpa only [Env.consAnonList_nil] using hEr)
    (by
      simp only [Env.consAnonList_nil]
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hαh, hprot⟩)
  simp only [Env.consAnonList_nil] at hblk
  rcases hblk with hif | ⟨P₁, e, P₂, u, c₁, hP, hru, -, -, hu⟩
  · obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrf, hη'⟩ := hif
    obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hrf
    rw [hpos, hb] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [hproj] at hsp
    have hspf : root.FoldedSpineAlong π_f.projs :=
      ((Value.FoldedSpineAlong.append_iff_tuD hrd).mp hsp).1
    /- a fold on the spine has no anchor -/
    have hζ : ζ = none :=
      (hrd.anchorsHidden hspf.bot_not_mem_tuD (hhw.2.2.2 _ _ hmem)).1
    subst hζ
    have hfold : (ηs, none) ∈ Ω.folds := by
      cases hrf with
      | base hl hrd' =>
          obtain ⟨b'', hmem'⟩ := Env.mem_bindings_of_lookup hl
          exact List.mem_flatMap.mpr ⟨_, hmem', hrd'.folds_subset _ (by simp [Value.folds])⟩
    have hno : ∀ ζ' ∈ ηs, ∀ z, (z, ζ') ∉ Ω.anchors :=
      fun ζ' hζ' z => Env.not_anchor_target_of_fold_none hhw.1 hfold hζ' z
    rcases hη' with hα | ⟨ζ', hζ', hζch⟩
    · exact hno α₀ hα c hcα
    · have hζα : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ' α₀ :=
        Relation.TransGen.mono (fun _ _ h => h.1) _ _ (Env.mem_chain.mp hζch)
      obtain ⟨c'', hζc'', hc''α⟩ := Relation.TransGen.tail'_iff.mp hζα
      obtain rfl := huniq c'' c α₀ hc''α hcα
      have hζη : ζ' = η := by
        rcases Relation.reflTransGen_linear_m159D huniq hηc hζc'' with h | h
        · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
          · exact he
          · exact absurd hd (hno ζ' hζ' d)
        · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
          · exact he.symm
          · exact absurd hd (hnoη d)
      subst hζη
      exact hroot ζ' hη (hrd.hidden_subset ζ' (by simp [Value.hidden, hζ']))
  · rw [hP] at hsp
    exact Value.FoldedSpineAlong.not_blocker_m156C
      ((Value.FoldedSpineAlong.append_iff_tuD hru).mp hsp).2 hu

/-- **The reveal lemma** (both halves): a mutable borrow of a named binding hiding no lifetime of
    an unanchored fold `(γs, none)`, whose initial lifetime or view is in `γs`, is not exposed. -/
theorem Env.SimInvariant.revealed_notExposed_m159D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds)
    {π : Path} {x : String} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hroot : ∀ a ∈ γs, a ∉ root.hidden) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (htr : α₀ ∈ γs ∨ ∃ a, α = some a ∧ a ∈ γs) : ¬ root.ExposedMB D π.projs := by
  intro hx
  rcases htr with hα | ⟨a, rfl, ha⟩
  · exact Env.SimInvariant.revealed_notOnSpine_m156C hinv hf hα hb (hroot α₀ hα) hr hx.1
  · exact Env.SimInvariant.revealedView_notOnSpine_m159D hinv hf ha hb hroot hr hx.1

/-! ### The unfold transport -/

/-- Two distinct bindings hide disjoint lifetimes (`hidden_wf`'s `Nodup`). -/
theorem Env.hidden_disjoint_m159D {Ω : Env} (hnd : Ω.hidden.Nodup) {i j : Nat} (hij : i ≠ j)
    {b b' : BC.Binder} {v v' : Value} (hi : Ω.bindings[i]? = some (b, v))
    (hj : Ω.bindings[j]? = some (b', v')) {a : Lifetime} (ha : a ∈ v.hidden) :
    a ∉ v'.hidden := by
  intro ha'
  unfold Env.hidden at hnd
  rw [List.nodup_flatMap] at hnd
  obtain ⟨hi₁, hi₂⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj₁, hj₂⟩ := List.getElem?_eq_some_iff.mp hj
  have hpw := List.pairwise_iff_getElem.mp hnd.2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have hd := hpw i j hi₁ hj₁ hlt
    rw [hi₂, hj₂] at hd
    exact List.disjoint_left.mp hd ha ha'
  · have hd := hpw j i hj₁ hi₁ hlt
    rw [hi₂, hj₂] at hd
    exact List.disjoint_left.mp hd ha' ha

/-- **P3-N across a reveal** (round m159D; the unfold transport of plan round N1). The run of
    `Call.reveal_sim_framed`: the normalization `Ω ↦ Ω.substLifetimes ρ` (`ρ` injective, fixing
    `Γ.lifetimes`, `ηs.map ρ = γs`; `reveal_normalize`), then policy P and the plain unfold, which
    keep the outer frames (`hout₀`, `hout₁`). The opened fold `(ηs, none)` is read at a binding
    `i` of the current frame of `Ω`. A borrow of an outer frame tracked after the run for
    `(Γ.extend γs []).live` is tracked before for `Γ.live`, or has its initial lifetime or view in
    `ηs` — then it is not exposed by the reveal lemma (`Env.SimInvariant.revealed_notExposed_m159D`;
    its binding hides no lifetime of `ηs` by `hidden_wf`'s `Nodup`). -/
theorem Env.TrackedUnexposed.reveal_m159D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₀ Ω₁ : Env}
    {Φ : Nat → Finset Lifetime} {ρ : Lifetime → Lifetime} {ηs γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hinjρ : Function.Injective ρ)
    (hρΓ : ∀ a ∈ Γ.lifetimes, ρ a = a) (hmap : ηs.map ρ = γs)
    {i : Nat} {P : PathElems} {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {φ : Bool} (hi : i < Ω.curFrame.bindings.length)
    (hrf : EnvRead Ω ⟨i, P⟩ (.adt T n false hdr τs vs ηs none φ))
    (hout₀ : Ω₀.outFrames = (Ω.substLifetimes ρ).outFrames)
    (hout₁ : Ω₁.outFrames = Ω₀.outFrames)
    (h : Env.TrackedUnexposed D (fun _ => Γ.live) Φ Ω) :
    Env.TrackedUnexposed D (fun _ => (Γ.extend γs []).live) Φ Ω₁ := by
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  obtain ⟨bf, vf, hbf, hηv⟩ : ∃ bf vf, Ω.bindings[i]? = some (bf, vf) ∧
      ∀ a ∈ ηs, a ∈ vf.hidden := by
    cases hrf with
    | base hl hrd =>
        obtain ⟨⟨bf, vf⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
        change vf = _ at hv
        subst hv
        exact ⟨bf, _, hget, fun a ha => hrd.hidden_subset a (by simp [Value.hidden, ha])⟩
  have hf : (ηs, none) ∈ Ω.folds := by
    cases hrf with
    | base hl hrd =>
        obtain ⟨b'', hmem'⟩ := Env.mem_bindings_of_lookup hl
        exact List.mem_flatMap.mpr ⟨_, hmem', hrd.folds_subset _ (by simp [Value.folds])⟩
  /- `ρ` fixes the lifetimes of `Γ`, and maps only `ηs` into `γs` -/
  have hfixΓ : ∀ a, ρ a ∈ Γ.lifetimes → ρ a = a := fun a ha => hinjρ (hρΓ (ρ a) ha)
  have hγ : ∀ a, ρ a ∈ γs → a ∈ ηs := fun a ha => by
    rw [← hmap] at ha
    obtain ⟨a', ha', he⟩ := List.mem_map.mp ha
    rw [← hinjρ he]
    exact ha'
  have hlive : ∀ (k : Nat) (a : Lifetime), ρ a ∈ (Γ.extend γs []).live → ρ a ∉ Φ k →
      (a ∈ Γ.live ∧ a ∉ Φ k) ∨ a ∈ ηs := fun k a hl hn => by
    rcases (BC.LftCtx.extend_nil_live Γ γs (ρ a)).mp hl with hl | hl
    · have he := hfixΓ a (BC.LftCtx.live_sub_lifetimes _ _ hl)
      rw [he] at hl hn
      exact .inl ⟨hl, hn⟩
    · exact .inr (hγ a hl)
  have h₁ : Env.TrackedUnexposed D (fun _ => (Γ.extend γs []).live) Φ (Ω.substLifetimes ρ) := by
    refine h.substLifetimes ρ fun k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr hx htr => ?_
    /- the borrow's binding in `Ω`, outside the current frame -/
    have hbΩ : Ω.bindings[Call.Env.outOffset k Ω + π.pos]? = some (.named x, root) := by
      rw [← Env.iterate_outFrames_getElem?]
      exact hb
    have hpos : i ≠ Call.Env.outOffset k Ω + π.pos := by
      have h₁ := Env.outsideCurFrame_iterate_tuD ho
      have h₂ := Env.curFrame_length_le_outOffset_tuD Ω k
      omega
    have hroot : ∀ a ∈ ηs, a ∉ root.hidden := fun a ha =>
      Env.hidden_disjoint_m159D hhw.1 hpos hbf hbΩ (hηv a ha)
    have hnx : ¬ ((α₀ ∈ ηs) ∨ ∃ a, α = some a ∧ a ∈ ηs) := fun hη =>
      Env.SimInvariant.revealed_notExposed_m159D (π := ⟨Call.Env.outOffset k Ω + π.pos, π.projs⟩)
        hinv hf hbΩ hroot hr hη hx
    rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · rcases hlive k α₀ hl hn with h' | h'
      · exact .inl h'
      · exact absurd (.inl h') hnx
    · cases α with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          rcases hlive k b hl hn with h' | h'
          · exact .inr ⟨b, rfl, h'⟩
          · exact absurd (.inr ⟨b, rfl, h'⟩) hnx
  exact (h₁.of_outFrames_eq hout₀).of_outFrames_eq hout₁

end BorrowCheck.LLBCA

end
