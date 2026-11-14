module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot

@[expose] public section

/-! # P3D, the generic transports (proof layer)

Design R27.36 §1.1 and §4 (w1 package, `reports/bc3-design-r2736.md`, fixes of
`reports/bc3-atk-r2736.md`); round 35 (`reports/bc3-w1-r35.md`). The threaded bundle
`Env.P3D D L Φ Ω = Env.TrackedUncrossableD D L Φ Ω ∧ Env.OuterLoansLandedD D Φ Ω`
(`Environment/DeepBot.lean`) replaces the old P3 (`Env.TrackedUncrossable`,
`TrackedUncrossableCore.lean`). This file has the transports that do not look inside a value:

* `Env.TrackedUncrossableD.of_pointwise`, `Env.OuterLoansLandedD.of_pointwise`: across a
  step keeping the frame offsets, given a per-binding pull-back of the crossable tracked borrows
  and a per-binding push-forward of the landed loans;
* the family transports `mono`, `tracked_mono`, `of_untracked`, `of_outFrames_eq`, `outFrames`,
  `of_outFrames`, and their `Env.P3D` bundles;
* the call transports `Env.P3D.callEntry`, `Env.P3D.callBodyReturn`. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: a mutable borrow of initial lifetime `α₀` and view `α` is **tracked at depth
    `k`** of the families `(L, Φ)`: one of them is in `L k` and outside `Φ k` (the premise of
    `Env.TrackedUncrossableD`). -/
def Env.TrackedAtD (L Φ : Nat → Finset Lifetime) (k : Nat) (α₀ : Lifetime)
    (α : Option Lifetime) : Prop :=
  (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k

/-! ### Across a step keeping the frame offsets -/

/-- The position in `Ω` of a position outside the current frame at depth `d`: past the offset of
    the frames at depth `d + 1`. -/
theorem Env.outsideCurFrame_iterate_tuD {Ω : Env} {d : Nat} {π : Path}
    (ho : (Env.outFrames^[d] Ω).OutsideCurFrame π) :
    Call.Env.outOffset (d + 1) Ω ≤ π.pos + Call.Env.outOffset d Ω := by
  rw [Call.Env.outOffset_succ_iterate]
  unfold Env.OutsideCurFrame at ho
  omega

/-- The converse of `Env.outsideCurFrame_iterate_tuD`, at environments of equal offsets. -/
theorem Env.outsideCurFrame_of_offset_tuD {Ω Ω' : Env}
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω) {d : Nat} {π : Path}
    (ho : Call.Env.outOffset (d + 1) Ω ≤ π.pos + Call.Env.outOffset d Ω) :
    (Env.outFrames^[d] Ω').OutsideCurFrame π := by
  have h := Call.Env.outOffset_succ_iterate d Ω'
  rw [hoff, hoff] at h
  unfold Env.OutsideCurFrame
  omega

/-- **TU across a step keeping the frame offsets**: every crossable borrow of a named binding of
    the target outside the current frame at depth `k`, tracked there for `(L', Φ')`, pulls back to
    a crossable borrow of the same binding of the source, tracked at depth `k` for `(L, Φ)`
    (`hback`). -/
theorem Env.TrackedUncrossableD.of_pointwise {L Φ L' Φ' : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedUncrossableD D L Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hback : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Value) (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L' Φ' k α₀ α → v'.CrossableD D S →
        ∃ (v : Value) (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Value) (w₀ : Value), Ω.bindings[j]? = some (.named x, v) ∧
          Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀' α' ∧
          v.CrossableD D S₀) :
    Env.TrackedUncrossableD D L' Φ' Ω' := by
  intro d π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hcr
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨v, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hb₀, hr₀, htr₀, hcr₀⟩ :=
    hback d _ x root hj hb π.projs ℓ α₀ α τ_p_0 τ_p w hr htr hcr
  refine h d ⟨π.pos, S₀⟩ x v ℓ' α₀' α' τ₁ τ₂ w₀
    (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hcr₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hb₀

/-- **Landing across a step keeping the frame offsets**: every loan of a named binding of the
    target outside the current frame at depth `k`, whose initial lifetime is outside `Φ' k`, is
    landed, or comes from such a loan (outside `Φ k`) of the same binding of the source whose
    landing carries over (`hland`). -/
theorem Env.OuterLoansLandedD.of_pointwise {Φ Φ' : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.OuterLoansLandedD D Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hland : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (P : PathElems) (α₀ : Lifetime), v'.LandSubjectAt P α₀ → α₀ ∉ Φ' k →
        v'.LandedAt D Ω' P α₀ ∨ ∃ (v : Value) (P₀ : PathElems) (α₀' : Lifetime),
          Ω.bindings[j]? = some (.named x, v) ∧ v.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (v.LandedAt D Ω P₀ α₀' → v'.LandedAt D Ω' P α₀)) :
    Env.OuterLoansLandedD D Φ' Ω' := by
  intro d π x root α₀ ho hb hl hΦ
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  rcases hland d _ x root hj hb π.projs α₀ hl hΦ with hL | ⟨v, P₀, α₀', hb₀, hl₀, hΦ₀, hlift⟩
  · exact hL
  · refine hlift (h d ⟨π.pos, P₀⟩ x v α₀' (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj)
      ?_ hl₀ hΦ₀)
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb₀

/-! ### Family transports -/

/-- **TU for fewer tracked lifetimes.** -/
theorem Env.TrackedUncrossableD.tracked_mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossableD D L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossableD D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ?_
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · exact .inl (hm k α₀ hl₀ hn)
  · exact .inr ⟨a, ha, hm k a hla hn⟩

/-- **TU for a smaller live family and larger frozen sets.** -/
theorem Env.TrackedUncrossableD.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossableD D L Φ Ω) (hl : ∀ k, L' k ⊆ L k) (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.TrackedUncrossableD D L' Φ' Ω :=
  h.tracked_mono fun k _ ha hn => ⟨hl k ha, fun hm => hn (hΦ k hm)⟩

/-- **TU for a family tracking nothing**: every lifetime of `L k` is in `Φ k`. -/
theorem Env.TrackedUncrossableD.of_untracked {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedUncrossableD D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  rcases htr with ⟨hl, hn⟩ | ⟨a, -, hl, hn⟩
  · exact absurd (h k α₀ hl) hn
  · exact absurd (h k a hl) hn

/-- **Landing for larger frozen sets.** -/
theorem Env.OuterLoansLandedD.mono {Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.OuterLoansLandedD D Φ' Ω := fun k π x root α₀ hout hb hl hn =>
  h k π x root α₀ hout hb hl fun hm => hn (hΦ k hm)

/-- **P3D for fewer tracked lifetimes and larger frozen sets.** -/
theorem Env.P3D.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env} (h : Env.P3D D L Φ Ω)
    (hl : ∀ k, L' k ⊆ L k) (hΦ : ∀ k, Φ k ⊆ Φ' k) : Env.P3D D L' Φ' Ω :=
  ⟨h.1.mono hl hΦ, h.2.mono hΦ⟩

/-- Depth `k` of an environment whose frames below the current one are those of another. -/
theorem Env.iterate_outFrames_of_eq_tuD {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    {k : Nat} {π : Path} (ho : (Env.outFrames^[k] Ω').OutsideCurFrame π) {b : Binder}
    {root : Value} (hb : (Env.outFrames^[k] Ω').bindings[π.pos]? = some (b, root)) :
    ∃ π₀ : Path, π₀.projs = π.projs ∧ (Env.outFrames^[k] Ω).OutsideCurFrame π₀ ∧
      (Env.outFrames^[k] Ω).bindings[π₀.pos]? = some (b, root) := by
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb ⊢
      have hge : Ω'.curFrame.bindings.length ≤ π.pos := ho
      have hb' := Env.outFrames_getElem?_of_ge hge
      rw [hb, hout] at hb'
      have hge₀ : Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length :=
        Nat.le_add_left _ _
      have hb₀ := Env.outFrames_getElem?_of_ge hge₀
      rw [Nat.add_sub_cancel, hb'] at hb₀
      exact ⟨⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩, rfl,
        hge₀, hb₀.symm⟩
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact ⟨π, rfl, by rw [Function.iterate_succ_apply]; exact ho,
        by rw [Function.iterate_succ_apply]; exact hb⟩

/-- **TU depends only on the frames below the current one.** -/
theorem Env.TrackedUncrossableD.of_outFrames_eq {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedUncrossableD D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedUncrossableD D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD hout ho hb
  rw [← hp] at hr ⊢
  exact h k π₀ x root ℓ α₀ α τ_p_0 τ_p w ho₀ hb₀ hr htr

/-- Proof-only: the anchor chains of `E` are kept in `E'` (what the hiding-chain disjunct of
    `Value.LandedAt` reads of its environment). -/
def Env.ChainSubTuD (E E' : Env) : Prop := ∀ a, Env.chain E a ⊆ Env.chain E' a

/-- Equal hidden lifetimes and anchor pairs keep the chains. -/
theorem Env.ChainSubTuD.of_perm {E E' : Env} (hh : ∀ x, x ∈ E.hidden ↔ x ∈ E'.hidden)
    (ha : ∀ p, p ∈ E.anchors ↔ p ∈ E'.anchors) : Env.ChainSubTuD E E' := fun a =>
  (Env.chain_congr_perm hh ha a).subset

/-- **Landing depends only on the frames below the current one** and on the anchor chains of the
    whole environment (`hC`; Fix B of `reports/bc3-inv-entrycut.md`: read at every depth). -/
theorem Env.OuterLoansLandedD.of_outFrames_eq {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hC : Env.ChainSubTuD Ω Ω') : Env.OuterLoansLandedD D Φ Ω' := by
  intro k π x root α₀ ho hb hl hΦ
  obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD hout ho hb
  rw [← hp] at hl ⊢
  exact (h k π₀ x root α₀ ho₀ hb₀ hl hΦ).of_chain_kst (hC α₀)

/-- **P3D depends only on the frames below the current one** (and the anchor chains, `hC`):
    every current-frame step keeping the chains keeps it. -/
theorem Env.P3D.of_outFrames_eq {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.P3D D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) (hC : Env.ChainSubTuD Ω Ω') :
    Env.P3D D L Φ Ω' :=
  ⟨h.1.of_outFrames_eq hout, h.2.of_outFrames_eq hout hC⟩

/-- **TU of the outer frames**: depth `k + 1` of `Ω` is depth `k` of `Ω.outFrames`. -/
theorem Env.TrackedUncrossableD.outFrames {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossableD D L Φ Ω) :
    Env.TrackedUncrossableD D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
    (by rw [Function.iterate_succ_apply]; exact hout)
    (by rw [Function.iterate_succ_apply]; exact hb) hr htr

/-- **Landing of the outer frames**, when their anchor chains are those of the whole environment
    (`hC`; Fix B). -/
theorem Env.OuterLoansLandedD.outFrames {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) (hC : Env.ChainSubTuD Ω Ω.outFrames) :
    Env.OuterLoansLandedD D (fun k => Φ (k + 1)) Ω.outFrames := by
  intro k π x root α₀ hout hb hl hΦ
  exact (h (k + 1) π x root α₀ (by rw [Function.iterate_succ_apply]; exact hout)
    (by rw [Function.iterate_succ_apply]; exact hb) hl hΦ).of_chain_kst (hC α₀)

/-- **TU from depth 0 and the outer frames' TU** (the converse of
    `Env.TrackedUncrossableD.outFrames`; not w2's `Env.TrackedUncrossableD.of_outFrames`, a
    transport across a step keeping the outer frames). -/
theorem Env.TrackedUncrossableD.of_depth0_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Env.TrackedAtD L Φ 0 α₀ α →
      ¬ root.CrossableD D π.projs)
    (h : Env.TrackedUncrossableD D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames) :
    Env.TrackedUncrossableD D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  cases k with
  | zero => exact h₀ π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  | succ k =>
      rw [Function.iterate_succ_apply] at hout hb
      exact h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr

/-- **Landing from depth 0 and the outer frames' landing.** -/
theorem Env.OuterLoansLandedD.of_depth0_tuD {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (α₀ : Lifetime), Ω.OutsideCurFrame π →
      Ω.bindings[π.pos]? = some (.named x, root) → root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ 0 →
      root.LandedAt D Ω π.projs α₀)
    (h : Env.OuterLoansLandedD D (fun k => Φ (k + 1)) Ω.outFrames) :
    Env.OuterLoansLandedD D Φ Ω := by
  intro k π x root α₀ hout hb hl hΦ
  cases k with
  | zero => exact h₀ π x root α₀ hout hb hl hΦ
  | succ k =>
      rw [Function.iterate_succ_apply] at hout hb
      exact (h k π x root α₀ hout hb hl hΦ).of_chain_kst (Env.chain_outFrames_sub_kst Ω α₀)

/-! ### Calls -/

/-- **P3D across the return of a call body** (the twin of
    `Env.TrackedUncrossable.callBodyReturn`): after the body's return and the frame pop, the
    caller's frames are the body's frames from depth 2 on (`hfin`), so the caller's depth `k` is
    the body's depth `k + 1`, with the call's reindexing of the families (`hshift`, `hshiftΦ`,
    and `hΦ` for the landing). -/
theorem Env.P3D.callBodyReturn {L L_b Φ Φ_b : Nat → Finset Lifetime} {Ω_b₀ Ω'' : Env}
    (hbody : Env.P3D D L_b Φ_b Ω_b₀) (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames)
    (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k)
    (hΦ : ∀ k, Φ_b (k + 1) ⊆ Φ k) (hC : Env.ChainSubTuD Ω_b₀ Ω'') :
    Env.P3D D L Φ Ω'' := by
  refine ⟨Env.TrackedUncrossableD.of_depth0_tuD ?_ ?_, ?_⟩
  · intro π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
    obtain ⟨π₀, hp, ho₀, hb₀⟩ :=
      Env.iterate_outFrames_of_eq_tuD (k := 0) hfin hout hb
    rw [← hp] at hr ⊢
    refine hbody.1 1 π₀ x root ℓ α₀ α τ_p_0 τ_p w ho₀ hb₀ hr ?_
    rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
    · exact .inl ⟨hshift 0 hl₀, fun hm => hn ((hshiftΦ 0 α₀ hl₀).mp hm)⟩
    · exact .inr ⟨a, ha, hshift 0 hla, fun hm => hn ((hshiftΦ 0 a hla).mp hm)⟩
  · rw [hfin]
    refine (hbody.1.outFrames.outFrames).tracked_mono fun k a ha hn => ?_
    exact ⟨hshift (k + 1) ha, fun hm => hn ((hshiftΦ (k + 1) a ha).mp hm)⟩
  · intro k π x root α₀ hout hb hl hn
    cases k with
    | zero =>
        obtain ⟨π₀, hp, ho₀, hb₀⟩ :=
          Env.iterate_outFrames_of_eq_tuD (k := 0) hfin hout hb
        rw [← hp] at hl ⊢
        exact (hbody.2 1 π₀ x root α₀ ho₀ hb₀ hl fun hm => hn (hΦ 0 hm)).of_chain_kst (hC α₀)
    | succ k =>
        rw [Function.iterate_succ_apply, hfin] at hout hb
        refine (hbody.2 (k + 2) π x root α₀ ?_ ?_ hl fun hm => hn (hΦ (k + 1) hm)).of_chain_kst
          (hC α₀)
        · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact hout
        · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact hb

/-- **P3D at the entry of a call body, from depth 1 on**: the body's depth `k + 1` is the caller's
    depth `k` (`hargs_out`, `he_out`). Depth 0 (the caller's own frame) is the premise `h₀`. In
    design R27.36 §3.1 it comes from the caller's `tracked_uncrossable` and `loans_landed` at
    `Φ_b 0` (`Env.AvoidsHard`, `AvoidsView`). -/
theorem Env.P3D.callEntry {L L_b Φ Φ_b : Nat → Finset Lifetime} {Ω Ω_args Ω_e : Env}
    (hcaller : Env.P3D D L Φ Ω) (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (hentryΦ : ∀ k, Φ k ⊆ Φ_b (k + 1))
    (h₀ : Env.P3D D (fun _ => L_b 0) (fun _ => Φ_b 0) Ω_e) (hC : Env.ChainSubTuD Ω Ω_e) :
    Env.P3D D L_b Φ_b Ω_e := by
  refine ⟨Env.TrackedUncrossableD.of_depth0_tuD (fun π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr =>
      h₀.1 0 π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr) ?_, ?_⟩
  · rw [he_out]
    exact (hcaller.1.of_outFrames_eq hargs_out).tracked_mono fun k a ha hn => hentry k a ha hn
  · intro k π x root α₀ hout hb hl hn
    cases k with
    | zero => exact h₀.2 0 π x root α₀ hout hb hl hn
    | succ k =>
        rw [Function.iterate_succ_apply, he_out] at hout hb
        obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD hargs_out hout hb
        rw [← hp] at hl ⊢
        exact (hcaller.2 k π₀ x root α₀ ho₀ hb₀ hl fun hm => hn (hentryΦ k hm)).of_chain_kst
          (hC α₀)

end BorrowCheck.LLBCA

end
