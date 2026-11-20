module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame

/-!
# P3 at exposed borrows: the generic and write transports (round m23, w1)

The X twins (`Env.TrackedUncrossableX`, w3's `Call/Frame/P3Exposed.lean`) of the generic and
write transports of `TrackedUncrossableCore.lean` (`reports/bc3-w3-m28.md` §3). Each twin is the
P3 proof with the borrow's exposure (`Value.ExposedMB`) pulled back to the source, next to the
crossing:

* `Env.TrackedUncrossableX.of_pointwise_m23` (frames kept, binding-wise pull-back) and
  `Env.TrackedUncrossableX.update_m23` (one binding updated), the combinators;
* `Value.ExposedMB.write_back_m23` (off the written path) and
  `Value.ExposedMB.write_back_same_m23` (below a same-head rewrite, `Value.WalkHeadEqTuD`,
  `Value.AnchorHeadEqTuD`), the exposure pull-backs;
* the family transports (`tracked_mono`, `outFrames`, `of_outFrames`, `callBodyReturn`,
  `callEntry`) and the write transports (`envWrite_sameH`, `envWrite_same`, `envWrite_leaf`,
  `envWrite_bot`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Exposure pull-backs -/

/-- **An exposed borrow after a write not above it was exposed before** (w3's
    `Value.ExposedMB.write_back_m1w3`, restated here below the cleanup files). -/
theorem Value.ExposedMB.write_back_m23 {root root' x u : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hw : Write root W x root') (hr : Read root W u)
    (hWS : ¬ W <+: S)
    (hxH : x.HoldsLiveRes → u.HoldsLiveRes := by intro h; simpa [Value.HoldsLiveRes] using h) :
    root.ExposedMB D S := by
  obtain ⟨hs, hb, ha⟩ := h
  exact ⟨Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hw hr)
      fun e Y he => hWS ⟨e :: Y, he.symm⟩,
    fun hb₀ => hb (hb₀.write_nh_m284A hw hr hWS hxH), fun ha₀ => ha (ha₀.write_tuD hw hWS)⟩

/-- **An exposed borrow after an arrival** (round m284A; round m292A: at a non-link node at `S`,
    `hS` — the borrow itself) was exposed before: `Value.BelowBotD.write_res_tuD` (row-free) at
    the borrow's position. -/
theorem Value.ExposedMB.write_back_slot_m284A {root root' x u : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hw : Write root W x root') (hr : Read root W u)
    (hWS : ¬ W <+: S) (hS : ∃ s, Read root S s ∧ ¬ s.IsLink_m288I) :
    root.ExposedMB D S := by
  obtain ⟨hs, hb, ha⟩ := h
  have ha₀ : ¬ root.InArlArbContent S := fun ha₀ => ha (ha₀.write_tuD hw hWS)
  exact ⟨Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hw hr)
      fun e Y he => hWS ⟨e :: Y, he.symm⟩,
    fun hb₀ => hb (hb₀.write_res_tuD hw hWS ha₀ hS), ha₀⟩

/-- **An exposed borrow after a same-head rewrite was exposed before**, at any path: the folded
    spines pull back (`hS`), and the deep-⊥ and activated-content positions push forward
    (`Value.BelowBotD.write_same_tuD`, `Value.InArlArbContent.write_same_tuD`). -/
theorem Value.ExposedMB.write_back_same_m23 {root root' u x : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hr : Read root W u) (hw : Write root W x root')
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) : root.ExposedMB D S :=
  ⟨Value.FoldedSpineAlong.write_back_same hr hw hS h.1,
    fun hb => h.2.1 (hb.write_same_tuD hw hr hH hA),
    fun ha => h.2.2 (ha.write_same_tuD hw hr hH hA)⟩

/-- An exposed borrow is not strictly below a written node with no folded spine below it, nor at
    it when the node is no mutable borrow. -/
theorem Value.ExposedMB.not_below_leaf_m23 {root root' x : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hw : Write root W x root')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : ¬ W <+: S := by
  rintro ⟨Z, rfl⟩
  cases Z with
  | nil =>
      rw [List.append_nil] at hr
      exact hxM _ _ _ _ _ _ (Read.det hw.readback hr)
  | cons e Y =>
      exact hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp h.1).2)

/-! ### The combinators -/

/-- **P3-X across a step keeping the frame offsets**: every exposed crossable borrow of a named
    binding of the target outside the current frame at depth `k`, tracked there for `(L', Φ')`,
    pulls back to an exposed crossable borrow of the same binding of the source, tracked at depth
    `k` for `(L, Φ)` (`hback`; the X twin of `Env.TrackedUncrossableD.of_pointwise`). -/
theorem Env.TrackedUncrossableX.of_pointwise_m23 {L Φ L' Φ' : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUncrossableX D L Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hback : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L' Φ' k α₀ α → v'.ExposedMB D S → v'.WrapCrossableAt D S →
        ∃ (v : Value) (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Ty) (w₀ : Value), Ω.bindings[j]? = some (.named x, v) ∧
          Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀' α' ∧
          v.ExposedMB D S₀ ∧ v.WrapCrossableAt D S₀) :
    Env.TrackedUncrossableX D L' Φ' Ω' := by
  intro d π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx hcr
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨v, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hb₀, hr₀, htr₀, hx₀, hcr₀⟩ :=
    hback d _ x root hj hb π.projs ℓ α₀ α τ_p_0 τ_p w hr htr hx hcr
  refine h d ⟨π.pos, S₀⟩ x v ℓ' α₀' α' τ₁ τ₂ w₀
    (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hx₀ hcr₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hb₀

/-- **P3-X across the update of one binding**, from a pull-back at that binding (`hback`). -/
theorem Env.TrackedUncrossableX.update_m23 {L Φ : Nat → Finset Lifetime} {Ω : Env} {p : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.TrackedUncrossableX D L Φ Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ (k : Nat) (x : String), b = .named x →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L Φ k α₀ α → out.ExposedMB D S → out.WrapCrossableAt D S →
        ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Ty) (w₀ : Value), Read root S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧
          Env.TrackedAtD L Φ k α₀' α' ∧ root.ExposedMB D S₀ ∧ root.WrapCrossableAt D S₀) :
    Env.TrackedUncrossableX D L Φ (Ω.update p out) := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hoff := Call.EnvWrite.outOffset_eq
    (EnvWrite.base (π := ⟨p, []⟩) hl (.base rfl rfl) rfl : EnvWrite Ω ⟨p, []⟩ out (Ω.update p out))
  refine h.of_pointwise_m23 hoff fun k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hx hcr => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hj : j = p
  · subst hj
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, h₁, h₂, h₃, h₄⟩ :=
      hback k x rfl S ℓ α₀ α τ_p_0 τ_p w hr htr hx hcr
    exact ⟨root, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hget, h₁, h₂, h₃, h₄⟩
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w, hb, hr, htr, hx, hcr⟩

/-! ### Family transports -/

/-- P3-X for a family with fewer tracked lifetimes (twin of
    `Env.TrackedUncrossable.tracked_mono`). -/
theorem Env.TrackedUncrossableX.tracked_mono_m23 {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossableX D L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossableX D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ?_ hx
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · exact .inl (hm k α₀ hl₀ hn)
  · exact .inr ⟨a, ha, hm k a hla hn⟩

/-- P3-X of the outer frames (twin of `Env.TrackedUncrossable.outFrames`). -/
theorem Env.TrackedUncrossableX.outFrames_m23 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx
  exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
    (by rw [Function.iterate_succ_apply]; exact hout)
    (by rw [Function.iterate_succ_apply]; exact hb) hr htr hx

/-- P3-X from depth 0 and the outer frames' P3-X (twin of
    `Env.TrackedUncrossable.of_outFrames`). -/
theorem Env.TrackedUncrossableX.of_outFrames_m23 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∈ L 0 ∧ α₀ ∉ Φ 0) ∨ ∃ a, α = some a ∧ a ∈ L 0 ∧ a ∉ Φ 0) →
      root.ExposedMB D π.projs → ¬ root.WrapCrossableAt D π.projs)
    (h : Env.TrackedUncrossableX D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames) :
    Env.TrackedUncrossableX D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx
  cases k with
  | zero => exact h₀ π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx
  | succ k =>
      rw [Function.iterate_succ_apply] at hout hb
      exact h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx

/-- P3-X across the return of a call body (twin of
    `Env.TrackedUncrossable.callBodyReturn`). -/
theorem Env.TrackedUncrossableX.callBodyReturn_m23 {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω_b₀ Ω'' : Env} (hbody : Env.TrackedUncrossableX D L_b Φ_b Ω_b₀)
    (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k) :
    Env.TrackedUncrossableX D L Φ Ω'' :=
  (hbody.outFrames_m23.of_outFrames_eq hfin).tracked_mono_m23 fun k a ha hn =>
    ⟨hshift k ha, fun hb => hn ((hshiftΦ k a ha).mp hb)⟩

/-- P3-X at the entry of a call body, from depth 1 on (twin of
    `Env.TrackedUncrossable.callEntry`; depth 0 is the premise `h₀`). -/
theorem Env.TrackedUncrossableX.callEntry_m23 {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e : Env} (hcaller : Env.TrackedUncrossableX D L Φ Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω_e.OutsideCurFrame π → Ω_e.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∈ L_b 0 ∧ α₀ ∉ Φ_b 0) ∨ ∃ a, α = some a ∧ a ∈ L_b 0 ∧ a ∉ Φ_b 0) →
      root.ExposedMB D π.projs → ¬ root.WrapCrossableAt D π.projs) :
    Env.TrackedUncrossableX D L_b Φ_b Ω_e := by
  refine Env.TrackedUncrossableX.of_outFrames_m23 h₀ ?_
  rw [he_out]
  exact (hcaller.of_outFrames_eq hargs_out).tracked_mono_m23 fun k a ha hn => hentry k a ha hn

/-! ### Write transports -/

/-- **P3-X across a same-children node rewrite that may change a fold's lifetime arguments**
    (twin of `Env.TrackedUncrossable.envWrite_sameH`), when the new node keeps the old node's walk
    and anchor heads (`hH`, `hA`, as `Env.P3D.envWrite_same_tuD`). -/
theorem Env.TrackedUncrossableX.envWrite_sameH_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {u x : Value} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n αs' θ₀' τs vs ηs ζ φ, x = .adt T n false (some (αs', θ₀')) τs vs ηs ζ φ →
      ∃ αs θ₀, u = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    (hview : ∀ (k : Nat) (ℓ : LoanId) (α₀ : Lifetime) (α α₁ : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w → (∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) :
    Env.TrackedUncrossableX D L Φ Ω' := by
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
  refine hP3.update_m23 hget fun k x' _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr => ?_
  have hcr₀ := Value.WrapCrossableAt.write_back_same hrd hwr hc
    (Value.boxBorrowIteAlong_of_same hc hB hS) hS hK hcr
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr hc hM hrr
  refine ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, ?_,
    hx.write_back_same_m23 hrd hwr hS hH hA, hcr₀⟩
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

/-- P3-X across a same-children node rewrite (twin of `Env.TrackedUncrossable.envWrite_same`). -/
theorem Env.TrackedUncrossableX.envWrite_same_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {u x : Value} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n h τs vs ηs ζ φ, x = .adt T n false h τs vs ηs ζ φ → u = x)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    (hview : ∀ (k : Nat) (ℓ : LoanId) (α₀ : Lifetime) (α α₁ : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w → (∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) :
    Env.TrackedUncrossableX D L Φ Ω' :=
  hP3.envWrite_sameH_m23 hr hw hc hB hS
    (fun T n αs' θ₀' τs vs ηs ζ φ he => ⟨αs', θ₀', (hK T n _ τs vs ηs ζ φ he).trans he⟩) hM
    hview hH hA

/-- **P3-X across a leaf write** (twin of `Env.TrackedUncrossable.envWrite_leaf`): an exposed
    borrow is never below the leaf (`Value.ExposedMB.not_below_leaf_m23`), so its exposure pulls
    back off the written path. -/
theorem Env.TrackedUncrossableX.envWrite_leaf_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hw : EnvWrite Ω π x Ω') (hxB : ∀ e Y, ¬ x.BoxBorrowIteAlong (e :: Y))
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxK : ∀ T n αs θ₀ τs vs ηs ζ φ, x ≠ .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨u, -, hru, -, -⟩ := Write.split (show Write root₀ (W ++ []) x out by simpa using hwr)
  refine hP3.update_m23 hget fun k x' _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr => ?_
  obtain ⟨w₀, hr₀, hcr₀⟩ := Value.WrapCrossableAt.write_back_leaf hwr hxB hxS hxK hxM hrr hcr
  exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hr₀, htr,
    hx.write_back_m23 hwr hru (hx.not_below_leaf_m23 hwr hxS hxM hrr)
      (fun h => absurd h (Value.not_holds_of_noSpine_m284A hxS)), hcr₀⟩

/-- P3-X across a `⊥` insertion (twin of `Env.TrackedUncrossable.envWrite_bot`). -/
theorem Env.TrackedUncrossableX.envWrite_bot_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {c : Value} {τ_b : BC.Ty} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') : Env.TrackedUncrossableX D L Φ Ω' :=
  hP3.envWrite_leaf_m23 hw (fun e Y h => by simp [Value.BoxBorrowIteAlong] at h)
    (fun e Y h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

end BorrowCheck.LLBCA

end
