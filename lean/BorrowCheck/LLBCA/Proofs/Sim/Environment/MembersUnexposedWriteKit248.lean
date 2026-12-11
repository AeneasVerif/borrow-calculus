module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

/-!
# `outer_unexposed` across a write at a binding of any frame, low (round m248B)

Low in the import graph (it imports `Environment/WriteLandingKit.lean` and
`Environment/MembersUnexposedBasic.lean` only), so that producers below the P3-N kit of
`Call/Frame/TrackedNotExposed.lean` (`Reorg/Pin.lean`, …) can supply the field `outerUnexposed`
of `Env.SimInvariant` (m238I's R2):
- `Value.ExposedMB.write_back_m248B` (twin of `Value.ExposedMB.write_back_m23`, the holder
  condition of `Value.BelowBotD.write_tuD` asked instead of the row of `write_res_tuD`);
- `Write.mutBorrow_back_m248B` (verbatim twin of `Write.mutBorrow_back_m55A`);
- `Env.MembersUnexposed_m210C.update_m248B` (the stored form across the update of one binding,
  from a pull-back of exposed borrows at that binding);
- `Env.MembersUnexposed_m210C.leaf_m248B` (the write of a leaf: no folded spine below, no mutable
  borrow, no live reservation) and its instance `.pin_m248B` (Reorg-PinDeadMutableBorrow).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **An exposed borrow after a write not at or above it was exposed before** (round m248B; twin
    of `Value.ExposedMB.write_back_m23` with the holder condition `hxH` of
    `Value.BelowBotD.write_tuD`). -/
theorem Value.ExposedMB.write_back_m248B {root root' x u : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hw : Write root W x root') (hr : Read root W u)
    (hWS : ¬ W <+: S)
    (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := by
      intro h; simp [Value.HoldsLiveRes] at h) :
    root.ExposedMB D S := by
  obtain ⟨hs, hb, ha⟩ := h
  exact ⟨Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hw hr)
      fun e Y he => hWS ⟨e :: Y, he.symm⟩,
    fun hb₀ => hb (hb₀.write_tuD hw hWS hxH), fun ha₀ => ha (ha₀.write_tuD hw hWS)⟩

/-- Twin of `Write.mutBorrow_back_m55A` (round m248B, low). -/
theorem Write.mutBorrow_back_m248B {root out x u : Value} {W S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hw : Write root W x out) (hr : Read root W u)
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hW : ¬ W <+: S) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
  have hwr := Write.reverse_tuD hw hr
  by_cases hSW : S <+: W
  · obtain ⟨Z, rfl⟩ := hSW
    have hZ : Z ≠ [] := by
      rintro rfl
      exact hW (by simp)
    obtain ⟨d, d', hd, hwd, hwd'⟩ := Write.split hwr
    obtain rfl := Read.det hd hm
    obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwd hZ
    exact ⟨w₀, hwd'.readback⟩
  · obtain ⟨n', hn', hk⟩ := Write.read_not_below_tuD hwr hm hW
    rcases hk with rfl | ⟨Z, hZ, -, -⟩
    · exact ⟨w, hn'⟩
    · exact absurd ⟨Z, hZ.symm⟩ hSW

/-- **The stored form across the update of one binding** (round m248B): every exposed borrow of
    the new value pulls back to an exposed borrow of the old one with the same initial lifetime
    and the same view (or the new view is `none`), and the member lifetimes do not grow. -/
theorem Env.MembersUnexposed_m210C.update_m248B {Γ Γ' : BC.LftCtx} {Ω : Env} {p : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ (x : String), b = .named x →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        out.ExposedMB D S →
        ∃ (S₀ : PathElems) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value),
          Read root S₀ (.mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) ∧ (α = none ∨ α' = α) ∧
            root.ExposedMB D S₀)
    (hM : Env.memLfts_m210C Γ' (Ω.update p out) ⊆ Env.memLfts_m210C Γ Ω) :
    Env.MembersUnexposed_m210C D Γ' (Ω.update p out) := by
  intro k π x r ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  simp only [Env.famAt0_m210C] at htr
  by_cases hk : k = 0
  · subst hk
    simp only [if_true] at htr
    have htr₀ : ∀ α' : Option Lifetime, (α = none ∨ α' = α) →
        (α₀ ∈ Env.famAt0_m210C (Env.memLfts_m210C Γ Ω) 0 ∧
          α₀ ∉ (fun _ => (∅ : Finset Lifetime)) 0) ∨
        ∃ a, α' = some a ∧ a ∈ Env.famAt0_m210C (Env.memLfts_m210C Γ Ω) 0 ∧
          a ∉ (fun _ => (∅ : Finset Lifetime)) 0 := by
      intro α' hα'
      simp only [Env.famAt0_m210C, if_true]
      rcases htr with ⟨h₀, h₀'⟩ | ⟨a, ha, h₁, h₁'⟩
      · exact .inl ⟨hM h₀, h₀'⟩
      · rcases hα' with hn | rfl
        · rw [hn] at ha
          cases ha
        · exact .inr ⟨a, ha, hM h₁, h₁'⟩
    have ho₀ : Ω.curFrame.bindings.length ≤ π.pos := by
      have h' : (Ω.update p out).curFrame.bindings.length ≤ π.pos := ho
      rwa [Env.curFrame_bindings_length_update] at h'
    have hb' : (Ω.update p out).bindings[π.pos]? = some (.named x, r) := hb
    rw [Env.bindings_update Ω p out hget] at hb'
    by_cases hj : π.pos = p
    · rw [hj, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨S₀, α', τ₁, τ₂, w₀, hr₀, hα', hx₀⟩ := hback x rfl π.projs ℓ α₀ α τ_p_0 τ_p w hr hx
      refine h 0 ⟨π.pos, S₀⟩ x root ℓ α₀ α' τ₁ τ₂ w₀ ho₀ ?_ hr₀ (htr₀ α' hα') hx₀
      change Ω.bindings[π.pos]? = _
      rw [hj]
      exact hget
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb'
      exact h 0 π x r ℓ α₀ α τ_p_0 τ_p w ho₀ hb' hr (htr₀ α (.inr rfl)) hx
  · simp only [hk, if_false, Finset.notMem_empty, false_and, and_false, exists_false,
      or_false] at htr

/-- **`outer_unexposed` across the write of a leaf at a binding of any frame** (round m248B; twin
    of `Env.TrackedUnexposed.envWrite_leaf`): a node no folded spine passes, that is no mutable
    borrow and holds no live reservation. An exposed borrow is not at or below it; elsewhere it
    pulls back (`Value.ExposedMB.write_back_m248B`). -/
theorem Env.MembersUnexposed_m210C.leaf_m248B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hxH : ¬ x.HoldsLiveRes)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Ω.update i out) := by
  refine h.update_m248B hget (fun _ _ S ℓ' a₀ a τ₁ τ₂ w hr hx => ?_)
    (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨X, rfl⟩ := hWS
    obtain ⟨m', hm', hmX⟩ := Read.split hr
    obtain rfl := Read.det hm' hw.readback
    cases X with
    | nil => exact hxM _ _ _ _ _ _ (Read.det (.base rfl rfl) hmX)
    | cons e T =>
        exact hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hm').mp hx.1).2
  · obtain ⟨w₀, hr₀⟩ := Write.mutBorrow_back_m248B hw hm hr hWS
    exact ⟨S, a, τ₁, τ₂, w₀, hr₀, .inr rfl,
      hx.write_back_m248B hw hm hWS fun hx' => absurd hx' hxH⟩

/-- **`outer_unexposed` across Reorg-PinDeadMutableBorrow** at a binding of any frame (round
    m248B): the pinned borrow is on no folded spine (`Env.MembersUnexposed_m210C.leaf_m248B`). -/
theorem Env.MembersUnexposed_m210C.pin_m248B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {τ_c : BC.Ty} {v_c : Value}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : Write root W (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) out)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Ω.update i out) :=
  h.leaf_m248B hget hm hw (fun e Y hs => by cases e <;> simp [Value.FoldedSpineAlong] at hs)
    (fun _ _ _ _ _ _ he => by cases he) (by simp [Value.HoldsLiveRes]) hA

end BorrowCheck.LLBCA

end
