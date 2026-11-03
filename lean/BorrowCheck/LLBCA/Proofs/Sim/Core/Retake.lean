module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCContext

@[expose] public section

/-! # The context `Γ ◁ Γ'` after a call -/

namespace BorrowCheck.LLBCA

/-- `Γ ◁ Γ'`: the visible lifetimes of `Γ` and the hidden lifetimes of `Γ'` are live,
    with the frozen lifetimes and the constraints of `Γ`. -/
theorem LftCtx.retake_sets {Γ : LftCtx} (Γ' : LftCtx) (hw : Γ.HiddenCtxWf) :
    (Γ.retake Γ').live = (Γ.live \ Γ.hidden) ∪ Γ'.hidden ∧ (Γ.retake Γ').frozen = Γ.frozen ∧
      (Γ.retake Γ').constraints = Γ.constraints := by
  have hrec : Γ.frozen ⊆ (Γ.live \ Γ.hidden) ∪ Γ'.hidden ∧
      ∀ c ∈ Γ.constraints, c.shorter ∈ (Γ.live \ Γ.hidden) ∪ Γ'.hidden ∧
        c.longer ∈ (Γ.live \ Γ.hidden) ∪ Γ'.hidden :=
    ⟨fun x hx => Finset.mem_union_left _ (hw.record.1 hx), fun c hc =>
      ⟨Finset.mem_union_left _ (hw.record.2 c hc).1,
        Finset.mem_union_left _ (hw.record.2 c hc).2⟩⟩
  simp only [LftCtx.retake, bcLftCtxRecord]
  rw [dif_pos hrec]
  exact ⟨rfl, rfl, rfl⟩

/-- `Γ ◁ Γ'` has well-formed hidden lifetimes when those of `Γ'` are not visible in
    `Γ`. -/
theorem LftCtx.retake_hiddenCtxWf {Γ : LftCtx} (Γ' : LftCtx) (hw : Γ.HiddenCtxWf)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) : (Γ.retake Γ').HiddenCtxWf := by
  have h := LftCtx.retake_sets Γ' hw
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [h.1]
    exact Finset.mem_union_right _ hz
  · rw [h.2.1]
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    exact hdisj z (Finset.mem_inter.mp hz).1 (hw.record.1 (Finset.mem_inter.mp hz).2)
  · intro a b hc
    rw [h.2.2] at hc
    exact ⟨fun hz => hdisj a hz (hw.record.2 _ hc).1,
      fun hz => hdisj b hz (hw.record.2 _ hc).2⟩

/-- `toBC(Γ ◁ Γ')` is `toBC(Γ)` when the hidden lifetimes of `Γ'` are not visible in
    `Γ`. -/
theorem LftCtx.retake_toBC {Γ : LftCtx} (Γ' : LftCtx) (hw : Γ.HiddenCtxWf)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) : (Γ.retake Γ').toBC = Γ.toBC := by
  have h := LftCtx.retake_sets Γ' hw
  have hwr := LftCtx.retake_hiddenCtxWf Γ' hw hdisj
  apply bcLftCtx_ext
  · rw [hwr.toBC_live, h.1, hw.toBC_live]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact hx
      · exact absurd hx hn
    · intro hx
      exact ⟨Or.inl hx, fun hz => hdisj x hz (Finset.mem_sdiff.mpr hx)⟩
  · rw [hwr.toBC_frozen, h.2.1, hw.toBC_frozen]
  · rw [hwr.toBC_constraints, h.2.2, hw.toBC_constraints]

/-- A lifetime order between frozen lifetimes holds in `Γ` iff it holds in `Γ ◁ Γ'`:
    both have the BC view `toBC(Γ)`, which derives exactly the orders between visible
    lifetimes. -/
theorem LftCtx.retake_lftLe_frozen_iff {Γ : LftCtx} (Γ' : LftCtx) (hw : Γ.HiddenCtxWf)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) {a b : Lifetime}
    (ha : a ∈ Γ.frozen) :
    BC.LftLe Γ.toLftCtx (some a) (some b) ↔ BC.LftLe (Γ.retake Γ').toLftCtx (some a) (some b) := by
  have hwr := LftCtx.retake_hiddenCtxWf Γ' hw hdisj
  have hto := LftCtx.retake_toBC Γ' hw hdisj
  have hle : ∀ {Ξ : LftCtx}, Ξ.HiddenCtxWf → BC.Ctx.Le Ξ.toLftCtx Ξ.toBC := fun hΞ =>
    ⟨fun c hc => .assum (by rw [hΞ.toBC_constraints]; exact hc),
      fun x hx => .mem fun hl => hx (hΞ.live hl)⟩
  have haV : a ∈ Γ.live \ Γ.hidden := hw.record.1 ha
  constructor
  · intro h
    have h' := (hle hw).lftLe h
    rw [← hto] at h'
    refine hwr.lftLe h' ?_
    intro z hz he
    cases he
    exact hdisj a hz haV
  · intro h
    have h' := (hle hwr).lftLe h
    rw [hto] at h'
    refine hw.lftLe h' ?_
    intro z hz he
    cases he
    exact (Finset.mem_sdiff.mp haV).2 hz

/-- `Γ` and `Γ ◁ Γ'` have the same frozen part. -/
theorem LftCtx.retake_frozenOnly {Γ : LftCtx} (Γ' : LftCtx) (hw : Γ.HiddenCtxWf)
    (hdisj : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden) :
    (Γ.retake Γ').toLftCtx.frozenOnly = Γ.toLftCtx.frozenOnly := by
  have h := LftCtx.retake_sets Γ' hw
  apply bcLftCtx_ext
  · exact h.2.1
  · exact h.2.1
  · simp only [BC.LftCtx.frozenOnly]
    rw [h.2.1]
    ext c
    simp only [Finset.mem_filter]
    refine and_congr_right fun hc => ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
    exact (LftCtx.retake_lftLe_frozen_iff Γ' hw hdisj (Finset.mem_product.mp hab).1).symm

end BorrowCheck.LLBCA

end
