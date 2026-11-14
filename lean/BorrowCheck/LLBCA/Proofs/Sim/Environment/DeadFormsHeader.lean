module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.StructPathInv

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Header typing of a dead mutable borrow (R27.10 F2)

`reports/bc3-hcs-design-v17.md` R27.10 §1. A dead mutable borrow is typed against its BC header
`&β mut (P | C)` (`Env.BCHeaderAt`): `w ≤ C` and `P ≤ τ_p` (`Env.headerTypingDeadB`). Hence
its give-back form holds in every weakening of `Γ` in which the header is good, `C ≤ P`
(`Env.headerForm_of_targetB`). -/

/-! ### Visible positions read through BC structural heads -/

theorem Value.VisibleAlong.deref_inv {v : Value} {Q : PathElems}
    (h : v.VisibleAlong (.deref :: Q)) :
    (∃ ℓ α₀ α τ_p_0 τ_p w, v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ w.VisibleAlong Q) ∨
      (∃ w, v = .box w ∧ w.VisibleAlong Q) := by
  unfold Value.VisibleAlong at h
  split at h
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next ℓ α₀ α τ_p_0 τ_p w Pi heq =>
    injection heq with _ hQ
    subst hQ
    exact .inl ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, h⟩
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next w Pi heq =>
    injection heq with _ hQ
    subst hQ
    exact .inr ⟨w, rfl, h⟩
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next => exact h.elim

theorem Value.VisibleAlong.field_inv {v : Value} {i : Nat} {Q : PathElems}
    (h : v.VisibleAlong (.field i :: Q)) :
    (∃ vs w, v = .tuple vs ∧ vs[i]? = some w ∧ w.VisibleAlong Q) ∨
      (∃ T n αs τs vs ηs ζ φ w, v = .adt T n true αs τs vs ηs ζ φ ∧ vs[i]? = some w ∧
        w.VisibleAlong Q) := by
  unfold Value.VisibleAlong at h
  split at h
  next =>
    rename_i heq
    simp at heq
  next vs j Pi heq =>
    injection heq with he hQ
    injection he with hj
    subst hQ hj
    obtain ⟨w, hw, hv⟩ := h
    exact .inl ⟨vs, w, rfl, hw, hv⟩
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next =>
    rename_i heq
    simp at heq
  next T n αs τs vs ηs ζ φ j Pi heq =>
    injection heq with he hQ
    injection he with hj
    subst hQ hj
    obtain ⟨w, hw, hv⟩ := h
    exact .inr ⟨T, n, αs, τs, vs, ηs, ζ, φ, w, rfl, hw, hv⟩
  next =>
    rename_i heq
    simp at heq
  next => exact h.elim

/-- Reading below a structural head: the child read along `e :: Q` is the read along `Q` from the
    child. -/
theorem Read.tail_of_head {v c t : Value} {e : PathElem} {Q : PathElems}
    (hc : Read v [e] c) (hr : Read v (e :: Q) t) : Read c Q t := by
  obtain ⟨x, h1, h2⟩ := Read.split (π₀ := [e]) (π₁ := Q) hr
  rw [Read.det h1 hc] at h2
  exact h2

theorem Value.VisibleAlong.structAt_toBC_deref {v t : Value} {R : BC.PathElems}
    (hvis : v.VisibleAlong (.deref :: R.toLLBCA)) (hr : Read v (.deref :: R.toLLBCA) t)
    (ih : ∀ {w t : Value}, w.VisibleAlong R.toLLBCA → Read w R.toLLBCA t →
      BC.Ty.StructAt w.toBC R t.toBC) :
    BC.Ty.StructAt v.toBC (.deref :: R) t.toBC := by
  rcases Value.VisibleAlong.deref_inv hvis with ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hw⟩ | ⟨w, rfl, hw⟩
  · simp only [Value.toBC]
    exact .mutBorrow (ih hw (Read.tail_of_head (.derefMutBorrow rfl rfl (.base rfl rfl)) hr))
  · simp only [Value.toBC]
    exact .box (ih hw (Read.tail_of_head (.derefBox rfl rfl (.base rfl rfl)) hr))

theorem Value.VisibleAlong.structAt_toBC_field {v t : Value} {i : Nat} {R : BC.PathElems}
    (hvis : v.VisibleAlong (.field i :: R.toLLBCA)) (hr : Read v (.field i :: R.toLLBCA) t)
    (ih : ∀ {w t : Value}, w.VisibleAlong R.toLLBCA → Read w R.toLLBCA t →
      BC.Ty.StructAt w.toBC R t.toBC) :
    BC.Ty.StructAt v.toBC (.field i :: R) t.toBC := by
  rcases Value.VisibleAlong.field_inv hvis with
    ⟨vs, w, rfl, hget, hw⟩ | ⟨T, n, αs, τs, vs, ηs, ζ, φ, w, rfl, hget, hw⟩
  · simp only [Value.toBC]
    exact .tuple (by simp [hget])
      (ih hw (Read.tail_of_head (.fieldTuple rfl hget rfl (.base rfl rfl)) hr))
  · simp only [Value.toBC]
    exact .cons (by simp [hget])
      (ih hw (Read.tail_of_head (.fieldAdt rfl hget rfl (.base rfl rfl)) hr))

/-- Along a position visible from `v` that a type reads through structural heads, the BC view of
    `v` reads the BC view of the target through structural heads. -/
theorem Value.VisibleAlong.structAt_toBC {τ u : BC.Ty} {R : BC.PathElems}
    (hst : BC.Ty.StructAt τ R u) :
    ∀ {v t : Value}, v.VisibleAlong R.toLLBCA → Read v R.toLLBCA t →
      BC.Ty.StructAt v.toBC R t.toBC := by
  induction hst with
  | nil =>
      intro v t _ hr
      rw [Read.det hr (.base rfl rfl)]
      exact .nil
  | box _ ih =>
      intro v t hvis hr
      exact Value.VisibleAlong.structAt_toBC_deref hvis hr ih
  | mutBorrow _ ih =>
      intro v t hvis hr
      exact Value.VisibleAlong.structAt_toBC_deref hvis hr ih
  | tuple _ _ ih =>
      intro v t hvis hr
      exact Value.VisibleAlong.structAt_toBC_field hvis hr ih
  | cons _ _ ih =>
      intro v t hvis hr
      exact Value.VisibleAlong.structAt_toBC_field hvis hr ih

/-! ### Header typing -/

/-- TODO(merge-v?): Subtype-MutableBorrow-Dead-Right (new upstream rule) relates
    `&α mut (τ_p | τ_c)` to any compatible `&β mut (P | C)` with `β` dead and the source
    forgettable; it does not compare the components. The inversions below
    (`SubtypeTF.mutBorrow_none_inv`, `SubtypeTF.mutBorrow_inv`) need them. Verdict: FALSE as
    stated. Counterexample: `x, y` live and unrelated, `τ_p = τ_c = &x i32`, `P = C = &y i32`,
    `β = ∅`: the source is forgettable and compatible with the target, but `P ≤ τ_p` needs
    `y ≥ x`. Owed: the header-typing consumers must exclude a header reached by Dead-Right (e.g.
    from the LLBCα well-formedness of the borrow, which then holds a dead borrow value). -/
theorem SubtypeTF.mutBorrow_inv_deadRight {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    (hdead : BC.LftDead Γ β) (hf : BC.Forgettable D Δ Γ Α false (.mutBorrow α τ_p τ_c))
    (hPC : BC.Compat D P C) :
    BC.LftGe Γ α β ∧ BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c C ∧
      BC.Subtype D Δ Γ ∅ P τ_p := by
  sorry

/-- TODO(merge-v?): the header typing of a mutable borrow read inside a folded value's field when
    a mutable borrow crossed by the structural path is related to the field type only by
    Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`, third outcome of
    `BC.SubtypeTF.structPath_inv` after the merge). Verdict: FALSE as stated (below a borrow
    related by Dead-Right the contents are unconstrained, as in
    `SubtypeTF.mutBorrow_inv_deadRight`). Owed: as there. -/
theorem SubtypeTF.headerTyping_deadRightAlong {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {σ τf : BC.Ty} {R : BC.PathElems} {α : Option Lifetime}
    {b : Option BC.LftVar} {τ_p wc P C : BC.Ty}
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τf R)
    (hσR : σ.StructAt R (.mutBorrow α τ_p wc)) (hstτ : τf.StructAt R (.mutBorrow b P C)) :
    ∃ Α' : BC.LftSet, BC.LftGe Γ α (BC.LftVar.toFree? b) ∧
      BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α') wc C ∧ BC.Subtype D Δ Γ ∅ P τ_p := by
  sorry

/-- Inversion of a trans-free subtyping between mutable borrows with a dead source view, at any
    index: the current is below the target current and the target promise below the promise,
    both at the empty index. -/
theorem SubtypeTF.mutBorrow_none_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) :
    BC.Subtype D Δ Γ ∅ τ_c C ∧ BC.Subtype D Δ Γ ∅ P τ_p := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  | mutBorrow h0 h1 _ hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨hα, rfl, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      rename_i α' _ _ _
      cases α' with
      | some a => simp at hα
      | none =>
          exact ⟨hc.toSubtype.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe (.emptyDead rfl) h), hp.toSubtype⟩
  | mutBorrowDeadRight h1 hdead hf hPC _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨-, rfl, rfl⟩ := h1
      obtain ⟨-, hc, hp⟩ := SubtypeTF.mutBorrow_inv_deadRight hdead hf hPC
      exact ⟨hc.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe (.emptyDead rfl) h), hp⟩
  | _ => simp only [reduceCtorEq] at *

/-! ### Header typing, live and dead (R27.11 §1.1, R27.12 §1) -/

/-- Inversion of a trans-free subtyping between mutable borrows, at any index and any source view:
    the target view is below the source view, the current is below the target current at the
    filtered index, and the target promise is below the promise at `∅`. -/
theorem SubtypeTF.mutBorrow_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β P C)) :
    BC.LftGe Γ α β ∧ BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c C ∧
      BC.Subtype D Δ Γ ∅ P τ_p := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨hαβ, rfl, rfl⟩ := he
      have hαβ' := congrArg BC.LftVar.toFree? hαβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hαβ'
      subst hαβ'
      exact ⟨.reflOld rfl, .reflOld rfl, .reflOld rfl⟩
  | mutBorrow h0 h1 hge hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨hα, rfl, rfl⟩ := h0
      obtain ⟨hβ, rfl, rfl⟩ := h1
      have hα' := congrArg BC.LftVar.toFree? hα
      have hβ' := congrArg BC.LftVar.toFree? hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα' hβ'
      subst hα' hβ'
      exact ⟨hge, hc.toSubtype, hp.toSubtype⟩
  | mutBorrowDeadRight h1 hdead hf hPC _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨hβ, rfl, rfl⟩ := h1
      have hβ' := congrArg BC.LftVar.toFree? hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hβ'
      subst hβ'
      exact SubtypeTF.mutBorrow_inv_deadRight hdead hf hPC
  | _ => simp only [reduceCtorEq] at *

/-- **Header typing, live or dead** (R27.11 §1.1; R27.12 §1 / r276 F1). A mutable borrow
    `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` at a position with BC header `&β mut (P | C)` has, in
    `Γ^Ω = hctx(Γ, Ω)`, the header view below its view (`β ≤ α`), `P ≤ τ_p` at `∅`, and `w ≤ C` at
    the index `filterLe(α, Α)` for some `Α` (the index reached along the header path). For a dead
    borrow the index is `∅` (`Env.headerTypingDeadB`); for a live one it is in general not.
    * Visible: the header is the borrow's own BC view `&α mut (τ_p | w)`.
    * Field of an unanchored fold: the fold's field typing read along the structural remainder
      (`SubtypeTF.structPath_inv`), then Subtype-MutableBorrow inversion. -/
theorem Env.headerTypingB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hD : D.WellFormed) (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C) :
    ∃ Α : BC.LftSet, BC.LftGe (Env.hctx Γ Ω) α β ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α) w.toBC C ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ P τ_p := by
  cases hh with
  | visible _ hread hv =>
      rw [EnvRead.det hread hr] at hv
      simp only [Value.toBC] at hv
      have hrefl : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅
          (.mutBorrow α τ_p w.toBC) (.mutBorrow β P C) := hv ▸ BC.SubtypeTF.refl rfl
      exact ⟨∅, SubtypeTF.mutBorrow_inv hrefl⟩
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs _ hfold hk hvisR hd hτf hstτ =>
      obtain ⟨pos, projs⟩ := π_b
      obtain ⟨pf, qf⟩ := π_f
      simp only at hpos hprojs
      subst hpos hprojs
      obtain ⟨x, hx, hxr⟩ := EnvRead.split hr
      rw [EnvRead.det hx hfold] at hxr
      have hreadR : Read v R.toLLBCA (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
        Read.tail_of_head (.fieldAdt rfl hk rfl (.base rfl rfl)) hxr
      have hwfold := Env.wellFormed_read_at hbw hfold hD
      obtain ⟨T_d', hd', -, -, -, -, -, -, hlenf, -, hhas, hvals, -⟩ := hwfold
      obtain rfl := hd.unique hd'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
        at hlenf hhas
      obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨hkτ, hτk⟩ := List.getElem?_eq_some_iff.mp hτf
      have htype := hhas trivial k hkv hkτ
      simp only [BC.LftCtx.killOpt, hvk, hτk] at htype
      have hwfv := Values.WellFormed.get hvals k hkv
      rw [hvk] at hwfv
      have hσc : v.toBC.Closed := hwfv.toBC_closed
      have hwfσ : v.toBC.WellFormed D Δ.toBC := hwfv.toBC.toWF hσc
      have hτc : τf.Closed := (htype.closed_iff hD).mp hσc
      have hTF := BC.Subtype.toTransFreeRec hD hwfσ hσc hτc htype
      have hσR := Value.VisibleAlong.structAt_toBC hstτ hvisR hreadR
      rcases BC.SubtypeTF.structPath_inv hσR hwfσ hTF with
        ⟨τu, hst, hsub, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ | hdr
      · cases hst.det hstτ
        simp only [Value.toBC] at hsub
        exact ⟨_, SubtypeTF.mutBorrow_inv hsub⟩
      · subst hQ
        exact absurd (hstτ.prefix_structHead hst) hn
      · simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] using
          SubtypeTF.headerTyping_deadRightAlong hdr (by simpa only [Value.toBC] using hσR) hstτ

/-- **The derived form of a header-ful borrow** (R27.11 §1.1, R27.12 §1). Let
    `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` sit under the BC header `&β mut (P | C)`. In every context `Ξ`
    above `Γ^Ω` in which the view `α` is dead and the header is good (`C ≤ P`), the give-back form
    `Ξ ⊢ w : τ_p` holds. This covers the kill-step and view-kill-step clauses of a live borrow and
    every clause of a dead one (`α = none`); it does **not** give the full form of a live borrow
    (r276 F1). `Ξ` is the consumer's actual context: a killed context, or an outer-frame context,
    provided it is above `Γ^Ω`. -/
theorem Env.headerFormB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hD : D.WellFormed) (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ) (hdead : BC.LftDead Ξ α)
    (hCP : BC.Subtype D Δ.toBC Ξ ∅ C P) :
    HasType D Δ Ξ ∅ w τ_p := by
  obtain ⟨Α, -, hwC, hPτ⟩ := Env.headerTypingB hD hbw hr hh
  have hwC' : BC.Subtype D Δ.toBC Ξ ∅ w.toBC C :=
    (hwC.mono hle).to_empty_alpha fun b hb =>
      hdead.leDead (hle.lftLe (BC.LftSet.le_of_mem_filterLe hb))
  exact BC.Subtype.trans hwC' (BC.Subtype.trans hCP (hPτ.mono hle))

/-- **Header typing** (R27.10 F2): a dead mutable borrow `MB(ℓ, α₀, ∅, τ_p_0, τ_p, w)` at a
    position with BC header `&β mut (P | C)` has `w ≤ C` and `P ≤ τ_p` in `Γ^Ω = hctx(Γ, Ω)`,
    where the bindings of an environment well formed in `Γ` are typed.
    * Visible: the header is the borrow's own BC view `&∅ mut (τ_p | w)`.
    * Field of an unanchored fold: the fold's field typing (`Value.WellFormed`, folded clause,
      `ζ = none`) read along the structural remainder (`SubtypeTF.structPath_inv`), then
      Subtype-MutableBorrow inversion. -/
theorem Env.headerTypingDeadB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {P C : BC.Ty}
    (hD : D.WellFormed) (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC C ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ P τ_p := by
  cases hh with
  | visible _ hread hv =>
      obtain ⟨pos, projs⟩ := π_b
      rw [EnvRead.det hread hr] at hv
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hv
      obtain ⟨-, rfl, rfl⟩ := hv
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs _ hfold hk hvisR hd hτf hstτ =>
      -- the borrow is read along `R` from the field value
      obtain ⟨pos, projs⟩ := π_b
      obtain ⟨pf, qf⟩ := π_f
      simp only at hpos hprojs
      subst hpos hprojs
      obtain ⟨x, hx, hxr⟩ := EnvRead.split hr
      rw [EnvRead.det hx hfold] at hxr
      have hreadR : Read v R.toLLBCA (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
        Read.tail_of_head (.fieldAdt rfl hk rfl (.base rfl rfl)) hxr
      -- the field typing of the unanchored fold
      have hwfold := Env.wellFormed_read_at hbw hfold hD
      obtain ⟨T_d', hd', -, -, -, -, -, -, hlenf, -, hhas, hvals, -⟩ := hwfold
      obtain rfl := hd.unique hd'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
        at hlenf hhas
      obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨hkτ, hτk⟩ := List.getElem?_eq_some_iff.mp hτf
      have htype := hhas trivial k hkv hkτ
      simp only [BC.LftCtx.killOpt, hvk, hτk] at htype
      have hwfv := Values.WellFormed.get hvals k hkv
      rw [hvk] at hwfv
      have hσc : v.toBC.Closed := hwfv.toBC_closed
      have hwfσ : v.toBC.WellFormed D Δ.toBC := hwfv.toBC.toWF hσc
      have hτc : τf.Closed := (htype.closed_iff hD).mp hσc
      have hTF := BC.Subtype.toTransFreeRec hD hwfσ hσc hτc htype
      have hσR := Value.VisibleAlong.structAt_toBC hstτ hvisR hreadR
      rcases BC.SubtypeTF.structPath_inv hσR hwfσ hTF with
        ⟨τu, hst, hsub, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ | hdr
      · cases hst.det hstτ
        simp only [Value.toBC] at hsub
        exact SubtypeTF.mutBorrow_none_inv hsub
      · subst hQ
        exact absurd (hstτ.prefix_structHead hst) hn
      · obtain ⟨Α', -, hwC, hPτ⟩ := SubtypeTF.headerTyping_deadRightAlong hdr (by simpa only [Value.toBC] using hσR) hstτ
        exact ⟨hwC.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe (.emptyDead rfl) h),
          hPτ⟩

/-- **The form in a weakening with a good header** (R27.10 F2): if the header `&β mut (P | C)`
    of a dead mutable borrow is good, `C ≤ P`, in some `Γ'` above `Γ^Ω`, its give-back typing
    `w : τ_p` holds in `Γ'` (`Env.headerTypingDeadB`, monotonicity, transitivity). It needs no
    dead-forms hypothesis: it applies to exempt and non-exempt borrows alike. -/
theorem Env.headerForm_of_targetB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {P C : BC.Ty}
    (hD : D.WellFormed) (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : Ω.BCHeaderAt D π_b β P C)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    (hCP : BC.Subtype D Δ.toBC Γ' ∅ C P) :
    HasType D Δ Γ' ∅ w τ_p := by
  obtain ⟨hwC, hPτ⟩ := Env.headerTypingDeadB hD hbw hr hh
  exact BC.Subtype.trans (hwC.mono hle) (BC.Subtype.trans hCP (hPτ.mono hle))

end BorrowCheck.LLBCA

end
