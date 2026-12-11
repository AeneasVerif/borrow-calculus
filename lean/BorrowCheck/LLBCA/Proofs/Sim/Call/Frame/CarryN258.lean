module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExitPass252
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXPrep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaiseMembers252
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.MembersRefine258
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposedExpand248

/-!
# P3-N twins of the remaining P3-X carry producers (round m258B, for m238I's R5)

Family-agnostic P3-N (`Env.TrackedUnexposed`) twins of P3-X transports that the per-depth carry
of `Call.OutcomeCarry` / `PreparedReorgFrameResult` reads and that had no N twin yet
(`reports/bc3-wB-m258.md`, the return):
- the fold pass: `Env.TrackedUnexposed.raise_m258B` (a header raise under clause 4 of the RAISE
  certificate, family form of `Env.MembersUnexposed_m210C.raise_m252B`),
  `Env.RaiseStepOuter_m174C.tuN_m258B`, `Env.FoldPassMove.tuN_m258B` (twin of
  `Env.FoldPassMove.tuX_m144A`), `Env.FoldPassReach.tuN_m258B`;
- the checked refinements: `Env.TrackedUnexposed.envWrite_cyclicRepr_m258B` (spine-fixed,
  `Value.ExposedMB.of_spineFixed_m258B`), `…shrBorrow_retype_m258B`, `…directRefine_m258B`,
  `…refine_m258B`, `…initialPreparation_m258B`, `…cyclicPreparation_m258B` (twins of
  `TrackedUncrossableXPrep.lean`);
- the symbolic expansion: `Env.TrackedUnexposed.expandFn_m258B` (twin of
  `Env.TrackedUncrossableX.expandFn_m23`).
No user yet. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The fold pass -/

/-- **P3-N across a header raise at a binding of any frame, under clause 4** (family form of
    `Env.MembersUnexposed_m210C.raise_m252B`): the raise keeps the children and writes no
    borrow; an exposed borrow after it was exposed before (clause 4 carries deep `⊥` forward). -/
theorem Env.TrackedUnexposed.raise_m258B {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} {W : PathElems} {T₁ : String} {n₁ : Nat}
    {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value}
    {ηs₁ : List Lifetime} {φ₁ : Bool}
    (h : Env.TrackedUnexposed D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrd : Read root W (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hwr : Write root W (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out)
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁) :
    Env.TrackedUnexposed D L Φ (Ω.update i out) := by
  have hS : ∀ Y, (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y →
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y := by
    intro Y hY
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using hY
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  refine h.update hget (fun _ _ _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx => ?_)
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) hrr
  have hx₀ : root.ExposedMB D S :=
    ⟨Value.FoldedSpineAlong.write_back_same hrd hwr hS hx.1,
      fun hb => hx.2.1 (hb.write_raise_m224B hwr hrd hloc),
      fun ha => hx.2.2 (ha.write_adtRaise_m177B hwr hrd)⟩
  rcases hα with rfl | hSW
  · exact ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, htr, hx₀⟩
  · subst hSW
    cases Read.det hwr.readback hrr

/-- **P3-N across the fold pass's outer RAISE** (twin of `Env.RaiseStepOuter_m174C.tuX`): the
    raise of the folded value at the field path of an anchor, under clause 4
    (`Env.RaiseCert_m174C.local_m252B`). No family-relative hypothesis is needed. -/
theorem Env.RaiseStepOuter_m174C.tuN_m258B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨hstep, hcert, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  have hrd : Read root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwr : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  exact hP3.raise_m258B hget hrd hwr (hcert.local_m252B hk hget hrK hwK rfl hrc hwP)

/-- **P3-N across one move of the fold pass** (twin of `Env.FoldPassMove.tuX_m144A`): `cur` by
    `of_outFrames_eq`, PIN by `envWrite_leaf`, WRAP / WRAP-Rt / WRAP-LEAF by `envWrite_bot`, NORM
    by `mbNone_m243A`, DEAD-RIGHT-F by `leafWrite_m243A`, act-WRAP / act-WRAP-DR by the exit
    pass's N twins, RAISE by `Env.RaiseStepOuter_m174C.tuN_m258B`. No row. -/
theorem Env.FoldPassMove.tuN_m258B {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldPassMove D Δ Γ₀ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  cases h with
  | cur hout => exact hP3.of_outFrames_eq hout
  | pin _ hw _ =>
      exact hP3.envWrite_leaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | wrap hw _ =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
        hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)
  | norm hn _ =>
      obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
        f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hn
      obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      exact hP3.mbNone_m243A hget hr hw
  | deadRight hd _ => exact hd.tuN_m243A L Φ hP3
  | actWrap hA => exact Env.ExitWrapStep.tuN_m243A (.inl hA) L Φ hP3
  | wrapRt hw =>
      obtain ⟨i, W, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -, hget,
        -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)
  | raise hr => exact hr.tuN_m258B L Φ hP3
  | actWrapDR hA _ => exact Env.ExitWrapDRStep.tuN_m243A (.inl hA) L Φ hP3
  | wrapLeaf hw =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, -, hrK,
        hwK, -, hrc, hwP, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)

/-- **P3-N across the states the fold pass reaches** (twin of `Env.FoldPassReach.tuX_m144A`). -/
theorem Env.FoldPassReach.tuN_m258B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {E Ω₁ : Env}
    (h : Env.FoldPassReach D Δ Γ₀ A E Ω₁) (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ E) : Env.TrackedUnexposed D L Φ Ω₁ := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih => exact hs.2.tuN_m258B L Φ ih

/-! ### The checked refinements -/

/-- **P3-N across the replacement of a whole binding by a spine-fixed cyclic representation**
    (twin of `Env.TrackedUncrossableX.envWrite_cyclicRepr_m23`; only `Value.SpineFixed` is read). -/
theorem Env.TrackedUnexposed.envWrite_cyclicRepr_m258B {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hP3 : Env.TrackedUnexposed D L Φ Ω) (hl : Ω.lookup i = some v) (hsf : Value.SpineFixed v v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Env.TrackedUnexposed D L Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = v at hroot
  subst hroot
  refine hP3.update hget fun _ _ _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx => ?_
  obtain ⟨-, hback, -⟩ := hsf.path_m21 hx.1
  obtain ⟨y, hy, hyy⟩ := hback _ hrr
  cases hyy with
  | inert _ hx' _ _ => exact (hx' .deref trivial).elim
  | mutBorrow => exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, _, hy, htr, hx.of_spineFixed_m258B hsf⟩

/-- **P3-N across the rewrite of one shared borrow's type annotations** (twin of
    `Env.TrackedUncrossableX.shrBorrow_retype_m23`): a leaf write. -/
theorem Env.TrackedUnexposed.shrBorrow_retype_m258B {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {i : Nat} {v v' : Value} {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ'₀ τ' : BC.Ty} {α : Option Lifetime} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (hl : Ω.lookup i = some v) (hwv : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ') v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Env.TrackedUnexposed D L Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  exact hP3.envWrite_leaf (π := ⟨i, Pi⟩) (.base hl hwv rfl)
    (fun e Y hY => by simp [Value.FoldedSpineAlong] at hY) (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N across one checked refinement step** (twin of
    `Env.TrackedUncrossableX.directRefine_m23`). -/
theorem Env.TrackedUnexposed.directRefine_m258B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (h : DirectRefine D Δ Γ Ω Ω') : Env.TrackedUnexposed D L Φ Ω' := by
  cases h with
  | physical hl _ _ _ _ hw hi _ =>
      cases hw with
      | base _ _ hΩ =>
          subst hΩ
          exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hi)
  | initial hl _ _ _ hwv _ hw => exact hP3.shrBorrow_retype_m258B hl hwv hw
  | current hl _ _ _ _ hwv _ hw => exact hP3.shrBorrow_retype_m258B hl hwv hw
  | cyclic hl _ _ _ _ _ hw hsf => exact hP3.envWrite_cyclicRepr_m258B hl hsf hw

/-- P3-N across a checked refinement (twin of `Env.TrackedUncrossableX.refine_m23`). -/
theorem Env.TrackedUnexposed.refine_m258B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  induction h with
  | refl h => exact h ▸ hP3
  | step h₁ _ ih => exact ih (hP3.directRefine_m258B h₁)

/-- P3-N across the initial preparation. -/
theorem Env.TrackedUnexposed.initialPreparation_m258B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' :=
  Env.TrackedUnexposed.refine_m258B h.refinement hP3

/-- P3-N across the cyclic preparation. -/
theorem Env.TrackedUnexposed.cyclicPreparation_m258B {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' :=
  Env.TrackedUnexposed.refine_m258B h.refinement hP3

/-! ### The symbolic expansion -/

/-- **P3-N across a symbolic expansion** whose guards on `s` agree with `c` (twin of
    `Env.TrackedUncrossableX.expandFn_m23`; the proof of
    `Env.MembersUnexposed_m210C.expandFn_m248B` at any family). -/
theorem Env.TrackedUnexposed.expandFn_m258B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (s : SymbolicId) (c : Bool) (hD : D.WellFormed) (hg : Ω.GuardsAgree s c)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.expandFn s c) := by
  intro d π x root' ℓ α₀ α τ₁ τ₂ w' ho hb hr htr hx
  rw [Call.Env.iterate_outFrames_expandFn] at ho hb
  have ho' : ∀ P, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, P⟩ := by
    intro P
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.expand_curFrame, Env.expand_bindings, List.length_map] at ho
    exact ho
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgr : root.GuardsAgree s c := by
    intro P b' w τ_i_0 τ hite
    have hv' := hv
    rw [Env.iterate_outFrames_getElem?] at hv'
    have hl : Ω.lookup (Call.Env.outOffset d Ω + π.pos) = some root := by
      simp [Env.lookup, hv']
    exact hg (π := ⟨Call.Env.outOffset d Ω + π.pos, P⟩) (.base hl hite)
  obtain ⟨y, hy, hEy, hgy⟩ := Value.read_back_expandFn s c root π.projs hr
  obtain ⟨τ₁', τ₂', w, rfl, -⟩ := Value.mutBorrow_of_expandFn hgy hEy
  exact hP3 d ⟨π.pos, root.backProjs s π.projs⟩ x root ℓ α₀ α τ₁' τ₂' w (ho' _) hv hy htr
    (hx.of_expandFn_m23 hD hr hgr)

end BorrowCheck.LLBCA

end
