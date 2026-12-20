module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldResFlip
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure

@[expose] public section

/-!
# Landing after the End: current-frame de-reservations (C4, reading (c); round 48)

`reports/bc3-w3-r47.md` §2, reading (c) ADOPTED: a live reservation released by VML-End from a
VML (F6B-1) is realized **after** the End — in outer frames by the post-phase walk's `leafRes`,
in the current frame by D-RES (`Env.FoldResFlipStep`) as part of the End's `loans_landed`
producer. This file is the current-frame kit:

* `Env.LoansLandedOff Ω S`: `loans_landed` off a set `S` of sites (binding, path);
* `Env.ResFlipAt.landedOff`: a de-reservation at the site `(i, W)` lands everything landed before
  and removes the site from the exceptions — `RL(false)` is no hard loan and a dead end for the
  folded spines, so the loans below it are off-spine (`Value.HardLoanAt.write_back_deadEnd_tuD`);
* `Env.ResFlipAt.rlTrueCount_lt`: the realization terminates;
* `Env.realizeFlips_loansLanded`: from landing off `S`, and a D-RES available at every excepted
  site that still holds an unlanded hard loan (`hflip`), a run of D-RES steps reaches
  `loans_landed`.

Proof-only.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Landing is monotone in the anchor chains. -/
theorem Value.LandedAt.chainMono {E E' : Env} (hC : Env.ChainSubTuD E E') {root : Value}
    {P : PathElems} {α₀ : Lifetime} (h : root.LandedAt D E P α₀) : root.LandedAt D E' P α₀ := by
  rcases h with hns | hbb | harl | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl hns
  · exact .inr (.inl hbb)
  · exact .inr (.inr (.inl harl))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hC _ hc⟩

/-- Updating a binding keeps the size of the current frame. -/
theorem Env.curFrame_length_updateElems_ls {U : Finset BC.LftConstraint} :
    ∀ (l : List EnvElem) (i : Nat) (v : Value),
      (Env.curFrame ⟨Env.updateElems l i v, U⟩).bindings.length =
        (Env.curFrame ⟨l, U⟩).bindings.length
  | [], _, _ => rfl
  | .frame :: t, i, v => by simp [Env.updateElems, Env.curFrame, Env.bindings]
  | .binding b w :: t, 0, v => by simp [Env.updateElems, Env.curFrame, Env.bindings]
  | .binding b w :: t, i + 1, v => by
      have ih := Env.curFrame_length_updateElems_ls (U := U) t i v
      simp only [Env.curFrame, Env.bindings] at ih
      simp [Env.updateElems, Env.curFrame, Env.bindings, ih]

theorem Env.curFrame_length_update_ls (Ω : Env) (i : Nat) (v : Value) :
    (Ω.update i v).curFrame.bindings.length = Ω.curFrame.bindings.length :=
  Env.curFrame_length_updateElems_ls (U := Ω.upConstraints) Ω.elems i v

/-- Proof-only: **`loans_landed` off a set of sites** `S` (binding index, path): every hard loan
    `loans_landed` asks about is landed, unless it sits at a site of `S`. -/
def Env.LoansLandedOff (D : BC.DeclCtx) (Γ : LftCtx) (Ω : Env)
    (S : Nat → PathElems → Prop) : Prop :=
  ∀ (j : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[j]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    (α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen)) → ¬ S j P →
    root.LandedAt D Ω P α₀

/-- Landing off no site is `loans_landed`. -/
theorem Env.LoansLandedOff.toLanded {Γ : LftCtx} {Ω : Env}
    (h : Env.LoansLandedOff D Γ Ω fun _ _ => False) : Env.LoansLanded D Γ Ω :=
  fun j x root P α₀ hb hl hc => h j x root P α₀ hb hl hc id

/-- Proof-only: **a de-reservation at the site `(i, W)`**: the live reservation read at `W` in
    the named binding `i` becomes `RL(false)` with its current future erased. -/
def Env.ResFlipAt (Ω Ω' : Env) (i : Nat) (W : PathElems) : Prop :=
  ∃ (x : String) (root out : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Ty) (τs_l : List BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧
    Read root W (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    Write root W (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out ∧ Ω' = Ω.update i out

/-- **D-RES flips at a site.** -/
theorem Env.FoldResFlipStep.resFlipAt {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.FoldResFlipStep D Δ Γ Ω Ω') : ∃ i W, Env.ResFlipAt Ω Ω' i W := by
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, i, x, root, out, Q, T, n, αs, θ₀, τs, vs,
    ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  exact ⟨i, Q ++ .field k :: P, x, root, out, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hget,
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN),
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK, rfl⟩

/-- **A de-reservation removes a live reservation.** -/
theorem Env.ResFlipAt.rlTrueCount_lt {Ω Ω' : Env} {i : Nat} {W : PathElems}
    (h : Env.ResFlipAt Ω Ω' i W) : Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨x, root, out, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hget, hr, hw, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have h1 := EnvWrite.rlTrueCount_add (π := ⟨i, W⟩) (Ω' := Ω.update i out) (.base hl hr)
    (.base hl hw rfl)
  simp only [Value.rlTrueCount] at h1
  omega

/-- **A de-reservation keeps landing and lands its own site** (C4 (c), the current-frame
    realization): `RL(false)` is no hard loan, the loans below it are off the folded spines, and
    every other hard loan and landing witness is read back across the write (the dead-end write
    kit, `Value.HardLoanAt.write_back_deadEnd_tuD`). Round m132D: the de-reservation's own new soft
    subject (the `RL(false)` at `W`; F-QF1 (c) of `reports/bc3-inv-qfold.md`, K11″ D5, owed
    `Value.LandedFreeD W`, K-END) is the explicit hypothesis `hown` (before: the row
    `Env.P3DTransportOpen.softTransport`, deleted). Not used by the simulation (no caller outside
    this file). -/
theorem Env.ResFlipAt.landedOff {Γ : LftCtx} {Ω Ω' : Env} {i : Nat} {W : PathElems}
    (h : Env.ResFlipAt Ω Ω' i W) {S : Nat → PathElems → Prop}
    (hS : Env.LoansLandedOff D Γ Ω S)
    (hown : ∀ (x : String) (r : Value) (a : Lifetime), Ω'.bindings[i]? = some (.named x, r) →
      r.SoftLoanAt W a → r.LandedAt D Ω' W a) :
    Env.LoansLandedOff D Γ Ω' fun j P => S j P ∧ ¬ (j = i ∧ P = W) := by
  obtain ⟨x, root, out, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hget, hr, hw, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hxS : ∀ e Y, ¬ (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).FoldedSpineAlong
      (e :: Y) := fun e Y hs => by simp [Value.FoldedSpineAlong] at hs
  have hxL := (Value.inert_resLoan_tuD (vis := vis) (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (α := none)
    (β := β) (τ_p := τ_p) (τ_f := τ_f) (τs := τs_l) (v_c := v_c)).2.2.2.2.2.2.2.1
  have hhid : (Ω.update i out).hidden = Ω.hidden := EnvWrite.hidden_eq (π := ⟨i, W⟩)
    (.base hl hw rfl) (.base hl hr) rfl
  have hC : Env.ChainSubTuD Ω (Ω.update i out) :=
    Env.ChainSubTuD.iterate_of_envWrite (π := ⟨i, W⟩) (.base hl hr) (.base hl hw rfl) rfl rfl 0
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P a hb hla hcond hnS
  rw [hhid, Env.curFrame_length_update_ls] at hcond
  rw [hbs] at hb
  by_cases hj : j = i
  · subst hj
    rw [List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨hx, rfl⟩ := hb
    rcases hla with hla | hsa
    · rcases Value.HardLoanAt.write_back_deadEnd_tuD (E := Ω.update j out) hw hr hxS hxL hla with
        hL | ⟨hl₀, hlift⟩
      · exact hL
      · by_cases hPW : P = W
        · subst hPW
          obtain ⟨m, hrm, hm⟩ := hla.split_tuD
          obtain rfl := Read.det (by simpa using hrm) hw.readback
          exact absurd hm (Value.not_hardLoanAt_tuD hxL (Value.not_isLiveRes_of_noSpine_tuD hxS) a)
        · rw [hx] at hget
          exact hlift ((hS j x' root P a hget (.inl hl₀) hcond
            fun hs => hnS ⟨hs, fun h' => hPW h'.2⟩) |>.chainMono hC)
    · by_cases hPW : P = W
      · /- The de-reservation's own new soft subject (F-QF1 (c) of `reports/bc3-inv-qfold.md`,
           K11″ D5): owed `Value.LandedFreeD W`, K-END. -/
        subst hPW
        exact hown x' out a (by rw [hbs, List.getElem?_set_self hlt, hx]) hsa
      · by_cases hWP : W <+: P
        · obtain ⟨T, rfl⟩ := hWP
          cases T with
          | nil => exact absurd (List.append_nil W) hPW
          | cons e Y =>
              exact .inl fun hs => hxS e Y
                (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
        · have hs₀ : root.LandSubjectAt P a :=
            Value.LandSubjectAt.write_tuD (.inr hsa) (Write.reverse_tuD hw hr) hWP
          rw [hx] at hget
          exact ((hS j x' root P a hget hs₀ hcond fun hs => hnS ⟨hs, fun h' => hPW h'.2⟩)
            |>.write_tuD hw hr hWP (hxH := by simp [Value.HoldsLiveRes])).chainMono hC
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    exact (hS j x' r P a hb hla hcond fun hs => hnS ⟨hs, fun h' => hj h'.1⟩).chainMono hC

/-- An unlanded hard loan that `loans_landed` asks about. -/
def Env.UnlandedAt (D : BC.DeclCtx) (Γ : LftCtx) (Ω : Env) (j : Nat) (P : PathElems) : Prop :=
  ∃ (x : String) (root : Value) (α₀ : Lifetime), Ω.bindings[j]? = some (.named x, root) ∧
    root.LandSubjectAt P α₀ ∧
      (α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen)) ∧
    ¬ root.LandedAt D Ω P α₀

/-- **The current-frame realization after the End** (C4 (c)): from landing off a set of sites
    `S`, given a D-RES at every excepted site holding an unlanded hard loan in every state reached
    by D-RES steps (`hflip`), a run of D-RES steps reaches `loans_landed` (termination:
    `Env.rlTrueCount`). Round m132D: each flip's own new soft subject is landed (`hown`, see
    `Env.ResFlipAt.landedOff`). -/
theorem Env.realizeFlips_loansLanded {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {S : Nat → PathElems → Prop} (h0 : Env.LoansLandedOff D Γ Ω S)
    (hflip : ∀ Ω₁, Relation.ReflTransGen (Env.FoldResFlipStep D Δ Γ) Ω Ω₁ → ∀ j P, S j P →
      Env.UnlandedAt D Γ Ω₁ j P →
      ∃ Ω₂, Env.FoldResFlipStep D Δ Γ Ω₁ Ω₂ ∧ Env.ResFlipAt Ω₁ Ω₂ j P)
    (hown : ∀ Ω₁ Ω₂ j P, Env.ResFlipAt Ω₁ Ω₂ j P → ∀ (x : String) (r : Value) (a : Lifetime),
      Ω₂.bindings[j]? = some (.named x, r) → r.SoftLoanAt P a → r.LandedAt D Ω₂ P a) :
    ∃ Ω', Relation.ReflTransGen (Env.FoldResFlipStep D Δ Γ) Ω Ω' ∧ Env.LoansLanded D Γ Ω' := by
  suffices key : ∀ (n : Nat) (Ω₁ : Env) (S₁ : Nat → PathElems → Prop), Ω₁.rlTrueCount = n →
      Relation.ReflTransGen (Env.FoldResFlipStep D Δ Γ) Ω Ω₁ → (∀ j P, S₁ j P → S j P) →
      Env.LoansLandedOff D Γ Ω₁ S₁ →
      ∃ Ω', Relation.ReflTransGen (Env.FoldResFlipStep D Δ Γ) Ω Ω' ∧ Env.LoansLanded D Γ Ω' from
    key _ Ω S rfl .refl (fun _ _ h => h) h0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω₁ S₁ hn hreach hsub hoff
  by_cases hdone : Env.LoansLanded D Γ Ω₁
  · exact ⟨Ω₁, hreach, hdone⟩
  · have hex : ∃ j P, S₁ j P ∧ Env.UnlandedAt D Γ Ω₁ j P := by
      by_contra hno
      refine hdone fun j x root P α₀ hb hl hc => ?_
      by_contra hnl
      by_cases hs : S₁ j P
      · exact hno ⟨j, P, hs, x, root, α₀, hb, hl, hc, hnl⟩
      · exact hnl (hoff j x root P α₀ hb hl hc hs)
    obtain ⟨j, P, hs, hun⟩ := hex
    obtain ⟨Ω₂, hst, hat⟩ := hflip Ω₁ hreach j P (hsub j P hs) hun
    exact ih _ (hn ▸ hat.rlTrueCount_lt) Ω₂ _ rfl (hreach.tail hst)
      (fun j' P' h' => hsub j' P' h'.1) (hat.landedOff hoff (hown _ _ _ _ hat))

end BorrowCheck.LLBCA

end
