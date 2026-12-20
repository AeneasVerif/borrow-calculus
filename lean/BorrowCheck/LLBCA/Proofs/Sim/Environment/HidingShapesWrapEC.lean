module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWrapV

@[expose] public section

/-! # WRAP-V-F for the EC invariant: no scope conjunct (round m72D, W1)

`reports/bc3-wD-m72.md`. Round m71D observed (`reports/bc3-wD-m71.md` cp. 4, attack 3) that the
scope conjunct `hsc` of `Env.FoldWrapVStepM` (the new `VML(ρ, …)` is hidden by an enclosing fold
when `ρ` is hidden) is discarded by `Env.FoldWrapVStepM.realStep_m71D`: under LL-HS/EC the
current-frame landing clauses are re-derived from well-formedness, so the step does not need it.
It is only supplied by the residue row `Env.FoldPassOpen.vmlScope` when the fold is not reached
structurally, which made `Env.realRightForget_wrapV_m71D` depend on `sorryAx`. (Round m144A:
the conjunct and the rows `vmlScope` / `vmlScopeSelf` are deleted; `Env.FoldWrapVStepM` is now
this step at a fixed location.)

Here (additive, with no open obligation; nothing is used by the build):

* `Env.FoldWrapVAtEC_m72D` / `Env.FoldWrapVStepEC_m72D`: WRAP-V-F without `hsc`, located at the
  binding and the path of the wrapped node (`Env.FoldWrapVStepM.toEC_m72D`: every WRAP-V-F step
  is one);
* `Env.FoldWrapVStepEC_m72D.reorg_m72D`, `.realStep_m72D`, `.landed_below_m72D`,
  `.openMbCount_lt_m72D`: as round m71D's lemmas for `Env.FoldWrapVStepM`;
* `Env.FoldWrapVStepEC_m72D.of_killTyped_m72D`, `.of_selfTyped_m72D`: the producers of
  `Reorg/FoldWrapV.lean` without the scope rows `vmlScope` / `vmlScopeSelf`;
* `Env.RealStepClass_m72D` (round m71D's classes and the EC wrap), `Env.RealStepKeeps_m72D`,
  `Env.RealCover_m72D`, `Env.hiddenPhase_of_cover_m72D`;
* **`Env.realRightForget_wrapV_m72D`**: the RightForget row at a fold on any folded spine, free of
  `sorryAx` (replaces `Env.realRightForget_wrapV_m71D`);
* **`Env.realRightForget_wrapV_loan_m72D`**: the RightForget row at a node reached through
  shared / fake mutable loans of the field (`Value.SLPathFP`), from the congruent decomposition
  of the field typing down to the node (`BC.LoanCongrFP`) and RightForget's two premises at the
  index reached; the new field re-checks by `BC.SubtypeTF.selfRecheck_fwv` under
  `BC.LoanCongrFP.replace`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The step -/

/-- Proof-only (round m72D): **WRAP-V-F without the scope conjunct, located**. The conjuncts of
    `Env.FoldWrapVStepM` except `hsc`, with the binding `i` and the path `π = Q ++ .field k :: P`
    of the wrapped node `N` exposed (for the measure of `reports/bc3-wD-m72.md` W2). -/
def Env.FoldWrapVAtEC_m72D (Mb : Value → Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) (i : Nat) (π : PathElems) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N f' : Value) (ρ : Lifetime) (τ_N : BC.Ty),
    π = Q ++ .field k :: P ∧
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧
    Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f' ∧
    N.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    BC.LftLive (Env.hctx Γ Ω) ρ ∧
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) N.toBC τ_N ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N ∧
    BC.Ty.WellFormed D Δ.toBC τ_N ∧ τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Mb N ∧ Ω' = Ω.update i out

/-- Proof-only (round m72D): **WRAP-V-F without the scope conjunct** (some location). -/
def Env.FoldWrapVStepEC_m72D (Mb : Value → Prop) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (π : PathElems), Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω Ω' i π

/-- Every WRAP-V-F step is an EC one. -/
theorem Env.FoldWrapVStepM.toEC_m72D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, h₁, h₂,
    h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hmb, h₁₇⟩ := h
  exact ⟨i, Q ++ .field k :: P, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f',
    ρ, τ_N, rfl, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hmb, h₁₇⟩

/-- A weaker side condition. -/
theorem Env.FoldWrapVAtEC_m72D.mono {Mb Mb' : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {π : PathElems} (hM : ∀ N, Mb N → Mb' N)
    (h : Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω Ω' i π) : Env.FoldWrapVAtEC_m72D Mb' D Δ Γ Ω Ω' i π := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hπ, h₁, h₂,
    h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hmb, h₁₇⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hπ, h₁, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hM N hmb, h₁₇⟩

/-- **WRAP-V-F (EC) is a `Reorg-Subtype`** keeping the structural invariants and the BC view: the
    proof of `Env.FoldWrapVStepM.reorg`, which does not read the scope conjunct. -/
theorem Env.FoldWrapVStepEC_m72D.reorg_m72D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, hre, -, rfl⟩ := h
  set Γh := Env.hctx Γ Ω
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) (by simp [Env.lookup, hget])
      (.base rfl rfl))).read (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN))
  have hxr : ∀ {R : PathElems} {y : Value}, Read (.virtualMutLoan ρ ρ N τ_N []) R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y := by
    intro R y hr
    by_cases hv : ∃ a b m τ l, y = .virtualMutLoan a b m τ l
    · obtain ⟨a, b, m, τ, l, rfl⟩ := hv
      exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
    · exact .inr (Read.of_virtualMutLoan_wvs hr fun a b m τ l he => hv ⟨a, b, m, τ, l, he⟩)
  have hbwf : (Value.virtualMutLoan ρ ρ N τ_N []).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hnwf, .reflOld rfl, hkill, trivial, hforg.change_alpha_inside, hτN,
      fun _ h => by cases h⟩
  exact Env.foldFieldRewrite_reorg hwf hhw hacyc hcc hk hget hQ hrK hwK hwfK hP hrN hwP
    (fun _ => .virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkill trivial) hbwf
    ⟨hρ, hρ, halN, hτNal, fun _ h => by cases h⟩ hxr
    (fun hAD _ => ⟨fun hd => hd, fun hc' => ⟨hAD _, hc'⟩⟩) hre

/-- **WRAP-V-F (EC) is a REAL step** for `Env.RealState_m68D` and `Env.RealRel_m68D` (the proof of
    `Env.FoldWrapVStepM.realStep_m71D`, which does not read the scope conjunct). -/
theorem Env.FoldWrapVStepEC_m72D.realStep_m72D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  obtain ⟨hwf, hhw, hacyc, hcc, horc, hLL, hPL, hup⟩ := hs
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := h.reorg_m72D hwf hhw hacyc hcc
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, hcur,
    hget, -, hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have houtB : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj =>
    Env.update_rest hget out j (by omega)
  have hup' : Env.UpWf Γ (Ω.update i out) :=
    hup.update (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hup.1 c hc).1)
      (fun p hp => by rw [hanc] at hp; exact hp)
      (fun x' old hg c hc β hle => by
        rw [hget] at hg
        cases hg
        rw [hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)]
        exact hup.2.1 c hc β hle x root (List.mem_of_getElem? hget))
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hup' hlen
    houtB hhid hanc hLL hPL
  exact ⟨hreorg, ⟨hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hLL', hPL', hup'⟩,
    ⟨hto, hhid, hanc, hout, rfl⟩⟩

/-- **After WRAP-V-F (EC) every path strictly below the written virtual loan is landed.** -/
theorem Env.FoldWrapVAtEC_m72D.landed_below_m72D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {i : Nat} {π : PathElems}
    (h : Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω Ω' i π) :
    ∃ (x : String) (root' : Value),
      i < Ω.curFrame.bindings.length ∧ Ω'.bindings[i]? = some (.named x, root') ∧
      ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
        root'.LandedAt D E (π ++ e :: R) a := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, rfl, hcur,
    hget, -, hrK, hwK, -, -, -, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine ⟨x, out, hcur, ?_, fun e R a E => Value.landedAt_below_vml_m71D hwAll.readback⟩
  rw [Env.bindings_update Ω i out hget]
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-- **WRAP-V-F (EC) whose wrapped node holds a counted mutable borrow lowers `openMbCount`.** -/
theorem Env.FoldWrapVStepEC_m72D.openMbCount_lt_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FoldWrapVStepEC_m72D Value.HoldsOpenMb D Δ Γ Ω Ω') :
    Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR,
    hbR, hvR⟩, rfl⟩ := h
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
  have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
  have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  have h4 := hR.openMbCount_le hbR hvR
  simp only [Value.openMbCount] at h1 h2 h4
  exact Env.openMbCount_update_lt hget (by omega)

/-! ## The producers without the scope rows -/

/-- **WRAP-V-F (EC) exists** at a node of a folded field on any folded spine, from the field
    typing's inversion (`Env.FoldWrapVStepM.of_killTyped` without the scope of the new virtual
    loan, hence without the residue row `Env.FoldPassOpen.vmlScope`, deleted in round m172A); or DEAD-RIGHT-F at a crossed
    mutable borrow related to the field type only by Dead-Right. -/
theorem Env.FoldWrapVStepEC_m72D.of_killTyped_m72D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ρ : Lifetime}
    {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC)
    (hkf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P))
      N.toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N) →
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N)
    (hmb : Mb N) :
    (∃ out, Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω (Ω.update i out) i (Q ++ .field k :: P)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d, hT, -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hτk := hτ T_d hT hk'
  have hσP := Read.structAt_toBC hrN hP
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hτNwf : τ_N.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.mutLoan_iff.mp (hτk.wellFormed hτkwf)).1
  rcases BC.SubtypeTF.structPath_inv hσP hfwf (hsubBC.toTransFree hD hfwf) with
    ⟨τu, hstu, hleaf, hrepc⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQe] at hτk
    exact absurd (hτk.prefix_structHead hst₁) hn
  · exact .inr (Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ hrK hk hP hT hk' hdr)
  cases hstu.det hτk
  -- the killed typing, at `N`'s LLBCα index
  have hkillBC : BC.Subtype D Δ.toBC (Γh.killOpt (some ρ))
      (BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N := hkf hleaf
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P hwfk hP
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hkill : BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) (Value.alphaAt Γh ΑK vs[k] P) N.toBC τ_N :=
    hkillBC.retarget_alpha fun b hb => (hret b hb).elim
      (fun hd => .inl ((BC.Ctx.Le.kill_self _ _).lftDead hd))
      (fun ⟨g, hg, hbg⟩ => .inr ⟨g, hg, (BC.Ctx.Le.kill_self _ _).lftLe hbg⟩)
  -- the node's forgettability and well-formedness
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  -- the stored type's validity
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  have hτNal : τ_N.ValidLifetimes Γh :=
    (BC.Ty.ValidLifetimes_mutLoan.mp (hτk.allValid_wvs hτf)).2
  -- the write and the new field's re-check
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N τ_N [])
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P hP hrN hwP
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Γh.killOpt none) ΑK f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    have hleaf' : BC.SubtypeTF D Δ.toBC Γh (BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS P))
        (Value.virtualMutLoan ρ ρ N τ_N []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N) :=
      .refl (by simp [Value.toBC, latestFuture])
    exact (hrepc _ _ hrep hleaf').toSubtype
  exact .inl ⟨out, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, N, f', ρ, τ_N,
    rfl, hcur, hget, hQ, hrK, hwK, hwfK, Value.StructAlong.loanSpine P hP, hrN, hwP, hnwf, hρ,
    hkill, hforg, hτNwf, hτNal, hre, hmb, rfl⟩

/-- **WRAP-V-F (EC), self-typed** (`Env.FoldWrapVStepM.of_selfTyped` without the scope conjunct,
    hence without the residue row `Env.FoldPassOpen.vmlScopeSelf`, deleted in round m172A): `N` at the loan spine `P` of
    the field is wrapped as `VML(ρ, ρ, N, toBC N, [])`; the field typing's information is the new
    field's re-check `hreb`. Round m493B: also the located write of the wrap (the data
    `Env.stepFF_of_write_m493B` reads). -/
theorem Env.FoldWrapVStepEC_m72D.of_selfTypedW_m493B {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ρ : Lifetime}
    {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC)
    (hreb : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hmb : Mb N) :
    ∃ out, Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω (Ω.update i out) i (Q ++ .field k :: P) ∧
      Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N N.toBC []) out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hNal : N.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N N.toBC [])
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  exact ⟨out, ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, N, f', ρ, N.toBC,
    rfl, hcur, hget, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hnwf, hρ, .reflOld rfl, hforg, hNwf, hNal,
    fun T_d hT hk' => hreb T_d hT hk' f' hwP, hmb, rfl⟩,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK⟩

/-- `Env.FoldWrapVStepEC_m72D.of_selfTypedW_m493B` without the located write (the statement of
    rounds m72D–m490B). -/
theorem Env.FoldWrapVStepEC_m72D.of_selfTyped_m72D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ρ : Lifetime}
    {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC)
    (hreb : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hmb : Mb N) :
    ∃ out, Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω (Ω.update i out) i (Q ++ .field k :: P) := by
  obtain ⟨out, hat, -⟩ := Env.FoldWrapVStepEC_m72D.of_selfTypedW_m493B hwf hhw hcur hget hQ hrK hk
    hP hrN hρ hfN hreb hmb
  exact ⟨out, hat⟩

/-! ## The step classes and the pass with the EC wrap -/

/-- **The REAL step classes with the EC wrap** (round m72D): round m71D's classes, and WRAP-V-F
    without the scope conjunct (`Env.FoldWrapVStepEC_m72D`, no side condition). -/
inductive Env.RealStepClass_m72D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop
  | old {Ω Ω' : Env} : Env.RealStepClass_m71D D Δ Γ Ω Ω' → Env.RealStepClass_m72D D Δ Γ Ω Ω'
  | wrapEC {Ω Ω' : Env} : Env.FoldWrapVStepEC_m72D (fun _ => True) D Δ Γ Ω Ω' →
      Env.RealStepClass_m72D D Δ Γ Ω Ω'

/-- A chain of round m71D's steps is a chain of round m72D's. -/
theorem Env.RealStepClass_m71D.transGen_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω') :
    Relation.TransGen (Env.RealStepClass_m72D D Δ Γ) Ω Ω' := by
  induction h with
  | single hs => exact .single (.old hs)
  | tail _ hs ih => exact .tail ih (.old hs)

/-- **Each class keeps `Env.RealState_m68D`, the relation, and is a `Reorg`, for the classes whose
    preservation is proved** — here the EC wrap (`Env.FoldWrapVStepEC_m72D.realStep_m72D`). -/
theorem Env.RealStepClass_m72D.realStep_wrapEC_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldWrapVStepEC_m72D (fun _ => True) D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  h.realStep_m72D hs

/-- **What each REAL step class owes the pass** (round m72D). For the EC wrap, the `Reorg`, the
    relation and `Env.RealState_m68D` are proved (`Env.FoldWrapVStepEC_m72D.realStep_m72D`); the
    other conjuncts of the EC `sim_inv` are TRUE-argued as for `wrapV` (round m71D). Open. -/
def Env.RealStepKeeps_m72D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m72D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- The preservation obligation of round m72D contains round m71D's. -/
theorem Env.RealStepKeeps_m72D.toM71D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : Env.RealStepKeeps_m72D D Δ Γ) : Env.RealStepKeeps_m71D D Δ Γ :=
  fun Ω Ω' hI hs => h Ω Ω' hI (.old hs)

/-- A composite REAL step keeps what a single one keeps. -/
theorem Env.RealStepKeeps_m72D.transGen {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hkeep : Env.RealStepKeeps_m72D D Δ Γ) {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m72D D Δ Γ) Ω Ω')
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  induction h with
  | single hs => exact hkeep _ _ hI hs
  | tail _ hs ih =>
      obtain ⟨hr₁, hI₁, hrel₁⟩ := ih
      obtain ⟨hr₂, hI₂, hrel₂⟩ := hkeep _ _ hI₁ hs
      exact ⟨hr₁.trans hr₂, hI₂, hrel₁.trans hrel₂⟩

/-- **The coverage obligation of REAL's hidden phase, with the EC wrap** (round m72D). Verdict:
    **UNKNOWN** (as `Env.RealCover_m71D`). -/
def Env.RealCover_m72D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω₀ : Env) : Prop :=
  ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
    ¬ Env.HiddenRealized_m65D D Ω →
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m72D D Δ Γ) Ω Ω' ∧ lt Ω' Ω

/-- Round m71D's coverage is an instance. -/
theorem Env.RealCover_m71D.toM72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    {Ω₀ : Env} (h : Env.RealCover_m71D D Δ Γ lt Ω₀) : Env.RealCover_m72D D Δ Γ lt Ω₀ := by
  intro Ω hI hrel hn
  obtain ⟨Ω', hst, hlt⟩ := h Ω hI hrel hn
  exact ⟨Ω', Env.RealStepClass_m71D.transGen_m72D hst, hlt⟩

/-- **The hidden phase of the full REAL from the coverage with the EC wrap** (proved). -/
theorem Env.hiddenPhase_of_cover_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (lt : Env → Env → Prop) (hlt : WellFounded lt)
    (hcov : Env.RealCover_m72D D Δ Γ lt Ω₀) (hkeep : Env.RealStepKeeps_m72D D Δ Γ)
    (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPassWf_m70D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) lt hlt
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hl⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep.transGen hst hI.1
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hl⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

/-! ## The RightForget rows with no residue -/

/-- **The RightForget row on any folded spine, free of `sorryAx`** (round m72D; replaces
    `Env.realRightForget_wrapV_m71D`, which went through the residue row `vmlScope`). A node `N` at
    a structural path `P` of the field `k` of a current-frame folded value on a folded spine, whose
    field type at `P` is `mut_loan ρ τ_N` with `ρ` live, with RightForget's two premises and a
    counted mutable borrow, has a REAL step lowering `openMbCount` and keeping
    `Env.RealState_m68D` / `Env.RealRel_m68D`: the EC wrap, or DEAD-RIGHT-F at a crossed mutable
    borrow that the field type relates only by Dead-Right. -/
theorem Env.realRightForget_wrapV_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC)
    (hkill : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N)
    (hmb : N.HoldsOpenMb) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m72D D Δ Γ) Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧ Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧
      Env.RealRel_m68D Ω Ω' := by
  rcases Env.FoldWrapVStepEC_m72D.of_killTyped_m72D (Mb := Value.HoldsOpenMb) hs.1 hs.2.1 hcur
    hget hQ hrK hk hP hrN hρ hτ hfN (fun _ => hkill) hmb with ⟨out, h⟩ | ⟨out, h⟩
  · have h' : Env.FoldWrapVStepEC_m72D Value.HoldsOpenMb D Δ Γ Ω (Ω.update i out) := ⟨i, _, h⟩
    have h₀ : Env.FoldWrapVStepEC_m72D (fun _ => True) D Δ Γ Ω (Ω.update i out) :=
      ⟨i, _, h.mono fun _ _ => trivial⟩
    obtain ⟨hr, hs', hrel⟩ := h₀.realStep_m72D hs
    exact ⟨_, .single (.wrapEC h₀), h'.openMbCount_lt_m72D, hr, hs', hrel⟩
  · obtain ⟨hr, hs', hrel, hlt⟩ := h.realStep_m68D hs
    exact ⟨_, .single (.old (.old (.dr h))), hlt, hr, hs', hrel⟩

/-- **The RightForget row at a node reached through loans of the field** (round m72D, W1). The
    node `N` lies at the path `P` of the field `k` through structural heads, fake mutable loans
    and shared loans (`Value.SLPathFP P P'`, `P'` the BC path); the field typing decomposes by
    congruences down to `N` (`BC.LoanCongrFP`, ending at the index `Α'`) where the declared field
    type has `mut_loan ρ τ_N`, and RightForget's two premises hold at `Α'`: `N`'s view is
    forgettable and `kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ_N` (trans-free). Then the EC wrap
    `VML(ρ, ρ, N, toBC N, [])` exists: its killed typing is reflexive, and the new field re-checks
    by `BC.LoanCongrFP.replace` with the leaf `BC.SubtypeTF.selfRecheck_fwv`. -/
theorem Env.realRightForget_wrapV_loan_m72D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {P' : BC.PathElems} {N : Value}
    {ρ : Lifetime} {τ_N : BC.Ty} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsP : vs[k].SLPathFP P P') (hrN : Read vs[k] P N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hcg : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.LoanCongrFP D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P' N.toBC
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N) Α')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Α' N.toBC τ_N)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC) (hmb : Mb N) :
    ∃ out, Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω (Ω.update i out) i (Q ++ .field k :: P) := by
  refine Env.FoldWrapVStepEC_m72D.of_selfTyped_m72D hwf hhw hcur hget hQ hrK hk hsP.loanSpine hrN
    hρ hfN (fun T_d hT hk' f' hwP => ?_) hmb
  have hrep := hsP.write_toBC hrN hwP
  have hvml : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
    simp [Value.toBC, latestFuture]
  rw [hvml] at hrep
  exact ((hcg T_d hT hk').replace hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN)).toSubtype

end BorrowCheck.LLBCA

end
