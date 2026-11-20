module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSpineLow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EvidenceBase

/-!
# D-RES and ARL-WRAP: realizing a live reservation inside a folded field (proof layer)

Round 43 (`reports/bc3-w1-r43.md`; F6″ WP-3, `reports/bc3-design-f6b.md` §9.1 D3(b, c),
`reports/bc3-inv-q1.md`, `reports/bc3-inv-g1p.md` (e)). Two realization steps of the landing pass,
both rewrites of one node of a folded field (`Env.FoldFieldRewrite`):

* `Env.FoldResFlipStep` (D-RES): a live reservation `RL(true, ℓ, α₀, α, τ_p, v_c, …)` becomes
  `RL(false, ℓ, α₀, ∅, τ_p, v_c, …)` (Subtype-ReservedLoan, from the activation guard only,
  `Subtype.resLoan_flip_of_activation_frf`);
* `Env.FoldArlWrapStep` (ARL-WRAP): a node `N` is wrapped as `ARL(α', τ_p', τ_c', β', X, N)` with
  the parameters of the type (Subtype-ActivatedReservedLoan-Right).

Each is a `Reorg-Subtype` keeping the structural invariants and `toBC` (`.reorg`), and keeps P3D
(`.p3D`: only the current frame changes).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/- `Read.head_cases_frf` is in `Environment/HidingShapesSpineLow.lean` (round m203A: moved, unchanged). -/

/-! ### D-RES -/

/-- **D-RES from the activation guard** (I-Q1 `InvQ1.resLoan_flip_of_activation`,
    `reports/bc3-inv-q1.md`): the live reservation `RL(true, ℓ, α₀, α, τ_p, v_c, …)` is a subtype
    of `RL(false, ℓ, α₀, ∅, τ_p, v_c, …)` by Subtype-ReservedLoan when the activation's guard holds:
    `v_c ≤ e` at `∅` and `&∅ mut (τ_p | e)` forgettable (so `e ≤ τ_p` and `e` forgettable). -/
theorem Subtype.resLoan_flip_of_activation_frf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    (hD : D.WellFormed)
    (hs : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hfc : BC.Forgettable D Δ.toBC Γ ∅ true v_c.toBC → Forgettable D Δ Γ ∅ true v_c)
    (hseq : subtypeSequence D Δ Γ Α τ_f τs) (hvis : vis = false → BC.LftDead Γ β) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) := by
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC Γ ∅ e τ_p := hep
  exact Subtype.resLoan rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (BC.LftLe.reflOld rfl) (.reflOld rfl)
    (.refl rfl) (List.prefix_refl _) hseq (fun _ => (.emptyDead rfl))
    (fun _ => hfc (.subtype hs hfe.change_alpha_inside)) (fun _ => hs.trans hep') hvis

/-- The BC view of a deactivated reservation (I-Q1 `InvQ1.resLoan_flip_toBC`): the activated loan
    when visible. -/
theorem Value.resLoan_flip_toBC_frf {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).toBC =
      .mutLoan β (latestFuture τ_f τs) := by
  simp [Value.toBC]

/-- Proof-only: **D-RES** (F6″ D3(b), `reports/bc3-design-f6b.md` §9.1): inside a folded field
    of a named binding of the current frame, a live reservation `RL(true, ℓ, α₀, α, τ_p, v_c, vis,
    β₀, β, τ_f, τs_l)` at the loan spine `P` becomes `RL(false, ℓ, α₀, ∅, τ_p, v_c, vis, β₀, β,
    τ_f, τs_l)`, by an LLBCα subtyping at its index and with the new field re-checked
    (`Env.FoldFieldRewrite`; the design's `Ω.loanSet`-instance of the subtyping is generalized to
    every loan set, as the D-RES leaf is). -/
def Env.FoldResFlipStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value)
    (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty),
    Env.FoldFieldRewrite D Δ Γ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) Ω Ω'

/-- **D-RES is a `Reorg-Subtype`** keeping the structural invariants and `toBC`
    (`Env.FoldFieldRewrite.reorg`): the two reservations have the same content, hence the same
    borrows and fold anchors. -/
theorem Env.FoldResFlipStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.FoldResFlipStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  refine h.reorg hwf hhw hacyc hcc (fun {R y} hr => ?_) ⟨fun hd => hd, fun hc => hc⟩
  rcases Read.head_cases_frf hr with ⟨-, rfl⟩ | ⟨e, R', c, rfl, hc, hcr⟩
  · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
  · cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact .inr ⟨.loan :: R', Read.cons_iff.mpr ⟨_, rfl, hcr⟩⟩
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **P3D across D-RES** (`Env.FoldFieldRewrite.p3D`). -/
theorem Env.FoldResFlipStep.p3D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldResFlipStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω) :
    Env.P3D D L Φ Ω' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h.p3D hhid hanc hP3

/-- **D-RES exists** at a live reservation of a folded field whose activation guard holds in
    `Γ^Ω` (`hs`, `hf`, with `hwm`, `hcl` the guard's well-formedness), for any re-check of the
    new field (`hreb`). The leaf is `Subtype.resLoan_flip_of_activation_frf`: the content's
    forgettability at `∅` moves from BC (`Forgettable.of_toBC`, at the content's index, then
    inert at `inside = true`), the stored futures and the visibility clause come from the
    reservation's well-formedness, which also gives the new node's. -/
theorem Env.FoldResFlipStep.of_activationRebuild {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value}
    {vis : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hreb : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldResFlipStep D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  -- the reservation's well-formedness, validity and its content's facts
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hrC : Read root ((Q ++ .field k :: P) ++ [.loan]) v_c :=
    hrAll.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hal : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  obtain ⟨ha₁, -, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩ := hal
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrC).hidden_subset η hη))
  have hbot : PathElem.bot ∉ (Q ++ .field k :: P) ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.mem_nil_iff,
      or_false]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hancC : v_c.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrC hbot
  unfold Value.WellFormed at hnwf
  obtain ⟨-, h₂, h₃, hvc, hct, hcpf, hseq, -, hvis, hwp, hwff, hws⟩ := hnwf
  have hfc : BC.Forgettable D Δ.toBC Γh ∅ true v_c.toBC → Forgettable D Δ Γh ∅ true v_c :=
    fun hb => (Forgettable.of_toBC hD hvc halc rfl hb.change_alpha_inside hHLc
      hancC).change_alpha_inside
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hxwf : (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h₂, h₃, hvc, hct, hcpf, hseq,
      fun _ => ⟨(.emptyDead rfl), hs.trans hep', hfc (.subtype hs hfe.change_alpha_inside)⟩, hvis, hwp,
      hwff, hws⟩
  -- the write
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  exact ⟨out, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, i, x, root, out, Q, T, n, αs, θ₀, τs, vs,
    ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP,
    fun _ => Subtype.resLoan_flip_of_activation_frf hD hs hwm hcl hf hfc hseq hvis, hxwf,
    ⟨ha₁, BC.LftValid_none, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩, fun T_d hT hk' => hreb T_d hT hk' f' hwP,
    Value.ActRealized0_m257I.resLoan_m269A, rfl⟩

/-- **D-RES exists** at a live reservation at a structural path `P` of a folded field whose type
    there is `τQ` (`hτ`; in the design, `mut_loan ρ σ`), with the activation guard (`hs`, `hf`) and
    the re-check leaf `toBC RL(false, …) ≤ τQ` at the node's BC index (`hre`; for a visible
    reservation, `toBC RL(false, …) = mut_loan β (latestFuture τ_f τs_l)`,
    `Value.resLoan_flip_toBC_frf`): `Env.FoldResFlipStep.of_activationRebuild` with the structural
    re-check `Env.foldField_rebuild_struct`; or, when a mutable borrow crossed by `P` is related to
    the field type only by Subtype-MutableBorrow-Dead-Right (round m3), DEAD-RIGHT-F at that
    crossing (`Env.FoldDeadRightStep.of_deadRightAlong`). -/
theorem Env.FoldResFlipStep.of_activation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f e τQ : BC.Ty} {τs_l : List BC.Ty} {v_c : Value}
    {vis : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) τQ)
    (hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hre : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC τQ) :
    (∃ out, Env.FoldResFlipStep D Δ Γ Ω (Ω.update i out)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) := by
  by_cases hdr : ∃ T_d, D.HasTypeDecl T T_d ∧
      ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
  · obtain ⟨T_d, hT, hk', hdr⟩ := hdr
    exact .inr (Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ hrK hk hP hT hk' hdr)
  refine .inl ?_
  exact Env.FoldResFlipStep.of_activationRebuild hwf hhw hcur hget hQ hrK hk
    (Value.StructAlong.loanSpine P hP) hrN hs hwm hcl hf
    (Env.foldField_rebuild_struct hwf hget hQ hrK hk hP hrN hτ hre
      fun T_d hT hk' h => hdr ⟨T_d, hT, hk', h⟩)

/-! ### ARL-WRAP -/

/-- Proof-only: **ARL-WRAP** (F6″ D3(c), generalized by `reports/bc3-inv-g1p.md` (e)): inside a
    folded field of a named binding of the current frame, the node `N` at the loan spine `P` is
    wrapped as `ARL(α', τ_p', τ_c', β', X, N)`, by an LLBCα subtyping at its index (in practice
    Subtype-ActivatedReservedLoan-Right) and with the new field re-checked
    (`Env.FoldFieldRewrite`). D3(c)'s `ARL(∅, τ_p, toBC v_c, β, latestFuture τ_f τs_l, RL)` is an
    instance. Round m269A (`reports/bc3-wC-m261.md`, correction 1): the new node's fact holds,
    `N.ArlOk0_m257I β' X` (the re-check `toBC N ≤ mut_loan β' X` alone admits a stored type that
    does not keep the kills of `N`, and the step would then break `act_realized`). -/
def Env.FoldArlWrapStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (N : Value) (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty) (β' : Option Lifetime)
    (X : BC.Ty),
    Env.FoldFieldRewrite D Δ Γ N (.activatedResLoan α' τ_p' τ_c' β' X N) Ω Ω' ∧
      N.ArlOk0_m257I β' X

/-- **ARL-WRAP is a `Reorg-Subtype`** keeping the structural invariants and `toBC`
    (`Env.FoldFieldRewrite.reorg`): the wrapper's only child is `N`. -/
theorem Env.FoldArlWrapStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨N, α', τ_p', τ_c', β', X, h, -⟩ := h
  refine h.reorg hwf hhw hacyc hcc (fun {R y} hr => ?_) ⟨fun hd => hd, fun hc => hc⟩
  rcases Read.head_cases_frf hr with ⟨-, rfl⟩ | ⟨e, R', c, rfl, hc, hcr⟩
  · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
  · cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact .inr ⟨R', hcr⟩
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **P3D across ARL-WRAP** (`Env.FoldFieldRewrite.p3D`). -/
theorem Env.FoldArlWrapStep.p3D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω) :
    Env.P3D D L Φ Ω' := by
  obtain ⟨_, _, _, _, _, _, h, -⟩ := h
  exact h.p3D hhid hanc hP3

/-- **ARL-WRAP exists** at a node `N` of a folded field typed by Dead-Right at the type's
    parameters (`reports/bc3-inv-g1p.md` (e), `Env.FoldArlWrapStep.of_resLoanRight` there): `α'`
    dead, the parameters compatible and well formed, and `toBC N ≤ mut_loan β' X` at `N`'s index
    (`hN'`); the ARL's lifetimes and types are valid (`hval`; round m15: `α'` only valid, as the
    leaf's `LftDead α'` requires — the former `LftLiveOpt α'` premise contradicted it, making the
    step vacuous, w3's `Subtype.not_arl_live_m13w3`; round m16: `β'` likewise only valid, its
    only use); for any re-check of the new field (`hreb`). The leaf is
    Subtype-ActivatedReservedLoan-Right, whose premises are exactly those. Round m269A: the new
    node's fact `N.ArlOk0_m257I β' X` is a premise (`hN0`; the BC premise `hN'` does not give it;
    the lemma has no caller). -/
theorem Env.FoldArlWrapStep.of_resLoanRightRebuild {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {P : PathElems} {N : Value} {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hdead : BC.LftDead (Env.hctx Γ Ω) α') (hpc : BC.Compat D τ_p' τ_c')
    (hcf : BC.Compat D τ_c' X) (hwp : BC.Ty.WellFormed D Δ.toBC τ_p')
    (hwc : BC.Ty.WellFormed D Δ.toBC τ_c') (hwX : BC.Ty.WellFormed D Δ.toBC X)
    (hN' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) N.toBC
      (.mutLoan β' X))
    (hval : BC.LftValid (Env.hctx Γ Ω) α' ∧ BC.LftValid (Env.hctx Γ Ω) β' ∧
      τ_p'.ValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.ValidLifetimes (Env.hctx Γ Ω) ∧
      X.ValidLifetimes (Env.hctx Γ Ω))
    (hreb : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.activatedResLoan α' τ_p' τ_c' β' X N) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hN0 : N.ArlOk0_m257I β' X) :
    ∃ out, Env.FoldArlWrapStep D Δ Γ Ω (Ω.update i out) := by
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
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN))
  have hxwf : (Value.activatedResLoan α' τ_p' τ_c' β' X N).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hdead, .resLoan rfl hpc (hpc.trans hcf) hwp hwc hwX, hnwf, hN'⟩
  obtain ⟨hv₁, hv₂, hv₃, hv₄, hv₅⟩ := hval
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.activatedResLoan α' τ_p' τ_c' β' X N)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  exact ⟨out, N, α', τ_p', τ_c', β', X, ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk,
    P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP,
    fun _ => .activatedResLoanRight rfl hdead hpc hcf hN', hxwf,
    ⟨hv₁, hv₂, halN, hv₃, hv₄, hv₅⟩, fun T_d hT hk' => hreb T_d hT hk' f' hwP,
    fun hN => Value.ActRealized0_m257I.arl_m269A hN hN0, rfl⟩, hN0⟩

/-- **ARL-WRAP exists** at a node `N` at a structural path `P` of a folded field whose type there
    is `τQ` (`hτ`), with Dead-Right's premises at the type's parameters and the re-check leaf
    `toBC ARL(α', τ_p', τ_c', β', X, N) = res_loan(α', τ_p', τ_c', β', X) ≤ τQ` at the node's BC
    index (`hre`): `Env.FoldArlWrapStep.of_resLoanRightRebuild` with the structural re-check
    `Env.foldField_rebuild_struct`; or, at a Dead-Right crossing of `P` (round m3), DEAD-RIGHT-F
    (`Env.FoldDeadRightStep.of_deadRightAlong`). -/
theorem Env.FoldArlWrapStep.of_resLoanRight {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {P : PathElems} {N : Value} {α' β' : Option Lifetime} {τ_p' τ_c' X τQ : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) τQ)
    (hdead : BC.LftDead (Env.hctx Γ Ω) α') (hpc : BC.Compat D τ_p' τ_c')
    (hcf : BC.Compat D τ_c' X) (hwp : BC.Ty.WellFormed D Δ.toBC τ_p')
    (hwc : BC.Ty.WellFormed D Δ.toBC τ_c') (hwX : BC.Ty.WellFormed D Δ.toBC X)
    (hN' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) N.toBC
      (.mutLoan β' X))
    (hval : BC.LftValid (Env.hctx Γ Ω) α' ∧ BC.LftValid (Env.hctx Γ Ω) β' ∧
      τ_p'.ValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.ValidLifetimes (Env.hctx Γ Ω) ∧
      X.ValidLifetimes (Env.hctx Γ Ω))
    (hre : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) (Value.activatedResLoan α' τ_p' τ_c' β' X N).toBC τQ)
    (hN0 : N.ArlOk0_m257I β' X) :
    (∃ out, Env.FoldArlWrapStep D Δ Γ Ω (Ω.update i out)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) := by
  by_cases hdr : ∃ T_d, D.HasTypeDecl T T_d ∧
      ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
  · obtain ⟨T_d, hT, hk', hdr⟩ := hdr
    exact .inr (Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ hrK hk hP hT hk' hdr)
  refine .inl ?_
  exact Env.FoldArlWrapStep.of_resLoanRightRebuild hwf hcur hget hQ hrK hk
    (Value.StructAlong.loanSpine P hP) hrN hdead hpc hcf hwp hwc hwX hN' hval
    (Env.foldField_rebuild_struct hwf hget hQ hrK hk hP hrN hτ hre
      fun T_d hT hk' h => hdr ⟨T_d, hT, hk', h⟩) hN0

end BorrowCheck.LLBCA

end
