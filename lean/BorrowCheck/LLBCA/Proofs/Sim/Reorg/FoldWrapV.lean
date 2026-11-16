module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight

/-!
# WRAP-V-F: the virtual-mutable-loan wrap inside a fold's field (#15)

`reports/bc3-inv-form.md` §2.3, `reports/bc3-atk-form.md` §3 (crate F1, kernel-checked BC
premises). Proof-side; no rule, invariant or statement change: WRAP-V-F is a Reorg-Subtype step
(Subtype-VirtualMutableLoan-Right at the leaf, the structural congruences above it, and the
folded value's field re-check), the twin, inside a folded value's field, of R27.35's WRAP-V
(`Env.ExitWrapVStep`, `Reorg/EndLifetimes/WrapV.lean`, w3; the low-level lemmas both need are in
`Reorg/WrapVShared.lean`).

At a node `N` of the field `k` of a folded value `K`, reached along a structural path `P`, whose
field typing goes through Subtype-MutableLoan-RightForget at a live `ρ` (the subject below it is
then typed against its promise only in a kill context: its full form can be FALSE, crate F1), `N`
is wrapped as `VML(ρ, ρ, N, τ_N, [])`. The leaf premises are RightForget's: `ρ` live, the killed
typing `kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ_N`, and `N`'s forgettability; the field re-check of the new
field is a premise of the step. Every mutable borrow of `N` stops counting in the pass's measure
(`Value.openMbCount` stops at a VML).

* `Env.FoldWrapVStepM`: the step, with a side condition `Mb` on the wrapped node;
* `Env.FoldWrapVStep`: the step of the fold pass (`N` holds a counted mutable borrow);
* `Env.FoldWrapVStep₀`: the realization step of the landing pass (F6″ WP-3,
  `reports/bc3-design-f6b.md` §9.1 D3(a)), with no side condition;
* `Env.FoldWrapVStepM.reorg`: it is a Reorg-Subtype keeping the structural invariants and `toBC`;
* `fold_pass_wrapV`: in the current frame, it is a step of the pass that lowers `openMbCount`
  and keeps `rlTrueCount`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The scope of WRAP-V-F's new virtual loan, kill-typed** (round m14; round m54C: with the
    producer's data): a `ρ` among the hidden lifetimes `ηs` of the folded value `K` read at `Q`
    hides the new `VML(ρ, …)` written inside `K`'s field; otherwise the residue
    `Env.FoldPassOpen.vmlScope` (TRUE-argued; UNKNOWN as mechanizable), where `ρ` is the region of
    a `mut_loan` of `K`'s field type (`hτk`) and `K` is not reached structurally (`hQs`). -/
theorem Env.foldWrapV_scope_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q P : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {ρ : Lifetime} {τ_N : BC.Ty} {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hQs : ¬ root.StructAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτk : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) :
    ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ := by
  by_cases hη : ρ ∈ ηs
  · exact fun _ => ⟨Q, .field k, P, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK, .inl hη⟩
  · exact Env.FoldPassOpen.residue_TODO (.vmlScope hwf hhw hget hQ hQs hrK hT hk' hτk hη)

/-- **The scope of WRAP-V-F's new virtual loan, self-typed** (round m54C): as
    `Env.foldWrapV_scope_m14`, from the data of `Env.FoldWrapVStepM.of_selfTyped` (the re-check
    `hreb`); otherwise the residue `Env.FoldPassOpen.vmlScopeSelf` (UNKNOWN). -/
theorem Env.foldWrapV_scopeSelf_m54C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q P : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {N : Value} {ρ : Lifetime}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hrN : Read vs[k] P N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hreb : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ := by
  by_cases hη : ρ ∈ ηs
  · exact fun _ => ⟨Q, .field k, P, T, n, _, τs, vs, ηs, none, φ, rfl, hrK, .inl hη⟩
  · exact Env.FoldPassOpen.residue_TODO
      (.vmlScopeSelf hwf hhw hget hQ hrK hk hrN hρ hreb hη)

/-- **The scope of WRAP-V-F's new virtual loan, at a fold reached structurally** (round m14): when
    `K` lies at a structural path `Q` of a named binding and `ρ` is the region of a `mut_loan` of
    `K`'s field type, a hidden `ρ` is one of `K`'s own hidden lifetimes `ηs`. The field type's
    lifetimes are `K`'s header lifetimes or `ηs` (`BC.TypeDecl.fieldTypesExists_allLive`, in a
    context without the other hidden lifetimes), and `K`'s header is part of the binding's BC view,
    which has no hidden lifetime (`hidden_wf`). -/
theorem Env.foldWrapV_scope_struct_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q P : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {ρ : Lifetime}
    {τ_N : BC.Ty} {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQs : root.StructAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτk : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) :
    ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ := by
  intro hρH
  by_cases hη : ρ ∈ ηs
  · exact ⟨Q, .field k, P, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK, .inl hη⟩
  exfalso
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  let Γ' : BC.LftCtx := ⟨Γh.live \ (Ω.hidden.toFinset \ ηs.toFinset), ∅, ∅, by simp, by simp⟩
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs.foldedSpine
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  have hKv := toBC_allLive (hwfK.weak hD) halK rfl
  have hsub : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC.lifetimes ⊆
      root.toBC.lifetimes := BC.Ty.StructAt.lifetimes_subset (Read.structAt_toBC hrK hQs)
  have hdis := hhw.2.2.1 x root hmem
  have hKv' : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC.ValidLifetimes Γ' :=
    hKv.mono_on fun a ha hal => by
      simp only [Γ', Finset.mem_sdiff, List.mem_toFinset, not_and, not_not]
      refine ⟨hal, fun hh => absurd (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hsub ha⟩)
        (by rw [hdis]; simp)⟩
  simp only [Value.toBC] at hKv'
  obtain ⟨hαs', hτs'⟩ := BC.Ty.ValidLifetimes_adt.mp hKv'
  have hηs : ∀ γ ∈ ηs.map some, BC.LftValid Γ' γ := by
    intro γ hγ
    obtain ⟨η, hη', rfl⟩ := List.mem_map.mp hγ
    refine .inr ?_
    simp only [Γ', BC.LftLiveOpt, Finset.mem_sdiff, List.mem_toFinset, not_and, not_not]
    exact ⟨(Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη']))),
      fun _ => hη'⟩
  have hτf := BC.TypeDecl.fieldTypesExists_allLive (Γ := Γ')
    (fun α hα => BC.LftValidV_ofOpt.mp (hαs' _ (by
      exact List.mem_flatMap.mpr ⟨α, hα, List.mem_singleton_self _⟩))) hτs' n hηs
    (List.getElem_mem hk')
  have hρv := (BC.Ty.ValidLifetimes_mutLoan.mp (hτk.allValid_wvs hτf)).1
  have hρv' := BC.LftValidV_ofOpt.mp hρv
  rcases hρv' with h | h
  · cases h
  · simp only [Γ', BC.LftLiveOpt, BC.LftLive, Finset.mem_sdiff, List.mem_toFinset, not_and,
      not_not] at h
    exact hη (h.2 hρH)

/-- Proof-only: **WRAP-V-F** (`reports/bc3-inv-form.md` §2.3). In the named binding `i`, inside
    the field `k` of the folded value `K` read at `Q`, the node `N` at the loan spine `P` of the
    field (round 32: a structural path, or one through fake mutable / shared loans, as
    `Env.ExitWrapVStep`'s) is wrapped as `VML(ρ, ρ, N, τ_N, [])`, with the premises of
    Subtype-VirtualMutableLoan-Right at the index of `N`'s position (`ρ` live, the killed typing
    `kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ_N`, `N`'s forgettability, `τ_N` well formed and valid) and the new
    field's re-check against `K`'s field type in `kill(Γ^Ω, ζ)`; `N` holds a mutable borrow
    satisfies the side condition `Mb` (round 43). Round 29: in the current frame only (the
    outer-frame twin needs a `FoldPassCrossOn` field, `reports/bc3-inv-form.md` §2.3). Round m14:
    the step records the scope of the new `VML(ρ, …)`, a hard landing subject of `ρ`: a hidden `ρ`
    is hidden by a fold enclosing it (`Value.InsideFoldedHidingChainAlong`), which lands it
    (`loans_landed`, `fold_pass_wrapV`); the producers supply it by
    `Env.foldWrapV_scope_struct_m14` (`K` reached structurally, `ρ` a region of its field type)
    or `Env.foldWrapV_scope_m14` (`ρ ∈ ηs`, else the residue `Env.FoldPassOpen.vmlScope`), and
    for the self-typed producers `Env.foldWrapV_scopeSelf_m54C` (else `vmlScopeSelf`). -/
def Env.FoldWrapVStepM (Mb : Value → Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N f' : Value) (ρ : Lifetime) (τ_N : BC.Ty),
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
    (ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ) ∧
    Mb N ∧ Ω' = Ω.update i out

/-- Proof-only: `N` holds a mutable borrow counted by the fold pass's measure (not below a `⊥` or
    a VML). -/
def Value.HoldsOpenMb (N : Value) : Prop :=
  ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ PathElem.bot ∉ R ∧ N.NoVmlAlong R

/-- Proof-only: **WRAP-V-F, the fold-pass step**: the wrapped node holds a counted mutable
    borrow, so the step lowers `Value.openMbCount`. -/
def Env.FoldWrapVStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.FoldWrapVStepM Value.HoldsOpenMb D Δ Γ Ω Ω'

/-- Proof-only: **WRAP-V-F₀, the realization step** (F6″ D3(a)): no side condition on the wrapped
    node (its `Mb` conjunct is `True`). -/
def Env.FoldWrapVStep₀ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.FoldWrapVStepM (fun _ => True) D Δ Γ Ω Ω'

/-- A fold-pass step is a realization step. -/
theorem Env.FoldWrapVStep.to₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldWrapVStep D Δ Γ Ω Ω') : Env.FoldWrapVStep₀ D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, h₁, h₂,
    h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hsc, -, h₁₇⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, h₁, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hsc, trivial, h₁₇⟩

/-- **WRAP-V-F is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.WrapStepAtDepthF.reorg`, with the leaf Subtype-VirtualMutableLoan-Right instead of
    Subtype-Bot, and the field re-check a premise of the step): `Env.foldFieldRewrite_reorg`. -/
theorem Env.FoldWrapVStepM.reorg {Mb : Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, hget,
    hQ, hrK, hwK, hwfK, hP, hrN, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, hre, -, -, rfl⟩ := h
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

/-- **WRAP-V-F is a `Reorg-Subtype`** (the fold-pass step, `Env.FoldWrapVStepM.reorg`). -/
theorem Env.FoldWrapVStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.FoldWrapVStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors :=
  Env.FoldWrapVStepM.reorg hwf hhw hacyc hcc h

/-- **WRAP-V-F₀ is a `Reorg-Subtype`** (the realization step, `Env.FoldWrapVStepM.reorg`). -/
theorem Env.FoldWrapVStep₀.reorg₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.FoldWrapVStep₀ D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors :=
  Env.FoldWrapVStepM.reorg hwf hhw hacyc hcc h

/-- **P3D across WRAP-V-F₀**: the step only updates a binding of the current frame, keeping the
    outer frames, the hidden lifetimes and the anchors. -/
theorem Env.FoldWrapVStepM.p3D {Mb : Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
    (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc])

/-- **WRAP-V-F exists** at a node `N` of a folded field, reached along a structural path `P`,
    whose field type is `mut_loan ρ τ_N` at `P` with `ρ` live and whose BC view is a forgettable
    structural head (`reports/bc3-inv-form.md` §2.3; crate F1). The field typing inverts along
    `P` (`BC.SubtypeTF.structPath_inv`: no escape above `P`, the field type being structural
    there) to `toBC N ≤ mut_loan ρ τ_N`, i.e. `toBC N ≤ τ_N` in `kill(Γ^Ω, ρ)` (by RightForget,
    or by MutableLoan-Right and kill-monotonicity); the killed typing and the forgettability move
    to `N`'s LLBCα index (`Value.alphaS_retarget`; at `inside = true` the index is inert); the new
    field re-checks by the structural replacement with the reflexive leaf
    `toBC VML(ρ, ρ, N, τ_N, []) = mut_loan ρ τ_N`. Round 43: for any side condition `Mb` met by
    `N`, the killed typing obtained from the inverted node judgement by `hkf`. Round m3 (#23 of
    `reports/bc3-inv-deadright.md`): when a mutable borrow crossed by `P` is related to the field
    type only by Subtype-MutableBorrow-Dead-Right, WRAP-V-F's re-check cannot keep the crossing
    forgettable (the wrapped node's image `mut_loan ρ τ_N` is unrelated to the crossing's promise:
    FALSE in general, as #16 of `reports/bc3-inv-deadright.md`); that case is routed to
    DEAD-RIGHT-F instead (`Env.FoldDeadRightStep.of_deadRightAlong`: the crossing becomes a dead
    borrow). -/
theorem Env.FoldWrapVStepM.of_killTyped {Mb : Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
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
    (∃ out, Env.FoldWrapVStepM Mb D Δ Γ Ω (Ω.update i out)) ∨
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
  -- the new virtual loan's scope (`Env.foldWrapV_scope_struct_m14`; else the residue)
  have hsc : ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ := by
    by_cases hQs : root.StructAlong Q
    · exact Env.foldWrapV_scope_struct_m14 hwf hhw hget hQs hrK hT hk' hτk
    · exact Env.foldWrapV_scope_m14 hwf hhw hget hQ hQs hrK hT hk' hτk
  exact .inl ⟨out, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, N, f', ρ, τ_N,
    hcur, hget, hQ, hrK, hwK, hwfK, Value.StructAlong.loanSpine P hP, hrN, hwP, hnwf, hρ, hkill,
    hforg, hτNwf, hτNal, hre, hsc, hmb, rfl⟩

/-- The node judgement of a forgettable structural head typed at `mut_loan ρ τ_N` inverts to
    the killed typing (RightForget, or MutableLoan-Right and kill-monotonicity). -/
theorem _root_.BorrowCheck.BC.SubtypeTF.killed_of_structHead_fwv {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {ρ : Lifetime} {σ τ_N : BC.Ty}
    (hNs : σ.StructHead)
    (h : BC.SubtypeTF D Δ Γ Α σ (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) :
    BC.Subtype D Δ (Γ.killOpt (some ρ)) Α σ τ_N := by
  rcases BC.SubtypeTF.structHead_mutLoan_inv_wvs (β := some ρ) h hNs with hs | ⟨hs, -⟩
  · exact hs.toSubtype.mono (BC.Ctx.Le.kill_self Γ (some ρ))
  · exact hs.toSubtype

/-- **WRAP-V-F exists** (the fold-pass step) at a forgettable structural head typed by
    RightForget: `Env.FoldWrapVStepM.of_killTyped`. -/
theorem Env.FoldWrapVStep.of_rightForget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ρ : Lifetime}
    {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N) (hNs : N.toBC.StructHead)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        PathElem.bot ∉ R ∧ N.NoVmlAlong R) :
    (∃ out, Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_killTyped hwf hhw hcur hget hQ hrK hk hP hrN hρ hτ hfN
    (BC.SubtypeTF.killed_of_structHead_fwv hNs) hmb

/-- **WRAP-V-F₀ exists** (the realization step) at a forgettable structural head typed by
    RightForget: `Env.FoldWrapVStepM.of_killTyped`. -/
theorem Env.FoldWrapVStep₀.of_rightForget₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ρ : Lifetime}
    {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N) (hNs : N.toBC.StructHead)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC) :
    (∃ out, Env.FoldWrapVStep₀ D Δ Γ Ω (Ω.update i out)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_killTyped hwf hhw hcur hget hQ hrK hk hP hrN hρ hτ hfN
    (BC.SubtypeTF.killed_of_structHead_fwv hNs) trivial

/-- **WRAP-V-F₀ at a live reservation typed by RightForget** (F6″ D3(a), the second case of
    `BC.SubtypeTF.resLoan_mutLoan_inv_ws`): the field type is `mut_loan ρ σ` at the structural path
    `P` of the node `N`, with the killed typing `kill(Γ^Ω, ρ) ⊢ toBC N ≤ σ` and `N`'s
    forgettability given at `N`'s BC index; `N` is wrapped as `VML(ρ, ρ, N, σ, [])`
    (`Env.FoldWrapVStepM.of_killTyped`). -/
theorem Env.FoldWrapVStep₀.of_resLoanRightForget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
    (hkill : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N) :
    (∃ out, Env.FoldWrapVStep₀ D Δ Γ Ω (Ω.update i out)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_killTyped hwf hhw hcur hget hQ hrK hk hP hrN hρ hτ hfN (fun _ => hkill)
    trivial

/-- **The self-typed re-check leaf** (a copy of w3's `BC.SubtypeTF.selfRecheck_wrapV`,
    `Reorg/EndLifetimes/WrapV.lean`, which this module does not import): from a RightForget's data
    at any index `Α`, `⌊ρ mut τN⌋ ≤ ⌊ρ mut τ'⌋` by Subtype-MutableLoan-RightForget ∘
    Subtype-MutableLoan-Dead-Left and Forgettable-MutableLoan (inside). -/
theorem _root_.BorrowCheck.BC.SubtypeTF.selfRecheck_fwv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ρ : Option Lifetime} {τN τ' : BC.Ty}
    (hk : BC.SubtypeTF D Δ (Γ.killOpt ρ) Α τN τ') (hf : BC.Forgettable D Δ Γ Α true τN) :
    BC.SubtypeTF D Δ Γ Α (.mutLoan (BC.LftVar.ofOpt ρ) τN) (.mutLoan (BC.LftVar.ofOpt ρ) τ') :=
  .mutLoanRightForget (α := ρ) rfl (by simp)
    (.mutLoanDeadLeft (α := ρ) (by simp) rfl (BC.LftDead.killed Γ ρ) hk)
    (.mutLoan (β := ρ) (by simp) hf (.inl rfl))

/-- **WRAP-V-F, self-typed** (round 32; the fold-pass twin of `Env.ExitWrapVStep.of_inArl`,
    `reports/bc3-inv-arl.md` §1): the node `N` at the structural path `P` of the field `k` of the
    folded value `K` is wrapped as `VML(ρ, ρ, N, toBC N, [])` at a live `ρ`. The virtual loan's
    premises are index-free: its killed typing is Subtype-Refl and its forgettability is `N`'s at
    any index (`hfN`, inert at `inside = true`). The field typing's information
    (`kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ'` at the node judgement ending the descent of the field typing)
    lives in the new field's re-check, given by the caller (`hreb`). Round 43: for any side
    condition `Mb` met by `N`. Round m14: the new loan's scope `hsc`, by default
    `Env.foldWrapV_scopeSelf_m54C` (`ρ` relates to the field type only through `hreb` here). -/
theorem Env.FoldWrapVStepM.of_selfTyped {Mb : Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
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
    (hmb : Mb N)
    (hsc : ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ :=
      Env.foldWrapV_scopeSelf_m54C hwf hhw hget hQ hrK hk hrN hρ hreb) :
    ∃ out, Env.FoldWrapVStepM Mb D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  -- the node's well-formedness and forgettability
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
  -- the write and the new field's re-check
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N N.toBC [])
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  exact ⟨out, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, N, f', ρ, N.toBC,
    hcur, hget, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hnwf, hρ, .reflOld rfl, hforg, hNwf, hNal,
    fun T_d hT hk' => hreb T_d hT hk' f' hwP, hsc, hmb, rfl⟩

/-- **WRAP-V-F, self-typed** (the fold-pass step): `Env.FoldWrapVStepM.of_selfTyped`. -/
theorem Env.FoldWrapVStep.of_selfTyped {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        PathElem.bot ∉ R ∧ N.NoVmlAlong R) :
    ∃ out, Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_selfTyped hwf hhw hcur hget hQ hrK hk hP hrN hρ hfN hreb hmb

/-- **WRAP-V-F₀, self-typed** (the realization step): `Env.FoldWrapVStepM.of_selfTyped`. -/
theorem Env.FoldWrapVStep₀.of_selfTyped₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldWrapVStep₀ D Δ Γ Ω (Ω.update i out) :=
  Env.FoldWrapVStepM.of_selfTyped hwf hhw hcur hget hQ hrK hk hP hrN hρ hfN hreb trivial

/-- **WRAP-V-F is a step of the pass** (current frame): the Reorg-Subtype of
    `Env.FoldWrapVStep.reorg`; `sim_inv` by `Env.RetargetFacts.simInvariantKept` (the outer
    frames are unchanged, so no borrow is outside the current frame in binding `i`); the visible
    dead pins (the write is below a folded value); the caller-frame facts (the variable payloads
    below the VML are those of `N`); the carry and P3 (the outer frames are kept). It lowers
    `openMbCount` (`N`'s borrow stops counting at the VML) and keeps `rlTrueCount`. -/
theorem fold_pass_wrapV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (h : Env.FoldWrapVStep D Δ Γ₀ Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hanc⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hcur, hget,
    hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, hsc, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR,
    hvR⟩, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hvar : PathElem.var ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  -- `sim_inv`: a retarget of the current frame
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantKept hinv (Env.update_rest hget out) (fun _ => False)
      (fun π' _ _ _ _ _ _ hpi _ ho _ _ => absurd ho (by
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update, hpi]
        omega))
      (fun hi => absurd hi (by omega))
      (hllf := fun _ => by
        simpa [Env.consAnonList] using Env.LoansLanded.update_top_m14
          (by simpa [Env.consAnonList] using hinv.loansLanded) hget hwAll
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (fun a hx hc => by
            have ha : a = ρ := by
              rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
              · cases h
              · cases h
                rfl
              · cases h
              · simp [Value.SoftNode] at h
            subst ha
            have hhid : a ∈ Ω.hidden := hc.resolve_right fun hj => by have := hj.1; omega
            exact .inr (.inr (.inr ((hsc hhid).write_at_m14 hwAll))))
          (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq]))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.virtualMutLoan ρ ρ N τ_N []) (Ω.update i out) :=
    .base hl hwAll rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun hi => absurd hcur (by omega)) hvar
      fun _ _ _ hx => Read.of_virtualMutLoan_wvs hx (fun _ _ _ _ _ he => by cases he)
  have hlt : out.openMbCount < root.openMbCount := by
    have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
    have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
    have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
    have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    have h4 := hR.openMbCount_le hbR hvR
    simp only [Value.openMbCount] at h1 h2 h4
    omega
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll) hew
    simp only [Value.rlTrueCount] at this
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr,
    fun _ Z _ _ => (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hanc])).toZ Z,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    .single_move h0 (.cur hout)⟩,
    Env.openMbCount_update_lt hget hlt, hrl⟩

end BorrowCheck.LLBCA

end
