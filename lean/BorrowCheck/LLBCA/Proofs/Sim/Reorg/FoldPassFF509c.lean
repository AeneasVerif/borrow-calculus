module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509b
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF503b
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadImage

/-! # The fold pass under R10.3: the loan-path ∅-alternatives (round m509B)

Proof-only (`reports/bc3-wB-m509.md`). The loan-aware twins of round m500A / m503A's structural
∅-alternatives: under R10.3 the field typing at `∅` descends along a loan path of the field
(`BC.SubtypeTF.coreDesc_m509B`); a mutable borrow it relates by Subtype-MutableBorrow-Dead-Right,
or a node it relates by Subtype-MutableLoan-RightForget at a live region, gives a current-frame
DEAD-RIGHT-F (`Env.FoldDeadRightAt.of_descLeafFF_m509B`) or WRAP-V-F
(`Env.FoldWrapVStep.of_fieldDescFF_m509B`) that keeps R10.3 (`Env.PassAltFF_m503A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- (round m509B) `Env.FoldDeadRightAt.of_descLeaf_m186B` for a borrow of any view `α` (the same
    proof). -/
theorem Env.FoldDeadRightAt.of_descLeafG_m509B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α' : BC.LftSet} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC Q'
        (.mutBorrow α τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c)) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ (∃ nv, Write root Q₀ nv out) ∧
      ((∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC)
          (.mutBorrow β τ'_p τ'_c) σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
        Env.StepFF_m490B D Δ Γ Ω (Ω.update i out)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC =
      .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  -- the node's forgettability is index-free
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q)
      false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hrAll : Read root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node: a node of the field type (well formed, valid)
  have hwτ₁ := htg.1 hD hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (htg.2 _ hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrM (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrM hwP
  rw [hCto] at hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hhard : ∀ P' S y, Q = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrM
      rfl
    · exact hsQ.hardInit_strict P' S hPS hS hy
  exact ⟨out, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', ℓ, α₀, α, τ_p_0,
    τ_p, w, β, τ'_p, τ'_c, hget, hQ₀, hrK, hwK, hsQ.loanSpine, hrM, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, ⟨_, hwK⟩, fun hreb0 => .inl ⟨i, .named x, root, out, Q₀,
      T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, Q, _, _, f', hget, hrK, hwK, hsQ.loanSpine, hrM, hwP,
      fun h => by simpa only [Value.FFAR] using h, fun T_d' hT' hk'' => by
        cases hT.unique hT'
        rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
        have hdv : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
            (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC = .mutBorrow β τ'_p τ'_c := by
          simp [Value.toBC]
        rw [hdv] at hrep
        exact (hreb0 _ hrep).toSubtype, rfl⟩⟩

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **DEAD-RIGHT-F at the end of the field descent at `∅` is an R10.3-keeping alternative**
    (round m509B, the loan-path twin of `Env.DRAtEmptyAt_m500A.alt_m503A`): a mutable borrow at a
    loan path (`Value.SLPathFP`) of a field of a current-frame fold, related by
    Subtype-MutableBorrow-Dead-Right to a node `&β mut (τ'_p | τ'_c)` of the field type with the
    rebuild of the field typing AT `∅`. -/
theorem Env.altDescLeaf_m509B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α' : BC.LftSet} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c)) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  obtain ⟨out, hdr, -, hff⟩ := Env.FoldDeadRightAt.of_descLeafG_m509B hwf hhw hget hQ₀ hrK hk hsQ
    hrM hT hk' htg (fun w' σ' hr hw' => (hreb w' σ' hr hw').of_empty_alpha) hβ hfB hcomp
  exact ⟨_, hff fun σ' hr => hreb _ σ' hr (.refl rfl), .inl (hdr.toStep hcur)⟩

/-- (round m509B) `Env.FoldWrapVStepM.of_selfTyped` with the R10.3 data of the step when the new
    field also re-checks at `∅`. -/
theorem Env.FoldWrapVStepM.of_selfTypedFF_m509B {Mb : Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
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
    (hreb0 : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hmb : Mb N) :
    ∃ out, Env.FoldWrapVStepM Mb D Δ Γ Ω (Ω.update i out) ∧
      Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) := by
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
  refine ⟨out, ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, N, f', ρ, N.toBC,
    hcur, hget, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hnwf, hρ, .reflOld rfl, hforg, hNwf, hNal,
    fun T_d hT hk' => hreb T_d hT hk' f' hwP, hmb, rfl⟩, .inl ⟨i, .named x, root, out, Q, T, n, αs,
    θ₀, τs, vs, ηs, none, φ, k, hk, P, N, _, f', hget, hrK, hwK, hP, hrN, hwP,
    fun h => by simpa only [Value.FFAR] using h, fun T_d hT hk' => ?_, rfl⟩⟩
  rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
  exact hreb0 T_d hT hk' f' hwP

/-- **WRAP-V-F at a RightForget of the field descent at `∅` is an R10.3-keeping alternative**
    (round m509B, the `∅` twin of `Env.FoldWrapVStep.of_fieldDesc`): the node at a prefix of a loan
    path of a current-frame fold field, related by Subtype-MutableLoan-RightForget at a live
    region, with the rebuild of the field typing AT `∅`, wrapped self-typed below a virtual
    mutable loan. -/
theorem Env.altFieldDesc_m509B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {R' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsR : vs[k].SLPathFP R R') (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ R) (hvR : vs[k].NoVmlAlong R) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : R' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := Value.SLPathFP.split_fwv hsR hPe hst
  obtain ⟨N, hrN, hR₂⟩ := hrM.split
  cases BC.Ty.LoanAtFP.det_fwv hst (hs₁.read_toBC hrN)
  have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
    simp [Value.toBC, latestFuture]
  have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
    hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
  obtain ⟨out, hst', hff⟩ := Env.FoldWrapVStepM.of_selfTypedFF_m509B (Mb := Value.HoldsOpenMb) hwf
    hhw hcur hget hQ hrK hk hs₁.loanSpine hrN hρl hfg
    (fun T_d' hT' hk'' f' hwv => by
      cases hT.unique hT'
      exact (hrb _ _ (hs₁.write_toBC hrN hwv) hleaf).toSubtype.of_empty_alpha)
    (fun T_d' hT' hk'' f' hwv => by
      cases hT.unique hT'
      exact (hrb _ _ (hs₁.write_toBC hrN hwv) hleaf).toSubtype)
    ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, hR₂, fun hb => hbR (List.mem_append_right _ hb),
      hvR.drop hrN⟩
  exact ⟨_, hff, .inr hst'⟩

/-- A node of the transparent descent (`BC.SubtypeTF.arlPeel`'s head or ADT) is not a layer. -/
theorem _root_.BorrowCheck.BC.Ty.NotLayer_m509B.of_arl {t : BC.Ty}
    (h : t.ArlHead ∨ t.ArlStopNode) : t.NotLayer_m509B := by
  rcases h with h | ⟨T, αs, τs, rfl⟩ | ⟨T, τs, V, rfl⟩
  · cases t with
    | lit | symbolic | var | box | tuple | adt | cons | mutBorrow | shrBorrow | bot | ifThenElse
    | fnPtr | variants => trivial
    | mutLoan | shrLoan | resLoan | resBorrow =>
        simp only [BC.Ty.ArlHead, BC.Ty.StructHead] at h
  · trivial
  · trivial

/-- **The node at a strict BC prefix of a loan path whose image is a mutable borrow type is a
    mutable borrow of the value** (round m509B; hidden shared loans are transparent). -/
theorem Value.SLPathFP.mutAt_m509B {v : Value} {R : PathElems} {R' : BC.PathElems}
    (h : v.SLPathFP R R') : ∀ {P₁ P₂ : BC.PathElems}, R' = P₁ ++ P₂ → P₂ ≠ [] →
      ∀ {α : Option BC.LftVar} {p c : BC.Ty}, BC.Ty.LoanAtFP v.toBC P₁ (.mutBorrow α p c) →
        ∃ (R₁ R₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (a' : Option Lifetime)
          (τp0 τp : BC.Ty) (w' : Value), R = R₁ ++ R₂ ∧ v.SLPathFP R₁ P₁ ∧
          Read v R₁ (.mutBorrow ℓ α₀ a' τp0 τp w') ∧
          (Value.mutBorrow ℓ α₀ a' τp0 τp w').toBC = .mutBorrow α p c := by
  induction h with
  | nil =>
      intro P₁ P₂ hP hP₂
      exact absurd (List.append_eq_nil_iff.mp hP.symm).2 hP₂
  | box _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | box hl =>
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨.deref :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .box hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩
  | mutBorrow _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · exact ⟨[], _, _, _, _, _, _, _, rfl, .nil, .base rfl rfl, hl.nil_inv.symm⟩
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | mutBorrow hl =>
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨.deref :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .mutBorrow hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩
  | tuple hvi _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | tuple hg hl =>
          rw [List.getElem?_map, hvi] at hg
          cases hg
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨_ :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .tuple hvi hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hvi], hr⟩, he⟩
  | adt hvi _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | cons hg hl =>
          rw [List.getElem?_map, hvi] at hg
          cases hg
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨_ :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .adt hvi hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hvi], hr⟩, he⟩
  | variants hn hvi _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      rcases P₁ with _ | ⟨e', P₁⟩
      · simp only [Value.toBC] at hl
        cases hl
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | variants hl₁ hg hl =>
          rw [BC.Variants.lookup_set_self hn] at hl₁
          cases hl₁
          rw [List.getElem?_map, hvi] at hg
          cases hg
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨_ :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .variants hn hvi hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hvi], hr⟩, he⟩
  | fakeMutLoan _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | mutLoan hl =>
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨.loan :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .fakeMutLoan hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩
  | shrLoanVis _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC] at hl
      cases hl with
      | shrLoan hl =>
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨.loan :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .shrLoanVis hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩
  | shrLoanHid _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      simp only [Value.toBC] at hl
      obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
      exact ⟨.loan :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .shrLoanHid hs,
        Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩
  | iteT _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC, if_true] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC, if_true] at hl
      cases hl with
      | ite0 hl =>
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨.ifThenElse :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .iteT hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩
  | iteF _ ih =>
      intro P₁ P₂ hP hP₂ α p c hl
      rcases P₁ with _ | ⟨e, P₁⟩
      · have he := hl.nil_inv
        simp only [Value.toBC, Bool.false_eq_true, if_false] at he
        cases he
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      simp only [Value.toBC, Bool.false_eq_true, if_false] at hl
      cases hl with
      | ite1 hl =>
          obtain ⟨R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, hs, hr, he⟩ := ih hP hP₂ hl
          exact ⟨.ifThenElse :: R₁, R₂, ℓ, α₀, a', τp0, τp, w', rfl, .iteF hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, he⟩

/-- **A loan-path DEAD-RIGHT-F candidate whose target node mirrors the path is an R10.3-keeping
    alternative** (round m509B; branch `hstrL` of `fold_pass_residual`): the pass's borrow `M` at a
    loan path `Q` (`Value.SLPathFP`, image `Q'`) of a current-frame fold field, the field type
    following `Q'` through the same loan types to a node `&β mut (τ'_p | τ'_c)`, `β` dead, `M`
    forgettable (at any index) and compatible with it. Under R10.3 the field typing at `∅`
    descends along `Q'` (`BC.SubtypeTF.coreDesc_m509B`); its target core is the mirrored node
    (`BC.Ty.CoreAlong_m509B.loanAt`), so:
    * reached, peeled to the head (`BC.SubtypeTF.arlPeel`): the head is `&β mut`, DEAD-RIGHT-F of
      `M` at `∅` (`Env.altDescLeaf_m509B`); peeled to a RightForget: WRAP-V-F of `M` at `∅`
      (`Env.altFieldDesc_m509B`); a Dead-Right head: as the first; a `⊥` / shared-borrow head:
      impossible (the core is `&β mut`);
    * a judgement strictly above: Dead-Right at a mutable borrow → its DEAD-RIGHT-F at `∅`;
      RightForget → WRAP-V-F at `∅`; `⊥` or a shared borrow → impossible (the mirrored path goes
      on through the node). -/
theorem Env.altLoanMirror_m509B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {Q : PathElems} {Q' : BC.PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hbQ : PathElem.bot ∉ Q) (hvQ : vs[k].NoVmlAlong Q)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hτQ : BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
      (.mutBorrow β τ'_p τ'_c))
    (hal : BC.Ty.AlignedFP_m639 vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q')
    (hβ : BC.LftDead (Env.hctx Γ Ω) β) {Α₁ : BC.LftSet}
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false
      (.mutBorrow (some a : Option Lifetime) τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow (some a : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c)) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  have hfB' := fun {Α : BC.LftSet} => BC.Forgettable.mutBorrowIdx_m509B (Α' := Α) hD hwN hfB
  have htgQ : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c) := ⟨fun _ hw => hτQ.wellFormed hw, fun _ hv => hτQ.allValid hv⟩
  have hTF := (hff.fieldTy_m503A hget hrK hT hk hk').toTransFree hD hfwf
  rcases BC.SubtypeTF.coreDesc_m509B hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) hσQ hfwf hTF with
    ⟨t, Α₀, c, hs, hst, hc, -, -, hr⟩ |
      ⟨P₁, P₂, u₁, t₁, Α₂, c₁, hPe, hP₂, hlt₁, hj, hnl, hst₁, hc₁, ht₁, -, hr₁⟩
  · -- `M` reached: its target core is the mirrored node
    have hcβ : BC.Ty.mutBorrow β τ'_p τ'_c = c :=
      (BC.Ty.Strip_m509B.base (t := BC.Ty.mutBorrow β τ'_p τ'_c) trivial).det
        (hc.loanAt (fun _ h => h) hal hτQ)
    subst hcβ
    rcases BC.SubtypeTF.arlPeel _ (Nat.lt_succ_self _)
        (show (BC.Ty.mutBorrow (some a : Option Lifetime) τ_p w.toBC).StructHead from trivial) hs with
      ⟨τ₀, Α₃, hp, hh, -, -, -, hr₃⟩ | ⟨τ₀, Α₃, hp, hj, -, hr₃⟩
    · have he := (hp.strip_m509B rfl (BC.Ty.NotLayer_m509B.of_arl hh)).det hst
      rw [he] at hr₃
      exact Env.altDescLeaf_m509B hwf hhw hcur hget hQ₀ hrK hk hsQ hrM hT hk' htgQ
        (fun w' σ' hrep hw' => hr w' σ' hrep (hr₃ w' hw')) hβ hfB' hcomp
    · rcases hj with ⟨A, rfl, -⟩ | ⟨ρ, τ'', rfl, hρ, hkill, hfg⟩ |
        ⟨⟨α', p', c', rfl, -⟩ | ⟨α', t', rfl, -⟩, -, -⟩
      · cases (hp.strip_m509B rfl trivial).det hst
      · exact Env.altFieldDesc_m509B hwf hhw hcur hget hQ₀ hrK hk hsQ hrM hbQ hvQ hT hk'
          (List.append_nil Q').symm hσQ hρ hkill hfg
          fun w' σ' hrep hw' => hr w' σ' hrep (hr₃ w' hw')
      · have he := (hp.strip_m509B rfl trivial).det hst
        rw [he] at hr₃
        exact Env.altDescLeaf_m509B hwf hhw hcur hget hQ₀ hrK hk hsQ hrM hT hk' htgQ
          (fun w' σ' hrep hw' => hr w' σ' hrep (hr₃ w' hw')) hβ hfB' hcomp
      · cases (hp.strip_m509B rfl trivial).det hst
  · -- a judgement strictly above `M`
    have halP := hal
    rw [hPe] at halP
    have hτP := hτQ
    rw [hPe] at hτP
    have hσP := hσQ
    rw [hPe] at hσP
    obtain ⟨y₁, hy₁⟩ := BC.Ty.LoanAtFP.alignedPrefix_m639 hlt₁ halP hτP
    have hy₂ := BC.Ty.LoanAtFP.split_m509B hy₁ hτP
    have hsy := hc₁.loanAt (fun _ h => h) halP.prefix_ hy₁
    have hu₂' := BC.Ty.LoanAtFP.split_m509B hlt₁ hσP
    rcases hj with ⟨A, rfl, -⟩ | ⟨ρ, τ'', rfl, hρ, hkill, hfg⟩ |
      ⟨⟨α', p', c', rfl, hd'⟩ | ⟨α', t', rfl, -⟩, hfg, hcp⟩
    · have hcA := (BC.Ty.Strip_m509B.base (t := BC.Ty.bot A) trivial).det hst₁
      subst hcA
      cases BC.Ty.Strip_m509B.loanAt_bot hy₂ trivial hsy
    · exact Env.altFieldDesc_m509B hwf hhw hcur hget hQ₀ hrK hk hsQ hrM hbQ hvQ hT hk' hPe hlt₁ hρ
        hkill hfg hr₁
    · have hsh := hcp.toShape
      have hc₁e := (BC.Ty.Strip_m509B.base (t := BC.Ty.mutBorrow α' p' c') trivial).det hst₁
      cases hu₂' with
      | nil => exact absurd rfl hP₂
      | mutBorrow =>
          obtain ⟨R₁, R₂, ℓ₁, α₀₁, a₁, τp0₁, τp₁, w₁, rfl, hs₁, hrN₁, he₁⟩ :=
            hsQ.mutAt_m509B hPe hP₂ hlt₁
          simp only [Value.toBC] at he₁
          rw [← he₁] at hr₁ hfg hcp
          exact Env.altDescLeaf_m509B hwf hhw hcur hget hQ₀ hrK hk hs₁ hrN₁ hT hk' ht₁ hr₁ hd' hfg
            hcp
      | box | tuple | cons | variants => simp [BC.Ty.shape] at hsh
      | mutLoan | shrLoan => exact absurd ⟨trivial, trivial⟩ hnl
      | ite0 =>
          cases hy₂ with
          | tuple | cons | ite0 | variants =>
              cases hc₁e.trans (hsy.det (.base trivial))
      | ite1 =>
          cases hy₂ with
          | tuple | cons | ite1 | variants =>
              cases hc₁e.trans (hsy.det (.base trivial))
    · have hsh := hcp.toShape
      have hc₁e := (BC.Ty.Strip_m509B.base (t := BC.Ty.shrBorrow α' t') trivial).det hst₁
      cases hu₂' with
      | nil => exact absurd rfl hP₂
      | box | tuple | cons | mutBorrow | variants => simp [BC.Ty.shape] at hsh
      | mutLoan | shrLoan => exact absurd ⟨trivial, trivial⟩ hnl
      | ite0 =>
          cases hy₂ with
          | tuple | cons | ite0 | variants =>
              cases hc₁e.trans (hsy.det (.base trivial))
      | ite1 =>
          cases hy₂ with
          | tuple | cons | ite1 | variants =>
              cases hc₁e.trans (hsy.det (.base trivial))

/-- **`Env.altLoanMirror_m509B` from the pass's loan-leaf candidate** (`BC.SubtypeTF.LoanLeafDR_fnl`
    at any index: the field type mirrors the path to `&β mut`, `M` related only by Dead-Right). -/
theorem Env.altLoanLeafDR_m509B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {Q : PathElems} {Q' : BC.PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hbQ : PathElem.bot ∉ Q) (hvQ : vs[k].NoVmlAlong Q)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {Α : BC.LftSet}
    (hdr : BC.SubtypeTF.LoanLeafDR_fnl D Δ.toBC (Env.hctx Γ Ω) Α vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' a τ_p w.toBC)
    (hcg : ¬ BC.LoanOneSidedFP D Δ.toBC ((Env.hctx Γ Ω).killOpt none)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q') :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  obtain ⟨Α', β, τ'_p, τ'_c, hτQ, hodr, hleaf, -⟩ := hdr
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hold⟩ := hfield T_d hT hk'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node (hσQ.wellFormed hfwf) hleaf hodr
  /- round m639A: no one-sided residue along `Q'`, so the field type mirrors the path aligned -/
  have hal := BC.SubtypeTF.aligned_m639 hD hσQ hfwf (hold.toTransFree hD hfwf) hτQ hcg
  exact Env.altLoanMirror_m509B hwf hhw hff hcur hget hQ₀ hrK hk hsQ hrM hbQ hvQ hT hk' hτQ hal
    hodr.1 hfB hcomp

end BorrowCheck.LLBCA

end
