module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDRKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CovWit441

/-!
# WRAP-DR: the exit walk's Dead-Right outcome (W-DR, `reports/bc3-atk-fnorm.md` (e))

Where the exit walk would NORM (or pin) a mutable borrow `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` whose
image is related to its container's type at `&β mut (τ'_p | τ'_c)` only by BC
Subtype-MutableBorrow-Dead-Right (F-NORM: the full form `Γ^Ω ⊢ toBC w ≤ τ_p` is FALSE in
reachable states, CEX-N), the walk instead rewrites `M` into the dead borrow
`DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)` by the **existing** LLBCα
Subtype-MutableBorrow-Dead-Right (a `Reorg-Subtype`): `β` dead, `M` forgettable (only its kill
form, which BC's Dead-Right carries), compatible with the target. The dead borrow's BC view is the
target node itself, so the container re-checks reflexively at that node. It is the exit-walk twin
of w1's fold-pass DEAD-RIGHT-F (`Env.FoldDeadRightStep`, `Env.FoldFieldRewrite` of `M`).

* `Env.ExitWrapDRStep`: the step, in an activated node's content (`Env.ExitWrapDRStepAct`, the
  data of `Env.ActWrapStep` with the dead borrow as the leaf) or in a folded field
  (`Env.ExitWrapDRStepField`, the data of `Env.FoldFieldRewrite`, any frame);
* `Env.ExitWrapDRStepAct.of_node`, `Env.ExitWrapDRStepField.of_node`: the step from the BC
  Dead-Right data of the node and the container's re-check;
* `Env.ExitWrapDRStep.reorg`, `Env.exitWrapDR_writeAt`, `Env.ExitWrapDRStep.facts`: its
  preservation facts (the twin of `Env.ExitWrapVStep.facts`), given the step's good-header gate
  (`Env.ExitWrapDRGate`; the walk takes gated steps, `Env.ExitWrapDRStepG`, round m25); the
  outer carry is `Env.ExitWrapDRStep.killCarry_m137A` (round m137A: from the gate, whose good
  case types every changed crossed borrow in the killed contexts of `Γ^Ω`
  (`Env.ExitWrapDRGate.crossK_m137A`), and the K-form dead-wrap kit of `ExitWrapDRKit.lean`;
  it replaces round m51's cross-free carry and closes the former row `killCarryCross`). Round
  m243A (CUR-5): the step records (K) or (CF) at its own position in the current frame; the gate
  is asked in outer frames only (`Env.ExitWrapDRCurW_m243A`, `Env.ExitWrapDRStep.gateOrCur_m243A`
  in `ExitLiveCandDR.lean`). Round m280A: the row `Env.ExitWrapDROpen.ungated` (an outer-frame
  step whose gate fails) and its residue `Env.ExitWrapDROpen.residue_TODO` are deleted: the
  producers also return the gate when the step's path crosses no mutable borrow in its container
  (`Value.NoMbCross_m280A`, `Env.ExitWrapDRGate.of_noCross_m280A`), and the walk
  (`Env.walkOutcome_wdr` in `ExitLive.lean`) supplies the gate at every use.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/- `Env.ExitWrapDRStepAct` moved unchanged to `Reorg/FoldPassActDefs.lean` (round m185B). -/

/-- Proof-only: **WRAP-DR in a folded field** (`Env.FoldFieldRewrite`'s data, any frame, any
    anchor): the node `n` at the loan spine `P` of the field `k` of the folded value at the folded
    spine `Q` is rewritten into a dead borrow `d` retaining it, and the field re-checks against its
    declared type. Round m5: any node. Round m243A (CUR-5): in the current frame the step records
    (CF) at its own position (`Env.CrossNonSubj_m230I`, from the walk's violator). -/
def Env.ExitWrapDRStepField (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (f' : Value) (m d : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P m ∧ d.DeadWrapOf m ∧ Write vs[k] P d f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ m d) ∧
    d.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    d.AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (∀ P' S y, P = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read m R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ m.NoVmlAlong R) ∧
    (¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩) ∧
    Ω' = Ω.update i out

/-- Proof-only: **WRAP-DR**, the exit walk's Dead-Right outcome (W-DR): an activated arm or a
    field arm. -/
def Env.ExitWrapDRStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.ExitWrapDRStepAct D Δ Γ Ω Ω' ∨ Env.ExitWrapDRStepField D Δ Γ Ω Ω'

/-- The borrows of a dead wrap of `n` are `n`'s. -/
theorem Value.DeadWrapOf.borrows {d n : Value} (hd : d.DeadWrapOf n) {R : PathElems} {y : Value}
    (hr : Read d R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read n R' y := by
  rcases hd.read hr with rfl | h
  · rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
    · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
  · exact .inr h

/-- The fold anchors of a dead wrap of `n` are `n`'s contained ones, none dead. -/
theorem Value.DeadWrapOf.anchors {d n : Value} (hd : d.DeadWrapOf n) {Γa : BC.LftCtx} :
    (n.AnchorsDead Γa → d.AnchorsDead Γa) ∧ (n.AnchorsContained Γa → d.AnchorsContained Γa) := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨fun _ => trivial, fun hc => hc⟩
  · exact ⟨fun _ => trivial, fun hc => hc⟩

/-- A dead wrap counts no open mutable borrow, and the retained value's reserved loans. -/
theorem Value.DeadWrapOf.counts {d n : Value} (hd : d.DeadWrapOf n) :
    d.openMbCount = 0 ∧ d.rlTrueCount = n.rlTrueCount := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp [Value.openMbCount, Value.rlTrueCount]
  · simp [Value.openMbCount, Value.rlTrueCount]

/-- A dead wrap folds what its retained value folds. -/
theorem Value.DeadWrapOf.folds {d n : Value} (hd : d.DeadWrapOf n) : d.folds = n.folds := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp [Value.folds]
  · simp [Value.folds]

/-- **The End-exit kit across a dead wrap** (the WRAP-DR twin of `Env.ExitKitRest.botWrite`): the
    dead borrow's pinned borrows and folded values are its retained value's. -/
theorem Env.ExitKitRest.deadWrapWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitKitRest D Δ Γ Ω) {π : Path} {n d : Value} (hdw : d.DeadWrapOf n)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π d Ω') : Env.ExitKitRest D Δ Γ Ω' := by
  have hpc := h.pmbAnchorsHidden.envRead hr
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hw.hctx_eq hr hdw.folds]) ?_
      (fun _ _ => ?_), Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw ?_⟩
  · intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    rcases hdw.read hq with he | ⟨Q', hQ'⟩
    · rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · cases he
      · cases he
    · exact hpc Q' ℓ α₀ β τ_p_0 τ_p τ_c u hQ' hα
  · rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp [Value.AnchorsDead]
    · simp [Value.AnchorsDead]
  · intro Q T m cons hdr τs vs ηs ζ hq
    rcases hdw.read hq with he | ⟨Q', hQ'⟩
    · rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · cases he
      · cases he
    · cases hr with
      | base hl hrc => exact h.phiFoldExists (π := π ++ Q') (.base hl (hrc.append hQ'))

/-- **WRAP-DR in an activated node's content is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view (as `Env.ExitWrapVStep.reorg`, with the leaf
    Subtype-MutableBorrow-Dead-Right): the content by the loan-spine congruence
    (`Subtype.write_spine`), the activated node by `Subtype.actSet` with the new re-check, the root
    by `Subtype.congr_of_toBC_eq`; the dead borrow's only borrows and anchors are `M`'s. -/
theorem Env.ExitWrapDRStepAct.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ExitWrapDRStepAct D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hdw, hwP, hleaf, hbwf, hbal, hre, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleaf Λ''
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hbwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll hbal
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hmbn : n.MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrnE
  have hsbn : n.SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrnE
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      rcases hdw.borrows hr with ⟨hne, -⟩ | ⟨R, hR⟩
      · exact (hne _ _ _ _ _ _ rfl).elim
      · exact hmbn hR
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      rcases hdw.borrows hr with ⟨-, hne⟩ | ⟨R, hR⟩
      · exact (hne _ _ _ _ _ rfl).elim
      · exact hsbn hR
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll hdw.anchors))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **WRAP-DR is a `Reorg-Subtype`** keeping the structural invariants and the BC view: the
    activated arm by `Env.ExitWrapDRStepAct.reorg`, the field arm by `Env.foldFieldRewrite_reorg`
    (any frame, any anchor; as w1's `Env.FoldDeadRightStep.reorg`). -/
theorem Env.ExitWrapDRStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  rcases h with h | ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d,
      hget, hQ, hrK, hwK, hwfK, hP, hrM, hdw, hwP, hleaf, hxwf, hxal, hre, -, -, -, rfl⟩
  · exact h.reorg hwf hhw hacyc hcc
  · exact Env.foldFieldRewrite_reorg hwf hhw hacyc hcc hk hget hQ hrK hwK hwfK hP hrM hwP hleaf
      hxwf hxal hdw.borrows (fun _ => hdw.anchors) hre

/-- **The write of a dead borrow retaining `M` through a content container** (the WRAP-DR twin of
    `Env.exitWrap_writeAt`): the BC view of the binding is kept, the outer frames are transported,
    and every variable payload of the new environment was one of the old (the dead borrow's nodes
    are itself or `M`'s). -/
theorem Env.exitWrapDR_writeAt {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {K K' : Value} {e₀ : PathElem} {P : PathElems} {c old f' d : Value}
    (hdw : d.DeadWrapOf old)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hctK : K.IsContentContainer)
    (hctK' : K'.IsContentContainer) (he₀ : e₀ ≠ .var)
    (hKc : K.childAt e₀ = some c)
    (hwK₁ : Write K (e₀ :: P) d K')
    (hwK₀ : Write K [e₀] f' K') (hPf : c.FoldedSpineAlong P) (hrc : Read c P old) :
    out.toBC = root.toBC ∧ Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      ∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ e₀ :: P) d out := Write.append hrK hwK₁ hwK
  have hrAll : Read root (Q ++ e₀ :: P) old :=
    hrK.append (Read.cons_iff.mpr ⟨c, hKc, hrc⟩)
  have hvar : PathElem.var ∉ Q ++ e₀ :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, Ne.symm he₀, hPf.var_not_mem⟩
  have hwe : Write root (Q ++ [e₀]) f' out := Write.append hrK hwK₀ hwK
  have hto : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  refine ⟨hto, (Call.FrameTransport.of_update hl hto hin).outFrames, fun {ρ name w} hx => ?_⟩
  have hew : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ d (Ω.update i out) := .base hl hwAll rfl
  rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u, -, hwu⟩
  · exact ⟨_, hx₀⟩
  · rcases hdw.read hn with he | ⟨R, hR⟩
    · rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · cases he
      · cases he
    · exact ⟨⟨i, (Q ++ e₀ :: P) ++ R⟩, .base hl (hrAll.append hR)⟩
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e S =>
        have he := Write.var_head hwu
        subst he
        apply hvar
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-- A dead wrap of a node keeps the unreserved loans (`Write.resKept_wrap`'s twin). -/
theorem Write.resKept_deadWrap {w w' n d : Value} {P : PathElems} (hdw : d.DeadWrapOf n)
    (hw : Write w P d w') (hr : Read w P n) : w.ResKept w' :=
  hw.resKept_of fun r hr' x hx => by
    obtain rfl := hr'.det hr
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · simpa [Value.resFalseLoans] using hx
    · simpa [Value.resFalseLoans] using hx

/-- **`frozen_kill_steps` (v2) after a dead wrap, with pins pending** (the twin of
    `Env.FrozenKillStepsHeld2.botWrite`): a borrow kept from the source sits at a position not
    below the dead borrow (the wrapped node has no `⊥` child); the others are the fresh
    kill-steps. -/
theorem Env.FrozenKillStepsHeld2.deadWrapWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {n d : Value} (hdw : d.DeadWrapOf n)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π d Ω') (hcb : n.childAt .bot = none)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hfr : Env.FksFresh D Δ Γ Ω Ω') : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, rfl⟩ := hw
    exact Env.curFrame_bindings_length_update _ _ _
  have hU : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  refine hf.keptOn hhid hanc hlen (fun q ℓ α₀ α τ0 τp w w₀ hr₁ hr₀ => ?_) hfr hU
  refine Env.posKept_of_write hw q fun e S hq => ?_
  subst hq
  obtain ⟨d₁, hd₁, hrd₁⟩ := EnvRead.split hr₁
  obtain rfl := EnvRead.det hd₁ hw.read_written
  obtain ⟨d₀, hd₀, hrd₀⟩ := EnvRead.split hr₀
  obtain rfl := EnvRead.det hd₀ hr
  obtain ⟨x₁, hx₁, -⟩ := Read.cons_iff.mp hrd₁
  obtain ⟨x₀, hx₀, -⟩ := Read.cons_iff.mp hrd₀
  cases e with
  | bot =>
      rw [hcb] at hx₀
      cases hx₀
  | _ =>
      rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp [Value.childAt] at hx₁
      · simp [Value.childAt] at hx₁

/-- **The FKS clauses at a mutable borrow moved below a dead wrap** (the twin of
    `Env.FksAt.insertBot_arlShapes`): transported from FKS v2 of the source at its old position
    (not visible, since `π` is not), the live-form premise being unavailable below `.bot`. -/
theorem Env.FksAt.insertDW {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {n d : Value} (hdw : d.DeadWrapOf n)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π d Ω')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) (hnvπ : ¬ Ω.VisiblePath π)
    (hold : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.FksAt D Δ Γ Ω q α₀ α τ_p w)
    {T' : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead Ω' (π ++ (PathElem.bot :: T')) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.FksAt D Δ Γ Ω' (π ++ (PathElem.bot :: T')) α₀ α τ_p w := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  rcases EnvWrite.insertDW_back hdw hr hw hx with ⟨T'', hq, hx₀, hIFH, hIFNH⟩ | ⟨hne, -⟩
  swap
  · exact (hne .bot T' rfl).elim
  have hT : T'' = T' := by
    have h₁ := congrArg Path.projs hq
    simp only [Path.append_projs] at h₁
    simpa using h₁.symm
  subst hT
  have hnv₀ : ¬ Ω.VisiblePath (π ++ T'') := by
    rintro ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T'') at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hF := hold _ ℓ α₀ α τ_p_0 τ_p w hx₀
  refine ⟨fun hnv hsub hnc => ?_, fun a ha' hnv hout hnh hha hfr => ?_⟩
  · have hsub₀ := Env.wrapAt_subject (q' := π ++ T'') hh hP' hlen rfl hsub
    have hnc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ T'') α₀ := fun hi =>
      hnc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hIFH hi)
    obtain ⟨h₁, h₂⟩ := hF.1 hnv₀ hsub₀ hnc₀
    rw [hK]
    refine ⟨fun hlp => ?_, h₂⟩
    rcases hlp with hn | hi | hi | ⟨-, hr' | hr'⟩
    · exact h₁ (.inl hn)
    · exact (hIFNH α₀ hi).elim
    · exact (Env.not_insideFoldedNotHidingHeld_zero hi).elim
    · exact (Env.not_revealablePath_below_deadWrap hdw hw.read_written .bot T'' hr').elim
    · exact (Env.not_revealablePathHeld_zero hr').elim
  · rw [hK]
    refine hF.2 a ha' hnv₀ ?_ (by rw [← hh]; exact hnh) (by rw [← hh]; exact hha) hfr
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hlen] at hout
    exact hout

/-- Proof-only (round m23): **a crossed borrow's new content in the good case of the crossing
    fact** (w3's `Value.DrCrossGood_m19w3`) in the context `G`: the content `w` is the content of a
    mutable borrow read at a path `P₁` of some value `f'` re-checked against `τf` in a context
    `Θ ≤ G`, in the good case there (good header, structural path, no Dead-Right crossing at or
    above, dead index). For WRAP-DR's field arm `f'` is the new field against its declared type;
    for the activated arm, the new given-back value against `τ_f` under the congruence re-check. -/
def Env.DrCrossGoodAt_wdr (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (α : Option Lifetime)
    (τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (Θ : BC.LftCtx) (Α : BC.LftSet) (f' : Value) (τf : BC.Ty) (P₁ : PathElems) (ℓ : LoanId)
    (α₀ : Lifetime) (τ_p_0 : BC.Ty),
    BC.Ctx.Le Θ G ∧ f'.toBC.WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Θ Α f'.toBC τf ∧
    Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Value.DrCrossGood_m19w3 D Δ Θ G Α f' τf P₁ α

/-- **The good case types the new content** (`Value.DrCrossGood_m19w3.hasType`). -/
theorem Env.DrCrossGoodAt_wdr.hasType {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {G : BC.LftCtx} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (h : Env.DrCrossGoodAt_wdr D Δ G α τ_p w) : HasType D Δ G ∅ w τ_p := by
  obtain ⟨Θ, Α, f', τf, P₁, ℓ, α₀, τ_p_0, hle, hwf, hre, hr, hg⟩ := h
  exact hg.hasType hD hle hwf hre hr

/-- Proof-only (round m23): **the WRAP-DR gate at a crossed borrow** (the analogue of w3's
    `Env.DrStepGated_m20w3`): in every killed context of `Γ^Ω` where the old content `w₀` is typed
    at the promise, the new content `w` is in the good case. -/
def Env.DrCrossGated_wdr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (α : Option Lifetime) (τ_p : BC.Ty) (w₀ w : Value) : Prop :=
  ∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ w₀ τ_p →
    Env.DrCrossGoodAt_wdr D Δ ((Env.hctx Γ Ω).killOpt c) α τ_p w

/-- Proof-only (round m25): **the good-header gate of a WRAP-DR step**: every mutable borrow
    crossed above the wrapped node (`π = q ++ deref :: P₂`) whose content changed is inside the
    gate (`Env.DrCrossGated_wdr`, w3's `Value.DrCrossGood_m19w3`). The analogue of w3's
    `Env.DrStepGated_m20w3`. -/
def Env.ExitWrapDRGate (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (π : Path) (n d : Value), EnvRead Ω π n → EnvWrite Ω π d Ω' → d.DeadWrapOf n →
    ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w w₀ : Value) (P₂ : PathElems), EnvRead Ω' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → π = q ++ (PathElem.deref :: P₂) →
      Write w₀ P₂ d w →
      (¬ ∃ w₁, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₁) ∧ w.toBC = w₁.toBC) →
      Env.DrCrossGated_wdr D Δ Γ Ω α τ_p w₀ w

/-- Proof-only (round m243A, CUR-5): **a current-frame dead wrap with (CF)**: some dead-wrap write
    reaching `Ω'` is at a position `π` of the current frame, not visible, whose crossed borrows are
    no subjects of the hidden gate (`Env.CrossNonSubj_m230I`). A witness: its readers use its own
    position. -/
def Env.ExitWrapDRCurW_m243A (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (π : Path) (n d : Value), EnvRead Ω π n ∧ EnvWrite Ω π d Ω' ∧ d.DeadWrapOf n ∧
    n.childAt .bot = none ∧ ¬ Ω.VisiblePath π ∧ ¬ Ω.OutsideCurFrame π ∧
    Env.CrossNonSubj_m230I Γ Ω π

/-- Proof-only (round m25): **a gated WRAP-DR step** (the exit walk's W-DR outcome). Round m243A
    (CUR-5): the gate is asked in an OUTER frame only; in the current frame the step may instead
    carry (CF) at its position (`Env.ExitWrapDRCurW_m243A`). -/
def Env.ExitWrapDRStepG (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.ExitWrapDRStep D Δ Γ Ω Ω' ∧
    (Env.ExitWrapDRGate D Δ Γ Ω Ω' ∨ Env.ExitWrapDRCurW_m243A Γ Ω Ω')

/-! ### Round m280A: the gate of a W-DR step crossing no mutable borrow -/

/-- Proof-only (round m280A): **no mutable borrow is read at a strict prefix of `R` in `v`** (the
    form of the walk's "no crossing" premises, e.g. `Env.exitLiveWalk_rnfNorm`'s). -/
def Value.NoMbCross_m280A (v : Value) (R : PathElems) : Prop :=
  ∀ (R₁ S : PathElems), R = R₁ ++ S → S ≠ [] →
    ∀ (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty) (u : Value),
      ¬ Read v R₁ (.mutBorrow ℓ β₀ β σ_0 σ u)

/-- Nothing is crossed by the empty path. -/
theorem Value.NoMbCross_m280A.nil (v : Value) : Value.NoMbCross_m280A v [] := by
  intro R₁ S hR hS
  exact absurd (List.append_eq_nil_iff.mp hR.symm).2 hS

/-- A prefix of a path crossing no mutable borrow crosses none. -/
theorem Value.NoMbCross_m280A.prefix {v : Value} {R₁ R₂ : PathElems}
    (h : Value.NoMbCross_m280A v (R₁ ++ R₂)) : Value.NoMbCross_m280A v R₁ := by
  intro A S hA hS
  refine h A (S ++ R₂) (by rw [hA, List.append_assoc]) ?_
  intro he
  exact hS (List.append_eq_nil_iff.mp he).1

/-- Below a fake mutable loan: its `.loan` edge crosses no mutable borrow. -/
theorem Value.NoMbCross_m280A.fakeLoan {v : Value} {R : PathElems} (h : Value.NoMbCross_m280A v R)
    (γ : Option Lifetime) : Value.NoMbCross_m280A (.fakeMutLoan γ v) (.loan :: R) := by
  intro R₁ S hR hS ℓ β₀ β σ_0 σ u hr
  cases R₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact h R₁ S hR hS ℓ β₀ β σ_0 σ u hcr

/-- **The gate of a dead wrap crossing no mutable borrow inside its container** (round m280A; the
    no-crossing case of `Env.ExitWrapDRGate.of_actKept_m157A`, for both arms): the dead wrap `d` of
    the node `n` at the path `Q ++ e₀ :: P` of the binding `i`, below the content container `K`
    read at `Q` whose child at `e₀` is `c`, with no mutable borrow of `c` at a strict prefix of
    `P`. A mutable borrow of the new environment whose BC content changed
    (`EnvWrite.mutBorrow_notKept_cases`) is in the dead wrap — impossible, its borrows are below
    `.bot` and `n` has no `⊥` child — or strictly above `n` below `K`, crossed by `P` — excluded.
    So the gate is vacuous. -/
theorem Env.ExitWrapDRGate.of_noCross_m280A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out K c n d : Value} {Q P : PathElems}
    {e₀ : PathElem} (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q K)
    (hct : K.IsContentContainer) (hKc : K.childAt e₀ = some c)
    (hrAll : Read root (Q ++ e₀ :: P) n) (hwAll : Write root (Q ++ e₀ :: P) d out)
    (hdw : d.DeadWrapOf n) (hcb : n.childAt .bot = none) (hnc : Value.NoMbCross_m280A c P) :
    Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out) := by
  intro π₀ n₀ d₀ _ _ _ q ℓ α₀ α τ_p_0 τ_p w w₀ P₂ hr' hr₀ _ _ hne
  exfalso
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ d (Ω.update i out) := .base hl hwAll rfl
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := e₀) (P := P) rfl hrK hct hr'
      hne with ⟨S, rfl, hn⟩ | ⟨hqpos, -, S, S', hSne, hproj, hq'⟩
  · /- in the dead wrap: below its `.bot` edge, at a position `n` does not have -/
    cases S with
    | nil =>
        have he := Read.det hn (.base rfl rfl)
        rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases he
        · cases he
    | cons e T =>
        obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hn
        have he : e = .bot := by
          rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases e with
            | bot => rfl
            | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hy
          · cases e with
            | bot => rfl
            | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hy
        subst he
        cases hr₀ with
        | base hl' hr'' =>
            simp only [Path.append_pos, Path.append_projs] at hl' hr''
            rw [hl] at hl'
            cases hl'
            obtain ⟨y', hy', hy'r⟩ := Read.split hr''
            cases Read.det hy' hrAll
            obtain ⟨z, hz, -⟩ := Read.cons_iff.mp hy'r
            rw [hcb] at hz
            cases hz
  · /- strictly above `n` below `K`: crossed by `P`, excluded -/
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hproj hq'
    subst hqpos hq'
    have hPS : P = S' ++ S := by
      simp only [List.append_assoc, List.cons_append] at hproj
      exact (List.cons.inj (List.append_cancel_left hproj)).2
    have hrq : Read root (Q ++ e₀ :: S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
      cases hr₀ with
      | base hl' hr'' =>
          rw [hl] at hl'
          cases hl'
          exact hr''
    obtain ⟨y, hy, hyr⟩ := hrq.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hKc] at hc₁
    cases hc₁
    exact hnc S' S hPS hSne ℓ α₀ α τ_p_0 τ_p w₀ hcr

/-- The crossed borrow after a write below it: its content is the written one. -/
theorem Write.read_crossed_m51A {root out d w w' : Value} {R₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hwr : Write root (R₁ ++ .deref :: P₂) d out)
    (h₁ : Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (h₂ : Write w P₂ d w') :
    Read out R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨v₁, v₁', hv₁, hw₁, hw₂⟩ := Write.split hwr
  obtain rfl := Read.det hv₁ h₁
  cases hw₁ with
  | derefMutBorrow hv hp hout hw' =>
      cases hv
      cases hout
      simp only [List.cons.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      obtain rfl := Write.det hw' h₂
      exact hw₂.readback
  | base hp _ => cases hp
  | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
  | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all

/-- **The crossing fact of a gated WRAP-DR** (round m137A): the good-header gate types every
    crossed borrow whose BC content changes in each killed context of `Γ^Ω` where its old content
    was typed (`Env.DrCrossGated_wdr`, `Env.DrCrossGoodAt_wdr.hasType`); a crossed borrow whose BC
    content is unchanged keeps its typings trivially. So the value-level crossing fact holds in
    its K-form for every crossed borrow, in the killed contexts of `Γ^Ω`, hence of `Γ.thaw^Ω`
    (`Env.keep_thaw_m131A`). -/
theorem Env.ExitWrapDRGate.crossK_m137A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {root out n d : Value}
    {R : PathElems} (hg : Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out))
    (hl : Ω.lookup i = some root) (hrn : Read root R n) (hwr : Write root R d out)
    (hdw : d.DeadWrapOf n) :
    Call.Value.DWCrossK_m133A D Δ (fun _ _ => True) (Env.hctx Γ.thaw Ω) root R d := by
  intro R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ _
  subst hR
  by_cases heq : w'.toBC = w.toBC
  · intro b ht
    unfold HasType at ht ⊢
    rw [heq]
    exact ht
  refine Env.keep_thaw_m131A hhw fun c ht => ?_
  refine (hg ⟨i, R₁ ++ .deref :: P₂⟩ n d (.base hl hrn) (.base hl hwr rfl) hdw ⟨i, R₁⟩ ℓ α₀ α
    τ_p_0 τ_p w' w P₂ (.base (Env.lookup_update_self hl) (Write.read_crossed_m51A hwr h₁ h₂))
    (.base hl h₁) rfl h₂ ?_ c ht).hasType hD
  rintro ⟨w₁, ⟨hl₁, hr₁⟩, heq'⟩
  obtain rfl := Option.some.inj (hl₁.symm.trans hl)
  cases Read.det hr₁ h₁
  exact heq heq'

/-- **W-DR-CARRY, closed** (round m51 for a step changing no crossed borrow's BC content,
    formerly the row `killCarry`; round m137A for every gated step, formerly the row
    `Env.ExitWrapDROpen.killCarryCross`): a WRAP-DR inside its good-header gate (`hg`) carries the
    caller kill-steps, the covers, the frozen hidden lifetimes and the outer forms
    (`Call.Env.KillCarry`), for every tracked family. Both arms by the container-agnostic
    dead-wrap kit `Call.Env.KillCarry.of_deadWrap_m51A`: the container (the folded value, or the
    activated node) keeps its BC view; no node strictly above the wrapped one in the rewritten
    child has a hard initial lifetime (the step's `hhi`), so no tracked node is crossed; the
    crossing fact, in its K-form, is the gate's (`Env.ExitWrapDRGate.crossK_m137A`). The
    false-as-stated shape of the former row (m134: a borrow crossed above a W-DR'd crossed borrow
    whose promise has a live borrow type there, `deadMutBorrow_not_le_liveMutBorrow`) fails the
    gate, so it is not a case of this carry (round m25's row `ungated`, deleted round m280A: the
    walk never takes an ungated outer-frame step, `Env.walkOutcome_wdr`). -/
theorem Env.ExitWrapDRStep.killCarry_m137A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (h : Env.ExitWrapDRStep D Δ Γ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hg : Env.ExitWrapDRGate D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, hwfK, hP,
      hrM, hdw, hwP, -, -, -, -, hhi, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
      hwfK, hP, hrM, hdw, hwP, -, -, -, -, hhi, -, -, rfl⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      cases u with
      | activatedResBorrow => simp [Value.VisibleAlong] at hu
      | activatedResLoan => simp [Value.VisibleAlong] at hu
      | _ => simp [Value.actStored] at hs
    exact Call.Env.KillCarry.of_deadWrap_m51A hD hl hrK hwK
      (Value.actStored_contentContainer hs c').1 hc (Value.actStored_write hs c') hwu
      ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrM hdw hwP hnvR hh ha hhi
      (hg.crossK_m137A hD hinv.hiddenWf hl hrAll hwAll hdw)
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
        some vs[k] := by simp [Value.childAt, hk]
    have hwK₀ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl (.base rfl rfl)
    have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl hwP
    have hrAll : Read root (Q ++ .field k :: P) m :=
      hrK.append (Read.cons_iff.mpr ⟨vs[k], hKc, hrM⟩)
    have hwAll : Write root (Q ++ .field k :: P) d out := Write.append hrK hwK₁ hwK
    have hnvR : ¬ root.VisibleAlong (Q ++ .field k :: P) := fun hvis => by
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      simp [Value.VisibleAlong] at hu
    exact Call.Env.KillCarry.of_deadWrap_m51A hD hl hrK hwK (by simp [Value.IsContentContainer])
      hKc hwK₀ hwK₁ (Values.WeakWellFormed.get (hwfK.weak hD).2.1 hget') hP hrM hdw hwP hnvR hh ha
      hhi (hg.crossK_m137A hD hinv.hiddenWf hl hrAll hwAll hdw)

/-- **(CF) at a write position makes the kill-step clauses of a crossed borrow vacuous** (round
    m243A; the position-level form of `Env.WalkViolator.crossed_fksAt_m230I`): a mutable borrow
    read at a strict prefix `q` of a current-frame position `π` with (CF) has its initial lifetime
    protected, not hidden, or inside a fold hiding its chain; so in a target `Ω'` keeping the
    hidden lifetimes, the protection, the frame and the hiding folds at `q`, neither clause of
    `Env.FksAt` applies, whatever the new content. -/
theorem Env.CrossNonSubj_m230I.fksAt_m243A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π q : Path} {S : PathElems} (hcf : Env.CrossNonSubj_m230I Γ Ω π)
    (hπ : π = q ++ S) (hS : S ≠ []) {ℓ : LoanId} {β₀ : Lifetime} {β' : Option Lifetime}
    {σ_0 σ : BC.Ty} {u₀ : Value} (hr : EnvRead Ω q (.mutBorrow ℓ β₀ β' σ_0 σ u₀))
    (hcur : ¬ Ω.OutsideCurFrame q) (hh : Ω'.hidden = Ω.hidden)
    (hP : Env.prot Γ Ω' = Env.prot Γ Ω)
    (hcfo : Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q)
    (hifhc : Ω.InsideFoldedHidingChain q β₀ → Ω'.InsideFoldedHidingChain q β₀)
    (σ' : BC.Ty) (u : Value) : Env.FksAt D Δ Γ Ω' q β₀ β' σ' u := by
  refine ⟨fun _ hsub hni => ?_, fun _ _ _ hout => absurd (hcfo hout) hcur⟩
  exfalso
  rcases hsub with hhu | ⟨hout, -⟩
  · rw [hh, hP] at hhu
    obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
    exact hni (hifhc ((hcf q S ℓ β₀ β' σ_0 σ u₀ hπ hS hr).1 (List.mem_toFinset.mp hβ₀h) hβ₀p))
  · exact hcur (hcfo hout)

/-- (CF) at a position gives (CF) at every prefix of it (the borrows strictly above the prefix are
    strictly above the position). -/
theorem Env.CrossNonSubj_m230I.prefix_m243A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {P' P S : PathElems} (h : Env.CrossNonSubj_m230I Γ Ω ⟨i, P'⟩) (hP : P' = P ++ S) :
    Env.CrossNonSubj_m230I Γ Ω ⟨i, P⟩ := by
  subst hP
  intro q S' ℓ β₀ β' σ_0 σ u₀ hq hS' hr
  refine h q (S' ++ S) ℓ β₀ β' σ_0 σ u₀ ?_ (fun he => hS' (List.append_eq_nil_iff.mp he).1) hr
  obtain ⟨qp, qs⟩ := q
  have h₁ : i = qp := congrArg Path.pos hq
  have h₂ : P = qs ++ S' := congrArg Path.projs hq
  subst h₁ h₂
  show Path.mk i (qs ++ S' ++ S) = Path.mk i (qs ++ (S' ++ S))
  rw [List.append_assoc]

/-- **The preservation facts of WRAP-DR** (the twin of `Env.ExitWrapVStep.facts`):
    `Env.ExitWrapDRStep.reorg`, `Env.exitWrapDR_writeAt`, the pin premises
    (`Env.EndPinPremises.containerWrite`, `.foldedWrite`), `sim_inv`'s FKS-free part
    (`Env.RetargetFacts.updateAny`, `Env.OuterRevealedCovered.walk` along the wrap's walk), FKS v2
    (`Env.FrozenKillStepsHeld2.deadWrapWrite`), the End-exit kit
    (`Env.ExitKitRest.deadWrapWrite`), the dead-region protection
    (`Env.ArlDeadRegionProtOn.of_write`), P3 (`Env.TrackedUncrossable.envWrite_leaf`), the carry
    in the current frame (`Call.Env.KillCarry.of_outFrames_eq`), the outer carry
    (`Env.ExitWrapDRStep.killCarry_m137A`, from the gate; until round m137A the residue
    `killCarryCross` when a crossed borrow's content changed); round m25: the crossed borrows'
    kill-steps from the gate (`hg`, `Env.ExitWrapDRGate`). Round m243A (CUR-5): `hg` is the gate
    OR a current-frame witness with (CF) (`Env.ExitWrapDRCurW_m243A`): then the outer frames are
    unchanged (the kill carry by `Call.Env.KillCarry.of_outFrames_eq`) and the crossed borrows'
    clauses are vacuous (`Env.CrossNonSubj_m230I.fksAt_m243A`). -/
theorem Env.ExitWrapDRStep.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω')
    (hg : Env.ExitWrapDRGate D Δ Γ Ω Ω' ∨ Env.ExitWrapDRCurW_m243A Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω') := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  have hU : Ω'.upConstraints = Ω.upConstraints := by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · rfl
    · rfl
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) hU
  obtain ⟨hft, hvar, hpre', hcore, π, n₀, d₀, hrπ, hwπ, hdw₀, hcb, hnvπ⟩ :
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧
      ∃ (π : Path) (n₀ d₀ : Value), EnvRead Ω π n₀ ∧ EnvWrite Ω π d₀ Ω' ∧ d₀.DeadWrapOf n₀ ∧
        n₀.childAt .bot = none ∧ ¬ Ω.VisiblePath π := by
    rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, -, hP,
        hrM, hdw, hwP, -, -, -, -, hhi, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, -⟩, -, -, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, hQ, hrK, hwK,
        -, hP, hrM, hdw, hwP, -, -, -, -, hhi, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, -⟩, -, rfl⟩
    · obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
      obtain ⟨hto', hft, hvar⟩ := Env.exitWrapDR_writeAt hdw hget hQ hrK hwK hctK hctK' (by simp)
        hc hwu (Value.actStored_write hs c') (Value.LoanSpineAlong.foldedSpine P hP) hrM
      have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
        | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
        | _ => simp [Value.actStored] at hs
      have hin' : out.initLfts = root.initLfts :=
        Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
          Value.IsContentContainer.initLfts_eq hctK'])
      obtain ⟨hsrc, hhd⟩ := hdw.forgetSource
      have hleaf : Nonempty {t : Value.WalkTree n d // t.SpineGood []} :=
        ⟨⟨.stop hsrc (by rw [hhd]; exact Finset.empty_subset _), fun P' x hcr _ => by
          cases hcr
          exact .inr ⟨[], rfl⟩⟩⟩
      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hrM hwP
      have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
        refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
          hctK hc hwe t (fun P' y hcr hy _ a ha' => ?_) (fun a => by rw [hh]) hW
        exfalso
        rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
        · rw [h0] at ha'
          exact Finset.notMem_empty a ha'
        · rw [hhi P' S y hS hy] at ha'
          exact Finset.notMem_empty a ha'
      have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
        obtain rfl := hr'.det hrK
        exact Write.resKept_deadWrap hdw hwu hru
      refine ⟨hft, hvar, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha,
        (Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres horc
          (fun _ => Value.AnchStep_m155I.deadWrap_m166A hrAll hwAll hdw)).simInvariantCore
          hinv.toCore,
        ⟨i, Q ++ .loan :: P⟩, n, d, .base hl hrAll, .base hl hwAll rfl, hdw,
        Value.not_bot_of_read_mutBorrow hR hbR, fun ⟨x', v', hv', hvis⟩ => ?_⟩
      change Ω.bindings[i]? = _ at hv'
      rw [hget] at hv'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
      change root.VisibleAlong (Q ++ .loan :: P) at hvis
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      cases u with
      | activatedResBorrow => simp [Value.VisibleAlong] at hu
      | activatedResLoan => simp [Value.VisibleAlong] at hu
      | _ => simp [Value.actStored] at hs
    · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
      have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
          some vs[k] := by simp [Value.childAt, hk]
      have hwK₀ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
          (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
        .fieldAdt rfl hget' rfl rfl (.base rfl rfl)
      have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
          (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
        .fieldAdt rfl hget' rfl rfl hwP
      have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) m :=
        .fieldAdt rfl hget' rfl hrM
      have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
        simp [Value.IsContentContainer]
      have hctK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).IsContentContainer
          := by simp [Value.IsContentContainer]
      obtain ⟨hto', hft, hvar⟩ := Env.exitWrapDR_writeAt hdw hget hQ hrK hwK hctK hctK' (by simp)
        hKc hwK₁ hwK₀ (Value.LoanSpineAlong.foldedSpine P hP) hrM
      have hrAll : Read root (Q ++ .field k :: P) m := hrK.append hrK₁
      have hwAll : Write root (Q ++ .field k :: P) d out := Write.append hrK hwK₁ hwK
      have hwe : Write root (Q ++ [.field k]) f' out := Write.append hrK hwK₀ hwK
      have hin' : out.initLfts = root.initLfts :=
        Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
          Value.IsContentContainer.initLfts_eq hctK'])
      obtain ⟨hsrc, hhd⟩ := hdw.forgetSource
      have hleaf : Nonempty {t : Value.WalkTree m d // t.SpineGood []} :=
        ⟨⟨.stop hsrc (by rw [hhd]; exact Finset.empty_subset _), fun P' x hcr _ => by
          cases hcr
          exact .inr ⟨[], rfl⟩⟩⟩
      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hrM hwP
      have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
        refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
          hctK hKc hwe t (fun P' y hcr hy _ a ha' => ?_) (fun a => by rw [hh]) hW
        exfalso
        rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
        · rw [h0] at ha'
          exact Finset.notMem_empty a ha'
        · rw [hhi P' S y hS hy] at ha'
          exact Finset.notMem_empty a ha'
      have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
        obtain rfl := hr'.det hrK
        exact Write.resKept_deadWrap hdw hwK₁ hrK₁
      refine ⟨hft, hvar, hpre.foldedWrite hget hrK hwK hh ha,
        (Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres horc
          (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK)).simInvariantCore
          hinv.toCore,
        ⟨i, Q ++ .field k :: P⟩, m, d, .base hl hrAll, .base hl hwAll rfl, hdw,
        Value.not_bot_of_read_mutBorrow hR hbR, fun ⟨x', v', hv', hvis⟩ => ?_⟩
      change Ω.bindings[i]? = _ at hv'
      rw [hget] at hv'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
      change root.VisibleAlong (Q ++ .field k :: P) at hvis
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      simp [Value.VisibleAlong] at hu
  have hkc : Ω'.outFrames ≠ Ω.outFrames → ∀ L Φ : Nat → Finset Lifetime,
      (∀ k a, a ∈ L k → a ∈ Γ.frozen) → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
    intro hne L Φ _
    rcases hg with hg | ⟨π', n', d', -, hwπ', -, -, -, hcur', -⟩
    · exact Env.ExitWrapDRStep.killCarry_m137A hinv h hh ha hg L Φ
    · /- round m243A: a current-frame write keeps the outer frames -/
      exfalso
      obtain ⟨-, -, rfl⟩ := hwπ'
      exact hne (Env.outFrames_update_of_lt _ _ _ (Nat.lt_of_not_le hcur'))
  have hfr : Env.FksFresh D Δ Γ Ω Ω' := by
    intro q ℓ α₀ α τ_p_0 τ_p w hx hnk
    rcases hg with hg | ⟨π', n', d', hrπ', hwπ', hdw', -, hnvπ', hcur', hcf'⟩
    swap
    · /- round m243A (CUR-5): a current-frame step with (CF) at its position: a crossed borrow's
         clauses are vacuous (`Env.CrossNonSubj_m230I.fksAt_m243A`) -/
      rcases EnvWrite.insertDW_back hdw' hrπ' hwπ' hx with ⟨T', rfl, -, -, -⟩ |
        ⟨-, w₀, hold, rfl | ⟨P₂, hπq, -⟩⟩
      · exact Env.FksAt.insertDW hdw' hrπ' hwπ' hW hh ha hnvπ'
          (fun _ _ _ _ _ _ _ hx' => Env.FksAt.of_fks2_arlShapes hinv.frozenKillSteps2 hx') hx
      · exact (hnk ⟨w, hold, rfl⟩).elim
      · obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwπ' hh ha
        have hpos : q.pos = π'.pos := (congrArg Path.pos hπq).symm
        have hpk := Env.posKept_of_write hwπ' q fun e' T heq => by
          have h₁ := congrArg (fun p : Path => p.projs.length) heq
          rw [hπq] at h₁
          simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
          omega
        refine hcf'.fksAt_m243A hπq (List.cons_ne_nil _ _) hold
          (fun ho => hcur' (by unfold Env.OutsideCurFrame at ho ⊢; rwa [hpos] at ho)) hh hP'
          (fun hout => ?_) (fun hi => Env.InsideFoldedHidingChain.transport
            (fun η hη => (hch α₀) ▸ hη) hpk.2.1 hi) τ_p w
        unfold Env.OutsideCurFrame at hout ⊢
        rw [hlen] at hout
        exact hout
    rcases EnvWrite.insertDW_back hdw₀ hrπ hwπ hx with ⟨T', rfl, -, -, -⟩ |
      ⟨-, w₀, hold, rfl | ⟨P₂, hπq, hwd⟩⟩
    · exact Env.FksAt.insertDW hdw₀ hrπ hwπ hW hh ha hnvπ
        (fun _ _ _ _ _ _ _ hx' => Env.FksAt.of_fks2_arlShapes hinv.frozenKillSteps2 hx') hx
    · exact (hnk ⟨w, hold, rfl⟩).elim
    · -- the good-header gate: the new content keeps the old typings
      have hgq := hg π n₀ d₀ hrπ hwπ hdw₀ q ℓ α₀ α τ_p_0 τ_p w w₀ P₂ hx hold hπq hwd hnk
      obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwπ hh ha
      refine Env.FksAt.of_retyped (Env.FksAt.of_fks2_arlShapes hinv.frozenKillSteps2 hold)
        (Env.posKept_of_write hwπ q fun e' T heq => ?_) hh hW hP' (fun hout => ?_)
        (fun η hη => (hch α₀) ▸ hη)
        (fun c ht => (hgq c ht).hasType hwf.declsWf)
      · have h₁ := congrArg (fun p : Path => p.projs.length) heq
        rw [hπq] at h₁
        simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
        omega
      · unfold Env.OutsideCurFrame at hout ⊢
        rw [hlen] at hout
        exact hout
  have h2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' :=
    Env.FrozenKillStepsHeld2.deadWrapWrite hdw₀ hinv.frozenKillSteps2.real hrπ hwπ hcb hh ha hfr
  have hprot : ∀ K : BC.LftCtx, Env.prot K Ω' = Env.prot K Ω := fun K =>
    Env.prot_congr_perm rfl fun q => by rw [ha]
  refine ⟨hr, hcore.toPending h2.1.v1 (.ofReal h2), hpre', hto, hft, hh, ha, hvar, fun hk => ?_,
    fun S hS => ?_, fun L Φ hL => ?_, fun L Φ hT => ?_⟩
  · exact (Env.ExitKitRest.deadWrapWrite ⟨hk.pmbAnchorsHidden, hk.phiFoldExists⟩ hdw₀ hrπ
      hwπ).toExitKit
  · rcases hdw₀ with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hS.of_write hrπ hwπ (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ he => by cases he) hW hh (hprot Γ)
    · exact hS.of_write hrπ hwπ (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ he => by cases he) hW hh (hprot Γ)
  · by_cases hout : Ω'.outFrames = Ω.outFrames
    · exact Call.Env.KillCarry.of_outFrames_eq hout (fun a h => by rw [hh] at h; exact h)
        (fun p hp => by rw [ha]; exact hp)
        (Env.hctx_up_of_sub (by obtain ⟨-, -, rfl⟩ := hwπ; exact Finset.Subset.refl _)
          (fun a ha' => .inl (by rw [hh]; exact ha'))
          (fun _ _ hl hnh => ⟨hl, fun h => hnh (by rw [hh] at h; exact h)⟩))
    · exact hkc hout L Φ hL
  · rcases hdw₀ with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hT.envWrite_leaf hwπ (fun e Y h => by simp [Value.BoxBorrowIteAlong] at h)
        (fun e Y h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    · exact hT.envWrite_leaf hwπ (fun e Y h => by simp [Value.BoxBorrowIteAlong] at h)
        (fun e Y h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

/-- **WRAP-DR lowers `openMbCount` and keeps `rlTrueCount`**: `M` counted itself, the dead borrow
    counts nothing; the dead borrow's retained value `M` is counted by `rlTrueCount`. -/
theorem Env.ExitWrapDRStep.measure {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    Ω'.openMbCount < Ω.openMbCount ∧ Ω'.rlTrueCount = Ω.rlTrueCount := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, -, hP,
      hrM, hdw, hwP, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, hQ, hrK, hwK,
      -, hP, hrM, hdw, hwP, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩, -, rfl⟩
  · obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    have hPf := Value.LoanSpineAlong.foldedSpine P hP
    have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
    have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
          (Value.FoldedSpineAlong.noVml hPf))
    have h1 := hwAll.openMbCount_add hrAll hbot hvQ
    have h3 := hR.openMbCount_le hbR hvR
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have h2 := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
    obtain ⟨hd1, hd2⟩ := hdw.counts
    simp only [Value.openMbCount] at h3
    dsimp only at h2
    exact ⟨Env.openMbCount_update_lt hget (by omega), by omega⟩
  · have hrAll : Read root (Q ++ .field k :: P) m :=
      hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
    have hwAll : Write root (Q ++ .field k :: P) d out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
    have hPf := Value.LoanSpineAlong.foldedSpine P hP
    have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
    have hvQ : root.NoVmlAlong (Q ++ .field k :: P) :=
      (Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he)
          (by simp [Value.childAt, hk]) (Value.FoldedSpineAlong.noVml hPf))
    have h1 := hwAll.openMbCount_add hrAll hbot hvQ
    have h3 := hR.openMbCount_le hbR hvR
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have h2 := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
    obtain ⟨hd1, hd2⟩ := hdw.counts
    simp only [Value.openMbCount] at h3
    dsimp only at h2
    exact ⟨Env.openMbCount_update_lt hget (by omega), by omega⟩

/-- (round m441A) `Env.ExitWrapDRStepAct.of_node` with the cover witness of its write (`Env.CovWit_m437A`). -/
theorem Env.ExitWrapDRStepAct.of_node_w_m441A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u c : Value} {τ_s : BC.Ty} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime}
    {τ'_p τ'_c : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : c.LoanSpineAlong false P) (hrM : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhi : ∀ P' S y, P = P' ++ S → Read c P' y → y.hardInitLfts = ∅)
    {Α' : BC.LftSet} (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC (.mutBorrow β τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s)
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) ∧
      (Value.NoMbCross_m280A c P → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out)) ∧
      Env.CovWit_m437A Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨c', hwP⟩ := read_write_exists hrM
    (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hnwf := Value.WellFormed.read_at_spine hrM hcwf hPf
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hrw : Read root (Q ++ .loan :: P ++ [.deref]) w := by
    have h := hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩ :
      Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w)
    simpa using h
  have hEw : EnvRead Ω ⟨i, Q ++ .loan :: P ++ [.deref]⟩ w := .base hl hrw
  have halw : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHLw : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .loan :: P ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
  have hancw : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hforg := Forgettable.mutBorrow_of_bc
    (Α := Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) hD
    (hnwf.weak hD).toBCWF hfB hnwf.2.2.2.1 halw hHLw hancw
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwT
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvT
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) := by
    unfold Value.WellFormed
    exact ⟨hpc, hd, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  refine ⟨out, ⟨i, x, root, out, Q, u, c, c', τ_s, P, _, _, hget, hQ, hrK, hwK, hs, hc, hwfK, hP,
    hrM, .inl ⟨β, τ'_p, τ'_c, rfl⟩, hwP,
    fun _ => .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre c' hwP, hhi,
    ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩,
    fun h => .inr (hcf h), rfl⟩, fun hnc => ?_,
    Env.CovWit_m437A.act hget hrK hwK hs hc hrM hwP
      (Value.covRw_deadWrap_m437A (.inl ⟨β, τ'_p, τ'_c, rfl⟩)) hcf⟩
  exact Env.ExitWrapDRGate.of_noCross_m280A hget hrK (Value.actStored_contentContainer hs c').1
    hc hrAll hwAll (.inl ⟨β, τ'_p, τ'_c, rfl⟩) (by simp [Value.childAt]) hnc

/-- **WRAP-DR in an activated node's content, from the node's BC Dead-Right data**: `M` at the loan
    spine `P` of the content `c` (well formed at the node's index) is BC-forgettable at its index
    (`hfB`, Subtype-MutableBorrow-Dead-Right's premise), compatible with the target node
    `&β mut (τ'_p | τ'_c)` (well formed, valid in `Γ^Ω`), `β` dead; the new content re-checks
    (`hre`). `M`'s LLBCα forgettability is `Forgettable.of_toBC` (its lifetimes valid, its hidden
    lifetimes live, its anchors dead below a `⊥`-free path of a named binding). -/
theorem Env.ExitWrapDRStepAct.of_node {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u c : Value} {τ_s : BC.Ty} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime}
    {τ'_p τ'_c : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : c.LoanSpineAlong false P) (hrM : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhi : ∀ P' S y, P = P' ++ S → Read c P' y → y.hardInitLfts = ∅)
    {Α' : BC.LftSet} (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC (.mutBorrow β τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s)
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) ∧
      (Value.NoMbCross_m280A c P → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out)) :=
  (Env.ExitWrapDRStepAct.of_node_w_m441A hwf hhw hget hQ hrK hs hc hwfK hcwf hP hrM hhi hfB hd hcomp hwT
    hvT hre hcf).imp fun _ h => ⟨h.1, h.2.1⟩

/-- **WRAP-DR in a folded field, from the node's BC Dead-Right data** (as
    `Env.ExitWrapDRStepAct.of_node`; the field re-check `hre`). -/
theorem Env.ExitWrapDRStepField.of_node {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hfwf : vs[k].WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrM : Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhi : ∀ P' S y, P = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅)
    {Α' : BC.LftSet} (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC (.mutBorrow β τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ f', Write vs[k] P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩) :
    ∃ out, Env.ExitWrapDRStepField D Δ Γ Ω (Ω.update i out) ∧
      (Value.NoMbCross_m280A vs[k] P → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨f', hwP⟩ := read_write_exists hrM
    (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hrAll : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hnwf := Value.WellFormed.read_at_spine hrM hfwf hPf
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hrw : Read root (Q ++ .field k :: P ++ [.deref]) w := by
    have h := hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩ :
      Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w)
    simpa using h
  have hEw : EnvRead Ω ⟨i, Q ++ .field k :: P ++ [.deref]⟩ w := .base hl hrw
  have halw : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHLw : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
  have hancw : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hforg := Forgettable.mutBorrow_of_bc
    (Α := Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) hD
    (hnwf.weak hD).toBCWF hfB hnwf.2.2.2.1 halw hHLw hancw
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwT
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvT
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hpc, hd, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  refine ⟨out, ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', _, _, hget, hQ,
    hrK, hwK, hwfK, hP, hrM, .inl ⟨β, τ'_p, τ'_c, rfl⟩, hwP,
    fun _ => .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre f' hwP, hhi,
    ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩, hcf, rfl⟩,
    fun hnc => ?_⟩
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  exact Env.ExitWrapDRGate.of_noCross_m280A hget hrK (by simp [Value.IsContentContainer])
    (by simp [Value.childAt, List.getElem?_eq_getElem hk]) hrAll (Write.append hrK hwK₁ hwK)
    (.inl ⟨β, τ'_p, τ'_c, rfl⟩) (by simp [Value.childAt]) hnc

/-! ### Kit: the first Dead-Right crossing of a structural path of a value -/


/-- **The first Dead-Right crossing, with the rebuild above it** (L1 of
    `reports/bc3-inv-deadright.md` keeping `SubtypeTF.structPath_inv`'s first outcome at the
    crossing): the crossing's premises (forgettability of the source borrow, compatibility with the
    target borrow), and the closure replacing the source borrow by any node typed at the target
    borrow at the tracked index. Local copy of w1's `first_fdr` (round m3). -/
theorem BC.SubtypeTF.DeadRightAlong.first_wdr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} (hwf : σ.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ Α σ τ) :
    ∀ {Q : BC.PathElems}, BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q →
      ∃ (Q₁ Q₂ : BC.PathElems) (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : BC.Ty),
        Q = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) ∧
        BC.Ty.StructAt τ Q₁ (.mutBorrow β τ'_p τ'_c) ∧
        BC.SubtypeTF.OnlyDeadRight D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) α β τ_p τ_c τ'_p τ'_c ∧
        BC.Forgettable D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) false (.mutBorrow α τ_p τ_c) ∧
        BC.Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) ∧
        ∀ w σ', BC.Ty.ReplaceAt σ Q₁ (.mutBorrow α τ_p τ_c) w σ' →
          BC.SubtypeTF D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) w (.mutBorrow β τ'_p τ'_c) →
          BC.SubtypeTF D Δ Γ Α σ' τ := by
  intro Q hdr
  induction hn : Q.length using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
      obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr⟩ := hdr
      rcases BC.SubtypeTF.structPath_inv hσ₁ hwf h with
        ⟨τu, hst, hsub, hrepc⟩ | ⟨Q₁', e, Q₂', τ₁, hQ, hst, hnh⟩ | hdr'
      · cases hst.det hτ₁
        obtain ⟨hf, hc⟩ :=
          BC.SubtypeTF.DeadRightAlongF.node (hσ₁.wellFormed hwf) hsub hodr
        exact ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr, hf, hc, hrepc⟩
      · subst hQ
        exact absurd (hτ₁.prefix_structHead hst) hnh
      · have hlt : Q₁.length < n := by
          subst hn
          simp
        obtain ⟨R₁, R₂, α', β', p, c, p', c', rfl, hσR, hτR, hodrR, hfR, hcR, hrebR⟩ :=
          ih _ hlt hdr' rfl
        exact ⟨R₁, R₂ ++ .deref :: Q₂, α', β', p, c, p', c', by simp, hσR, hτR, hodrR, hfR, hcR,
          hrebR⟩

/-- The prefix of a structural path read to some node is structural. -/
theorem Value.StructAlong.prefix_wdr : ∀ {P₁ P₂ : PathElems} {v y : Value},
    v.StructAlong (P₁ ++ P₂) → Read v P₁ y → v.StructAlong P₁
  | [], _, _, _, _, _ => trivial
  | e :: P₁, P₂, v, y, hs, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              exact ⟨c, hc, Value.StructAlong.prefix_wdr hs' hcr⟩
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.prefix_wdr (v := d) hs hcr
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.prefix_wdr (v := d) hs hcr
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  exact ⟨c, hc, Value.StructAlong.prefix_wdr hs' hcr⟩
              | _ => exact (show False from hs).elim
          | false => cases e with | _ => exact (show False from hs).elim
      | _ => cases e with | _ => exact (show False from hs).elim


/-- P37 along a structural path below a fake mutable loan, to a mutable borrow (the `= ∅` form of
    `Value.fakeMutLoan_struct_hardInit`): no node on the way has a hard initial lifetime. -/
theorem Value.fakeMutLoan_struct_hardInit_wdr {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∀ P' S y, PathElem.loan :: R = P' ++ S → Read (.fakeMutLoan γ v) P' y →
      y.hardInitLfts = ∅ := by
  intro P' S y hPS hy
  cases P' with
  | nil =>
      cases Read.det hy (.base rfl rfl)
      simp [Value.hardInitLfts]
  | cons e P'' =>
      simp only [List.cons_append, List.cons.injEq] at hPS
      obtain ⟨rfl, hR'⟩ := hPS
      obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hy
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases S with
      | nil =>
          simp only [List.append_nil] at hR'
          subst hR'
          cases Read.det hcy hrM
          simp [Value.hardInitLfts]
      | cons e' S' =>
          rw [hR'] at hR
          exact Value.StructAlong.hardInit_strict P'' hR (List.cons_ne_nil _ _) hcy

/-- (round m441A) `Env.ExitWrapDRStepAct.of_arlCrossing` with the cover witness of its write (`Env.CovWit_m437A`). -/
theorem Env.ExitWrapDRStepAct.of_arlCrossing_w_m441A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hle : BC.LftLe (Env.hctx Γ Ω) γ β)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
      τ_f)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R))
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: .loan :: R⟩) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) ∧
      (Value.NoMbCross_m280A v R → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out)) ∧
      Env.CovWit_m437A Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hbcwf, hwfc, -⟩ := hwfK₀
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hbcwf).2.2.2.2.1
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  simp only [Value.toBC] at hwfσc
  have hwfv : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  obtain ⟨Q₁, Q₂, α', β', τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_wdr hwfv hsub hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p', w, rfl, hPQ, hrC⟩ := hR.mutBorrow_of_toBC_wdr hQe hσ₁
  subst hPQ
  have hP₁ : v.StructAlong P₁ := Value.StructAlong.prefix_wdr hR hrC
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p' w).toBC = .mutBorrow α' τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, -, -, -, -, hτfv⟩ := halK
  obtain ⟨v', hwv⟩ := read_write_exists hrC (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p' w)))
  have hvP : v.LoanSpineAlong false P₁ := Value.StructAlong.loanSpine P₁ hP₁
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: P₁) := hvP
  have hre : ∀ c', Write (.fakeMutLoan γ v) (.loan :: P₁) (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p' w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (BC.Ty.mutLoan (do let a ← β; pure (BC.LftVar.free a)) τ_f) := by
    intro c' hw
    obtain rfl := Write.det hw (.fakeMutLoan rfl rfl rfl hwv)
    have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwv
    rw [hCto] at hrep
    have hnew := hreb _ _ hrep (.refl (by simp [Value.toBC]))
    simp only [Value.toBC]
    exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
  obtain ⟨out, hstep, hgate, hwit⟩ := Env.ExitWrapDRStepAct.of_node_w_m441A hwf hhw
    hget hQ hrK rfl rfl hwfK hwfc hcP (Read.cons_iff.mpr ⟨v, rfl, hrC⟩)
    (Value.fakeMutLoan_struct_hardInit_wdr hP₁ hrC)
    (hCto ▸ hfB) hodr.1
    (hCto ▸ hcomp) (hτ₁.wellFormed hτfwf) (hτ₁.allValid_wvs hτfv) hre
    (fun h => (hcf h).prefix_m243A (S := .deref :: P₂) (by simp))
  exact ⟨out, hstep, fun hnc => hgate (hnc.prefix.fakeLoan γ), hwit⟩

/-- **WRAP-DR at the first Dead-Right crossing below a given-back value** (W-DR, the crossing form):
    `u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))` at a folded spine of a named binding, its re-check a
    congruence in `Γ^Ω` (`hle`, `hsub`), and a mutable borrow crossed by the structural path `R` of
    `v` related to `τ_f` only by Subtype-MutableBorrow-Dead-Right (`hdr`). The first such crossing
    (`BC.SubtypeTF.DeadRightAlong.first_wdr`) is a `Value.mutBorrow C` read at a prefix `P₁` of `R`
    (`Value.StructAlong.mutBorrow_of_toBC_wdr`); `C` is rewritten into
    `DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some C)` with `&β' mut (τ'_p | τ'_c)` the node of `τ_f` there,
    and the re-check is rebuilt above the crossing with a reflexive leaf, under
    Subtype-MutableLoan. -/
theorem Env.ExitWrapDRStepAct.of_arlCrossing {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hle : BC.LftLe (Env.hctx Γ Ω) γ β)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
      τ_f)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R))
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: .loan :: R⟩) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) ∧
      (Value.NoMbCross_m280A v R → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out)) :=
  (Env.ExitWrapDRStepAct.of_arlCrossing_w_m441A hwf hhw hget hQ hrK hR hle hsub hdr hcf).imp
    fun _ h => ⟨h.1, h.2.1⟩

/-- A Dead-Right crossing of a path is one of every extension of it. -/
theorem BC.SubtypeTF.DeadRightAlong.append_wdr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems}
    (h : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q) (R : BC.PathElems) :
    BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ (Q ++ R) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, h₁, h₂, h₃⟩ := h
  exact ⟨Q₁, Q₂ ++ R, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp, h₁, h₂, h₃⟩

end BorrowCheck.LLBCA

end
