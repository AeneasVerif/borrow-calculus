module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.BC.Proofs.DeadRightAlongF
public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight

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
  preservation facts (the twin of `Env.ExitWrapVStep.facts`); the invariant part is the named
  residue `Env.ExitWrapDRStep.facts_rest_residue`.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: **WRAP-DR in an activated node's content.** The activated reserved node `u` at the
    folded spine `Q` of a named binding has content `c`; the mutable borrow `M` at the loan spine
    `P` of `c` is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)` (LLBCα
    Subtype-MutableBorrow-Dead-Right, the leaf `hleaf`), and the new content re-checks against
    `u`'s stored type. -/
def Env.ExitWrapDRStepAct (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧ Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write c P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
      D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    Ω' = Ω.update i out

/-- Proof-only: **WRAP-DR in a folded field** (`Env.FoldFieldRewrite`'s data, any frame, any
    anchor): the mutable borrow `M` at the loan spine `P` of the field `k` of the folded value at
    the folded spine `Q` is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)`, and the field
    re-checks against its declared type. -/
def Env.ExitWrapDRStepField (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (f' : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
      D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Proof-only: **WRAP-DR**, the exit walk's Dead-Right outcome (W-DR): an activated arm or a
    field arm. -/
def Env.ExitWrapDRStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.ExitWrapDRStepAct D Δ Γ Ω Ω' ∨ Env.ExitWrapDRStepField D Δ Γ Ω Ω'

/-- The nodes of a dead borrow retaining `m`: the dead borrow itself, or nodes of `m` (through
    its retained-value edge `.bot`). -/
theorem Read.of_deadMutBorrow_wdr {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} {m x : Value}
    {R : PathElems} (hr : Read (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some m)) R x) :
    x = .deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some m) ∨ ∃ R', Read m R' x := by
  cases R with
  | nil => exact .inl (Read.det hr (.base rfl rfl))
  | cons e R' =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨R', hcr⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **WRAP-DR in an activated node's content is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view (as `Env.ExitWrapVStep.reorg`, with the leaf
    Subtype-MutableBorrow-Dead-Right): the content by the loan-spine congruence
    (`Subtype.write_spine`), the activated node by `Subtype.actSet` with the new re-check, the root
    by `Subtype.congr_of_toBC_eq`; the dead borrow's only borrows and anchors are `M`'s. -/
theorem Env.ExitWrapDRStepAct.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ExitWrapDRStepAct D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hget, hQ,
    hrK, hwK, hs, hc, hwfK, hP, hrc, hwP, hleaf, hbwf, hbal, hre, rfl⟩ := h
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
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrAll
  have hmbn : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead hrnE
  have hsbn : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead hrnE
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      rcases Read.of_deadMutBorrow_wdr hr with he | ⟨R, hR⟩
      · cases he
      · exact hmbn hR
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      rcases Read.of_deadMutBorrow_wdr hr with he | ⟨R, hR⟩
      · cases he
      · exact hsbn hR
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨fun _ => trivial, fun hc' => hc'⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive),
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
  rcases h with h | ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', ℓ, α₀, α,
      τ_p_0, τ_p, w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hwfK, hP, hrM, hwP, hleaf, hxwf, hxal,
      hre, rfl⟩
  · exact h.reorg hwf hacyc hcc
  · exact Env.foldFieldRewrite_reorg hwf hhw hacyc hcc hk hget hQ hrK hwK hwfK hP hrM hwP hleaf
      hxwf hxal (fun hr => by
        rcases Read.of_deadMutBorrow_wdr hr with rfl | ⟨R', hR'⟩
        · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
        · exact .inr ⟨R', hR'⟩)
      (fun _ => ⟨fun _ => trivial, fun hc => hc⟩) hre

/-- **The write of a dead borrow retaining `M` through a content container** (the WRAP-DR twin of
    `Env.exitWrap_writeAt`): the BC view of the binding is kept, the outer frames are transported,
    and every variable payload of the new environment was one of the old (the dead borrow's nodes
    are itself or `M`'s). -/
theorem Env.exitWrapDR_writeAt {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {K K' : Value} {e₀ : PathElem} {P : PathElems} {c old f' : Value}
    {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hctK : K.IsContentContainer)
    (hctK' : K'.IsContentContainer) (he₀ : e₀ ≠ .var)
    (hKc : K.childAt e₀ = some c)
    (hwK₁ : Write K (e₀ :: P) (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some old)) K')
    (hwK₀ : Write K [e₀] f' K') (hPf : c.FoldedSpineAlong P) (hrc : Read c P old) :
    out.toBC = root.toBC ∧ Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      ∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ e₀ :: P) (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some old)) out :=
    Write.append hrK hwK₁ hwK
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
  have hew : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some old))
      (Ω.update i out) :=
    .base hl hwAll rfl
  rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u, -, hwu⟩
  · exact ⟨_, hx₀⟩
  · rcases Read.of_deadMutBorrow_wdr hn with he | ⟨R, hR⟩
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

/-- **Residue (W-DR, round m3; narrowed round m4): the invariant facts of WRAP-DR**, the twin of
    `Env.ExitWrapVStep.facts`, given what `Env.ExitWrapDRStep.facts` proves (the
    `Reorg-Subtype`, the structural invariants, the BC view, the outer-frame transport, the hidden
    lifetimes, the anchors and the variable payloads: `Env.ExitWrapDRStep.reorg`,
    `Env.exitWrapDR_writeAt`) and the pin premises (`Env.EndPinPremises.containerWrite`,
    `.foldedWrite`). Owed: `sim_inv` with pins pending, the End-exit kit, the dead-region protection, the carry and the tracked uncrossable sets.
    Verdict: TRUE-argued (`reports/bc3-atk-fnorm.md` Checkpoint 4): `M` moves below the dead
    borrow's retained-value edge (`.bot`, as below a `⊥(some M)`), so it leaves the pinnable /
    header-ful positions as for the WRAP (`Env.ExitWrapStep.facts`,
    `Env.FrozenKillStepsHeld2.botWrite`: FKS v2 at `M` below the dead borrow is its kill form
    `kill(Γ^Ω, α) ⊢ w ≤ τ_p`, the Forgettable premise, then `kill(·, α₀)` by monotonicity); the
    kit, the dead-region protection, the carry and the tracked uncrossable sets as for WRAP-V's
    `Env.ExitWrapVStep.facts`. Not mechanized: the `⊥`-WRAP's lemmas (`Value.WalkTree.wrapBot`,
    `Write.resKept_wrap`, `Env.RetargetFacts.wrapAtDepthF_outerRt`, `…botWrite`) are stated for a
    `⊥(some M)` leaf; their dead-borrow twins are owed. -/
theorem Env.ExitWrapDRStep.facts_rest_residue {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hr : Reorg D Δ Γ Ω Γ Ω')
    (hwf' : Env.WellFormedAndLive D Δ Γ Ω') (hacyc' : Ω'.BorrowDepAcyclic)
    (hcc' : Ω'.ClosedCycles) (hto : Ω'.toBC = Ω.toBC)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hft : Call.FrameTransport Ω.outFrames Ω'.outFrames) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) (hpre' : Env.EndPinPremises D Δ Γ Ω') :
    Env.SimInvariantPending D Δ Γ Ω' ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω') := by
  sorry

/-- **The preservation facts of WRAP-DR** (the twin of `Env.ExitWrapVStep.facts`):
    `Env.ExitWrapDRStep.reorg`, `Env.exitWrapDR_writeAt` and the residue
    `Env.ExitWrapDRStep.facts_rest_residue`. -/
theorem Env.ExitWrapDRStep.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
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
  obtain ⟨hr, hwf', hacyc', hcc', hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨hft, hvar, hpre'⟩ : Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Env.EndPinPremises D Δ Γ Ω' := by
    rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c,
        hget, hQ, hrK, hwK, hs, hc, -, hP, hrM, hwP, -, -, -, -, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
        β, τ'_p, τ'_c, hget, hQ, hrK, hwK, -, hP, hrM, hwP, -, -, -, -, rfl⟩
    · obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
      obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
      obtain ⟨-, hft, hvar⟩ := Env.exitWrapDR_writeAt hget hQ hrK hwK hctK hctK' (by simp) hc
        hwu (Value.actStored_write hs c') (Value.LoanSpineAlong.foldedSpine P hP) hrM
      have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
        | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
        | _ => simp [Value.actStored] at hs
      exact ⟨hft, hvar, hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha⟩
    · obtain ⟨-, hft, hvar⟩ := Env.exitWrapDR_writeAt hget hQ hrK hwK
        (by simp [Value.IsContentContainer]) (by simp [Value.IsContentContainer]) (by simp)
        (by simp [Value.childAt, hk]) (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
        (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl))
        (Value.LoanSpineAlong.foldedSpine P hP) hrM
      exact ⟨hft, hvar, hpre.foldedWrite hget hrK hwK hh ha⟩
  obtain ⟨hinv', hkit, hprot, hkc, htu⟩ :=
    h.facts_rest_residue hinv hpre hr hwf' hacyc' hcc' hto hb hft hh ha hpre'
  exact ⟨hr, hinv', hpre', hto, hft, hh, ha, hvar, hkit, hprot, hkc, htu⟩

/-- **WRAP-DR lowers `openMbCount` and keeps `rlTrueCount`**: `M` counted itself, the dead borrow
    counts nothing; the dead borrow's retained value `M` is counted by `rlTrueCount`. -/
theorem Env.ExitWrapDRStep.measure {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    Ω'.openMbCount < Ω.openMbCount ∧ Ω'.rlTrueCount = Ω.rlTrueCount := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c,
      hget, hQ, hrK, hwK, hs, hc, -, hP, hrM, hwP, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
      τ'_p, τ'_c, hget, hQ, hrK, hwK, -, hP, hrM, hwP, -, -, -, -, rfl⟩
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
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have h2 := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
    simp only [Value.openMbCount, Value.rlTrueCount] at h1 h2
    exact ⟨Env.openMbCount_update_lt hget (by omega), by omega⟩
  · have hrAll : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
    have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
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
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have h2 := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
    simp only [Value.openMbCount, Value.rlTrueCount] at h1 h2
    exact ⟨Env.openMbCount_update_lt hget (by omega), by omega⟩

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
    {Α' : BC.LftSet} (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC (.mutBorrow β τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨c', hwP⟩ := read_write_exists hrM
    (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hrAll, -, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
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
  exact ⟨out, i, x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hget,
    hQ, hrK, hwK, hs, hc, hwfK, hP, hrM, hwP,
    fun _ => .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre c' hwP, rfl⟩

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
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.ExitWrapDRStepField D Δ Γ Ω (Ω.update i out) := by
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
  exact ⟨out, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0,
    τ_p, w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hwfK, hP, hrM, hwP,
    fun _ => .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre f' hwP, rfl⟩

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
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R)) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) := by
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
  refine Env.ExitWrapDRStepAct.of_node hwf hhw hget hQ hrK rfl rfl hwfK hwfc
    hcP (Read.cons_iff.mpr ⟨v, rfl, hrC⟩) (hCto ▸ hfB) hodr.1
    (hCto ▸ hcomp) (hτ₁.wellFormed hτfwf) (hτ₁.allValid_wvs hτfv) fun c' hw => ?_
  obtain rfl := Write.det hw (.fakeMutLoan rfl rfl rfl hwv)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwv
  rw [hCto] at hrep
  have hnew := hreb _ _ hrep (.refl (by simp [Value.toBC]))
  simp only [Value.toBC]
  exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype

/-- A Dead-Right crossing of a path is one of every extension of it. -/
theorem BC.SubtypeTF.DeadRightAlong.append_wdr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems}
    (h : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q) (R : BC.PathElems) :
    BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ (Q ++ R) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, h₁, h₂, h₃⟩ := h
  exact ⟨Q₁, Q₂ ++ R, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp, h₁, h₂, h₃⟩

end BorrowCheck.LLBCA

end
