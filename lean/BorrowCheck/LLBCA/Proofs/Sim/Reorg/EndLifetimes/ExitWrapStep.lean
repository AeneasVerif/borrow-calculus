module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitHeaderTransport
public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CrossVisible100
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActDefs
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite

/-!
# The terminal WRAP of the live cascade (KI-d)

R27.13 §1 item 1, `reports/bc3-w3-wrap-arm.md` Checkpoint 4, `reports/bc3-inv-exitlive-outer.md`
§3.2: a live step of P-NP at the End exit ends either with a dead borrow at a pin path (then
PINned) or with a WRAP that puts the violator below a `⊥` (then it leaves L7.2's scope: below a
`⊥` nothing is pinnable). The WRAP is through an activated reserved node (`Env.ActWrapStep`) or in
the field of a folded value (`Env.WrapStepAtDepthF`). Unlike the cascade steps
(`Env.ExitCascadeStep`) it removes a mutable borrow (the wrapped node holds one off a `⊥`).

`Env.ExitWrapStep.facts`: the FKS-free part of `sim_inv` in any frame, the pin premises, the BC
view, the outer frames up to `Call.FrameTransport`, the hidden lifetimes, the anchor pairs, the
variable payloads and the strict decrease of the measure. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/- `Env.WrapCrossHAtIn` and `Env.ExitWrapStepAct` are defined in `Reorg/FoldPassActDefs.lean`
   (round m152A: moved there unchanged, upstream of the fold pass, whose move
   `Env.FoldPassMove.actWrap` names the latter). -/

/-- The widened crossing fact gives the hidden one. -/
theorem Env.WrapCrossHAtIn.hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    {P : PathElems} {c : Value} {τ_b : BC.Ty} {G : BC.LftCtx} {F : Finset Lifetime}
    (h : Env.WrapCrossHAtIn D Δ Ω v P c τ_b G F) :
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      P = P₁ ++ .deref :: P₂ → Read v P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' → α₀ ∈ Ω.hidden →
      HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p :=
  fun P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP h₁ h₂ hα => h P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP h₁ h₂ (.inl hα)

/-- The field arm of `Env.ExitWrapStep`. -/
abbrev Env.ExitWrapStepField (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
      (P : PathElems) (c : Value) (τ_b A : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].StructAlong P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC) ∧
    BC.Compat D A (.bot τ_b) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    (vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ c.NoVmlAlong R) ∧
    (∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      ¬ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∧
    Ω' = Ω.update i out

/-- The (R) candidate of a fold field (round m247A; m230I's definition, `reports/bc3-wI-m230.md`
    cp. 6): the node `c` at the structural path `P` of the field `f` (the field `k` of the folded
    value read at `Q`), forgettable, whose `⊥`-wrap keeps the field's re-check (in the context
    killed at the fold's anchor, as `Value.WellFormed` asks it). No clause on the borrows crossed
    by `P`. Round m348A (X2 of `reports/bc3-wC-m246.md`): `P` is a LOAN SPINE of the field
    (`Value.LoanSpineAlong false`: structural heads, fake mutable / shared loans, reserved loans
    with a current, conditionals), not only a structural path; the step's `Reorg-Subtype` is then
    `Env.foldFieldRewrite_reorg` with the leaf Subtype-Bot. -/
def Env.FoldWrapCandR_m230I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (ηs : List Lifetime) (ζ : Option Lifetime) (k : Nat) (f : Value)
    (P : PathElems) (c : Value) (τ_b : BC.Ty) (f' : Value) : Prop :=
  f.LoanSpineAlong false P ∧ Read f P c ∧ Write f P (.bot (some c) τ_b) f' ∧
  Forgettable D Δ (Env.hctx Γ Ω)
    (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f P) false c ∧
  CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
  ∀ T_d, D.HasTypeDecl T T_d →
    ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **The current-frame crossing arm of the fold-field WRAP** (round m247A, CUR-4 of
    `reports/bc3-wI-m230.md` cp. 6; m230I's definition): as `Env.ExitWrapStepField`, in the
    CURRENT frame, with the field's re-check after the wrap recorded (`Env.FoldWrapCandR_m230I`,
    instead of derived from a `⊥` of the declared field type and "no crossing"), and (CF)
    (`Env.CrossNonSubj_m230I`: a crossed borrow with a hidden unprotected initial lifetime lies
    inside a fold hiding its chain) in place of "no mutable borrow crossed". No P37: the step keeps
    the outer frames, so `outer_revealed_covered` needs no walk (`Env.RetargetFacts.wrapAtDepthF_curRt_m247A`). -/
def Env.ExitWrapStepFieldC_m230I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
      (P : PathElems) (c : Value) (τ_b : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ ¬ Ω.curFrame.bindings.length ≤ i ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k vs[k] P c τ_b f' ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ c.NoVmlAlong R) ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧
    Ω' = Ω.update i out

/-- **The terminal WRAP of a live step** (R27.13 §1 item 1). Either an activated WRAP
    (`Env.ActWrapStep`, its data restated) or a WRAP at depth in the field of a folded value
    (`Env.WrapStepAtDepthF`, restated at the binding `i`); in both, the crossed nodes with a hard
    initial lifetime, the wrapped node included, have it frozen or hidden (P37, for the outer
    frames), and the wrapped node holds a mutable borrow off a `⊥` (the measure decreases).
    Round 37 (`reports/bc3-inv-exitouter.md`): the activated arm records, in an outer frame, the
    crossing fact of the dead borrows with a hidden initial lifetime (`Call.Env.WrapCrossHAt`,
    F-H; round 41: at `Γ^Ω` thawed only, `Env.WrapCrossHAtIn`); the field arm records that no
    mutable borrow is crossed strictly above the wrapped node (F-N). The two arms are
    `Env.ExitWrapStepAct` and `Env.ExitWrapStepField`. Round m247A (CUR-4 of
    `reports/bc3-wI-m230.md`): a THIRD arm, `Env.ExitWrapStepFieldC_m230I` — the fold-field WRAP in
    the current frame that may cross mutable borrows (crossed borrows are non-subjects by (CF)). -/
def Env.ExitWrapStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Env.ExitWrapStepAct D Δ Γ Ω Ω' ∨ Env.ExitWrapStepField D Δ Γ Ω Ω' ∨
    Env.ExitWrapStepFieldC_m230I D Δ Γ Ω Ω'

/-- The activated arm of the terminal WRAP is an activated WRAP, its zero-crossing field arm a
    WRAP at depth (round m247A: the current-frame crossing arm is returned as is). -/
theorem Env.ExitWrapStep.toStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') :
    (∃ i, Env.ActWrapStep D Δ Γ i Ω Ω') ∨ Env.WrapStepAtDepthF D Δ Γ Ω Ω' ∨
      Env.ExitWrapStepFieldC_m230I D Δ Γ Ω Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK,
      hP, hrc, hwP, hnwf, hforg, hcomp, hτb, hre, -, -, -, -, -, hΩ⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, hQ, hrK,
      hwK, hwfK, hP, hrc, hwP, hbot, hcA, hcwf, hforg, hcomp, hτb, -, -, -, hΩ⟩ | hC
  · exact .inl ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK,
      hP, hrc, hwP, hnwf, hforg, hcomp, hτb, hre, hΩ⟩
  · exact .inr (.inl ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f',
      hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hbot, hcA, hcwf, hforg, hcomp, hτb, hΩ⟩)
  · exact .inr (.inr hC)

/-- **The write of a terminal WRAP**: in the named binding `i`, below the content container `K`
    read at `Q` along a folded spine, the node `old` at the folded spine `P` of its child `c` is
    wrapped as `⊥(some old) τ_b`. It keeps the outer frames up to `Call.FrameTransport` (the
    binding keeps its BC view and its initial lifetimes) and the variable payloads (those below
    the `⊥` are those of `old`). -/
theorem Env.exitWrap_writeAt {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {K K' : Value} {e₀ : PathElem} {P : PathElems} {c old f' : Value}
    {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hctK : K.IsContentContainer)
    (hctK' : K'.IsContentContainer) (he₀ : e₀ ≠ .var)
    (hKc : K.childAt e₀ = some c) (hwK₁ : Write K (e₀ :: P) (.bot (some old) τ_b) K')
    (hwK₀ : Write K [e₀] f' K') (hPf : c.FoldedSpineAlong P) (hrc : Read c P old) :
    out.toBC = root.toBC ∧ Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      ∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ e₀ :: P) (.bot (some old) τ_b) out := Write.append hrK hwK₁ hwK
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
  have hew : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ (.bot (some old) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u, -, hwu⟩
  · exact ⟨_, hx₀⟩
  · obtain ⟨R, hR⟩ := Read.of_botSome hn (fun _ _ h => by cases h)
    exact ⟨⟨i, (Q ++ e₀ :: P) ++ R⟩, .base hl (hrAll.append hR)⟩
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

/-- Only a `⊥` or a dead borrow holding a value has a `⊥` child. -/
theorem Value.childAt_bot_eq {v c : Value} (h : v.childAt .bot = some c) :
    (∃ τ, v = .bot (some c) τ) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
      (∃ α τ₀ τ, v = .deadShrBorrow α τ₀ τ (some c)) := by
  cases v with
  | bot o τ =>
      cases o with
      | none => simp [Value.childAt] at h
      | some d =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .inl ⟨τ, rfl⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none => simp [Value.childAt] at h
      | some d =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .inr (.inl ⟨α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩)
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.childAt] at h
      | some d =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .inr (.inr ⟨α, τ₀, τ, rfl⟩)
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants => simp [Value.childAt] at h

/-- A node holding a mutable borrow off a `⊥` has no `⊥` child (it is neither a `⊥` nor a dead
    borrow holding a value). -/
theorem Value.not_bot_of_read_mutBorrow {v : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hR : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hbR : PathElem.bot ∉ R) :
    v.childAt .bot = none := by
  cases R with
  | nil =>
      cases Read.det hR (.base rfl rfl)
      simp [Value.childAt]
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hR
      cases e with
      | bot => exact absurd (by simp) hbR
      | var | deref | loan | cycle | field | ifThenElse =>
          cases hv : v.childAt .bot with
          | none => rfl
          | some x =>
              rcases Value.childAt_bot_eq hv with ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
              · simp [Value.childAt] at hd
              · simp [Value.childAt] at hd
              · simp [Value.childAt] at hd

/-- A position not strictly below a written one keeps its position facts (`Env.PosKept`). -/
theorem Env.posKept_of_write {Ω Ω' : Env} {π : Path} {nv : Value} (hw : EnvWrite Ω π nv Ω')
    (q : Path) (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Env.PosKept Ω Ω' q :=
  ⟨fun hn hv => hn ((hw.visiblePath_iff q hq).mpr hv),
    fun _ h => (hw.insideFoldedHiding_iff q hq).mpr h,
    fun _ h => (hw.insideFoldedNotHiding_iff q hq).mp h,
    fun h => (hw.revealablePath_iff q hq).mp h⟩


/-- **`frozen_kill_steps` (v2, hence v1) after a WRAP, with pins pending**: a borrow kept from the
    source sits at a position not below the written `⊥` (the wrapped node `c` is not a `⊥`, so the
    source reads nothing at a position below the `⊥`), which keeps its position facts
    (`Env.posKept_of_write`); the others are the fresh kill-steps (`Env.FksFresh`). -/
theorem Env.FrozenKillStepsHeld2.botWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {c : Value} {τ_b : BC.Ty}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hr : EnvRead Ω π c)
    (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') (hcb : c.childAt .bot = none)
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
  | _ => simp [Value.childAt] at hx₁

/-- What a read of a wrapped node `⊥(some N)` finds: the wrapper itself (no borrow) or a node of
    `N` (round m69D; moved here unchanged from `Environment/HidingShapesExist.lean` in round m348A,
    for the loan-spine arm of `Env.RetargetFacts.wrapAtDepthF_curRt_m247A`). -/
theorem Value.read_botSome_m69D {N y : Value} {A : BC.Ty} {R : PathElems}
    (hr : Read (.bot (some N) A) R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨(fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
  | cons e R =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨R, hrc⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **A wrap at depth in a folded field of the CURRENT frame, retarget data, given the field
    re-check** (round m247A; the current-frame twin of `Env.RetargetFacts.wrapAtDepthF_outerRt`
    with no P37): the update keeps the outer frames, so `outer_revealed_covered` is kept with no
    walk (`Env.OuterRevealedCovered.of_outFrames_hctx`). Round m348A (X2): along a LOAN SPINE `P`
    of the field; the `Reorg-Subtype` is the field rewrite `Env.foldFieldRewrite_reorg` with the
    leaf Subtype-Bot (`c ≤ ⊥(some c) τ_b`), and the re-check `hre` is the new field's. -/
theorem Env.RetargetFacts.wrapAtDepthF_curRt_m247A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty}
    {f' : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : ¬ Ω.curFrame.bindings.length ≤ i) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.RetargetFacts D Δ Γ Ω (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrAll : Read root (Q ++ .field k :: P) c :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩)
  have halc : c.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hxwf : (Value.bot (some c) τ_b).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcomp, hcwf, hτb⟩
  have hxal : (Value.bot (some c) τ_b).AllValidLifetimes (Env.hctx Γ Ω) := by
    unfold Value.AllValidLifetimes
    exact halc
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := Env.foldFieldRewrite_reorg hwf hinv.hiddenWf
    hinv.borrowDepAcyclic hinv.closedCycles hk hget hQ hrK hwK hwfK hP hrc hwP
    (fun _ => .bot rfl rfl (.refl rfl) hforg hcomp) hxwf hxal
    (fun hr => Value.read_botSome_m69D hr)
    (fun _ {_} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩) hre
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    refine hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => ?_)
      (fun a => by rw [hh]) hb.hctx_eq
    rwa [Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hcur)] at hp
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **The terminal WRAP keeps everything but `frozen_kill_steps`, and removes a mutable borrow**:
    the FKS-free part of `sim_inv` in any frame (the activated arm by the wrap's walk through the
    activated content, `Env.OuterRevealedCovered.walk`; the folded arm by
    `Env.RetargetFacts.wrapAtDepthF_outer`), the pin premises (nothing below the container is
    visible), the BC view, the outer frames up to `Call.FrameTransport`, the hidden lifetimes, the
    anchor pairs and the variable payloads (up to their position). It is a write of
    `⊥(some c) τ_b` over a forgettable, well-formed `c` at a named binding. -/
theorem Env.ExitWrapStep.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧ Ω'.hidden = Ω.hidden ∧
      Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (π : Path) (x : String) (root c : Value) (τ_b : BC.Ty) (Α : BC.LftSet),
        Ω.bindings[π.pos]? = some (.named x, root) ∧ EnvRead Ω π c ∧
          EnvWrite Ω π (.bot (some c) τ_b) Ω' ∧ Forgettable D Δ (Env.hctx Γ Ω) Α false c ∧
          c.WellFormed D Δ (Env.hctx Γ Ω) Α ∧ c.childAt .bot = none ∧
          ∀ ρ' v', Ω'.VisibleInBinding ρ' → (ρ' = π ∨ ∃ S : PathElems, S ≠ [] ∧ π = ρ' ++ S) →
            EnvRead Ω' ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK,
      hP, hrc, hwP, hnwf, hforg, hcomp, hτb, hre, hP37, hmb, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, hQ, hrK,
      hwK, hwfK, hP, hrc, hwP, hbot, hcA, hcwf, hforg, hcomp, hτb, hP37, hmb, hncr, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, hcur, hQ, hrK,
      hwK, hwfK, ⟨hP, hrc, hwP, hforg, hcomp, hτb, hre⟩, hcwf, hmb, -, rfl⟩
  · -- the activated arm
    have hA : Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) :=
      ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hwP,
        hnwf, hforg, hcomp, hτb, hre, rfl⟩
    obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
      hA.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
    obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
    obtain ⟨hto', hft, hvar⟩ := Env.exitWrap_writeAt hget hQ hrK hwK hctK hctK' (by simp) hc
      hwu (Value.actStored_write hs c') hPf hrc
    have hin' : out.initLfts = root.initLfts :=
      Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
        Value.IsContentContainer.initLfts_eq hctK'])
    have hleaf : Nonempty {t : Value.WalkTree n (.bot (some n) τ_b) // t.SpineGood []} :=
      ⟨⟨.wrapBot τ_b (.same _), fun P' x hcr hx => by
        cases hcr with
        | wrapBot hcr' => exact absurd hcr' (fun h => nomatch h)
        | wrapBotSelf => exact .inr ⟨[], rfl⟩⟩⟩
    obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hrc hwP
    have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
      by_cases hfr : Ω.curFrame.bindings.length ≤ i
      swap
      · /- round m233A: a current-frame update keeps the outer frames (P37 not asked there) -/
        refine hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => ?_)
          (fun a => by rw [hh]) hb.hctx_eq
        rwa [Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hfr)] at hp
      refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
        hctK hc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
      rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
      · rw [h0] at ha'
        exact absurd ha' (Finset.notMem_empty a)
      · exact hP37 hfr P' S y hS hy hff a ha'
    have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
      obtain rfl := hr'.det hrK
      exact Write.resKept_wrap hwu hru
    have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
      | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
      | _ => simp [Value.actStored] at hs
    have hb' : PathElem.bot ∉ Q ++ .loan :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ.bot_not_mem', hPf.bot_not_mem'⟩
    obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩ := hmb
    have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
          (Value.FoldedSpineAlong.noVml hPf))
    exact ⟨hr, (Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres
        horc (fun _ => Value.AnchStep_m155I.leaf_m158I hrAll hwAll
          (fun e => by
            cases e with
            | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
          (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial))).simInvariantCore hinv,
      hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha, hto, hft, hh, ha,
      hvar, Env.openMbCount_update_lt hget
        (Write.openMbCount_wrap_lt hwAll hrAll hb' hvQ hR hbR hvR),
      ⟨i, Q ++ .loan :: P⟩, x, root, n, τ_b, _, hget, .base hl hrAll, .base hl hwAll rfl, hforg,
      hnwf, Value.not_bot_of_read_mutBorrow hR hbR,
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll⟩
  · -- the folded arm
    have hrt : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
      intro T_d hT hk' htf
      obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
      rcases BC.Subtype.replace_botAt_or_deadRight hwf.declsWf htf
          (((hwfK.foldedField hk).1.weak hwf.declsWf).toBCWF) hwfτ
          (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct P hP hrc hwP) hst hcA with
        h | hdr
      · exact h
      · exact absurd hdr (Value.StructAlong.noDeadRightAlong_drr hP hncr)
    obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outerRt hinv hk hget hQ hrK hwK
      hwfK hP hrc hwP hrt hcwf hforg hcomp hτb hP37
    have hh : (Ω.update i out).hidden = Ω.hidden := hf.hidden
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hPf : vs[k].FoldedSpineAlong P := Value.StructAlong.foldedSpine P hP
    obtain ⟨-, hft, hvar⟩ := Env.exitWrap_writeAt hget hQ hrK hwK
      (by simp [Value.IsContentContainer]) (by simp [Value.IsContentContainer]) (by simp)
      (by simp [Value.childAt, hk]) (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hPf hrc
    obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk (.base hl hrK) (.base hl hwK rfl) hrc hwP
    obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩ := hmb
    have hvQ : root.NoVmlAlong (Q ++ .field k :: P) :=
      (Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) (by simp [Value.childAt, hk])
          (Value.FoldedSpineAlong.noVml hPf))
    have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
    have hrAll : Read root (Q ++ .field k :: P) c :=
      hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩)
    have hb' : PathElem.bot ∉ Q ++ .field k :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ.bot_not_mem', hPf.bot_not_mem'⟩
    exact ⟨hr, hf.simInvariantCore hinv, hpre.foldedWrite hget hrK hwK hh ha, hto, hft, hh, ha,
      hvar, Env.openMbCount_update_lt hget
        (Write.openMbCount_wrap_lt hwAll hrAll hb' hvQ hR hbR hvR),
      _, x, root, c, τ_b, _, hget, hrπ, hwπ, hforg, hcwf, Value.not_bot_of_read_mutBorrow hR hbR,
      Env.visAbove_of_barrier hget hrK Value.HeaderBarrier.folded Value.HeaderBarrier.folded hwK
        hwAll⟩
  · -- the current-frame crossing arm (round m247A): the re-check after the wrap is recorded
    obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_curRt_m247A hinv hk hget hcur hQ
      hrK hwK hwfK hP hrc hwP hre hcwf hforg hcomp hτb
    have hh : (Ω.update i out).hidden = Ω.hidden := hf.hidden
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hPf : vs[k].FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
    obtain ⟨-, hft, hvar⟩ := Env.exitWrap_writeAt hget hQ hrK hwK
      (by simp [Value.IsContentContainer]) (by simp [Value.IsContentContainer]) (by simp)
      (by simp [Value.childAt, hk]) (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hPf hrc
    obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk (.base hl hrK) (.base hl hwK rfl) hrc hwP
    obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩ := hmb
    have hvQ : root.NoVmlAlong (Q ++ .field k :: P) :=
      (Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) (by simp [Value.childAt, hk])
          (Value.FoldedSpineAlong.noVml hPf))
    have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
    have hrAll : Read root (Q ++ .field k :: P) c :=
      hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩)
    have hb' : PathElem.bot ∉ Q ++ .field k :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ.bot_not_mem', hPf.bot_not_mem'⟩
    exact ⟨hr, hf.simInvariantCore hinv, hpre.foldedWrite hget hrK hwK hh ha, hto, hft, hh, ha,
      hvar, Env.openMbCount_update_lt hget
        (Write.openMbCount_wrap_lt hwAll hrAll hb' hvQ hR hbR hvR),
      _, x, root, c, τ_b, _, hget, hrπ, hwπ, hforg, hcwf, Value.not_bot_of_read_mutBorrow hR hbR,
      Env.visAbove_of_barrier hget hrK Value.HeaderBarrier.folded Value.HeaderBarrier.folded hwK
        hwAll⟩

/-! ### ACT-TU⁺ (`Value.ActImagedAt_m96C`, `Env.TrackedActUnimaged_m96C`, round m96C; defined in
    `ActTUDef118.lean` from round m118A) is deleted in round m133A (design KEEP: no fact is
    threaded through the End exit). -/

end BorrowCheck.LLBCA

end
