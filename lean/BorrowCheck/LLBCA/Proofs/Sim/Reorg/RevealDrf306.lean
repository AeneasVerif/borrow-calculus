module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRightL
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassGuardCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FoldPassFramed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles

/-!
# DEAD-RIGHT-F at a callee's reveal (round m306B, DRF-R)

`reports/bc3-wI-m299.md` (KD8) and `reports/bc3-wC-m296.md` (KD5, KD7): the End of a lifetime
revealed in a callee gives its loan back at a caller slot that may sit, inside a caller's folded
value, below a mutable borrow the fold typed by Subtype-MutableBorrow-Dead-Right; the arrival is
then exposed on the caller's folded spine. The fix chosen by the investigators is in the
simulation: at the reveal, DEAD-RIGHT-F rewrites every such borrow of the caller frames into
`DMB(β, …, some C)`, whose `.bot` child is on no folded spine.

This file packages one such rewrite at the reveal, `Env.RevealDrfStep_m306B` (an outer-frame
`Env.FoldDeadRightAt` step under the m172A guard), with everything a reveal needs across it
(`Env.RevealDrfCarry_m306B`): a reorganization in the same context, `sim_inv`
(`fold_pass_deadRightF_outer0_m301B`), the BC view, the hidden lifetimes and anchor pairs, the
current frame's bindings, the caller-frame facts (`Call.Env.FoldPassFramed`), the kill carry at
EVERY family (`Env.FoldDeadRightAt.killCarry_guard_m188B`), P3-N at every family
(`Env.TrackedUnexposed.envWrite_leaf`: the dead borrow is a leaf for the folded spines) and its
reach-closed N half (`Env.NCarryR_m262B.of_anchorsEq_m262B`). Runs of such steps compose
(`Env.RevealDrfCarry_m306B.ofRun`), and a MAXIMAL run exists from every `sim_inv` state
(`Env.revealDrf_maxRun_m306B`, by the measure `openMbCount`). The mutable place being revealed
lives in the current frame, which the run keeps (`Place.congrCur_m306B`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### A mutable place evaluation reads its own binding only -/

/-- **A place evaluation with a write-capable capability reads no other binding** (the twin of
    `PlaceEval.local_cycles`): at a closed source, the cyclic jumps are impossible and the
    shared jumps are excluded by the capability, so the evaluation is one in any environment. -/
theorem PlaceEval.congrEnv_m306B {Γ : BC.LftCtx} {Ω Ω' : Env} {π π' : Path}
    {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k out π') (hclosed : v.ClosedCycles)
    (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α) : PlaceEval Γ Ω' π v P k out π' := by
  induction hp with
  | base hP hv => exact .base hP hv
  | ifThenElse hv hi ih =>
      subst hv
      exact .ifThenElse rfl (ih (hclosed.child (e := .ifThenElse) trivial rfl) hk)
  | derefBox hv hP hi ih =>
      subst hv
      exact .derefBox rfl hP (ih (hclosed.child (e := .deref) trivial rfl) hk)
  | derefMutBorrow hv hP hcap hi ih =>
      subst hv
      exact .derefMutBorrow rfl hP hcap (ih (hclosed.child (e := .deref) trivial rfl) hk)
  | derefMutBorrowDerefCapa hv hP hcap hle hi ih =>
      exact (hk.2 _ hcap).elim
  | derefPinnedMutBorrow hv hP hcap hi ih =>
      rcases hcap with he | ⟨α, he, -⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | derefShrBorrow hv hr hcap hi ih =>
      rcases hcap with he | ⟨α, he, -⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterSharedLoan hv hcap hi ih =>
      subst hv
      exact .enterSharedLoan rfl hcap (ih (hclosed.child (e := .loan) trivial rfl) hk)
  | enterVirtualMutLoan hv hcap hi ih =>
      rcases hcap with he | ⟨α, he⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterFakeMutLoan hv hi ih =>
      subst hv
      exact .enterFakeMutLoan rfl (ih (hclosed.child (e := .loan) trivial rfl) hk)
  | cyclicMutLoan hv hr hi ih =>
      subst hv
      exact hclosed.root_not_target.elim
  | enterVirtualBottom hv hi ih =>
      subst hv
      exact .enterVirtualBottom rfl (ih (hclosed.child (e := .bot) trivial rfl) hk)
  | enterDeadMutBorrow hv hi ih =>
      subst hv
      exact .enterDeadMutBorrow rfl (ih (hclosed.child (e := .bot) trivial rfl) hk)
  | enterDeadShrBorrow hv hi ih =>
      subst hv
      exact .enterDeadShrBorrow rfl (ih (hclosed.child (e := .bot) trivial rfl) hk)
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      exact .enterActivatedResBorrow rfl (ih (hclosed.child (e := .loan) trivial rfl) hk)
  | cyclicResBorrow hv hP hcap hr hi ih =>
      subst hv
      exact hclosed.root_not_target.elim
  | enterReservedLoan hv hcap hi ih =>
      subst hv
      exact .enterReservedLoan rfl hcap (ih (hclosed.child (e := .loan) trivial rfl) hk)
  | enterActivatedResLoan hv hi ih =>
      subst hv
      exact .enterActivatedResLoan rfl (ih (hclosed.child (e := .loan) trivial rfl) hk)
  | fieldTuple hv hg hP hi ih =>
      subst hv
      exact .fieldTuple rfl hg hP (ih (hclosed.child (e := .field _) trivial hg) hk)
  | fieldAdt hv hg hP hi ih =>
      subst hv
      exact .fieldAdt rfl hg hP (ih (hclosed.child (e := .field _) trivial hg) hk)
  | fieldVariants hv hg hP hi ih =>
      subst hv
      exact .fieldVariants rfl hg hP (ih (hclosed.child (e := .field _) trivial hg) hk)

/-- A lookup inside the current frame depends on the current frame's bindings only. -/
theorem Env.lookup_congrCur_m306B {Ω Ω' : Env} {i : Nat}
    (hcur : Ω'.curFrame.bindings = Ω.curFrame.bindings) (hlt : i < Ω.curFrame.bindings.length) :
    Ω'.lookup i = Ω.lookup i := by
  have hlt' : i < Ω'.curFrame.bindings.length := by rw [hcur]; exact hlt
  unfold Env.lookup
  rw [← Env.curFrame_bindings_getElem? hlt, ← Env.curFrame_bindings_getElem? hlt', hcur]

/-- `findVarPos` reads the current frame's bindings only. -/
theorem Env.findVarPos_congrCur_m306B {Ω Ω' : Env}
    (hcur : Ω'.curFrame.bindings = Ω.curFrame.bindings) (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x := by
  unfold Env.findVarPos
  rw [hcur]

/-- **A mutable place is kept by a change of the environment that keeps the current frame and
    the hidden-lifetime context.** -/
theorem Place.congrCur_m306B {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value} {π : Path}
    (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles)
    (hcur : Ω'.curFrame.bindings = Ω.curFrame.bindings)
    (hctx : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Place Γ Ω' p .mut v π := by
  cases hp with
  | base hf hl hev =>
      have hlt := Env.lt_curFrame_length_of_findVarPos hf
      refine .base ((Env.findVarPos_congrCur_m306B hcur _).trans hf)
        ((Env.lookup_congrCur_m306B hcur hlt).trans hl) ?_
      rw [hctx]
      exact hev.congrEnv_m306B (hc.root hl) ⟨fun h => (by cases h), fun _ h => (by cases h)⟩

/-- A mutable path inside the current frame is kept by a change keeping the current frame. -/
theorem Env.MutablePath.congrCur_m306B {Ω Ω' : Env} {π : Path} {v : Value}
    (h : Ω.MutablePath π v) (hcur : Ω'.curFrame.bindings = Ω.curFrame.bindings)
    (hlt : π.pos < Ω.curFrame.bindings.length) : Ω'.MutablePath π v := fun root hr =>
  h root ((Env.lookup_congrCur_m306B hcur hlt).symm.trans hr)

/-- An unfolded path inside the current frame is kept by a change keeping the current frame. -/
theorem Env.UnfoldedPath.congrCur_m306B {Ω Ω' : Env} {π : Path}
    (h : Ω.UnfoldedPath π) (hcur : Ω'.curFrame.bindings = Ω.curFrame.bindings)
    (hlt : π.pos < Ω.curFrame.bindings.length) : Ω'.UnfoldedPath π := fun root hr =>
  h root ((Env.lookup_congrCur_m306B hcur hlt).symm.trans hr)

/-! ### The step and its carry -/

/-- Proof-only (round m306B): **DEAD-RIGHT-F at a reveal**: an `Env.FoldDeadRightAt` step in a
    named binding outside the current frame (a caller's), under the m172A guard. -/
def Env.RevealDrfStep_m306B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Env.FoldDeadRightAt D Δ Γ i Ω Ω' ∧
    Env.DrOuterGuard_m172A D Δ Γ i Ω Ω'

/-- Proof-only (round m306B): **what a run of DEAD-RIGHT-F steps at a reveal keeps**, from `Ω` to
    `Ω'` in the context `Γ`: a reorganization, `sim_inv` at the target, the BC view, the hidden
    lifetimes, the anchor pairs, the current frame's bindings, the caller-frame facts, the kill
    carry and P3-N at every family, and the N half at every tracked set. -/
def Env.RevealDrfCarry_m306B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
    Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
    Ω'.curFrame.bindings = Ω.curFrame.bindings ∧ Call.Env.FoldPassFramed Ω Ω' ∧
    (∀ L Φ : Nat → Finset Lifetime, Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ Ω') ∧
    (∀ F : Finset Lifetime, Env.NCarryR_m262B D F Ω Ω')

theorem Env.RevealDrfCarry_m306B.refl {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.RevealDrfCarry_m306B D Δ Γ Ω Ω :=
  ⟨.refl, hinv, rfl, rfl, fun _ => Iff.rfl, rfl, Call.Env.FoldPassFramed.refl Ω,
    fun _ _ => Call.Env.KillCarry.refl Γ Ω, fun _ _ h => h, fun F => Env.NCarryR_m262B.refl F Ω⟩

theorem Env.RevealDrfCarry_m306B.trans {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.RevealDrfCarry_m306B D Δ Γ Ω Ω₁) (h₂ : Env.RevealDrfCarry_m306B D Δ Γ Ω₁ Ω₂) :
    Env.RevealDrfCarry_m306B D Δ Γ Ω Ω₂ := by
  obtain ⟨hr₁, -, ht₁, hh₁, ha₁, hc₁, hf₁, hk₁, hx₁, hn₁⟩ := h₁
  obtain ⟨hr₂, hi₂, ht₂, hh₂, ha₂, hc₂, hf₂, hk₂, hx₂, hn₂⟩ := h₂
  exact ⟨hr₁.trans hr₂, hi₂, ht₂.trans ht₁, hh₂.trans hh₁, fun q => (ha₂ q).trans (ha₁ q),
    hc₂.trans hc₁, hf₁.trans hf₂, fun L Φ => (hk₁ L Φ).trans (hk₂ L Φ),
    fun L Φ h => hx₂ L Φ (hx₁ L Φ h), fun F => (hn₁ F).trans (hn₂ F)⟩

/-- **One DEAD-RIGHT-F step at a reveal keeps everything a reveal needs** and lowers
    `openMbCount`: the reorganization, `sim_inv`, the view, the hidden lifetimes, the anchors
    and the caller-frame facts by `fold_pass_deadRightF_outer0_m301B` (pass set `A = ∅`, so no
    visible dead pin is asked); the kill carry at every family by
    `Env.FoldDeadRightAt.killCarry_guard_m188B` (strict P37); P3-N by
    `Env.TrackedUnexposed.envWrite_leaf` (the written dead borrow is on no folded spine and is no
    mutable borrow); the N half by `Env.NCarryR_m262B.of_anchorsEq_m262B`; the current frame is
    not written. -/
theorem Env.RevealDrfStep_m306B.carry {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.RevealDrfStep_m306B D Δ Γ Ω Ω') :
    Env.RevealDrfCarry_m306B D Δ Γ Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, hout, hdr, hg⟩ := h
  have hdvp : Env.DeadVisiblePinnedP (fun _ => False) Ω := fun _ _ _ _ _ _ _ _ _ h => h
  obtain ⟨⟨hreorg, hinv', hto, -, hhid, hanc, hfr⟩, hlt, -⟩ :=
    fold_pass_deadRightF_outer0_m301B hinv hdvp hdr.toFH_m301B hg
  have hkc : ∀ L Φ : Nat → Finset Lifetime, Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' :=
    fun L Φ => Env.FoldDeadRightAt.killCarry_guard_m188B hinv hdr hg L Φ
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, -, hrK, hwK, -, -, hwP, -, -, -, -, -, rfl⟩ := hdr
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
  have hX : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ (Ω.update i out) := fun L Φ hP3 =>
    hP3.envWrite_leaf hew
      (fun e Y hs => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hs)
      (fun _ _ _ _ _ _ he => by cases he)
  have hcur : (Ω.update i out).curFrame.bindings = Ω.curFrame.bindings :=
    Env.curFrame_bindings_update_of_none Ω i out (List.getElem?_eq_none hout)
  exact ⟨⟨hreorg, hinv', hto, hhid, hanc, hcur, hfr, hkc, hX,
    fun _ => Env.NCarryR_m262B.of_anchorsEq_m262B hX hanc⟩, hlt⟩

/-- **A run of DEAD-RIGHT-F steps at a reveal keeps everything a reveal needs.** -/
theorem Env.RevealDrfCarry_m306B.ofRun {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Relation.ReflTransGen (Env.RevealDrfStep_m306B D Δ Γ) Ω Ω') :
    Env.RevealDrfCarry_m306B D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact Env.RevealDrfCarry_m306B.refl hinv
  | tail _ hs ih => exact ih.trans (Env.RevealDrfStep_m306B.carry ih.2.1 hs).1

/-- **A maximal run of DEAD-RIGHT-F steps at a reveal exists** from every `sim_inv` state: each
    step keeps `sim_inv` and lowers `openMbCount` (`Env.RevealDrfStep_m306B.carry`). The run
    ends at a state where no guarded outer DEAD-RIGHT-F step applies. -/
theorem Env.revealDrf_maxRun_m306B {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Relation.ReflTransGen (Env.RevealDrfStep_m306B D Δ Γ) Ω Ω' ∧
      ¬ ∃ Ω'', Env.RevealDrfStep_m306B D Δ Γ Ω' Ω'' := by
  induction hn : Ω.openMbCount using Nat.strong_induction_on generalizing Ω with
  | _ n ih =>
      by_cases hs : ∃ Ω'', Env.RevealDrfStep_m306B D Δ Γ Ω Ω''
      · obtain ⟨Ω₁, hs₁⟩ := hs
        obtain ⟨hc, hlt⟩ := Env.RevealDrfStep_m306B.carry hinv hs₁
        obtain ⟨Ω', hrun, hmax⟩ := ih Ω₁.openMbCount (hn ▸ hlt) hc.2.1 rfl
        exact ⟨Ω', Relation.ReflTransGen.head hs₁ hrun, hmax⟩
      · exact ⟨Ω, .refl, hs⟩

/-! ### After a maximal run: no zero-cross Dead-Right trigger is left in the caller frames -/

/-- A dead-borrow wrap written at a mutable borrow is determined by its result: two such writes
    of `root` with the same result are at the same path (a disjoint one would leave the other
    borrow in place; a longer one would have to enter the dead borrow, i.e. the borrow, at `.bot`). -/
theorem Write.dmbWrap_path_unique_m306B {root out : Value} {A B : PathElems}
    {β β' : Option Lifetime} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : BC.Ty} {c c' : Value}
    {ℓ ℓ' : LoanId} {α₀ α₀' : Lifetime} {α α' : Option Lifetime} {τ_p_0 τ_p τ_p_0' τ_p' : BC.Ty}
    {w w' : Value}
    (hwA : Write root A (.deadMutBorrow β a₁ a₂ a₃ a₄ c) out)
    (hwB : Write root B (.deadMutBorrow β' b₁ b₂ b₃ b₄ c') out)
    (hrA : Read root A (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hrB : Read root B (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w')) : A = B := by
  by_cases hAB : A <+: B
  · obtain ⟨S, rfl⟩ := hAB
    cases S with
    | nil => exact (List.append_nil A).symm
    | cons e S' =>
        exfalso
        obtain ⟨m, hm, hmS⟩ := Read.split hrB
        cases Read.det hm hrA
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
        obtain ⟨m', hm', hm'S⟩ := Read.split hwB.readback
        cases Read.det hm' hwA.readback
        obtain ⟨d', hd', -⟩ := Read.cons_iff.mp hm'S
        cases e with
        | bot => simp [Value.childAt] at hd
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd'
  · by_cases hBA : B <+: A
    · obtain ⟨S, rfl⟩ := hBA
      cases S with
      | nil => exact List.append_nil B
      | cons e S' =>
          exfalso
          obtain ⟨m, hm, hmS⟩ := Read.split hrA
          cases Read.det hm hrB
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
          obtain ⟨m', hm', hm'S⟩ := Read.split hwA.readback
          cases Read.det hm' hwB.readback
          obtain ⟨d', hd', -⟩ := Read.cons_iff.mp hm'S
          cases e with
          | bot => simp [Value.childAt] at hd
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd'
    · exfalso
      have h := (Write.read_disjoint_value hwB ⟨hBA, hAB⟩).mpr hrA
      cases Read.det h hwA.readback

/-- **After a maximal run of DEAD-RIGHT-F at a reveal, no zero-cross Dead-Right trigger is left
    in a caller frame** (round m306B, the "DR-F at every caller-frame borrow typed Dead-Right by
    the header" property, in its strict zero-cross class). Inside the field `k` of a folded value
    read at `Q` along a folded spine of a named binding outside the current frame, let the field
    typing reach a mutable borrow only by Dead-Right along the loan-aware path `P`
    (`Value.DeadRightAtL_m301B`), with no hard initial lifetime at the strict prefixes of `P`
    (`hP37s`) and at most one mutable borrow crossed on the whole path `Q ++ field k :: P`
    (`hone`; zero crossing above the Dead-Right node, as at crates KD5 and KD8). Then a guarded
    outer DEAD-RIGHT-F step exists (`Env.FoldDeadRightAt.of_deadRightAtL_m306B`, the guard by
    zero crossing, `Env.CrossAllGood_m171C.of_zeroCross`, every decomposition of the step being
    the constructed one, `Write.dmbWrap_path_unique_m306B`), contradicting maximality. -/
theorem Env.revealDrf_noTrigger_m306B {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmax : ¬ ∃ Ω', Env.RevealDrfStep_m306B D Δ Γ Ω Ω')
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hout : Ω.curFrame.bindings.length ≤ i)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : Value.DeadRightAtL_m301B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P)
    (hP37s : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → y.hardInitLfts = ∅)
    (hone : ∀ (R₁ R₂ R₁' R₂' : PathElems) (ℓ ℓ' : LoanId) (α₀ α₀' : Lifetime)
      (α α' : Option Lifetime) (τ_p_0 τ_p τ_p_0' τ_p' : BC.Ty) (w w' : Value),
      Q ++ .field k :: P = R₁ ++ .deref :: R₂ → Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Q ++ .field k :: P = R₁' ++ .deref :: R₂' →
      Read root R₁' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') → R₁ = R₁') : False := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨out, P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hP, hS, hrC, hwA⟩ :=
    Env.FoldDeadRightAt.of_deadRightAtL_m306B hwf hhw hget hQ hrK hk hT hk' hdr hP37s
  have hrA : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hfull : Q ++ .field k :: P = (Q ++ .field k :: P₁) ++ .deref :: P₂ := by simp [hP]
  have hlS : Ω.lookup i = some root := by simp [Env.lookup, hget]
  -- the guard: every decomposition of the step is the constructed one, zero-cross above it
  have hguard : Env.DrOuterGuard_m172A D Δ Γ i Ω (Ω.update i out) := by
    intro x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ' α₀' α' τ_p_0' τ_p' w' β'
      τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    rw [hget] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨-, rfl⟩ := hget'
    have hout' : out' = out := by
      have h₁ := Env.lookup_update_self (t' := out) hlS
      rw [hΩ', Env.lookup_update_self hlS] at h₁
      exact Option.some.inj h₁
    subst hout'
    have hk₁ : k' < vs'.length := (List.getElem?_eq_some_iff.mp hf).1
    have hfk : vs'[k'] = f := (List.getElem?_eq_some_iff.mp hf).2
    subst hfk
    have hrB : Read root (Q' ++ .field k' :: P') (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') :=
      hrK'.append (.fieldAdt rfl hf rfl hrN')
    have hwB : Write root (Q' ++ .field k' :: P') (.deadMutBorrow β' τ''_p τ''_p τ''_c τ''_c
        (some (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w'))) out' :=
      Write.append hrK' (.fieldAdt rfl hf rfl rfl hwP') hwK'
    have hAB := Write.dmbWrap_path_unique_m306B hwA hwB hrA hrB
    refine Env.CrossAllGood_m171C.of_zeroCross hk₁ (fun P₁'' P₂'' ℓ'' α₀'' α'' σ₀ σ w'' hP' hr'' =>
      ?_) hrN'
    have hrR : Read root (Q' ++ .field k' :: P₁'') (.mutBorrow ℓ'' α₀'' α'' σ₀ σ w'') :=
      hrK'.append (.fieldAdt rfl hf rfl hr'')
    have hfull' : Q ++ .field k :: P =
        (Q' ++ .field k' :: P₁'') ++ .deref :: (P₂'' ++ .deref :: P₂) := by
      rw [hfull, hAB, hP']
      simp
    have he := hone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfull' hrR hfull hrA
    rw [hAB, hP'] at he
    have hl := congrArg List.length he
    simp at hl
  exact hmax ⟨_, i, hout, hS, hguard⟩

/-! ### C-DRL (iv): the caller-frame kill carry of a relaxed DEAD-RIGHT-F, at the families avoiding
    its crossed hard initial lifetimes -/

/-- **`Call.Env.KillCarry` across an outer dead wrap with crossed hard initial lifetimes** (round
    m306B, C-DRL (iv); the relaxed twin of `Call.Env.KillCarry.of_deadWrap_m51A`): the strict
    `hhi` (no hard initial lifetime crossed) is replaced by the family fact the covers need — at
    every depth whose frames contain the binding, the crossed nodes' hard initial lifetimes on
    forget-free paths are not tracked by the covers' family `L k \ Φ k` (`hcrossF`). Only the covers
    (`Env.RevealCarry.of_deadWrap_m51A`) read it; the other components are as in the strict
    lemma. -/
theorem Call.Env.KillCarry.of_deadWrapF_m306B {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {Q P : PathElems} {root out K K' cK cK' n d : Value} {ek : PathElem}
    (hD : D.WellFormed) (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hwRoot : Write root Q K' out) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwKP : Write K (ek :: P) d K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P) (hrc : Read cK P n)
    (hdw : d.DeadWrapOf n) (hwP : Write cK P d cK')
    (hnvR : ¬ root.VisibleAlong (Q ++ ek :: P))
    (hh : (Ω.update p out).hidden = Ω.hidden) (ha : (Ω.update p out).anchors = Ω.anchors)
    (hcrossF : ∀ (k : Nat), Call.Env.outOffset k Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read cK P' y → cK.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L k \ Φ k)
    (hcrossK : Call.Value.DWCrossK_m133A D Δ (fun _ _ => True) (Env.hctx Ξ.thaw Ω) root
      (Q ++ ek :: P) d) :
    Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwr : Write root (Q ++ ek :: P) d out := Write.append hrK hwKP hwRoot
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ K' (Ω.update p out) := .base hl hwRoot rfl
  have hwN : EnvWrite Ω ⟨p, Q ++ ek :: P⟩ d (Ω.update p out) := .base hl hwr rfl
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  exact Call.Env.KillCarry.ofOld
    ⟨Call.Env.KillStepsCarry.of_deadWrap_m51A (Tr := fun _ => True) hdw hl hrn hwr rfl hto hnvR
        (hctx Ξ).symm (hcrossK.any_m137A _) (fun _ _ _ _ => trivial),
      Call.Env.RevealCarry.of_deadWrap_m51A hD hrE hwE hct hKc hwK hwfv hP hrc hdw hwP
        (hctx Ξ.thaw) hcrossF,
      Call.Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [ha]; exact hq),
      .ofReal (Call.Env.KillStepsCarryV.of_deadWrap_m51A (Tr := fun _ => True) hdw hl hrn hwr rfl
        hto hnvR (hctx Ξ.thaw) (hcrossK.any_m137A _) (fun _ _ _ _ => trivial)),
      Call.Env.AnchCarryP_m155I.of_update_m167B hl (fun _ => by
          rcases hdw with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
          · exact Value.AnchRootStep_m167B.of_write hrn hwr (by rw [hto])
              (by simp [Value.initLfts]) (Value.AnchStep_m155I.leaf_m158I hrn hwr
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial))
          · exact Value.AnchRootStep_m167B.of_write hrn hwr (by rw [hto])
              (by simp [Value.initLfts]) (Value.AnchStep_m155I.leaf_m158I hrn hwr
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial)))
        (fun q hq => by rw [ha]; exact hq)⟩
    (Call.Env.OuterFormsCarry.of_deadWrap_m51A hdw hl hrn hwN hh ha (hcrossK.any_m137A _))

/-- **The caller-frame kill carry of a GUARDED RELAXED outer DEAD-RIGHT-F** (round m306B, C-DRL
    (iv); the relaxed twin of `Env.FoldDeadRightAt.killCarry_guard_m188B`), at every family whose
    covers' sets `L k \ Φ k` avoid the hard initial lifetimes of the nodes the rewrite crosses on
    forget-free paths (`hfam`, stated over every decomposition of the step, as the guard). At
    crate KD7 the crossed caller reservation has `{a, c}`, frozen in the callee: a family of the
    callee body tracking `a` or `c` at depth 0 is NOT covered — see the open case (iv) of
    `reports/bc3-wB-m306.md`. Round m310B: superseded in the reveal's run by
    `Env.FoldDeadRightAtFH_m301B.killCarry_guardFS_m310B` (`Reorg/RevealDrf310.lean`: the family
    condition at the sharp depths, per decomposition of the step; the run is parameterized by the
    consumer's `Φ`, and KD7's `{a, c}` are in the body family's `Φ 0`). -/
theorem Env.FoldDeadRightAtFH_m301B.killCarry_guardF_m306B {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hg : Env.DrOuterGuard_m172A D Δ Γ i Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hfam : ∀ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems),
      Ω.bindings[i]? = some (.named x, root) →
      Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      ∀ (d : Nat), Call.Env.outOffset d Ω ≤ i → ∀ (P' S : PathElems) (y : Value),
        P = P' ++ S → S ≠ [] → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
        ∀ a ∈ y.hardInitLfts, a ∉ L d \ Φ d) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, -, hleaf, hxwf, hxal, hre, rfl⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hD : D.WellFormed := hwf.declsWf
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ :=
    Env.foldFieldRewrite_reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles hk hget hQ hrK hwK
      hwfK hP hrN hwP hleaf hxwf hxal (fun {R y} hr => by
        cases R with
        | nil =>
            cases Read.det hr (.base rfl rfl)
            exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
        | cons e R' =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
            cases e with
            | bot =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact .inr ⟨R', hcr⟩
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
      (fun _ => ⟨fun _ => trivial, fun hc => hc⟩) hre
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) [.field k] f'
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hwKP : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].loanSet vs[k] f' :=
    Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) hwff hrN hwP
      subset_rfl fun Λ'' _ => hleaf Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hxwf
  obtain ⟨T_d, hT, hk'⟩ : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hgood := hg x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c
    hget hrK hwK rfl (List.getElem?_eq_getElem hk) hrN hwP
  have hnvR : ¬ root.VisibleAlong (Q ++ .field k :: P) := fun hv => by
    have h2 := Value.visibleAlong_append_read hv hrK
    obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h2
    simp [Value.visibleChildAt] at hc
  exact Call.Env.KillCarry.of_deadWrapF_m306B hD hl hrK hwK hctK hKc hwK₁ hwKP (hwff.weak hD) hP
    hrN (.inl ⟨β, τ'_p, τ'_c, rfl⟩) hwP hnvR hhid hanc
    (fun d hd P' S y hPS hS hy hff a ha =>
      hfam x root Q T n αs θ₀ τs vs ηs φ k hk P hget hrK d hd P' S y hPS hS hy hff a ha)
    (Call.Value.containerCrossK_m133A hrK hctK hKc hwK₁ hwP
      fun P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr =>
        hgood.keptT_m188B hk hD (hwff'.weak hD).toBCWF hT hk' (hre T_d hT hk') (fun _ _ => True)
          P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr)

end BorrowCheck.LLBCA

end
