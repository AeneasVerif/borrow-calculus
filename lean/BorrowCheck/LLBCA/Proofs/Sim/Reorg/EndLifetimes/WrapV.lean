module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterVmlCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapVOrc
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath

/-!
# WRAP-V: the virtual-mutable-loan wrap of the End-exit walk (R27.35 §2)

`reports/bc3-hcs-design-v17.md` R27.35 §2, `reports/bc3-refute-wrapv.md` §1–§2,
`reports/bc3-refute-r2735.md`. Proof-side; no rule, invariant or statement change: WRAP-V is a
Reorg-Subtype step (Subtype-ActivatedReservedLoan, Subtype-VirtualMutableLoan-Right).

At a visible activated reserved loan `u = ARL(a, τ_p₁, τ_c₁, ρ, τ_f, FML(γ, v))` whose re-check
went through Subtype-MutableLoan-RightForget at a live `ρ` (no tie in `Γ^Ω`), the content is
wrapped as `VML(ρ, ρ, FML(γ, v), τ_f, [])` (R-WV-TOP): the re-check becomes reflexive, the
virtual loan's premises are the RightForget's (`kill(Γ^Ω, ρ) ⊢ toBC FML(γ, v) ≤ τ_f`, by
Subtype-MutableLoan-Dead-Left, and the content's forgettability), and every mutable borrow of
`v` leaves the scope of L7.2 (`Value.PinBlocks` of a VML).

* `Env.ExitWrapVStep`: the step (its data);
* `Env.ExitWrapVStep.of_top`: the step exists at the walk's RightForget outcome;
* `Env.ExitWrapVStep.openMbCount_lt`, `rlTrueCount_eq`: the walk measure decreases
  (`Value.openMbCount` stops at a VML, R27.35 §3);
* `Env.ExitWrapVStep.carry`: the outer-frame obligations, via the shared outer VML write
  (`Env.OuterVmlWrite`; the residue WRAPV-COVERS is closed since round m18).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The self-typed re-check leaf** (`reports/bc3-inv-arl.md` §1.2, `reports/bc3-atk-arl.md` C1):
    from a RightForget's data at any index `Α` (`kill(Γ, ρ) ⊢ τN ≤ τ'`, `τN` forgettable inside),
    `⌊ρ mut τN⌋ ≤ ⌊ρ mut τ'⌋` by Subtype-MutableLoan-RightForget ∘ Subtype-MutableLoan-Dead-Left
    (`ρ` dead in `kill(Γ, ρ)`) and Forgettable-MutableLoan (inside). -/
theorem _root_.BorrowCheck.BC.SubtypeTF.selfRecheck_wrapV {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ρ : Option Lifetime} {τN τ' : BC.Ty}
    (hk : BC.SubtypeTF D Δ (Γ.killOpt ρ) Α τN τ') (hf : BC.Forgettable D Δ Γ Α true τN) :
    BC.SubtypeTF D Δ Γ Α (.mutLoan (BC.LftVar.ofOpt ρ) τN) (.mutLoan (BC.LftVar.ofOpt ρ) τ') :=
  .mutLoanRightForget (α := ρ) rfl (by simp)
    (.mutLoanDeadLeft (α := ρ) (by simp) rfl (BC.LftDead.killed Γ ρ) hk)
    (.mutLoan (β := ρ) (by simp) hf (.inl rfl))

/-- A node that a structural path leaves has no hard initial lifetime (it is a box, a tuple, a
    mutable borrow or a constructed ADT value). -/
theorem Value.StructAlong.hardInitLfts_cons_wv {y : Value} {e : PathElem} {S : PathElems}
    (h : y.StructAlong (e :: S)) : y.hardInitLfts = ∅ := by
  unfold Value.hardInitLfts
  split
  next => simp [Value.StructAlong] at h
  next => simp [Value.StructAlong] at h
  next => simp [Value.StructAlong] at h
  next => simp [Value.StructAlong] at h
  next => simp [Value.StructAlong] at h
  next => simp [Value.StructAlong] at h
  next => rfl

/-- Along a structural path ending at a node without hard initial lifetime, no node has one. -/
theorem Value.StructAlong.hardInitLfts_prefix_wv {v m : Value} {R : PathElems}
    (hR : v.StructAlong R) (hm : Read v R m) (hmb : m.hardInitLfts = ∅)
    {P' S : PathElems} {y : Value} (hP : R = P' ++ S) (hy : Read v P' y) :
    y.hardInitLfts = ∅ := by
  subst hP
  obtain ⟨-, hS⟩ := Value.StructAlong.split_fw hR hy
  cases S with
  | nil =>
      rw [List.append_nil] at hm
      rw [Read.det hy hm]
      exact hmb
  | cons e S => exact hS.hardInitLfts_cons_wv

/-- The WRAP-V spines below a fake loan `FML(γ, v)`: `[]`, or `loan :: R₁` with `R₁` a prefix of
    a structural path of `v` to a node without hard initial lifetime; no node on them has a hard
    initial lifetime. -/
theorem Value.fakeMutLoan_spine_hardInitLfts_wv {γ : Option Lifetime} {v m : Value}
    {R₁ R₂ : PathElems} {P : PathElems} (hPe : P = [] ∨ P = .loan :: R₁)
    (hR : v.StructAlong (R₁ ++ R₂)) (hm : Read v (R₁ ++ R₂) m) (hmb : m.hardInitLfts = ∅) :
    ∀ (P' S : PathElems) (y : Value), P = P' ++ S →
      Read (.fakeMutLoan γ v) P' y → y.hardInitLfts = ∅ := by
  intro P' S y hP hy
  cases P' with
  | nil =>
      cases Read.det hy (.base rfl rfl)
      rfl
  | cons e P'' =>
      rcases hPe with rfl | rfl
      · simp at hP
      · simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hy
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        exact hR.hardInitLfts_prefix_wv hm hmb (by rw [hP, List.append_assoc]) hrd

/-- **The relaxed path fact of WRAP-V from the strict one** (round m339A): a spine free of hard
    initial lifetimes, the wrapped node included, gives the strict-prefix part and any constraint
    on the wrapped node's (empty) hard initial lifetimes. -/
theorem Value.wrapVHard_m339A {c n : Value} {P : PathElems} {G : Prop} {F : Lifetime → Prop}
    (hrc : Read c P n)
    (h : ∀ (P' S : PathElems) (y : Value), P = P' ++ S → Read c P' y → y.hardInitLfts = ∅) :
    (∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read c P' y →
      y.hardInitLfts = ∅) ∧ (G → ∀ a ∈ n.hardInitLfts, F a) := by
  refine ⟨fun P' S y hPS _ hy => h P' S y hPS hy, fun _ a ha => ?_⟩
  rw [h P [] n (by simp) hrc] at ha
  exact absurd ha (Finset.notMem_empty a)

/-- Proof-only (round m20): **what WRAP-V asks of a mutable borrow `E = MB(…, β₀, …, σ, w)` it
    crosses** (at `q`, the content `c`'s path `P₁` a strict prefix of the spine `P` to `n`): `E` is
    not an FKS subject, and either it is in the current frame or its content's typings against
    its promise survive the VML insertion below it (`Value.CrossTransfer` at `Γ^Ω`; read by the
    outer clause of `frozen_kill_steps` and by the caller kill carry). -/
def Env.WrapVCrossOk (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (q : Path)
    (β₀ : Lifetime) (σ : BC.Ty) (w : Value) (P₁ P : PathElems) (ρ : Lifetime) (n : Value)
    (τ_N : BC.Ty) : Prop :=
  ¬ Env.FksSubject Γ Ω q β₀ ∧
    (¬ Ω.OutsideCurFrame q ∨ ∀ (S₀ : PathElems) (w' : Value), P = P₁ ++ .deref :: S₀ →
      Write w S₀ (.virtualMutLoan ρ ρ n τ_N []) w' →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' σ)

/-- Proof-only: **WRAP-V below an activated reserved node** (R27.35 §2). In the named binding `i`,
    at the visible activated node `u` read at `Q` with stored type `τ_s` and content `c`, the node
    `n` at the loan spine `P` of `c` is wrapped as `VML(ρ, ρ, n, τ_N, [])`, with the premises of
    Subtype-VirtualMutableLoan-Right at the index of `n`'s position (`ρ` live, the killed typing
    `kill(Γ^Ω, ρ) ⊢ toBC n ≤ τ_N`, `n`'s forgettability, `τ_N` well formed and valid) and the new
    re-check of `u` (`toBC c' ≤ τ_s`); `n` holds a mutable borrow at a loan spine, and every
    mutable borrow strictly between `c` and `n` is in the current frame and not an FKS subject at
    its position (round 28, `reports/bc3-inv-arl.md` §6, `reports/bc3-atk-arl.md` C12–C13: the
    LLBCα step is legal across any crossing, and a non-subject's `frozen_kill_steps` clauses are
    vacuous; round 24 asked no crossing). R-WV-TOP
    is `P = []` (`n` the whole content `FML(γ, v)`, `τ_N = τ_f`), WRAP-V-IN `P = loan :: P₁`.
    Round m18 (for the outer covers, `Env.ExitWrapVStep.carry`): `ρ` is a region of the stored
    type `τ_s` (its origin), and no node on the spine `P` (`n` included) has a hard initial
    lifetime (the path fact); `τ_N` is forgettable inside (every producer is self-typed,
    `τ_N = toBC n`), so the new VML covers itself in `outer_revealed_covered`'s payloads. Round
    m128C recorded, in an outer frame, a hidden-view borrow at or below `n`
    (`Env.ActHidBelow_m128C`, read by ACT-HF's transport, both deleted with design KEEP); round
    m137A removed the clause (no reader). Round m275B (`reports/bc3-wB-m275.md`) added the node
    fact of `u` (`act_realized` on the spine view) in the keep form, last in the tuple; round m335A
    (`reports/bc3-wA-m335.md`, R1) dropped it again (no reader outside the `act_realized` kit,
    `reports/bc3-wC-m331.md` cp. 7). Round m339A (R8b of `reports/bc3-wI-m334.md`, class RF of
    (R-c′): WRAP-V over a live reservation): the path fact is relaxed at the wrapped node `n`
    itself — the nodes strictly above `n` on the spine still have no hard initial lifetime, `n`'s
    hard initial lifetimes are unconstrained in the current frame and frozen or hidden in an
    outer frame (its only readers are the outer covers, `Env.OuterVmlWrite.covers`, which ask
    exactly that). -/
def Env.ExitWrapVStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (n : Value) (ρ : Lifetime) (τ_N : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧ root.VisibleAlong Q ∧
    Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧ Read c P n ∧ Write c P (.virtualMutLoan ρ ρ n τ_N []) c' ∧
    n.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    BC.LftLive (Env.hctx Γ Ω) ρ ∧
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) n.toBC τ_N ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) true n ∧
    BC.Ty.WellFormed D Δ.toBC τ_N ∧ τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), n.LoanSpineAlong false R ∧ Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∧
    ((∀ (P₁ S : PathElems), P = P₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ w', Read c P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ w') →
        Env.WrapVCrossOk D Δ Γ Ω ⟨i, Q ++ .loan :: P₁⟩ β₀ σ w' P₁ P ρ n τ_N) ∧
      ρ ∈ τ_s.lifetimes ∧
      ((∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read c P' y →
        y.hardInitLfts = ∅) ∧
        (Ω.curFrame.bindings.length ≤ i → ∀ a ∈ n.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)) ∧
      (∃ Α', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true τ_N)) ∧
    Ω' = Ω.update i out

/-- **WRAP-V is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.ActWrapStep.reorg`, with the leaf Subtype-VirtualMutableLoan-Right instead of
    Subtype-Bot): the content's subtyping by the loan-spine congruence (`Subtype.write_spine`),
    the activated node's by `Subtype.actSet` with the new re-check, the root's by
    `Subtype.congr_of_toBC_eq` (an activated node's BC view is its header). -/
theorem Env.ExitWrapVStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.ExitWrapVStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, hvis, hrK, hwK, hs, hc, hwfK,
    hP, hrc, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, hre, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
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
  -- the content: LLBCα subtyping (Subtype-VirtualMutableLoan-Right at the leaf)
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ =>
        .virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkill trivial
  have hbwf : (Value.virtualMutLoan ρ ρ n τ_N []).WellFormed D Δ Γh (Value.alphaAt Γh ΑK c P) := by
    unfold Value.WellFormed
    exact ⟨hnwf, .reflOld rfl, hkill, trivial, hforg.change_alpha_inside, hτN,
      fun _ h => by cases h⟩
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hbwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  -- the root
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    simp only [Value.AllValidLifetimes]
    exact ⟨hρ, hρ, halRoot.read hrAll, hτNal, fun _ h => by cases h⟩)
  -- linkage
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hmbn : n.MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrnE
  have hsbn : n.SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrnE
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hr (fun _ _ _ _ _ he => by cases he)
      exact hmbn hR
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hr (fun _ _ _ _ _ he => by cases he)
      exact hsbn hR
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem', (Value.LoanSpineAlong.foldedSpine P hP).bot_not_mem'⟩
  have hAD : ∀ Γa : BC.LftCtx, n.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll
      ⟨fun hd => hd, fun hc' => ⟨hAD _, hc'⟩⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- Proof-only: **the RightForget outcome at a live `β`** of the re-check of a visible activated
    reserved loan `ARL(…, β, τ_f, FML(γ, v))` at `Q` (R-WV-TOP's premises): `β` not dead in
    `Γ^Ω`, `kill(Γ^Ω, β) ⊢ toBC v ≤ τ_f` at the loan's index (trans-free), `γ` dead there, and
    `toBC v` forgettable (inside). -/
def Env.ArlTopRFLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) :
    Prop :=
  ¬ BC.LftDead (Env.hctx Γ Ω) β ∧
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt β) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
      τ_f ∧
    BC.LftDead ((Env.hctx Γ Ω).killOpt β) γ ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true v.toBC

/-- **WRAP-V exists at the RightForget outcome of a visible activated reserved loan's re-check**
    (R-WV-TOP, `reports/bc3-refute-wrapv.md` §2.2, kernel-checked at crate `C` as
    `WrapVScratch.wrapv_top`): from `Env.arlImage_cases`'s RightForget data — the re-check of
    `toBC v` against `τ_f` in `kill(Γ^Ω, β)` at the loan's index, `γ` dead there, `toBC v`
    forgettable (inside) — at a live `β`. The killed typing is Subtype-MutableLoan-Dead-Left; the
    content's LLBCα forgettability is transported back from BC (`Forgettable.of_toBC`); the new
    re-check is reflexive. -/
theorem Env.ExitWrapVStep.of_top {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hsv : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt β) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      v.toBC τ_f)
    (hγ : BC.LftDead ((Env.hctx Γ Ω).killOpt β) γ)
    (hfv : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true
      v.toBC)
    (hβ : ¬ BC.LftDead (Env.hctx Γ Ω) β) :
    ∃ out, Env.ExitWrapVStep D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨ρ, rfl, hρ⟩ : ∃ ρ, β = some ρ ∧ BC.LftLive (Env.hctx Γ Ω) ρ := by
    cases β with
    | none => exact absurd (.emptyDead rfl) hβ
    | some ρ =>
        refine ⟨ρ, rfl, ?_⟩
        by_contra hn
        exact hβ (.dead rfl hn)
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfK₀ := hwfK
  obtain ⟨-, hhdr, hwfc, -⟩ := hwfK₀
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hhdr).2.2.2.2.1
  have hrc : Read root (Q ++ [.loan]) (.fakeMutLoan γ v) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hEc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ (.fakeMutLoan γ v) := .base hl hrc
  have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ (some ρ) τ_f (.fakeMutLoan γ v)).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  have hal : (Value.fakeMutLoan γ v).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrc
  have hHL : (Value.fakeMutLoan γ v).HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEc.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false]
    exact (Value.PinAlong.of_visibleAlong hvis).bot_not_mem
  have hanc : (Value.fakeMutLoan γ v).AnchorsDead (Env.hctx Γ Ω) :=
    Read.anchorsDead_of_binding hhw hmem hrc hbot
  have hfBC : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true
      (Value.fakeMutLoan γ v).toBC := by
    simp only [Value.toBC]
    exact .mutLoan rfl hfv (.inl rfl)
  have hforg := Forgettable.of_toBC hD hwfc hal rfl hfBC hHL hanc
  have hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Value.fakeMutLoan γ v).toBC τ_f := by
    simp only [Value.toBC]
    exact BC.SubtypeTF.mutLoanDeadLeft rfl rfl hγ hsv
  have hcwf : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hcal : (Value.fakeMutLoan γ v).toBC.ValidLifetimes (Env.hctx Γ Ω) :=
    toBC_allLive (hwfc.weak hD) hal rfl
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ (some ρ) τ_f (.fakeMutLoan γ v)).actSet
      (.virtualMutLoan ρ ρ (.fakeMutLoan γ v) (Value.fakeMutLoan γ v).toBC []))
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.virtualMutLoan ρ ρ (.fakeMutLoan γ v) (Value.fakeMutLoan γ v).toBC []).toBC
      (.mutLoan (some ρ) τ_f) := by
    have h := (BC.SubtypeTF.selfRecheck_wrapV hkill hfBC).toSubtype
    simp only [Value.toBC, latestFuture] at h ⊢
    exact h
  have hρτ : ρ ∈ (BC.Ty.mutLoan (some ρ) τ_f).lifetimes := by
    simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  exact ⟨out, i, x, root, out, Q, _, _, _, _, [], _, ρ, (Value.fakeMutLoan γ v).toBC, hget, hvis,
    hrK, hwK, rfl, rfl, hwfK, trivial, .base rfl rfl, .base rfl rfl, hwfc, hρ, .reflOld rfl, hforg,
    hcwf, hcal, hre,
    ⟨.loan :: R, ℓ, α₀, α, τ_p_0, τ_p, w, Value.StructAlong.loanSpine R hR,
      Read.cons_iff.mpr ⟨v, rfl, hrM⟩⟩, ⟨fun P₁ S hPS hS => by
        simp only [List.nil_eq_append_iff] at hPS
        exact absurd hPS.2 hS, hρτ,
      Value.wrapVHard_m339A (.base rfl rfl)
        (Value.fakeMutLoan_spine_hardInitLfts_wv (R₂ := []) (.inl rfl) (by simpa using hR)
          (by simpa using hrM) rfl), ⟨_, hfBC⟩⟩, rfl⟩

/-- **Without a RightForget at a live `β`, the re-check of a visible activated reserved loan is a
    congruence in `Γ^Ω`** (`τ_f` with a structural, `⊥` or reserved-borrow head,
    `Env.ArlTopOK`): `BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases` gives the congruence, or a
    RightForget at `β`; at a dead `β` the latter is the congruence
    (`BC.LftCtx.kill_eq_of_dead`, `γ ≤ β` by `γ` dead), at a live `β` it is excluded. -/
theorem Env.arlTop_congr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {p : Nat} {x : String} {root : Value} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτ : Env.ArlTopOK τ_f) (hntop : ¬ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v) :
    BC.LftLe (Env.hctx Γ Ω) γ β ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f := by
  have hD : D.WellFormed := hwf.declsWf
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  obtain ⟨-, -, hwfc, hty⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  rcases BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases hD htf hwfσc hσ hτ with
    ⟨hle, hs⟩ | ⟨hd, hs, hf⟩
  · exact ⟨hle, hs⟩
  · by_cases hβ : BC.LftDead (Env.hctx Γ Ω) β
    · rw [BC.LftCtx.kill_eq_of_dead hβ] at hd hs
      exact ⟨.deadLe hd, hs⟩
    · exact absurd ⟨hβ, hs, hd, hf⟩ hntop

/-- Proof-only: **a RightForget at a live `ρ` at an inner loan type of the re-check** (WRAP-V-IN's
    premises, R27.35 §2): `M`'s path `R` in the given-back value `v` splits as `R₁ ++ R₂`, the
    node `N` at `R₁` has the image `⌊ρ mut τ'⌋` in `τ_f` (`ρ` live), and `N` passes it by
    Subtype-MutableLoan-RightForget: `kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ'` at the BC index of `N`, with
    `toBC N` forgettable (inside). -/
def Env.ArlInRFLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (τ_f : BC.Ty) (v : Value) (R : PathElems) : Prop :=
  ∃ (R₁ R₂ : PathElems) (N : Value) (ρ : Lifetime) (τ' : BC.Ty),
    R = R₁ ++ R₂ ∧ Read v R₁ N ∧
    BC.Ty.StructAt τ_f (PathElems.toBCS R₁) (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') ∧
    BC.LftLive (Env.hctx Γ Ω) ρ ∧
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
        (PathElems.toBCS R₁)) N.toBC τ' ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
        (PathElems.toBCS R₁)) true N.toBC

/-- **WRAP-V-IN exists** (R27.35 §2): under a congruence re-check of `u` in `Γ^Ω` and an inner
    RightForget at a live `ρ` (`Env.ArlInRFLive`), the node `N` is wrapped as
    `VML(ρ, ρ, N, τ', [])`. The killed typing and the forgettability move from the BC index of `N`
    to its LLBCα index (`Value.alphaS_retarget`; at `inside = true` the index is inert); the new
    re-check is the structural replacement closure (`BC.SubtypeTF.structPath_inv`) with the
    reflexive leaf `toBC VML(ρ, ρ, N, τ', []) = ⌊ρ mut τ'⌋`. Round m3: when no mutable borrow
    crossed by the path to `N` is related to `τ_f` only by Subtype-MutableBorrow-Dead-Right
    (`hndr`): otherwise the re-check is FALSE in general (the crossing need not stay forgettable
    with `N` wrapped; #16 of `reports/bc3-inv-deadright.md`), and the walk handles that case
    separately (`Env.exitLiveWalk_arlInDeadRight_residue`). -/
theorem Env.ExitWrapVStep.of_in {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hle : BC.LftLe (Env.hctx Γ Ω) γ β)
    (hsv : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f)
    (hin : Env.ArlInRFLive D Δ Γ Ω root Q τ_f v R)
    (hndr : ∀ R₁ R₂, R = R₁ ++ R₂ → v.StructAlong R₁ →
      ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R₁))
    (hcr : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
        ¬ Ω.OutsideCurFrame ⟨i, Q ++ .loan :: .loan :: R₁⟩ ∧
          ¬ Env.FksSubject Γ Ω ⟨i, Q ++ .loan :: .loan :: R₁⟩ β₀) :
    ∃ out, Env.ExitWrapVStep D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨R₁, R₂, N, ρ, τ', rfl, hrN, hτ₁, hρ, hkill, hfN⟩ := hin
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hpa := Value.PinAlong.of_visibleAlong hvis
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpa
  obtain ⟨hR₁, hR₂⟩ := Value.StructAlong.split_fw hR hrN
  obtain ⟨m, hm, hrM₂⟩ := hrM.split
  cases Read.det hm hrN
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfK₀ := hwfK
  obtain ⟨-, hhdr, hwfc, -⟩ := hwfK₀
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hhdr).2.2.2.2.1
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R₁) :=
    Value.StructAlong.loanSpine R₁ hR₁
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R₁) N := Read.cons_iff.mpr ⟨v, rfl, hrN⟩
  have hnwf := Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  -- the node's forgettability
  have hrAll : Read root (Q ++ .loan :: .loan :: R₁) N :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, hrc⟩)
  have hEN : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R₁⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .loan :: .loan :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hpa.bot_not_mem, (Value.LoanSpineAlong.foldedSpine (act := false) R₁
      (Value.StructAlong.loanSpine R₁ hR₁)).bot_not_mem⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  -- the self-typed VML (`τ_N = toBC N`)
  have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hNal : N.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  -- the write and the new re-check
  obtain ⟨v', hwv⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N N.toBC [])
  have hwP : Write (.fakeMutLoan γ v) (.loan :: R₁) (.virtualMutLoan ρ ρ N N.toBC [])
      (.fakeMutLoan γ v') := .fakeMutLoan rfl rfl rfl hwv
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet (.fakeMutLoan γ v'))
  have hwfσ : v.toBC.WellFormed D Δ.toBC := by
    have h0 := (hwfc.weak hD).toBCWF
    simp only [Value.toBC] at h0
    exact (BC.Ty.WellFormed.mutLoan_iff.mp h0).1
  have hrep := Write.toBC_replaceAt_struct R₁ hR₁ hrN hwv
  have hσR₁ := Read.structAt_toBC hrN hR₁
  have hre : BC.Subtype D Δ.toBC Γh ΑK (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
    rcases BC.SubtypeTF.structPath_inv hσR₁ hwfσ hsv with ⟨τu, hstu, -, hrepc⟩ |
        ⟨Q₁, e, Q₂, τ₂, hQ, hst₁, hn⟩ | hdr
    rotate_right
    · exact absurd hdr (hndr R₁ R₂ rfl hR₁)
    · cases hstu.det hτ₁
      have hvml : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
          .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
        simp [Value.toBC, latestFuture]
      have hleaf : BC.SubtypeTF D Δ.toBC Γh
          (BC.Ty.alphaS Γh ΑK v.toBC (PathElems.toBCS R₁))
          (Value.virtualMutLoan ρ ρ N N.toBC []).toBC
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') :=
        hvml ▸ BC.SubtypeTF.selfRecheck_wrapV hkill hfN
      have hnew := hrepc _ _ hrep hleaf
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
    · rw [hQ] at hτ₁
      exact absurd (hτ₁.prefix_structHead hst₁) hn
  have hρτ : ρ ∈ (BC.Ty.mutLoan β τ_f).lifetimes := by
    have hρ' : ρ ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt (some ρ)) τ').lifetimes := by
      simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact .inr (hτ₁.lifetimes_subset hρ')
  refine ⟨out, i, x, root, out, Q, _, _, _, _, .loan :: R₁, N, ρ, N.toBC, hget, hvis, hrK, hwK,
    rfl, rfl, hwfK, hcP, hrc, hwP, hnwf, hρ, .reflOld rfl, hforg, hNwf, hNal, hre,
    ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, Value.StructAlong.loanSpine R₂ hR₂, hrM₂⟩,
    ⟨?_, hρτ, Value.wrapVHard_m339A hrc
      (Value.fakeMutLoan_spine_hardInitLfts_wv (.inr rfl) hR hrM rfl), ⟨_, hfN⟩⟩, rfl⟩
  intro P₁ S hPS hS ℓ' β₀ β' σ_0 σ w' hr'
  cases P₁ with
  | nil => cases Read.det hr' (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hPS
      obtain ⟨rfl, hPS⟩ := hPS
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr'
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      obtain ⟨h₁, h₂⟩ := hcr P₁ (S ++ R₂) (by rw [hPS, List.append_assoc]) (by simp [hS]) _ _ _ _ _
        _ hrd
      exact ⟨h₂, .inl h₁⟩

/-- **WRAP-V-IN through loan layers of the stored type, self-typed** (rounds 26, 28;
    `reports/bc3-inv-arl.md` §1, `reports/bc3-atk-arl.md` C1–C4): the node `N` is wrapped as
    `VML(ρ, ρ, N, toBC N, [])` at a live `ρ`. The virtual loan's premises are index-free: its
    killed typing is Subtype-Refl, its forgettability is `N`'s at any index (`hfN`, inert at
    `inside = true`). The information `kill(Γ^Ω, ρ) ⊢ toBC N ≤ τ'` of the descent lives in the new
    re-check, given by the caller for the written content (`hreb`; the descent's rebuild with the
    leaf `mut_loan ρ (toBC N) ≤ ⌊ρ mut τ'⌋` by RightForget ∘ Dead-Left). Round m19: the crossing
    field (`hcr`) asks every crossed borrow a non-subject, in the current frame or with its
    crossing transfer (`Env.WrapVCrossOk`, round m20), no longer no crossing. -/
theorem Env.ExitWrapVStep.of_inArl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {R₁ R₂ : PathElems} {N : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong (R₁ ++ R₂)) (hrN : Read v R₁ N)
    (hrM : Read v (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {ρ : Lifetime} {Α' : BC.LftSet} (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hρτ : ρ ∈ (BC.Ty.mutLoan β τ_f).lifetimes)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true N.toBC)
    (hreb : ∀ v', Write v R₁ (.virtualMutLoan ρ ρ N N.toBC []) v' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f))
    (hcr : ∀ R₀ S, R₁ ++ R₂ = R₀ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, Read v R₀ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
        ¬ Env.FksSubject Γ Ω ⟨i, Q ++ .loan :: .loan :: R₀⟩ β₀ ∧
          (¬ Ω.OutsideCurFrame ⟨i, Q ++ .loan :: .loan :: R₀⟩ ∨
            ∀ (S₀ : PathElems) (w' : Value), R₁ = R₀ ++ .deref :: S₀ →
              Write u S₀ (.virtualMutLoan ρ ρ N N.toBC []) w' →
              Value.CrossTransfer D Δ (Env.hctx Γ Ω) u w' σ)) :
    ∃ out, Env.ExitWrapVStep D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hpa := Value.PinAlong.of_visibleAlong hvis
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpa
  obtain ⟨hR₁, hR₂⟩ := Value.StructAlong.split_fw hR hrN
  obtain ⟨m, hm, hrM₂⟩ := hrM.split
  cases Read.det hm hrN
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfK₀ := hwfK
  obtain ⟨-, -, hwfc, -⟩ := hwfK₀
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R₁) :=
    Value.StructAlong.loanSpine R₁ hR₁
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R₁) N := Read.cons_iff.mpr ⟨v, rfl, hrN⟩
  have hnwf := Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  -- the node's forgettability
  have hrAll : Read root (Q ++ .loan :: .loan :: R₁) N :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, hrc⟩)
  have hEN : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R₁⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .loan :: .loan :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hpa.bot_not_mem, (Value.LoanSpineAlong.foldedSpine (act := false) R₁
      (Value.StructAlong.loanSpine R₁ hR₁)).bot_not_mem⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hNal : N.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  -- the write and the new re-check
  obtain ⟨v', hwv⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N N.toBC [])
  have hwP : Write (.fakeMutLoan γ v) (.loan :: R₁) (.virtualMutLoan ρ ρ N N.toBC [])
      (.fakeMutLoan γ v') := .fakeMutLoan rfl rfl rfl hwv
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet (.fakeMutLoan γ v'))
  refine ⟨out, i, x, root, out, Q, _, _, _, _, .loan :: R₁, N, ρ, N.toBC, hget, hvis, hrK, hwK,
    rfl, rfl, hwfK, hcP, hrc, hwP, hnwf, hρ, .reflOld rfl, hforg, hNwf, hNal, hreb v' hwv,
    ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, Value.StructAlong.loanSpine R₂ hR₂, hrM₂⟩,
    ⟨?_, hρτ, Value.wrapVHard_m339A hrc
      (Value.fakeMutLoan_spine_hardInitLfts_wv (.inr rfl) hR hrM rfl), ⟨_, hfN⟩⟩, rfl⟩
  intro P₁ S hPS hS ℓ' β₀ β' σ_0 σ w' hr'
  cases P₁ with
  | nil => cases Read.det hr' (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hPS
      obtain ⟨rfl, hPS⟩ := hPS
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr'
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      obtain ⟨h₁, h₂⟩ := hcr P₁ (S ++ R₂) (by rw [hPS, List.append_assoc]) (by simp [hS]) _ _ _ _ _
        _ hrd
      refine ⟨h₁, h₂.imp_right fun hx S₀ w' hP₀ hw' => hx S₀ w' ?_ hw'⟩
      simpa only [List.cons_append, List.cons.injEq, true_and] using hP₀

/-- **WRAP-V-TOP through loan layers of the stored type, self-typed** (rounds 26, 28;
    `reports/bc3-inv-arl.md` §1.2): the content `FML(γ, v)` is wrapped as
    `VML(ρ, ρ, FML(γ, v), toBC FML(γ, v), [])` at a live `ρ`, its premises index-free (Subtype-Refl,
    the fake loan's forgettability at any index `hfv`). The new re-check
    `⌊ρ mut toBC FML(γ, v)⌋ ≤ ⌊β mut τ_f⌋` is given by the caller (`hreb`: the descent's rebuild
    with the leaf by RightForget ∘ Dead-Left). -/
theorem Env.ExitWrapVStep.of_topArl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {ρ : Lifetime} {Α' : BC.LftSet} (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hρτ : ρ ∈ (BC.Ty.mutLoan β τ_f).lifetimes)
    (hfv : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true (Value.fakeMutLoan γ v).toBC)
    (hreb : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.mutLoan (some ρ) (Value.fakeMutLoan γ v).toBC) (.mutLoan β τ_f)) :
    ∃ out, Env.ExitWrapVStep D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfK₀ := hwfK
  obtain ⟨-, -, hwfc, -⟩ := hwfK₀
  have hrc : Read root (Q ++ [.loan]) (.fakeMutLoan γ v) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hEc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ (.fakeMutLoan γ v) := .base hl hrc
  have hal : (Value.fakeMutLoan γ v).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrc
  have hHL : (Value.fakeMutLoan γ v).HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEc.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false]
    exact (Value.PinAlong.of_visibleAlong hvis).bot_not_mem
  have hanc : (Value.fakeMutLoan γ v).AnchorsDead (Env.hctx Γ Ω) :=
    Read.anchorsDead_of_binding hhw hmem hrc hbot
  have hforg := Forgettable.of_toBC hD hwfc hal rfl hfv.change_alpha_inside hHL hanc
  have hcwf : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hcal : (Value.fakeMutLoan γ v).toBC.ValidLifetimes (Env.hctx Γ Ω) :=
    toBC_allLive (hwfc.weak hD) hal rfl
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet
      (.virtualMutLoan ρ ρ (.fakeMutLoan γ v) (Value.fakeMutLoan γ v).toBC []))
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.virtualMutLoan ρ ρ (.fakeMutLoan γ v) (Value.fakeMutLoan γ v).toBC []).toBC
      (.mutLoan β τ_f) := by
    simpa only [Value.toBC, latestFuture] using hreb
  exact ⟨out, i, x, root, out, Q, _, _, _, _, [], _, ρ, (Value.fakeMutLoan γ v).toBC, hget, hvis,
    hrK, hwK, rfl, rfl, hwfK, trivial, .base rfl rfl, .base rfl rfl, hwfc, hρ, .reflOld rfl, hforg,
    hcwf, hcal, hre,
    ⟨.loan :: R, ℓ, α₀, α, τ_p_0, τ_p, w, Value.StructAlong.loanSpine R hR,
      Read.cons_iff.mpr ⟨v, rfl, hrM⟩⟩, ⟨fun P₁ S hPS hS => by
        simp only [List.nil_eq_append_iff] at hPS
        exact absurd hPS.2 hS, hρτ,
      Value.wrapVHard_m339A (.base rfl rfl)
        (Value.fakeMutLoan_spine_hardInitLfts_wv (R₂ := []) (.inl rfl) (by simpa using hR)
          (by simpa using hrM) rfl), ⟨_, hfv⟩⟩, rfl⟩

/-- **WRAP-V decreases the walk measure's second component**: the wrapped node holds a mutable
    borrow at a structural path, and a VML counts no open mutable borrow (`Value.openMbCount`,
    R27.35 §3; the path to the node is a visible path then a loan spine, crossing neither a `⊥`
    nor a VML). -/
theorem Env.ExitWrapVStep.openMbCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStep D Δ Γ Ω Ω') : Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, hvis, hrK, hwK, hs, hc, -,
    hP, hrc, hwP, -, -, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hrM⟩, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hpa := Value.PinAlong.of_visibleAlong hvis
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hpa.bot_not_mem, hPf.bot_not_mem⟩
  have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
    hpa.noVml.append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml hPf))
  have h1 := hwAll.openMbCount_add hrAll hbot hvQ
  have hRf := Value.LoanSpineAlong.foldedSpine R hR
  have h2 := hrM.openMbCount_le hRf.bot_not_mem (Value.FoldedSpineAlong.noVml hRf)
  simp only [Value.openMbCount] at h1 h2
  exact Env.openMbCount_update_lt hget (by omega)

/-- **WRAP-V keeps the `RL(true)` count**: `Value.rlTrueCount` goes through a VML. -/
theorem Env.ExitWrapVStep.rlTrueCount_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStep D Δ Γ Ω Ω') : Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll) (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at this
  omega

/-- **A VML write keeps the End-exit kit but its outer half** (`Env.ExitKitRest.botWrite` with a
    virtual mutable loan instead of a `⊥`: the node `n` is read back below the loan). -/
theorem Env.ExitKitRest.vmlWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitKitRest D Δ Γ Ω) {π : Path} {n : Value} {ρ : Lifetime}
    {τ_N : BC.Ty} (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π (.virtualMutLoan ρ ρ n τ_N []) Ω') :
    Env.ExitKitRest D Δ Γ Ω' := by
  have hpc := h.pmbAnchorsHidden.envRead hr
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hw.hctx_eq hr (by simp [Value.folds])]) ?_
      (fun _ h => by simpa [Value.AnchorsDead] using h),
    Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw ?_⟩
  · intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    cases Q with
    | nil => cases Read.det (.base rfl rfl) hq
    | cons e Q =>
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hq
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact hpc Q ℓ α₀ β τ_p_0 τ_p τ_c u hrd hα
        | var | deref | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
  · intro Q T m cons hdr τs vs ηs ζ hq
    cases Q with
    | nil => cases Read.det (.base rfl rfl) hq
    | cons e Q =>
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hq
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            cases hr with
            | base hl hrc => exact h.phiFoldExists (π := π ++ Q) (.base hl (hrc.append hrd))
        | var | deref | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hd

/-! ### `frozen_kill_steps` across a VML insertion -/

private theorem Env.fksHasType_of_toBC_wrapV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` v2 across a VML insertion** (WRAP-V; the analogue of
    `Env.FrozenKillStepsHeld2.botWrite`): the borrows below the VML are the source's one `loan` up
    (same content; the position below an invisible `π` is invisible, not revealable — a VML has
    no revealable child — inside no folded value not hiding a lifetime, and its folded ancestors
    hiding a lifetime are kept), the others are at a kept position, with the same content or, for
    a borrow crossed by `π`, a content with the same BC view (`hcross`). -/
theorem Env.FrozenKillStepsHeld2.vmlWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {n : Value} {ρ : Lifetime} {τ_N : BC.Ty}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π (.virtualMutLoan ρ ρ n τ_N []) Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hnvπ : ¬ Ω.VisiblePath π)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      π = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (.virtualMutLoan ρ ρ n τ_N []) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀ ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p))) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) fun q => by rw [hanc]
  have hM := hf.main
  have hO := hf.outer
  have hnvb : ∀ T : PathElems, ¬ Ω.VisiblePath (π ++ T) := by
    rintro T ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T) at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hout' : ∀ q, Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hlen]
    exact h
  refine .of_parts (fun q ℓ α₀ α τ0 τp w hx hnv hc hhc => ?_)
    (fun q ℓ α₀ a τ0 τp w ⟨hx, hnv, ho, hh, hfz⟩ => ?_)
  · rcases EnvWrite.insertVml_back hr hw hx with ⟨T, rfl, hx₀, hIFH, hIFNH⟩ |
      ⟨hq, w₀, hx₀, hw₀⟩
    · have hc₀ := Env.wrapAt_subject (q' := π ++ T) hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ T) α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hIFH hi)
      obtain ⟨h₁, h₂⟩ := hM _ ℓ α₀ α τ0 τp w hx₀ (hnvb T) hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => h₁ (hlp.imp_right fun hl' => ?_), h₂⟩
      exfalso
      rcases hl' with hi | hi | ⟨-, hr' | hr'⟩
      · exact hIFNH α₀ hi
      · exact Env.not_insideFoldedNotHidingHeld_zero hi
      · exact Env.not_revealablePath_below_vml hw.read_written .loan T hr'
      · exact Env.not_revealablePathHeld_zero hr'
    · obtain ⟨hpi, hph, hpn, hpr⟩ := Env.posKept_of_write hw q hq
      have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hph hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ α₀ α τ0 τp w₀ hx₀ (hpi hnv) hc₀ hhc₀
      have he : w.toBC = w₀.toBC := by
        rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
        · rfl
        · rcases hcross q P₂ ℓ α₀ α τ0 τp w₀ w hx₀ hπ hwr with he | ⟨hns, -⟩
          · exact he
          · exact absurd hc₀ hns
      rw [hK]
      refine ⟨fun hlp => Env.fksHasType_of_toBC_wrapV he (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hα => Env.fksHasType_of_toBC_wrapV he (h₂ hα)⟩
      rcases hl' with hl' | hl' | ⟨hh, hl' | hl'⟩
      · exact .inl (hpn α₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh, .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
  · rcases EnvWrite.insertVml_back hr hw hx with ⟨T, rfl, hx₀, -, -⟩ | ⟨hq, w₀, hx₀, hw₀⟩
    · rw [hK]
      exact hO _ ℓ α₀ a τ0 τp w ⟨hx₀, hnvb T, hout' _ ho, by rwa [hhid] at hh, hfz⟩
    · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
      have hO₀ := hO q ℓ α₀ a τ0 τp w₀ ⟨hx₀, hpi hnv, hout' q ho, by rwa [hhid] at hh, hfz⟩
      rw [hK]
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · exact hO₀
      · rcases hcross q P₂ ℓ α₀ (some a) τ0 τp w₀ w hx₀ hπ hwr with he | ⟨-, hcur | htr⟩
        · exact Env.fksHasType_of_toBC_wrapV he hO₀
        · exact absurd (hout' q ho) hcur
        · exact htr _ (BC.Ctx.Le.kill_self _ _) hO₀

/-- Proof-only: **a virtual-mutable-loan write below a content container in an outer frame**
    (design R27.37 §1.5, the shared shape of the outer WRAP-V, `Env.ExitWrapVStep`, and of the
    walk's OWRAP-L leaf, `Value.RaiseWrap.leafVml`): at a named binding outside the current frame,
    the node `n` at `P` below the child `c` of a content container `u` (an activated node or a
    folded value, read at `Q`) is replaced by `VML(ρ, ρ, n, τ_N, [])`, the binding's BC view and
    initial lifetimes kept, with Subtype-VirtualMutableLoan-Right's premises at some set `Α`
    (`ρ` live, `n` well formed and forgettable at `inside = true`, `kill(Γ^Ω, ρ) ⊢ toBC n ≤ τ_N`,
    `τ_N` well formed and valid), and the crossing fact (`Value.CrossTransfer`) of every mutable
    borrow strictly between `c` and `n` (at `ExitWrapVStep`, there is none outside the current
    frame); `P` is a loan spine of `c` (round 58, for the covers). -/
abbrev Env.OuterVmlWriteAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u : Value) (e : PathElem)
    (c : Value) (P : PathElems) (n : Value) (ρ : Lifetime) (τ_N : BC.Ty) (Α : BC.LftSet) :
    Prop :=
    Ω.curFrame.bindings.length ≤ i ∧ Ω.bindings[i]? = some (.named x, root) ∧
    Read root Q u ∧ u.IsContentContainer ∧ u.childAt e = some c ∧ Read c P n ∧
    c.LoanSpineAlong false P ∧ Write root (Q ++ e :: P) (.virtualMutLoan ρ ρ n τ_N []) out ∧
    out.toBC = root.toBC ∧ out.initLfts = root.initLfts ∧
    n.WellFormed D Δ (Env.hctx Γ Ω) Α ∧ BC.LftLive (Env.hctx Γ Ω) ρ ∧
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Α n.toBC τ_N ∧
    Forgettable D Δ (Env.hctx Γ Ω) Α true n ∧
    BC.Ty.WellFormed D Δ.toBC τ_N ∧ τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ (R S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty)
      (w w' : Value), P = R ++ .deref :: S → Read c R (.mutBorrow ℓ β₀ β σ_0 σ w) →
      Read out (Q ++ e :: R) (.mutBorrow ℓ β₀ β σ_0 σ w') →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' σ) ∧
    Ω' = Ω.update i out

/-- Proof-only: `Env.OuterVmlWriteAt` for some data. -/
def Env.OuterVmlWrite (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u : Value) (e : PathElem)
    (c : Value) (P : PathElems) (n : Value) (ρ : Lifetime) (τ_N : BC.Ty) (Α : BC.LftSet),
    Env.OuterVmlWriteAt D Δ Γ Ω Ω' i x root out Q u e c P n ρ τ_N Α

/-- **An outer VML write transports the outer frames**: it keeps the binding's BC view and
    initial lifetimes (`Call.FrameTransport.of_update`). -/
theorem Env.OuterVmlWrite.frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.OuterVmlWrite D Δ Γ Ω Ω') :
    Call.FrameTransport Ω.outFrames Ω'.outFrames := by
  obtain ⟨i, x, root, out, -, -, -, -, -, -, -, -, -, hge, hget, -, -, -, -, -, -, hto, hin, -, -,
    -, -, -, -, -, rfl⟩ := h
  rw [Env.outFrames_update_of_ge Ω i out hge]
  exact Call.FrameTransport.of_update
    (by simp [Env.lookup, Env.outFrames_getElem?_of_ge hge, hget]) hto hin

/-- A write through a mutable borrow read at `A` writes its content and leaves a mutable borrow
    with the same signature at `A`. -/
theorem Write.through_mutBorrow {v v' x w : Value} {A S : PathElems} {ℓ : LoanId}
    {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    (hw : Write v (A ++ .deref :: S) x v') (hr : Read v A (.mutBorrow ℓ β₀ β σ_0 σ w)) :
    ∃ w', Write w S x w' ∧ Read v' A (.mutBorrow ℓ β₀ β σ_0 σ w') := by
  obtain ⟨m, m', hm, hmw, hout⟩ := Write.split hw
  obtain rfl := Read.det hm hr
  cases hmw with
  | derefMutBorrow hv hp hout' hw' =>
      cases hv
      cases hout'
      simp only [List.cons.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      exact ⟨_, hw', hout.readback⟩
  | base hp _ => cases hp
  | bot hv | var hv | derefBox hv | pinnedMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | activatedResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | ifThenElse hv | fieldTuple hv | fieldAdt hv =>
      simp_all

/-- **An outer WRAP-V is an outer VML write**: the container is the activated node, and no mutable
    borrow between its content and `n` is outside the current frame. Round m18: with the two facts
    the covers need from the step (`Env.OuterVmlWrite.covers`): `ρ` is frozen or hidden (a region
    of the stored type, hence of the outer root's BC view, `outer_frozen`: frozen in `Γ^Ω`, i.e.
    in `Γ.frozen ∪ frz`, `frz ⊆ hidden`), and no node on the spine has a hard initial lifetime.
    Round m173B: also `ρ ∈` the root's BC view itself (for the anchor carry). -/
theorem Env.ExitWrapVStep.toOuterVml {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hof : Env.OuterFrozen Γ Ω) (h : Env.ExitWrapVStep D Δ Γ Ω Ω')
    (hout : Ω'.outFrames ≠ Ω.outFrames) :
    ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u : Value) (e : PathElem)
      (c : Value) (P : PathElems) (n : Value) (ρ : Lifetime) (τ_N : BC.Ty) (Α : BC.LftSet),
      Env.OuterVmlWriteAt D Δ Γ Ω Ω' i x root out Q u e c P n ρ τ_N Α ∧
        ρ ∈ root.toBC.lifetimes ∧ (ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden) ∧
        (∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read c P' y →
          y.hardInitLfts = ∅) ∧ (∀ a ∈ n.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
        ∃ Α', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true τ_N := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, hvis, hrK, hwK, hs, hc, -,
    hP, hrc, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, -, -, ⟨hnc, hρτ, ⟨hsp, hsn⟩, hτf⟩, -, rfl⟩ :=
    h
  obtain ⟨-, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hge : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  have hmemO : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
    List.mem_of_getElem? ((Env.outFrames_getElem?_of_ge hge).trans hget)
  have hρB : ρ ∈ root.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrK hvis (Value.actStored_lifetimes hs hρτ)
  have hρF : ρ ∈ (Env.hctx Γ Ω).frozen := hof x root hmemO (Finset.mem_union_left _ hρB)
  have hρL : ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden := by
    rw [Env.hctx_frozen, Finset.mem_union] at hρF
    rcases hρF with hF | hF
    · exact .inl hF
    · exact .inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hF))
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  refine ⟨i, x, root, out, Q, u, .loan, c, P, n, ρ, τ_N, _, ⟨hge, hget, hrK, hctK, hc, hrc, hP,
    hwAll,
    hwK.toBC_congr hrK (Value.actStored_toBC hs c'),
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK']), hnwf, hρ, hkill, hforg, hτN, hτNal,
    fun R S ℓ β₀ β σ_0 σ w w' hPe hr hr' => ?_, rfl⟩, hρB, hρL, hsp, hsn hge, hτf⟩
  rcases (hnc R (.deref :: S) hPe (by simp) ℓ β₀ β σ_0 σ w hr).2 with hcur | htr
  · exact absurd (show Ω.OutsideCurFrame ⟨i, Q ++ .loan :: R⟩ from hge) hcur
  · have hw₂ : Write root ((Q ++ .loan :: R) ++ .deref :: S) (.virtualMutLoan ρ ρ n τ_N []) out := by
      rw [hPe] at hwAll
      simpa only [List.append_assoc, List.cons_append] using hwAll
    obtain ⟨w'', hw'', hro⟩ := Write.through_mutBorrow hw₂
      (hrK.append (Read.cons_iff.mpr ⟨c, hc, hr⟩))
    have he := Read.det hr' hro
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨-, -, -, -, -, rfl⟩ := he
    exact htr S w' hPe hw''

/-- Proof-only (round 58; round m18: the new VML node itself covers itself instead, so only the
    spine is asked): **the loan-spine nodes above the new VML node carry no tracked hard initial
    lifetime** at the depths whose frames contain the binding `i` (the spine premise of
    `Call.Env.RevealCarry.outerVml`). -/
def Env.VmlUntracked (L : Nat → Finset Lifetime) (Ω : Env) (i : Nat) (c : Value)
    (P : PathElems) : Prop :=
  ∀ (d : Nat), Call.Env.outOffset d Ω ≤ i → ∀ (P' S : PathElems) (y : Value),
    P = P' ++ S → S ≠ [] → Read c P' y → c.ForgetFreeAlong P' →
    ∀ a ∈ y.hardInitLfts, a ∉ L d

/-- **An outer VML write: the covers** (round m17): `outer_revealed_covered` at the target by
    `Env.OuterRevealedCovered.vmlSpine_wvo` (the walk tree of the spine, the VML a fresh endpoint
    with `ρ` frozen or hidden, no crossed hard initial lifetime), and `Env.VmlUntracked`
    (vacuous), given `ρ` frozen or hidden and the spine free of hard initial lifetimes
    (`hρL`, `hsp`; WRAP-V's step records them, round m18). The former residue WRAPV-COVERS (c),
    `ρ` untracked, is not needed: the new VML covers itself (`Env.OuterVmlWrite.reveal`). -/
theorem Env.OuterVmlWrite.covers {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {u : Value} {e : PathElem}
    {c : Value} {P : PathElems} {n : Value} {ρ : Lifetime} {τ_N : BC.Ty} {Α : BC.LftSet}
    (h : Env.OuterVmlWriteAt D Δ Γ Ω Ω' i x root out Q u e c P n ρ τ_N Α)
    (hρL : ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden)
    (hsp : ∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read c P' y →
      y.hardInitLfts = ∅)
    (hsn : ∀ a ∈ n.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ Ω' ∧
      ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Env.VmlUntracked (fun k => L k \ Φ k) Ω i c P := by
  obtain ⟨-, hget, hQ, hct, hc, hrc, hP, hwr, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  refine ⟨?_, fun L Φ _ d _ P' S y hPS hS hy _ a ha => ?_⟩
  swap
  · rw [hsp P' S y hPS hS hy] at ha
    exact absurd ha (Finset.notMem_empty a)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨u₀, u', hu₀, hwu₀, hwo⟩ := Write.split hwr
  obtain rfl := Read.det hu₀ hQ
  obtain ⟨c₀, c', hc₀, hwc', hwu⟩ := Write.split (π₀ := [e]) hwu₀
  obtain ⟨c₁, hc₁, hc₁r⟩ := Read.cons_iff.mp hc₀
  obtain rfl := Read.det hc₁r (.base rfl rfl)
  obtain rfl := Option.some.inj (hc₁.symm.trans hc)
  have hr : EnvRead Ω ⟨i, Q ++ e :: P⟩ n :=
    .base hl (hQ.append (Read.cons_iff.mpr ⟨_, hc, hrc⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) (Ω.update i out) :=
    .base hl hwr rfl
  have hh : (Ω.update i out).hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have ha : ∀ q, q ∈ (Ω.update i out).anchors ↔ q ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp only [Value.folds])
  exact Env.OuterRevealedCovered.vmlSpine_wvo hinv.outerRevealedCovered hwf hinv.hiddenWf hl hQ
    hct hc hP hrc hwc' (Write.append hQ hwu hwo) hρL
    (fun P' S y hPS hy _ a ha' => by
      by_cases hS : S = []
      · subst hS
        simp only [List.append_nil] at hPS
        subst hPS
        obtain rfl := Read.det hy hrc
        exact hsn a ha'
      · rw [hsp P' S y hPS hS hy] at ha'
        exact absurd ha' (Finset.notMem_empty a))
    hh (Env.hctx_congr (fun a => by rw [hh]) ha)

/-- **The caller covers across an outer VML write** (round 58): `Call.Env.RevealCarry.outerVml`
    at the container `u`, its content `c` weakly well formed (`sim_inv`); round m18: the new VML
    covers itself, its BC view `⌊ρ mut τ_N⌋` forgettable inside (Forgettable-MutableLoan) from
    `τ_N`'s forgettability (`hτf`), in the thawed context (`Env.hctx_le_thaw`). -/
theorem Env.OuterVmlWrite.reveal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) {L : Nat → Finset Lifetime}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {u : Value} {e : PathElem}
    {c : Value} {P : PathElems} {n : Value} {ρ : Lifetime} {τ_N : BC.Ty} {Α : BC.LftSet}
    (h : Env.OuterVmlWriteAt D Δ Γ Ω Ω' i x root out Q u e c P n ρ τ_N Α)
    (hU : Env.VmlUntracked L Ω i c P)
    (hτf : ∃ Α', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true τ_N) :
    Call.Env.RevealCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, hget, hQ, hct, hc, hrc, hP, hwr, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨Αc, hwc⟩ := (hwf.bindingsWf _ hmem).read
    (hQ.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)) hD
  obtain ⟨u₀, u', hu₀, hwu₀, hwo⟩ := Write.split hwr
  obtain rfl := Read.det hu₀ hQ
  obtain ⟨c₀, c', hc₀, hwc', hwu⟩ := Write.split (π₀ := [e]) hwu₀
  obtain ⟨c₁, hc₁, hc₁r⟩ := Read.cons_iff.mp hc₀
  obtain rfl := Read.det hc₁r (.base rfl rfl)
  obtain rfl := Option.some.inj (hc₁.symm.trans hc)
  have hr : EnvRead Ω ⟨i, Q ++ e :: P⟩ n :=
    .base hl (hQ.append (Read.cons_iff.mpr ⟨_, hc, hrc⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) (Ω.update i out) :=
    .base hl hwr rfl
  have hh : (Ω.update i out).hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have ha : ∀ q, q ∈ (Ω.update i out).anchors ↔ q ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp only [Value.folds])
  obtain ⟨Α', hfτ⟩ := hτf
  have hvf : ∃ (Α : BC.LftSet) (inside : Bool), BC.Forgettable D Δ.toBC (Env.hctx Γ.thaw Ω) Α
      inside (Value.virtualMutLoan ρ ρ n τ_N []).toBC :=
    ⟨Α', true, (BC.Forgettable.mutLoan (β := some ρ) (by simp [Value.toBC, latestFuture]) hfτ (.inl rfl)).mono
      (Env.hctx_le_thaw Γ Ω)⟩
  exact Call.Env.RevealCarry.outerVml hD (.base hl hQ) hct hc hwu (.base hl hwo rfl)
    (hwc.weak hD) hP hrc hwc' (Env.hctx_congr (fun a => by rw [hh]) ha) hvf hU

/-- **An outer VML write carries the caller kill-steps, given the covers** (round 57;
    `Call.Env.KillCarry.outerVml`): the write's crossing fact gives `Value.VmlCrossFacts`; round
    m173B: `ρ` in the root's BC view gives the anchor carry. -/
theorem Env.OuterVmlWrite.killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {L Φ : Nat → Finset Lifetime}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {u : Value} {e : PathElem}
    {c : Value} {P : PathElems} {n : Value} {ρ : Lifetime} {τ_N : BC.Ty} {Α : BC.LftSet}
    (hAt : Env.OuterVmlWriteAt D Δ Γ Ω Ω' i x root out Q u e c P n ρ τ_N Α)
    (hρB : ρ ∈ root.toBC.lifetimes)
    (hrev : Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω') :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, hget, hQ, hct, hc, hrc, -, hwr, hto, hin, -, -, -, -, -, -, hX, rfl⟩ := hAt
  refine Call.Env.KillCarry.outerVml (by simp [Env.lookup, hget]) hQ hct hc hrc hwr hin rfl ?_
    hrev hto hρB
  intro R S ℓ β₀ β σ_0 σ w w' hP hR hW
  have hw₂ : Write root ((Q ++ e :: R) ++ .deref :: S) (.virtualMutLoan ρ ρ n τ_N []) out := by
    rw [hP] at hwr
    simpa only [List.append_assoc, List.cons_append] using hwr
  obtain ⟨w'', hw'', hro⟩ := Write.through_mutBorrow hw₂
    (hQ.append (Read.cons_iff.mpr ⟨c, hc, hR⟩))
  obtain rfl := Write.det hW hw''
  exact hX R S ℓ β₀ β σ_0 σ w w' hP hR hro

/-- **An outer VML write: the outer-frame obligations** (R27.35 §2): `outer_revealed_covered`
    and `Env.VmlUntracked` are `Env.OuterVmlWrite.covers` (given `ρ` frozen or hidden and the
    spine free of hard initial lifetimes); the caller covers `Env.OuterVmlWrite.reveal` (given
    `τ_N` forgettable inside: the VML covers itself), the caller kill carry
    `Env.OuterVmlWrite.killCarry`. -/
theorem Env.OuterVmlWrite.carry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {u : Value} {e : PathElem}
    {c : Value} {P : PathElems} {n : Value} {ρ : Lifetime} {τ_N : BC.Ty} {Α : BC.LftSet}
    (hAt : Env.OuterVmlWriteAt D Δ Γ Ω Ω' i x root out Q u e c P n ρ τ_N Α)
    (hρB : ρ ∈ root.toBC.lifetimes) (hρL : ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden)
    (hsp : ∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read c P' y →
      y.hardInitLfts = ∅)
    (hsn : ∀ a ∈ n.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hτf : ∃ Α', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true τ_N) :
    Env.OuterRevealedCovered D Δ Γ Ω' ∧
      ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨horc, hU⟩ := Env.OuterVmlWrite.covers hinv hAt hρL hsp hsn
  exact ⟨horc, fun L Φ hL =>
    Env.OuterVmlWrite.killCarry hAt hρB (Env.OuterVmlWrite.reveal hinv hAt (hU L Φ hL) hτf)⟩

/-- **WRAP-V: the outer-frame obligations** (R27.35 §2): an outer WRAP-V is an outer VML write
    (`Env.ExitWrapVStep.toOuterVml`), whose frame transport is proved and whose other
    obligations are `Env.OuterVmlWrite.carry`, with the step's origin, path and forgettability
    facts (round m18). -/
theorem Env.ExitWrapVStep.carry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hout : Ω'.outFrames ≠ Ω.outFrames) :
    Env.OuterRevealedCovered D Δ Γ Ω' ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hof : Env.OuterFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  obtain ⟨i, x, root, out, Q, u, e, c, P, n, ρ, τ_N, Α, hAt, hρB, hρL, hsp, hsn, hτf⟩ :=
    h.toOuterVml hof hout
  obtain ⟨horc, hkc⟩ := Env.OuterVmlWrite.carry hinv hAt hρB hρL hsp hsn hτf
  exact ⟨horc, Env.OuterVmlWrite.frameTransport ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAt⟩,
    hkc⟩

/-- **WRAP-V keeps `sim_inv` with pins pending and the End-exit carries** (R27.35 §2): the
    Reorg-Subtype step and the FKS-free core (`Env.ExitWrapVStep.reorg`,
    `Env.RetargetFacts.updateAny`; `outer_revealed_covered` by the unchanged outer frames), the pin
    premises (`Env.EndPinPremises.containerWrite`: nothing below an activated node is visible),
    the variable payloads (those below the VML are those of `n`), the kit
    (`Env.ExitKitRest.vmlWrite`), `Env.ArlDeadRegionProtOn` (`of_write`), P3
    (`Env.TrackedUncrossable.envWrite_insert`: the VML has the single child `n`) and, in the
    current frame, the frames and `KillCarry` (`of_outFrames_eq`). The outer-frame obligations
    are `Env.ExitWrapVStep.carry`. -/
theorem Env.ExitWrapVStep.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hres₂ := fun ho => h.carry hinv ho
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, hvis, hrK, hwK, hs, hc, -,
    hP, hrc, hwP, -, -, -, -, -, -, -, -, ⟨hnc, hρτ, -, -⟩, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.actStored_toBC hs c')
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  have hew : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) (Ω.update i out) :=
    .base hl hwAll rfl
  have hEr : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [ha]
  -- the outer frames
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases ho : (Ω.update i out).outFrames = Ω.outFrames
    · exact hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => by rwa [ho] at hp)
        (fun a => by rw [hh]) hK
    · exact (hres₂ ho).1
  have hft : Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
    by_cases ho : (Ω.update i out).outFrames = Ω.outFrames
    · exact Call.FrameTransport.of_outFrames_eq ho
    · exact (hres₂ ho).2.1
  have hresK : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hanch : root.AnchStep_m155I out :=
    Value.AnchStep_m155I.leaf_m158I hrAll hwAll
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he)
      (fun _ hG => hG (Finset.mem_union_left _ (by
        rw [hto']
        exact Read.toBC_lifetimes_subset hrK hvis (Value.actStored_lifetimes hs hρτ))))
  have hcore := (Env.RetargetFacts.updateAny hhw hget hb hh hto' hin' hresK horc
    fun _ => hanch).simInvariantCore hinv.toCore
  have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
    cases u with
    | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
    | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr | ifThenElse =>
      simp [Value.actStored] at hs
  have hvar : PathElem.var ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, by simp, hPf.var_not_mem⟩
  -- FKS v2 across the VML insertion (`Env.FrozenKillStepsHeld2.vmlWrite`)
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: P⟩ := by
    rintro ⟨x', v, hv, hvis⟩
    rw [hget] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    change root.VisibleAlong (Q ++ .loan :: P) at hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp ((Read.visibleAlong_append hrK _).mp hvis).2
    cases u with
    | activatedResBorrow => simp [Value.visibleChildAt] at hd
    | activatedResLoan => simp [Value.visibleChildAt] at hd
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs
  have hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime)
      (α' : Option Lifetime) (τ0 τp : BC.Ty) (w w' : Value),
      EnvRead Ω q (.mutBorrow ℓ' α₀' α' τ0 τp w) →
      (⟨i, Q ++ .loan :: P⟩ : Path) = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (.virtualMutLoan ρ ρ n τ_N []) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀' ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τp)) := by
    intro q P₂ ℓ' α₀' α' τ0 τp w w' hxq hq hww
    have hqpos : q.pos = i := (congrArg Path.pos hq).symm
    have hqproj : Q ++ .loan :: P = q.projs ++ PathElem.deref :: P₂ := by
      have h₁ := congrArg Path.projs hq
      simpa only [Path.append_projs] using h₁
    have hrq : Read root q.projs (.mutBorrow ℓ' α₀' α' τ0 τp w) := by
      cases hxq with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    rcases List.append_eq_append_iff.mp hqproj with ⟨a', hQa, hPa⟩ | ⟨c₀, hqc, hPc⟩
    · -- the borrow lies at or below `u` (inside the content, strictly above `n`): a current-frame
      -- non-subject (the step's crossing field)
      cases a' with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, reduceCtorEq, false_and] at hPa
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hPa
          obtain ⟨rfl, hPP⟩ := hPa
          rw [hQa] at hrq
          obtain ⟨m, hm, hmu⟩ := hrq.split
          cases Read.det hm hrK
          obtain ⟨d, hd, hdP⟩ := Read.cons_iff.mp hmu
          rw [hc] at hd
          cases hd
          have hqe : q = ⟨i, Q ++ .loan :: P₁⟩ := by
            obtain ⟨qp, qP⟩ := q
            simp only at hqpos hQa
            subst hqpos hQa
            rfl
          subst hqe
          obtain ⟨h₁, h₂⟩ := hnc P₁ (.deref :: P₂) hPP (by simp) _ _ _ _ _ _ hdP
          exact .inr ⟨h₁, h₂.imp_right fun hx => hx P₂ w' hPP hww⟩
    · -- the borrow lies above `u`: the write passes through the content container `u`
      cases c₀ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, reduceCtorEq, false_and] at hPc
      | cons e a'' =>
          simp only [List.cons_append, List.cons.injEq] at hPc
          obtain ⟨rfl, rfl⟩ := hPc
          rw [hqc] at hrK
          obtain ⟨m, hm, hmu⟩ := hrK.split
          cases Read.det hm hrq
          obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hmu
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact .inl (Write.toBC_through_deep hww hdu hctK)
  have hres₁ := hinv.frozenKillSteps2.real.vmlWrite hEr hew hh ha hnvπ hcross
  refine ⟨hr, hcore.toPending hres₁.1.v1 (.ofReal hres₁),
    hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha,
    Env.toBC_update_of_toBC hl hto', hft, hh, ha, fun {ρ' name w} hx => ?_,
    fun hk => (Env.ExitKitRest.vmlWrite ⟨hk.pmbAnchorsHidden, hk.phiFoldExists⟩ hEr hew).toExitKit,
    fun S hS => hS.of_write hEr hew
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by cases he)
      hK hh hP', fun L Φ hL => ?_, fun L Φ hP3 => ?_⟩
  · rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
    · exact ⟨_, hx₀⟩
    · obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hn (fun _ _ _ _ _ he => by cases he)
      exact ⟨⟨i, (Q ++ .loan :: P) ++ R⟩, .base hl (hrAll.append hR)⟩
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
  · by_cases ho : (Ω.update i out).outFrames = Ω.outFrames
    · exact Call.Env.KillCarry.of_outFrames_eq ho (fun a h => by rwa [hh] at h)
        (fun p hp => by rwa [ha])
    · exact (hres₂ ho).2.2 L Φ hL
  · exact Env.TrackedUncrossable.envWrite_insert hP3 hEr hew rfl
      (fun e d hd => by
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            exact ⟨rfl, hd.symm⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd)
      (fun e _ h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim)
      (fun e _ h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim)
      (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)

end BorrowCheck.LLBCA

end
