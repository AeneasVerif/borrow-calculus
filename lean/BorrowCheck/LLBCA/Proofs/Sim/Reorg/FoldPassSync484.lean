module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481

/-!
# SYNC / SYNC-A of a stale activated node, then the pass's activated chain walk (round m484A)

`reports/bc3-wA-m484.md`, item (2). The pass's activated chain walk at any activated node
(`fold_pass_actChainShapeG_m481A`, round m481A) asks NORM-goodness at the lowest activated node
`u` of the subject's path: its index `NormIdxOK`, its stored type `mut_loan β τ_f`'s lifetimes not
`NormBad`. Where the stored future `τ_f` is stale, its re-choice is

* **SYNC-F** — a rewrite of the activated reserved loan's future in a FOLD field, the node at ANY
  loan spine of the field (`Env.PassSyncFAt_m484A`). It is a leaf rewrite keeping the children
  (`Env.LeafStepAtDepthF`, `Env.passSyncF_leaf_m484A`), so a current-frame pass step by
  `fold_pass_leaf`; the End exit's SYNC (cascade kind 4, `Env.ActSyncData_m335A`) asks a
  STRUCTURAL path from the fold, a restriction its cascade consumers need and the pass does not;
* **SYNC-A** — the same rewrite in an activated container's content (`Env.ActLowerAStep_m424A`,
  `fold_pass_syncA_m435A`).

`fold_pass_syncShapeG_m484A`: after the re-choice, the walk runs at the re-chosen node. What it
does not produce is the re-choice's DATA (an admissible future at the node's LLBCα index): BC
supplies the stored typing at the descent's index, the descent-index gap of m476A / m477A /
m482I.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m484A): **SYNC-F's data** at the activated reserved loan
    `ARL(a, τ_p, τ_c, β, τ_f, c)` read at `Q = Q₀ ++ field k :: P` (a loan spine `P` of the field `k`
    of the folded value at the folded spine `Q₀`): the new future `τ'_f` — the header raise
    `res(a, τ_p, τ_c, β, τ_f) ≤ res(a, τ_p, τ_c, β, τ'_f)` at the node's index, well formed and valid,
    the content re-checking `c ≤ mut_loan β τ'_f` there — and the re-check of the new field. -/
def Env.PassSyncFAt_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (c : Value) : Prop :=
  ∃ (Q₀ P : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length),
    Q = Q₀ ++ .field k :: P ∧ root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β τ'_f) ∧
    BC.Ty.WellFormed D Δ.toBC (.resLoan a τ_p τ_c β τ'_f) ∧
    τ'_f.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      c.toBC (.mutLoan β τ'_f) ∧
    ∀ f' : Value, Write vs[k] P (.activatedResLoan a τ_p τ_c β τ'_f c) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **SYNC-F is a leaf rewrite at depth** (`Env.LeafStepAtDepthF`, current frame): Subtype-
    ActivatedReservedLoan with the content kept, the children kept, nothing else changed. -/
theorem Env.passSyncF_leaf_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    {Q : PathElems} {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime}
    {τ_f τ'_f : BC.Ty} {c : Value} (h : Env.PassSyncFAt_m484A D Δ Γ Ω root Q a τ_p τ_c β τ_f τ'_f c) :
    ∃ out, Write root Q (.activatedResLoan a τ_p τ_c β τ'_f c) out ∧
      Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, P, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, rfl, hQs, hrK, hP, hrN, hsubH, hwfT, hvalF,
    hsubC, hre⟩ := h
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  obtain ⟨hdead, -, hwfc, -⟩ := hwfu
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.activatedResLoan a τ_p τ_c β τ'_f c)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  refine ⟨out, Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK, x, root, out, Q₀, T, n, αs,
    θ₀, τs, vs, ηs, ζ, φ, k, hk, P, _, _, f', hget, hQs, hrK, hwK, hwfK, hP, hrN, hwP,
    fun Λ => .activatedResLoan rfl rfl hsubH hdead (.refl rfl) hsubC,
    ⟨hdead, hwfT, hwfc, hsubC⟩, fun hv => ?_,
    Value.childAt_arlFuture_m424A a τ_p τ_c β τ_f τ'_f c, (fun _ _ _ _ _ _ he => by cases he),
    (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
    (by simp [Value.openMbCount]), ⟨id, id⟩,
    (fun r hr => by simpa [Value.resFalseLoans] using hr), fun hle => absurd hcur (by omega),
    fun hle => absurd hcur (by omega), hre f' hwP, (fun _ _ _ _ _ _ _ _ he => by cases he), rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hv
  exact ⟨h1, h2, h3, h4, h5, hvalF⟩

/-- Proof-only (round m484A): **a SYNC / SYNC-A re-choice making the subject's activated node
    NORM-good** — the subject (view `a`) at `Q ++ loan :: (S ++ T)` below the activated reserved loan
    `ARL(a', τ_p, τ_c, β, τ_f, c)` read at `Q` (`S` a loan-spine chain of `c`, as in
    `Env.PassActShapeG_m481A`), the node's index `NormIdxOK`, and a new future `τ'_f` with
    `mut_loan β τ'_f`'s lifetimes not `NormBad`, installed by SYNC-F (`Env.PassSyncFAt_m484A`, the
    node in a fold field) or by SYNC-A (`Env.ActLowerAStep_m424A` writing the node in an activated
    container's content).
    Round m565B (`reports/bc3-wB-m565.md`, X12-DR / PA5): the `NormIdxOK` clause on the node's index is
    dropped; the walk tries Dead-Right before HID-BELOW-VIEW at its NORM leaf and records the
    stale-index states it cannot dispatch as (L5) / (L6P) of `Env.PassChainLeftLSA_m481A`. -/
def Env.PassSyncShapeG_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) (a : Lifetime) : Prop :=
  ∃ (Q S T : PathElems) (a' : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (c : Value) (m : Nat),
    π.projs = Q ++ .loan :: (S ++ T) ∧ Read root Q (.activatedResLoan a' τ_p τ_c β τ_f c) ∧
    Env.ExitChainLSN_m468A m c S ∧
    (∀ y ∈ (BC.Ty.mutLoan β τ'_f).lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) ∧
    (Env.PassSyncFAt_m484A D Δ Γ₀ Ω root Q a' τ_p τ_c β τ_f τ'_f c ∨
      ∃ out, Write root Q (.activatedResLoan a' τ_p τ_c β τ'_f c) out ∧
        Env.ActLowerAStep_m424A D Δ Γ₀ π.pos Ω (Ω.update π.pos out))

/-- **A count-keeping re-choice of the subject's activated node, then the pass's activated chain
    walk** (round m484A, the common part of items (2)): the node `u` read at `Q` above the subject
    is rewritten into `u'` (same children, blocking no more pins, stored type `τ'_s` NORM-good) by a
    pass step keeping both counts; the subject's read, pin path and pinnability are kept, the
    node's index is unchanged, so `Env.PassActShapeG_m481A` holds at `u'` and
    `fold_pass_actChainShapeG_m481A` runs; its outcomes are composed with the re-choice.
    Round m565B: the index premise is dropped (`Env.PassActShapeG_m481A` no longer asks it). -/
theorem fold_pass_reChoiceWalk_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q S T : PathElems} {u u' c out : Value} {τ'_s : BC.Ty} {m : Nat}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ T)) (hrQ : Read root Q u) (hwQ : Write root Q u' out)
    (hchN : ∀ e, u'.childAt e = u.childAt e) (hc : u'.childAt .loan = some c)
    (hs' : u'.actStored = some τ'_s)
    (hpb : ∀ H : Lifetime → Prop, u'.PinBlocks H → u.PinBlocks H)
    (hch : Env.ExitChainLSN_m468A m c S)
    (hτok : ∀ y ∈ τ'_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hstep₁ : Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out))
    (hrl₁ : (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount)
    (hmb₁ : (Ω.update π_b.pos out).openMbCount = Ω.openMbCount)
    (harl₁ : (Ω.update π_b.pos out).arlCount_m282B = Ω.arlCount_m282B)
    (hfc₁ : (Ω.update π_b.pos out).foldCount_m533B ≤ Ω.foldCount_m533B) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧
      Ω_n.rlTrueCount = Ω.rlTrueCount ∧ (Ω_n.openMbCount < Ω.openMbCount ∨
        (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w', EnvRead Ω_n π_b
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
    (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
      Env.PassChainLeftLSA_m481A D Δ Γ₀ Ω₁ root₁ π_b) ∨
    ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      Env.PassActFoldCont_m481A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := by
  set i := π_b.pos
  have hhid₁ := hstep₁.2.2.2.2.1
  have hanc₁ := hstep₁.2.2.2.2.2.1
  obtain ⟨hΘ₁, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ hanc₁
  have hcur₁ : i < (Ω.update i out).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hget₁ : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hπ] at hrr ⊢
    exact Write.read_below_foldPass hrQ hwQ hchN (by simp) hrr
  have hpin₁ : (Ω.update i out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hπ] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrQ hwQ hchN (hpb _) hpa₀'
    intro P₁ e P₂ y hs'' hy hb
    refine h P₁ e P₂ y hs'' hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hsh₁ : Env.PassActShapeG_m481A Γ₀ (Ω.update i out) out π_b a := by
    refine ⟨Q, S, T, u', c, τ'_s, m, hπ, hwQ.readback, hs', hc, hch, ?_⟩
    rw [hΘ₁]
    exact hτok
  rcases fold_pass_actChainShapeG_m481A (A := A) hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hpin₁
      hcur₁ hsh₁ with ⟨Ω_n, hstep₂, hrl₂, hprog⟩ |
        ⟨Ω₂, root₂, hstep₂, hget₂, hcur₂, hk₂, hleft⟩ | ⟨Ω₂, hstep₂, hcont⟩
  · refine .inl ⟨Ω_n, hstep₁.trans hstep₂, by rw [hrl₂, hrl₁], ?_⟩
    rw [hmb₁] at hprog
    exact hprog
  · exact .inr (.inl ⟨Ω₂, root₂, hstep₁.trans hstep₂, hget₂, hcur₂,
      Env.PassKeep4_m574B.trans ⟨hrl₁, hmb₁, harl₁, hfc₁⟩ hk₂, hleft⟩)
  · obtain ⟨hrl₂, hmb₂, harl₂, hfc₂, hrest⟩ := hcont
    exact .inr (.inr ⟨Ω₂, hstep₁.trans hstep₂, hrl₂.trans hrl₁, hmb₂.trans hmb₁,
      harl₂.trans harl₁, hfc₂.trans hfc₁, hrest⟩)

/-- **A SYNC / SYNC-A re-choice of the subject's activated reserved loan, then the pass's activated
    chain walk** (round m484A, item (2)): the re-choice is a pass step keeping both counts
    (`fold_pass_leaf` with `Env.passSyncF_leaf_m484A`, or `fold_pass_syncA_m435A`), the node keeps
    its children and blocks no pin; `fold_pass_reChoiceWalk_m484A`. -/
theorem fold_pass_syncShapeG_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.PassSyncShapeG_m484A D Δ Γ₀ Ω root π_b a) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧
      Ω_n.rlTrueCount = Ω.rlTrueCount ∧ (Ω_n.openMbCount < Ω.openMbCount ∨
        (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w', EnvRead Ω_n π_b
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
    (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
      Env.PassChainLeftLSA_m481A D Δ Γ₀ Ω₁ root₁ π_b) ∨
    ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      Env.PassActFoldCont_m481A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := by
  obtain ⟨Q, S, T, a', τ_p₁, τ_c, β, τ_f, τ'_f, c, m, hπ, hrQ, hch, hτok, hsync⟩ := hsh
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  set i := π_b.pos
  obtain ⟨out, hwQ, hstep₁, hrl₁, hmb₁⟩ : ∃ out,
      Write root Q (.activatedResLoan a' τ_p₁ τ_c β τ'_f c) out ∧
      Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update i out) ∧
      (Ω.update i out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update i out).openMbCount = Ω.openMbCount := by
    rcases hsync with hF | ⟨out, hwQ, hA⟩
    · obtain ⟨out, hwQ, hleaf⟩ := Env.passSyncF_leaf_m484A hwf hget hcur hF
      obtain ⟨hstep, hmb⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hcur
      refine ⟨out, hwQ, hstep, ?_, hmb⟩
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      have h₁ := Write.rlTrueCount_add hwQ hrQ
      simp only [Value.rlTrueCount] at h₁
      have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
        (.base hl (Write.base rfl rfl) rfl)
      change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
        at henv
      omega
    · obtain ⟨hstep, hrl, hmb⟩ := fold_pass_syncA_m435A hinv hdvp hA
      exact ⟨out, hwQ, hstep, hrl, hmb⟩
  /- round m574B: the re-choice keeps the activated reserved loans and the folds -/
  obtain ⟨harl₁, hfc₁⟩ := Env.nodeWrite_arlFold_m574B hget hrQ hwQ rfl (le_of_eq rfl)
  exact fold_pass_reChoiceWalk_m484A hget hrr hpa hpin hcur hπ hrQ hwQ
    (Value.childAt_arlFuture_m424A a' τ_p₁ τ_c β τ_f τ'_f c) rfl rfl
    (fun _ hb => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb) hch hτok
    hstep₁ hrl₁ hmb₁ harl₁ hfc₁

/-! ### SYNC-F of an activated reserved BORROW -/

/-- Proof-only (round m484A): **SYNC-F's data at an activated reserved borrow**
    `ARB(a, τ_p, β, τ_f, v)` read at `Q = Q₀ ++ field k :: P` in a fold field: the new future `τ'_f`
    (`res_borrow(a, τ_p, β, τ_f) ≤ res_borrow(a, τ_p, β, τ'_f)` at the node's index, well formed,
    valid, the content re-checking `v ≤ &β mut (τ'_f | τ_p)` there) and the new field's re-check
    (LLBCα Subtype-ActivatedReservedBorrow with the content kept). -/
def Env.PassSyncFBAt_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (v : Value) : Prop :=
  ∃ (Q₀ P : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length),
    Q = Q₀ ++ .field k :: P ∧ root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.activatedResBorrow a τ_p β τ_f v) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p β τ'_f) ∧
    BC.Ty.WellFormed D Δ.toBC (.resBorrow a τ_p β τ'_f) ∧
    τ'_f.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      v.toBC (.mutBorrow β τ'_f τ_p) ∧
    ∀ f' : Value, Write vs[k] P (.activatedResBorrow a τ_p β τ'_f v) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- The future re-choice of an activated reserved borrow keeps its children. -/
theorem Value.childAt_arbFuture_m484A (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (v : Value) (e : PathElem) :
    (Value.activatedResBorrow a τ_p β τ'_f v).childAt e =
      (Value.activatedResBorrow a τ_p β τ_f v).childAt e := by
  cases e with
  | loan | var | deref | cycle | bot | field | ifThenElse => rfl

/-- **SYNC-F at an activated reserved borrow is a leaf rewrite at depth** (`Env.LeafStepAtDepthF`,
    current frame). -/
theorem Env.passSyncFB_leaf_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    {Q : PathElems} {a : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime}
    {τ_f τ'_f : BC.Ty} {v : Value} (h : Env.PassSyncFBAt_m484A D Δ Γ Ω root Q a τ_p β τ_f τ'_f v) :
    ∃ out, Write root Q (.activatedResBorrow a τ_p β τ'_f v) out ∧
      Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, P, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, rfl, hQs, hrK, hP, hrN, hsubH, hwfT, hvalF,
    hsubC, hre⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  obtain ⟨-, hwfc, -⟩ := hwfu
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.activatedResBorrow a τ_p β τ'_f v)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  refine ⟨out, Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK, x, root, out, Q₀, T, n, αs,
    θ₀, τs, vs, ηs, ζ, φ, k, hk, P, _, _, f', hget, hQs, hrK, hwK, hwfK, hP, hrN, hwP,
    fun Λ => .activatedResBorrow rfl rfl hsubH (.refl rfl) hsubC,
    ⟨hwfT, hwfc, hsubC⟩, fun hv => ?_,
    Value.childAt_arbFuture_m484A a τ_p β τ_f τ'_f v, (fun _ _ _ _ _ _ he => by cases he),
    (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
    (by simp [Value.openMbCount]), ⟨id, id⟩,
    (fun r hr => by simpa [Value.resFalseLoans] using hr), fun hle => absurd hcur (by omega),
    fun hle => absurd hcur (by omega), hre f' hwP, (fun _ _ _ _ _ _ _ _ he => by cases he), rfl⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hv
  exact ⟨h1, h2, h3, h4, hvalF⟩

/-- Proof-only (round m484A): **a SYNC-F re-choice making the subject's activated reserved BORROW
    NORM-good** (the twin of `Env.PassSyncShapeG_m484A`; no SYNC-A exists for a reserved borrow):
    the subject at `Q ++ loan :: (S ++ T)` below `ARB(a', τ_p, β, τ_f, v)` read at `Q` in a fold
    field, `S` a loan-spine chain of `v`, the node's index `NormIdxOK`, a new future `τ'_f` with
    `&β mut (τ'_f | τ_p)` NORM-good.
    Round m565B (`reports/bc3-wB-m565.md`, X12-DR / PA5): the `NormIdxOK` clause on the node's index is
    dropped; the walk tries Dead-Right before HID-BELOW-VIEW at its NORM leaf and records the
    stale-index states it cannot dispatch as (L5) / (L6P) of `Env.PassChainLeftLSA_m481A`. -/
def Env.PassSyncShapeGB_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) (a : Lifetime) : Prop :=
  ∃ (Q S T : PathElems) (a' : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (v : Value) (m : Nat),
    π.projs = Q ++ .loan :: (S ++ T) ∧ Read root Q (.activatedResBorrow a' τ_p β τ_f v) ∧
    Env.ExitChainLSN_m468A m v S ∧
    (∀ y ∈ (BC.Ty.mutBorrow β τ'_f τ_p).lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) ∧
    Env.PassSyncFBAt_m484A D Δ Γ₀ Ω root Q a' τ_p β τ_f τ'_f v

/-- **SYNC-F of the subject's activated reserved borrow, then the activated chain walk** (round
    m484A, item (2); `fold_pass_reChoiceWalk_m484A`). -/
theorem fold_pass_syncShapeGB_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.PassSyncShapeGB_m484A D Δ Γ₀ Ω root π_b a) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧
      Ω_n.rlTrueCount = Ω.rlTrueCount ∧ (Ω_n.openMbCount < Ω.openMbCount ∨
        (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w', EnvRead Ω_n π_b
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
    (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
      Env.PassChainLeftLSA_m481A D Δ Γ₀ Ω₁ root₁ π_b) ∨
    ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      Env.PassActFoldCont_m481A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := by
  obtain ⟨Q, S, T, a', τ_p₁, β, τ_f, τ'_f, v, m, hπ, hrQ, hch, hτok, hF⟩ := hsh
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  set i := π_b.pos
  obtain ⟨out, hwQ, hleaf⟩ := Env.passSyncFB_leaf_m484A hwf hget hcur hF
  obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hcur
  have hrl₁ : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have h₁ := Write.rlTrueCount_add hwQ hrQ
    simp only [Value.rlTrueCount] at h₁
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
      at henv
    omega
  /- round m574B: the re-choice keeps the activated reserved loans and the folds -/
  obtain ⟨harl₁, hfc₁⟩ := Env.nodeWrite_arlFold_m574B hget hrQ hwQ rfl (le_of_eq rfl)
  exact fold_pass_reChoiceWalk_m484A hget hrr hpa hpin hcur hπ hrQ hwQ
    (Value.childAt_arbFuture_m484A a' τ_p₁ β τ_f τ'_f v) rfl rfl
    (fun _ hb => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb) hch hτok
    hstep₁ hrl₁ hmb₁ harl₁ hfc₁

end BorrowCheck.LLBCA

end
