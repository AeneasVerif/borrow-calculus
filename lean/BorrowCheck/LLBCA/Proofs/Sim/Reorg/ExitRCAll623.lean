module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExitRCRealize613
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkRC614
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchStepF

/-!
# RC-ALL-X: the post-walk run of RC-W at the End exit (round m623B)

`reports/bc3-wB-m623.md`; design `reports/bc3-wI-m622.md` (round R1 "RC-ALL-X", checkpoints 1–3, 8).
The exit's RC-X outcome (`Env.ExitRCOut_m613B`) is produced from m615A's CONTROLLED run
(`Cleanup/WalkRC614.lean`: every opaque node realized top-down, the content exact and saturated)
instead of from one uncontrolled realization (`Env.exitRCCand_of_gates_m613B`, whose gates are asked
of EVERY realization). Here:

* m622I's kernel-checked scratch lemmas, ported (`Tests/M622I{Anch,FoldField,RcwExit}Scratch.lean`):
  the anchor-form gate at an invisible container of either kind (`M622I.anchMBP_write_invis`,
  `M622I.anch_of_invisible`), at a fold-field container (`M622I.anch_fold`), the new field's
  well-formedness (`M622I.foldField_wf`), the run's head at every exit violator of an `E` root
  (`M614I.rcw_view_m622`, `M622I.rcwExit_E`). The fold field's dead-goodness is DC-E's
  `Env.foldField_deadGood_m621B` (same statement as m622I's `foldField_deadGood`).

Proof-only; no rule or invariant changed. Placed ABOVE `ExitLive` (it imports the run): the
residues cannot call it until the run moves below `ExitLive` (see the report).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Part 1 — free of `ExitLive` definitions (round m627B, RC-SPLIT)

Everything up to Part 2 reads no `ExitLive` definition: it is above `ExitLive` only through
`Cleanup/WalkRC614.lean`, whose import of `FoldPassRC606` is the last edge (see
`reports/bc3-wB-m627.md`). Once `WalkRC614` imports `FoldPassRCCore627` instead, Part 1 moves
verbatim to a module below `ExitLive`. -/

namespace M622I

/-! ## The fold-field container (m622I cp. 2, `Tests/M622IFoldFieldScratch.lean`) -/

/-- **The new field of a well-formed folded container is well formed** at the container's index. -/
theorem foldField_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {c' : Value}
    (hk : k < vs.length)
    (hwf : (Value.adt T n false hdr τs (vs.set k c') ηs ζ φ).WellFormed D Δ Θ Α ad) :
    c'.WellFormed D Δ Θ Α ad := by
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwf
  have hk2 : k < (vs.set k c').length := by simpa using hk
  have h := Values.WellFormed.get hvs k hk2
  simpa using h

end M622I

namespace M614I

open Classical

variable {D : BC.DeclCtx}

/-! ### Named projections of `Carry0` / `MbChain` (round m627B)

`Carry0` and `MbChain` (`Cleanup/WalkRC614.lean`) are conjunctions that grow with each round; the
readers below go through these accessors, so a new conjunct is absorbed here only. -/

theorem Carry0.hidden_m627B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Carry0 D Δ Γ Ω Ω') : Ω'.hidden = Ω.hidden := by
  obtain ⟨-, -, -, h, -⟩ := h
  exact h

theorem Carry0.anchors_m627B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Carry0 D Δ Γ Ω Ω') : Ω'.anchors = Ω.anchors := by
  obtain ⟨-, -, -, -, h, -⟩ := h
  exact h

theorem Carry0.pmb_m627B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Carry0 D Δ Γ Ω Ω') (hpmb : Env.PmbAnchorsHidden Γ Ω) : Env.PmbAnchorsHidden Γ Ω' := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := h
  exact h hpmb

theorem MbChain.origin_m627B {v v' : Value} (h : MbChain v v') (H : Lifetime → Prop) :
    v.MbOrigin H v' ∧ v.PinOriginW H v' := by
  obtain ⟨h, -⟩ := h
  exact h H

theorem MbChain.pmbExact_m627B {v v' : Value} (h : MbChain v v') : v.PmbExactOrigins v' := by
  obtain ⟨-, h, -⟩ := h
  exact h

theorem MbChain.cyclic_m627B {v v' : Value} (h : MbChain v v') {Q : PathElems} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hr : Read v' Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (Q₀ : PathElems) (β : Option Lifetime) (σ_p_0 σ_p σ_c_0 σ_c : BC.Ty),
      Read v Q₀ (.cyclicMutBorrow ℓ Α_c β σ_p_0 σ_p σ_c_0 σ_c v_c) := by
  obtain ⟨-, -, h, -⟩ := h
  exact h hr

/-- (m622I cp. 8) m615A's `M614I.rcw_at_trigger` with its premise `hnt` (no full form of `M`, used
    only to derive that `M`'s view is hidden) replaced by the view's hiddenness itself. -/
theorem rcw_view_m622 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w)
    (ha_hid : a ∈ Ω.hidden)
    {Q₀ R₀ : PathElems} {n : Value} (hW : π.projs = Q₀ ++ R₀) (hvQ₀ : root.VisibleAlong Q₀)
    (hrn : Read root Q₀ n) (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    ∃ (Q : PathElems) (e : PathElem) (P : PathElems) (X c : Value), π.projs = Q ++ e :: P ∧
      Read root Q X ∧ X.pinChildAt e = some c ∧ X.visibleChildAt e = none ∧ Read c P
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      ∃ out c' κ, Write root (Q ++ [e]) c' out ∧ Comp D X e κ ∧ c'.toBC = κ ∧ Sat D c' ∧
        Env.PostWalkCarry D Δ Γ Ω (Ω.update π.pos out) ∧
        Env.PmbAnchorsHidden Γ (Ω.update π.pos out) ∧ Carry0 D Δ Γ Ω (Ω.update π.pos out) ∧
        MbChain root out ∧
        ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
          (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
          β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) →
          ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨π.pos, Q ++ e :: S⟩ β₀ →
          HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ_p := by
  obtain ⟨hcurN, hget, hr, hpa, -, hαh, hαp⟩ := hs
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcurN
    omega
  have hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hαh, hαp⟩
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  /- the subject's BC view is dead-good (the cover pushed down its pin path) -/
  have hpaW : root.PinAlong (Q₀ ++ R₀) := hW ▸ hpa
  have hrW : Read root (Q₀ ++ R₀) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := hW ▸ hr
  have hgM : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC := by
    obtain ⟨m, hm, hmr⟩ := Read.split hrW
    cases Read.det hm hrn
    obtain ⟨Α₂, hwfn⟩ := (hwf.bindingsWf _ hmem).read hrn hD
    exact Value.deadGood_pinAlong_m256A hD (Value.PinAlong.append_left hpaW hrn) hmr hwfn
      (Read.anchorsHidden hrn (Value.PinAlong.prefix hpaW).bot_not_mem
        (hinv.hiddenWf.2.2.2 _ _ hmem))
      (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
        (.inr ((EnvRead.base (π := ⟨π.pos, Q₀⟩) hl hrn).hidden_subset η hη))) hdg
  obtain ⟨Α₁, hwfM⟩ := (hwf.bindingsWf _ hmem).read hr hD
  rcases RC608.frontier hr hpa with hvis | ⟨P₁, e, P₂, F, d, hP, hv₁, hrF, hpF, hnF, hrd, -⟩
  · /- BC-visible: its view is named by the root's BC view, which names no hidden lifetime -/
    exfalso
    have hm := Read.toBC_lifetimes_subset hr hvis (view_mem_toBC (ℓ := ℓ) (α₀ := α₀) (y := a)
      (τ_p_0 := τ_p_0) (τ_p := τ_p) (w := w))
    have : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha_hid, hm⟩
    rw [hinv.hiddenWf.2.2.1 x root hmem] at this
    simp at this
  · /- the G_vis node lies at a prefix of the first opaque node -/
    have hpre : ∃ R₀', P₁ = Q₀ ++ R₀' := by
      rcases List.append_eq_append_iff.mp (hW.symm.trans hP) with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · exact ⟨a', h1⟩
      · cases c' with
        | nil => exact ⟨[], by simpa using h1.symm⟩
        | cons e' c'' =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨he, -⟩ := h2
            rw [h1, ← he] at hvQ₀
            have hvis' := (Read.visibleAlong_append hrF (e :: c'')).mp hvQ₀
            obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp hvis'.2
            rw [hnF] at hd'
            cases hd'
    obtain ⟨R₀', hR₀'⟩ := hpre
    have hpaQ : root.PinAlong (P₁ ++ [e]) := by
      rw [hP] at hpa
      exact Value.PinAlong.prefix (B := P₂) (by simpa using hpa)
    obtain ⟨out, c', κ, hw, hcomp, hto, hsat, hcarry, hpmb', h0, hmc⟩ :=
      rcw_step hinv hfks hpmb hget hcur hrF hv₁ hpF hnF hpaQ hR₀' hrn hdg
    refine ⟨P₁, e, P₂, F, d, hP, hrF, hpF, hnF, hrd, out, c', κ, hw, hcomp, hto, hsat, hcarry, hpmb',
      h0, hmc, fun S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex => ?_⟩
    exact subj_end hinv hget hrF hv₁ hpF hcomp hpaQ hw hto hsat h0 hR₀' hrn hdg hpin hrS hβ hex

end M614I

namespace RCA623

open M614I

variable {D : BC.DeclCtx}

/-! ## The keep facts of a run, at a fixed ancestor position `W`

m615A's run (`M614I.run_all`) composes RC-STEPs at nested containers; each step is an LLBCα
subtyping at its container (same BC view), at the CURRENT state's loan set. Below, every step is
realized at `Λ ∪ Ω_j.loanSet` for an outer `Λ` (`RC608.realize` takes any loan set covering the
content), so its subtyping narrows both to the state's loan set (the walk carry) and to `Λ`; lifted
to the node at a fixed ancestor position `W` by `Subtype.congr_of_toBC_eq_at_m109C` (the container
keeps its BC view) and composed by `Subtype.transRule`. -/

/-- Proof-only (round m623B): **the keep facts of a rewrite of a node** — an LLBCα subtyping at
    `Α` / `Λ`, the unreserved loans kept, the dead / contained fold anchors kept. -/
def KeptAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (Α : BC.LftSet) (Λ : Finset LoanId)
    (v v' : Value) : Prop :=
  Subtype D Δ Θ Α Λ v v' ∧ v.ResKept v' ∧ v.ACKept v'

theorem KeptAt.refl {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    (v : Value) : KeptAt D Δ Θ Α Λ v v :=
  ⟨.refl rfl, fun _ h => h, Value.ACKept.refl v⟩

theorem KeptAt.narrow {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {Λ Λ' : Finset LoanId}
    {v v' : Value} (h : KeptAt D Δ Θ Α Λ' v v') (hΛ : Λ ⊆ Λ') : KeptAt D Δ Θ Α Λ v v' :=
  ⟨h.1.narrowLoans hΛ, h.2⟩

theorem KeptAt.trans {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {Λ Λ' : Finset LoanId}
    {v₀ v₁ v₂ : Value} (h₁ : KeptAt D Δ Θ Α Λ v₀ v₁) (h₂ : KeptAt D Δ Θ Α Λ' v₁ v₂)
    (hΛ : Λ ∪ v₀.loanSet ⊆ Λ') : KeptAt D Δ Θ Α Λ v₀ v₂ :=
  ⟨Subtype.trans h₁.1 h₂.1 hΛ, h₁.2.1.trans h₂.2.1, Value.ACKept.trans h₁.2.2 h₂.2.2⟩

/-- Proof-only (round m623B): **the keep facts of a write of a root, at the node at `W`**. -/
def KeptW (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (Α : BC.LftSet) (Λ : Finset LoanId)
    (W : PathElems) (r r' : Value) : Prop :=
  ∀ c, Read r W c → ∃ c', Read r' W c' ∧ KeptAt D Δ Θ Α Λ c c'

theorem KeptW.refl {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    (W : PathElems) (r : Value) : KeptW D Δ Θ Α Λ W r r :=
  fun c hc => ⟨c, hc, KeptAt.refl c⟩

theorem KeptW.trans {Δ : TyVarCtx} {Θ : BC.LftCtx} {Α : BC.LftSet} {Λ Λ' : Finset LoanId}
    {W : PathElems} {r₀ r₁ r₂ : Value} (h₁ : KeptW D Δ Θ Α Λ W r₀ r₁)
    (h₂ : KeptW D Δ Θ Α Λ' W r₁ r₂) (hΛ : ∀ c, Read r₀ W c → Λ ∪ c.loanSet ⊆ Λ') :
    KeptW D Δ Θ Α Λ W r₀ r₂ := by
  intro c hc
  obtain ⟨c₁, hc₁, hk₁⟩ := h₁ c hc
  obtain ⟨c₂, hc₂, hk₂⟩ := h₂ c₁ hc₁
  exact ⟨c₂, hc₂, hk₁.trans hk₂ (hΛ c hc)⟩

/-- The loans of the node at `W` lie in `Λ`. -/
def LoansIn (W : PathElems) (r : Value) (Λ : Finset LoanId) : Prop :=
  ∀ c, Read r W c → c.loanSet ⊆ Λ

/-- The node at `W` of a binding of a well-formed state has its loans in the state's loan set. -/
theorem loansIn_state {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (W : PathElems) (Λ : Finset LoanId) :
    LoansIn W root (Λ ∪ Ω.loanSet) := by
  intro c hc
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact (EnvRead.loanSet_subset (EnvRead.base (π := ⟨i, W⟩) hl hc)).trans
    Finset.subset_union_right

/-- The index at an ancestor `W` of a written position is kept by the write. -/
theorem alphaAt_write_prefix {Θ : BC.LftCtx} {Α : BC.LftSet} {root out x : Value}
    {W R : PathElems} (hw : Write root (W ++ R) x out) :
    Value.alphaAt Θ Α out W = Value.alphaAt Θ Α root W := by
  obtain ⟨-, v₁', -, -, hw₀⟩ := Write.split hw
  exact Value.alphaAt_write_self hw₀

/-- **The keep facts of one RC-STEP at an ancestor `W`** (the content itself, or a node above the
    container): at `W = Q ++ [e]` the content's; at `W` a prefix of `Q` the container's, lifted
    along the path by `Subtype.congr_of_toBC_eq_at_m109C` (the container keeps its BC view). -/
theorem keptW_ofStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root out K K' c c' : Value} {Q W : PathElems} {e : PathElem} {Λ Λ' : Finset LoanId}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hpa : root.PinAlong (Q ++ [e]))
    (hrK : Read root Q K) (hc : K.childAt e = some c) (hwc : Write K [e] c' K')
    (hwK : Write root Q K' out) (hto : K'.toBC = K.toBC)
    (hαK : ∀ Α, Value.alphaAt (Env.hctx Γ Ω) Α K [e] = Α)
    (hW : W = Q ++ [e] ∨ ∃ R, Q = W ++ R) (hΛ : LoansIn W root Λ') (hΛΛ : Λ ⊆ Λ')
    (hcc : KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' c c')
    (hKK : KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' K K') :
    KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrc : Read K [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  rcases hW with rfl | ⟨R, rfl⟩
  · intro cw hcw
    obtain rfl := Read.det hcw (hrK.append hrc)
    refine ⟨c', (Write.append hrK hwc hwK).readback, ?_⟩
    rw [Value.alphaAt_append hrK, hαK]
    exact hcc.narrow hΛΛ
  · intro cw hcw
    obtain ⟨m, hm, hmR⟩ := Read.split hrK
    obtain rfl := Read.det hm hcw
    obtain ⟨v₁, cw', hr₁, hw₁, hw₀⟩ := Write.split hwK
    obtain rfl := Read.det hr₁ hcw
    have hfs : root.FoldedSpineAlong (W ++ (R ++ [e])) := by
      simpa using Value.PinAlong.foldedSpine _ hpa
    obtain ⟨hfW, hfRe⟩ := (Value.FoldedSpineAlong.append_iff_tuD hcw).mp hfs
    obtain ⟨hfR, -⟩ := (Value.FoldedSpineAlong.append_iff_tuD hmR).mp hfRe
    have hwfc := Value.WellFormed.read_at_spine hcw (hwf.bindingsWf _ hmem) hfW
    have hbot : PathElem.bot ∉ R := fun hm' =>
      hpa.bot_not_mem (by simp [hm'])
    have hleaf := hKK.1
    rw [Value.alphaAt_append hcw] at hleaf
    refine ⟨cw', hw₀.readback, KeptAt.narrow ⟨?_, Write.resKept_of_kept hw₁ hmR hKK.2.1,
      Write.acKept hw₁ hmR hbot hKK.2.2⟩ hΛΛ⟩
    exact Subtype.congr_of_toBC_eq_at_m109C hD R hfR hmR hw₁ hto hwfc.to_allowDead
      (hΛ _ hcw) hleaf

/-- **RC-STEP at an activated container, realized at an outer loan set** (`M614I.rcStepA_walk` with
    the realization at `Λ ∪ Ω.loanSet`): the FKS-free carry and the keep facts of the content and of
    the container. -/
theorem rcStepAL {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root u c : Value}
    {Q : PathElems} {τ_s : BC.Ty} (Λ : Finset LoanId) (hΛ : c.loanSet ⊆ Λ)
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) :
    ∃ c' out, Write u [.loan] c' (u.actSet c') ∧ Write root Q (u.actSet c') out ∧
      (u.actSet c').toBC = u.toBC ∧ c'.toBC = τ_s ∧ c'.adtCount ≤ c.adtCount ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
      KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Λ ∪ Ω.loanSet) c c' ∧
      KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Λ ∪ Ω.loanSet) u
        (u.actSet c') := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  have hwfc : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hty : BC.Subtype D Δ.toBC Γh ΑK c.toBC τ_s := RC608.actStored_hasType hs hc hwfK
  have hrc₁ : Read u [.loan] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  have hrAll : Read root (Q ++ [.loan]) c := hrK.append hrc₁
  have hrc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
  have halc : c.AllValidLifetimes Γh := hwf.allLive_read_hctx hrc
  have halu : u.AllValidLifetimes Γh := hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hsp : root.FoldedSpineAlong (Q ++ [.loan]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, RC608.actStored_spine hs hc⟩
  have hbot : PathElem.bot ∉ Q ++ [.loan] := hsp.var_bot_not_mem.2
  have hADany : ∀ Γa : BC.LftCtx, c.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨c', hscB, hto', halc', hwfc', -, -, hres, hac, hadt⟩ := RC608.realize (Ω := Ω)
    (Λ := Λ ∪ Ω.loanSet) hD hty halc hwfc (hwf.mutBorrowLinked_hctx_of_envRead hrc)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrc) (hΛ.trans Finset.subset_union_left)
    (RC608.actStored_valid hs halu) hHLc (hADany Γh)
  have hsc : Subtype D Δ Γh ΑK Ω.loanSet c c' := hscB.narrowLoans Finset.subset_union_right
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hwu : Write u [.loan] c' (u.actSet c') := Value.actStored_write hs c'
  have hre : BC.Subtype D Δ.toBC Γh ΑK c'.toBC τ_s := by
    rw [hto']
    exact .reflOld rfl
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwfc' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hsK : Subtype D Δ Γh ΑK Ω.loanSet u (u.actSet c') := Subtype.actSet hs hc hwfK hsc hre
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hacK : u.ACKept (u.actSet c') :=
    Value.ACKept.of_anchors (hwu.anchors_of_anchors hrc₁
      ⟨fun h => (hac h).1, fun h => (hac (hADany _)).2 h⟩)
  have hresK : u.ResKept (u.actSet c') := hwu.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrc₁
    exact hres
  obtain ⟨h0, hmc⟩ := anchorRewrite_carry0 hinv hget hcur hQ hrK hwK hto hsK hwfK'
    (fun _ => halu.write hwu halc') hacK hresK
    (fun e => by rw [hctK'.visibleChildAt_none])
    (fun ℓ α₀ α τ_p_0 τ_p w => RC608.actSet_ne_mutBorrow_m627B hs ℓ α₀ α τ_p_0 τ_p w)
    hctK hctK'
  exact ⟨c', out, hwu, hwK, hto, hto', hadt, h0, hmc, ⟨hscB, hres, hac⟩,
    ⟨Subtype.actSet hs hc hwfK hscB hre, hresK, hacK⟩⟩

/-- **RC-STEP at a fold-field container, realized at an outer loan set** (`M614I.rcStepF_walk` with
    the realization at `Λ ∪ Ω.loanSet`). -/
theorem rcStepFL {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {T_d : BC.TypeDecl} (Λ : Finset LoanId)
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hk : k < vs.length) (hΛ : vs[k].loanSet ⊆ Λ) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    ∃ f' out,
      Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) [.field k] f'
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ).toBC =
        (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC ∧
      f'.toBC = (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      f'.adtCount ≤ vs[k].adtCount ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
      KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Λ ∪ Ω.loanSet) vs[k] f' ∧
      KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Λ ∪ Ω.loanSet)
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set K := Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ
  set τf := (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : K.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hty : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC τf := (hfield T_d hT hk').2
  have hkc : K.childAt (.field k) = some vs[k] := by simp [K, Value.childAt, hk]
  have hrk₁ : Read K [.field k] vs[k] := Read.cons_iff.mpr ⟨vs[k], hkc, .base rfl rfl⟩
  have hrAll : Read root (Q ++ [.field k]) vs[k] := hrK.append hrk₁
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] := .base hl hrAll
  have hKRead : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have half : vs[k].AllValidLifetimes Γh := hwf.allLive_read_hctx hrf
  have halK : K.AllValidLifetimes Γh := hwf.allLive_read_hctx hKRead
  have hvτ : BC.Ty.ValidLifetimes Γh τf := by
    obtain ⟨ha₁, ha₂, -, -, -⟩ := halK
    refine BC.TypeDecl.fieldTypesExists_allLive ha₁ (BC.Tys.allValidLifetimes_iff.mpr ha₂) n
      (fun γ hγ => ?_) (List.getElem_mem hk')
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact BC.LftValid_some.mpr ((Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr (hKRead.hidden_subset η (by simp [K, Value.hidden, hη]))))
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hspQ : root.FoldedSpineAlong (Q ++ [.field k]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, by
      simp only [K, Value.FoldedSpineAlong]
      exact ⟨vs[k], List.getElem?_eq_getElem hk, trivial⟩⟩
  have hbot : PathElem.bot ∉ Q ++ [.field k] := hspQ.var_bot_not_mem.2
  have hADany : ∀ Γa : BC.LftCtx, vs[k].AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨f', hsfB, hto', half', hwff', -, -, hres, hac, hadt⟩ := RC608.realize (Ω := Ω)
    (Λ := Λ ∪ Ω.loanSet) hD hty half hwff (hwf.mutBorrowLinked_hctx_of_envRead hrf)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrf) (hΛ.trans Finset.subset_union_left) hvτ hHLf
    (hADany Γh)
  have hsf : Subtype D Δ Γh ΑK Ω.loanSet vs[k] f' := hsfB.narrowLoans Finset.subset_union_right
  set K' := Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ
  obtain ⟨out, hwK⟩ := read_write_exists hrK K'
  have hwk₁ : Write K [.field k] f' K' :=
    Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hfty : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt none) ΑK f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    obtain rfl := hT.unique hT'
    refine ⟨?_, ?_⟩
    · rw [hto']
      exact BC.Compat.reflOld rfl
    · rw [hto']
      exact .reflOld rfl
  obtain ⟨hwfK', hsK⟩ := Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
    hKRead.loanSet_subset hsf
  have hKΛ : K.loanSet ⊆ Λ ∪ Ω.loanSet := hKRead.loanSet_subset.trans Finset.subset_union_right
  obtain ⟨-, hsKB⟩ := Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff' hKΛ hsfB
  have hto : K'.toBC = K.toBC := Value.toBC_wrapFoldedField k _
  have hacK : K.ACKept K' :=
    Value.ACKept.of_anchors (hwk₁.anchors_of_anchors hrk₁
      ⟨fun h => (hac h).1, fun h => (hac (hADany _)).2 h⟩)
  have hresK : K.ResKept K' := hwk₁.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrk₁
    exact hres
  obtain ⟨h0, hmc⟩ := anchorRewrite_carry0 hinv hget hcur hQ hrK hwK hto hsK hwfK'
    (fun _ => halK.write hwk₁ half') hacK hresK
    (fun e => by simp [K', Value.visibleChildAt])
    (fun _ _ _ _ _ _ h => by simp [K'] at h) trivial trivial
  exact ⟨f', out, hwk₁, hwK, hto, hto', hadt, h0, hmc, ⟨hsfB, hres, hac⟩, ⟨hsKB, hresK, hacK⟩⟩

/-- **RC-STEP at a cascade container (either kind), at an outer loan set**: the write, the carry,
    the keep facts of the content and of the container (same BC view), and the container's index
    being its child's. -/
theorem rcStepL {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root c : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (Λ : Finset LoanId) (hΛ : c.loanSet ⊆ Λ)
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hcont : RC608.Cont D root Q e c κ) :
    ∃ c' out K K', Read root Q K ∧ K.childAt e = some c ∧ Write K [e] c' K' ∧
      Write root Q K' out ∧ K'.toBC = K.toBC ∧
      (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α K [e] = Α) ∧
      c'.toBC = κ ∧ c'.adtCount ≤ c.adtCount ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
      KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Λ ∪ Ω.loanSet) c c' ∧
      KeptAt D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (Λ ∪ Ω.loanSet) K K' := by
  rcases hcont with ⟨X, hrX, hs, rfl, hc⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrK, rfl, hck, hT, hk', rfl⟩
  · obtain ⟨c', out, hwu, hw, hto, hto', hadt, h0, hmc, hcc, hKK⟩ :=
      rcStepAL hinv Λ hΛ hcur hget hQ hrX hs hc
    refine ⟨c', out, X, _, hrX, hc, hwu, hw, hto, fun Θ Α => ?_, hto', hadt, h0, hmc, hcc, hKK⟩
    cases X with
    | activatedResBorrow => rfl
    | activatedResLoan => rfl
    | _ => simp [Value.actStored] at hs
  · obtain ⟨hkv, hck'⟩ := List.getElem?_eq_some_iff.mp hck
    subst hck'
    obtain ⟨f', out, hwk, hw, hto, hto', hadt, h0, hmc, hcc, hKK⟩ :=
      rcStepFL hinv Λ hcur hget hQ hrK hkv hΛ hT hk'
    refine ⟨f', out, _, _, hrK, by simp [Value.childAt, hkv], hwk, hw, hto, fun Θ Α => ?_, hto',
      hadt, h0, hmc, hcc, hKK⟩
    simp only [Value.alphaAt]
    split <;> rfl

/-! ## The run with its keep facts at `W` (`M614I.run_all`, re-done) -/

/-- The context and the index at `W` survive a carried write below `W`. -/
theorem keptW_conv {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' out x : Value}
    {W R : PathElems} {Λ : Finset LoanId} (h0 : Carry0 D Δ Γ Ω (Ω.update i root'))
    (hw : Write root (W ++ R) x root')
    (h : KeptW D Δ (Env.hctx Γ (Ω.update i root'))
      (Value.alphaAt (Env.hctx Γ (Ω.update i root')) ∅ root' W) Λ W root' out) :
    KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root' out := by
  obtain ⟨-, -, -, hh, ha, -⟩ := h0
  have hK : Env.hctx Γ (Ω.update i root') = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]
  rw [hK, alphaAt_write_prefix hw] at h
  exact h

theorem loansIn_union {W : PathElems} {r : Value} {Λ : Finset LoanId} (h : LoansIn W r Λ)
    (X : Finset LoanId) : ∀ c, Read r W c → Λ ∪ c.loanSet ⊆ Λ ∪ X := fun c hc =>
  Finset.union_subset Finset.subset_union_left ((h c hc).trans Finset.subset_union_left)

/-- Proof-only (round m623B): `M614I.SatRes` with the keep facts at the ancestor `W`. -/
def SatResW (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (root : Value)
    (P : PathElems) (v : Value) (W : PathElems) (Λ : Finset LoanId) : Prop :=
  ∃ v' out, Write root P v' out ∧ v'.toBC = v.toBC ∧ Sat D v' ∧
    Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
    KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out

/-- Proof-only (round m623B): `M614I.RunStmt` with the keep facts at an ancestor `W` (the content
    itself or a node above the container), for every loan set covering the node at `W`. -/
def RunStmtW (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N M : Nat) : Prop :=
  ∀ {Ω : Env} {i : Nat} {x : String} {root : Value} {Q : PathElems} {e : PathElem} {c : Value}
    {κ : BC.Ty} (W : PathElems) (Λ : Finset LoanId), (W = Q ++ [e] ∨ ∃ R, Q = W ++ R) →
    LoansIn W root Λ → c.adtCount = N → sizeOf κ = M → Env.SimInvariantCore D Δ Γ Ω →
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    root.PinAlong (Q ++ [e]) → RC608.Cont D root Q e c κ →
    ∃ c' out, Write root (Q ++ [e]) c' out ∧ c'.toBC = κ ∧ Sat D c' ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
      KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out

/-- Saturation at a node with one pin child, BC-visible (`M614I.satVis_one`). -/
theorem satVis_oneW {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root v w : Value}
    {P : PathElems} {E : PathElem} {W : PathElems} {Λ : Finset LoanId}
    (hr : Read root P v) (hc : v.childAt E = some w)
    (hpin : ∀ c' e d, (v.setChildTuD E c').pinChildAt e = some d → e = E ∧ d = c')
    (hvis : ∀ c', (v.setChildTuD E c').visibleChildAt E = some c')
    (ih : SatResW D Δ Γ Ω i root (P ++ [E]) w W Λ) : SatResW D Δ Γ Ω i root P v W Λ := by
  obtain ⟨w', out, hw, hto, hsat, h0, hmc, hk⟩ := ih
  refine ⟨v.setChildTuD E w', out, lift_child hr hc hw, ?_, ?_, h0, hmc, hk⟩
  · exact Write.toBC_congr (Write.of_cons_tuD hc (.base rfl rfl))
      (Read.cons_iff.mpr ⟨w, hc, .base rfl rfl⟩) hto
  · refine .of fun e d hp => ?_
    obtain ⟨rfl, rfl⟩ := hpin w' e d hp
    exact ⟨hsat, fun hn => by
      rw [hvis d] at hn
      cases hn⟩

/-- Saturation at an activated node: its content run (`M614I.satVis_act`). -/
theorem satVis_actW {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root v d : Value}
    {P : PathElems} {τ : BC.Ty} {W : PathElems} {Λ : Finset LoanId} (hr : Read root P v)
    (hs : v.actStored = some τ) (hc : v.childAt .loan = some d)
    (ih : ∃ d' out, Write root (P ++ [.loan]) d' out ∧ d'.toBC = τ ∧ Sat D d' ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
      KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out) :
    SatResW D Δ Γ Ω i root P v W Λ := by
  obtain ⟨d', out, hw, hto, hsat, h0, hmc, hk⟩ := ih
  refine ⟨v.setChildTuD .loan d', out, lift_child hr hc hw, ?_, ?_, h0, hmc, hk⟩
  · cases v with
    | activatedResBorrow => simp only [Value.setChildTuD, Value.toBC]
    | activatedResLoan => simp only [Value.setChildTuD, Value.toBC]
    | _ => simp [Value.actStored] at hs
  · refine .of fun e y hp => ?_
    cases v with
    | activatedResBorrow α τ_p β τ_f u =>
        cases e with
        | loan =>
            simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at hp
            subst hp
            exact ⟨hsat, fun _ => ⟨τ, .inl ⟨hs, rfl⟩, hto⟩⟩
        | var | deref | cycle | bot | field | ifThenElse =>
            simp [Value.setChildTuD, Value.pinChildAt] at hp
    | activatedResLoan α τ_p τ_c β τ_f u =>
        cases e with
        | loan =>
            simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at hp
            subst hp
            exact ⟨hsat, fun _ => ⟨τ, .inl ⟨hs, rfl⟩, hto⟩⟩
        | var | deref | cycle | bot | field | ifThenElse =>
            simp [Value.setChildTuD, Value.pinChildAt] at hp
    | _ => simp [Value.actStored] at hs

/-- A write at `W ++ R` read as one at `W ++ R` after rewriting the path. -/
theorem write_prefix_of {root out x : Value} {P W : PathElems} (hw : Write root P x out)
    (hWP : ∃ R, P = W ++ R) : ∃ R, Write root (W ++ R) x out := by
  obtain ⟨R, rfl⟩ := hWP
  exact ⟨R, hw⟩

/-- **The fields loop with the keep facts at `W`** (`M614I.fieldsLoop`). -/
theorem fieldsLoopW {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root : Value} {P : PathElems} (mk : List Value → Value) (vs : List Value)
    (hmkc : ∀ ws j, (mk ws).childAt (.field j) = ws[j]?)
    (hmks : ∀ ws j c', (mk ws).setChildTuD (.field j) c' = mk (ws.set j c'))
    (Good : Nat → Value → Prop)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root P (mk vs)) (hpa : root.PinAlong P) {W : PathElems} {Λ : Finset LoanId}
    (hWP : ∃ R, P = W ++ R) (hΛ : LoansIn W root Λ)
    (hstep : ∀ j (hj : j < vs.length) {root' : Value} {ws : List Value} (Λ' : Finset LoanId),
      Carry0 D Δ Γ Ω (Ω.update i root') → Read root' P (mk ws) → ws.length = vs.length →
      ws[j]? = some vs[j] → root'.PinAlong P → LoansIn W root' Λ' →
      ∃ w' out, Write root' (P ++ [.field j]) w' out ∧ Good j w' ∧
        Carry0 D Δ Γ (Ω.update i root') ((Ω.update i root').update i out) ∧ MbChain root' out ∧
        KeptW D Δ (Env.hctx Γ (Ω.update i root'))
          (Value.alphaAt (Env.hctx Γ (Ω.update i root')) ∅ root' W) Λ' W root' out) :
    ∃ ws out, Write root P (mk ws) out ∧ ws.length = vs.length ∧
      (∀ j (hj : j < ws.length), Good j ws[j]) ∧ Carry0 D Δ Γ Ω (Ω.update i out) ∧
      MbChain root out ∧
      KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have key : ∀ m, m ≤ vs.length → ∃ ws out, Write root P (mk ws) out ∧ ws.length = vs.length ∧
      (∀ j, m ≤ j → ws[j]? = vs[j]?) ∧ (∀ j (hj : j < ws.length), j < m → Good j ws[j]) ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out ∧
      KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨vs, root, hr.write_self, rfl, fun _ _ => rfl,
          fun _ _ h => absurd h (Nat.not_lt_zero _), ?_, MbChain.refl _, KeptW.refl W root⟩
        rw [update_self hl]
        exact Carry0.refl hinv
    | succ m ih =>
        intro hm
        obtain ⟨ws, out, hw, hlen, hsame, hgood, h0, hmc, hk⟩ := ih (by omega)
        have hrw : Read out P (mk ws) := hw.readback
        have hwj : ws[m]? = some vs[m] := by
          rw [hsame m le_rfl]
          exact List.getElem?_eq_getElem (by omega)
        obtain ⟨w', out', hw', hg, h0', hmc', hk'⟩ :=
          hstep m (by omega) (Λ ∪ (Ω.update i out).loanSet) h0 hrw hlen hwj (Write.pinAlong hw hpa)
            (loansIn_state (bindings_update_self hget) W Λ)
        have hc : (mk ws).childAt (.field m) = some vs[m] := by
          rw [hmkc]
          exact hwj
        have hw'' : Write out P (mk (ws.set m w')) out' := by
          rw [← hmks]
          exact lift_child hrw hc hw'
        obtain ⟨R, hwR⟩ := write_prefix_of hw hWP
        refine ⟨ws.set m w', out', write_write hw hw'', by simp [hlen], ?_, ?_, ?_,
          hmc.trans hmc', hk.trans (keptW_conv h0 hwR hk') (loansIn_union hΛ _)⟩
        · intro j hj
          rw [List.getElem?_set_ne (by omega)]
          exact hsame j (by omega)
        · intro j hj hjm
          by_cases hjm' : j = m
          · subst hjm'
            simp only [List.getElem_set_self]
            exact hg
          · simp only [List.getElem_set_ne (Ne.symm hjm')]
            exact hgood j (by simpa using hj) (by omega)
        · rw [update_update] at h0'
          exact h0.trans h0'
  obtain ⟨ws, out, hw, hlen, -, hgood, h0, hmc, hk⟩ := key vs.length le_rfl
  exact ⟨ws, out, hw, hlen, fun j hj => hgood j hj (hlen ▸ hj), h0, hmc, hk⟩

/-- Saturation at an activated node, from the run at its content (`M614I.satVis_actIH`). -/
theorem satVis_actIHW {Δ : TyVarCtx} {Γ : BC.LftCtx} {N M : Nat}
    (IH : ∀ N' M', N' < N ∨ (N' = N ∧ M' < M) → RunStmtW D Δ Γ N' M') {Ω : Env} {i : Nat}
    {x : String} {root v w : Value} {P : PathElems} {τ : BC.Ty} {W : PathElems}
    {Λ : Finset LoanId} (hWP : ∃ R, P = W ++ R) (hΛ : LoansIn W root Λ)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hpa : root.PinAlong P) (hr : Read root P v)
    (hN : v.adtCount ≤ N) (hM : sizeOf v.toBC ≤ M) (hs : v.actStored = some τ)
    (hc : v.childAt .loan = some w) (hp : v.pinChildAt .loan = some w) :
    SatResW D Δ Γ Ω i root P v W Λ := by
  have h1 := RC608.adtCount_child_le hc
  have h2 := RC608.actStored_size hs
  have hlt : w.adtCount < N ∨ (w.adtCount = N ∧ sizeOf τ < M) := by
    by_cases h : w.adtCount < N
    · exact .inl h
    · exact .inr ⟨by omega, by omega⟩
  exact satVis_actW hr hs hc (IH _ _ hlt W Λ (.inr hWP) hΛ rfl rfl hinv hcur hget
    (pinAlong_snoc hpa hr hp) (.inl ⟨v, hr, hs, rfl, hc⟩))

/-- **Saturation of a value at a pin path, with the keep facts at the ancestor `W`**
    (`M614I.satVis`). -/
theorem satVisW {Δ : TyVarCtx} {Γ : BC.LftCtx} (N M : Nat)
    (IH : ∀ N' M', N' < N ∨ (N' = N ∧ M' < M) → RunStmtW D Δ Γ N' M') :
    ∀ (s : Nat) (v : Value), sizeOf v = s → ∀ {Ω : Env} {i : Nat} {x : String} {root : Value}
      {P : PathElems} (W : PathElems) (Λ : Finset LoanId), (∃ R, P = W ++ R) →
      LoansIn W root Λ → Env.SimInvariantCore D Δ Γ Ω → i < Ω.curFrame.bindings.length →
      Ω.bindings[i]? = some (.named x, root) → root.PinAlong P → Read root P v →
      v.adtCount ≤ N → sizeOf v.toBC ≤ M → SatResW D Δ Γ Ω i root P v W Λ := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro v hs Ω i x root P W Λ hWP hΛ hinv hcur hget hpa hr hN hM
  have hWE : ∀ E : PathElem, ∃ R, P ++ [E] = W ++ R := fun E => by
    obtain ⟨R, rfl⟩ := hWP
    exact ⟨R ++ [E], by simp⟩
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- a BC-visible child, at any state of the run of this binding -/
  have hvisRec : ∀ (E : PathElem) (w : Value) {root' : Value} {ws : Value} (Λ' : Finset LoanId),
      Carry0 D Δ Γ Ω (Ω.update i root') → root'.PinAlong P → Read root' P ws →
      LoansIn W root' Λ' →
      ws.visibleChildAt E = some w → v.childAt E = some w → v.visibleChildAt E = some w →
      SatResW D Δ Γ (Ω.update i root') i root' (P ++ [E]) w W Λ' := by
    intro E w root' ws Λ' h0 hpa' hr' hΛ' hvw hcv hvv
    have hcw := Value.childAt_of_visibleChildAt hvw
    exact ihs (sizeOf w) (hs ▸ Value.sizeOf_childAt hcv) w rfl W Λ' (hWE E) hΛ' h0.core
      (by rw [Env.curFrame_bindings_length_update]; exact hcur) (bindings_update_self hget)
      (pinAlong_snoc hpa' hr' (Value.visibleChildAt_pinChildAt hvw))
      (hr'.append (Read.cons_iff.mpr ⟨w, hcw, .base rfl rfl⟩))
      (le_trans (RC608.adtCount_child_le hcv) hN)
      (le_trans (RC608.sizeOf_toBC_visibleChild hvv) hM)
  have h00 : Carry0 D Δ Γ Ω (Ω.update i root) := by
    rw [update_self hl]
    exact Carry0.refl hinv
  have hupd : Ω.update i root = Ω := update_self hl
  have hvisRec0 : ∀ (E : PathElem) (w : Value), v.visibleChildAt E = some w →
      SatResW D Δ Γ Ω i root (P ++ [E]) w W Λ := fun E w hvv => by
    have h := hvisRec E w Λ h00 hpa hr hΛ hvv (Value.childAt_of_visibleChildAt hvv) hvv
    rwa [hupd] at h
  cases hh : v.pinSpineHead with
  | false =>
      have hnp : ∀ e, v.pinChildAt e = none := fun e => by
        cases hpc : v.pinChildAt e with
        | none => rfl
        | some d =>
            have := Value.pinSpineHead_of_pinChildAt hpc
            rw [hh] at this
            cases this
      exact ⟨v, root, hr.write_self, rfl, Sat.of_noPin hnp, h00, MbChain.refl _, KeptW.refl W root⟩
  | true =>
  cases v with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      exact satVis_oneW (E := .deref) hr rfl
        (fun c' e d h => by
          cases e with
          | deref =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .deref w rfl)
  | box w =>
      exact satVis_oneW (E := .deref) hr rfl
        (fun c' e d h => by
          cases e with
          | deref =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .deref w rfl)
  | fakeMutLoan α w =>
      exact satVis_oneW (E := .loan) hr rfl
        (fun c' e d h => by
          cases e with
          | loan =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .loan w rfl)
  | shrLoan vis ℓ α w =>
      exact satVis_oneW (E := .loan) hr rfl
        (fun c' e d h => by
          cases e with
          | loan =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .loan w rfl)
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      cases res with
      | false => simp [Value.pinSpineHead] at hh
      | true =>
          exact satVis_oneW (E := .loan) hr rfl
            (fun c' e d h => by
              cases e with
              | loan =>
                  simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | cycle | bot | field | ifThenElse =>
                  simp [Value.setChildTuD, Value.pinChildAt] at h)
            (fun c' => rfl) (hvisRec0 .loan w rfl)
  | ifThenElse sv b w τ_i_0 τ =>
      exact satVis_oneW (E := .ifThenElse) hr rfl
        (fun c' e d h => by
          cases e with
          | ifThenElse =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | bot | field =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .ifThenElse w rfl)
  | activatedResBorrow α τ_p β τ_f w =>
      exact satVis_actIHW IH hWP hΛ hinv hcur hget hpa hr hN hM rfl rfl rfl
  | activatedResLoan α τ_p τ_c β τ_f w =>
      exact satVis_actIHW IH hWP hΛ hinv hcur hget hpa hr hN hM rfl rfl rfl
  | tuple vs =>
      obtain ⟨ws, out, hw, hlen, hgood, h0, hmc, hk⟩ := fieldsLoopW (D := D) (x := x) Value.tuple vs
        (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun j w' => ∃ w, vs[j]? = some w ∧ w'.toBC = w.toBC ∧ Sat D w') hinv hget hr hpa hWP hΛ
        (fun j hj root' ws Λ' h0 hr' hlen' hwj hpa' hΛ' => by
          obtain ⟨w', out, hw', hto, hsat, h0', hmc', hk'⟩ :=
            hvisRec (.field j) vs[j] Λ' h0 hpa' hr' hΛ' (by simpa [Value.visibleChildAt] using hwj)
              (by simp [Value.childAt, hj]) (by simp [Value.visibleChildAt, hj])
          exact ⟨w', out, hw', ⟨vs[j], List.getElem?_eq_getElem hj, hto, hsat⟩, h0', hmc', hk'⟩)
      refine ⟨.tuple ws, out, hw, ?_, ?_, h0, hmc, hk⟩
      · simp only [Value.toBC, BC.Ty.tuple.injEq]
        apply List.ext_getElem (by simp [hlen])
        intro j h1 h2
        simp only [List.getElem_map]
        obtain ⟨w, hw', hto, -⟩ := hgood j (by simpa using h1)
        rw [hto, (List.getElem?_eq_some_iff.mp hw').2.symm]
      · refine .of fun e d hp => ?_
        cases e with
        | field j =>
            simp only [Value.pinChildAt] at hp
            obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
            obtain ⟨w, -, -, hsat⟩ := hgood j hj
            refine ⟨hsat, fun hn => ?_⟩
            simp [Value.visibleChildAt, hj] at hn
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
  | adt T n cons hdr τs vs ηs ζ φ =>
      cases cons with
      | true =>
          obtain ⟨ws, out, hw, hlen, hgood, h0, hmc, hk⟩ := fieldsLoopW (D := D) (x := x)
            (fun ws => Value.adt T n true hdr τs ws ηs ζ φ) vs
            (fun _ _ => rfl) (fun _ _ _ => rfl)
            (fun j w' => ∃ w, vs[j]? = some w ∧ w'.toBC = w.toBC ∧ Sat D w') hinv hget hr hpa
            hWP hΛ
            (fun j hj root' ws Λ' h0 hr' hlen' hwj hpa' hΛ' => by
              obtain ⟨w', out, hw', hto, hsat, h0', hmc', hk'⟩ :=
                hvisRec (.field j) vs[j] Λ' h0 hpa' hr' hΛ'
                  (by simpa [Value.visibleChildAt] using hwj)
                  (by simp [Value.childAt, hj]) (by simp [Value.visibleChildAt, hj])
              exact ⟨w', out, hw', ⟨vs[j], List.getElem?_eq_getElem hj, hto, hsat⟩, h0', hmc',
                hk'⟩)
          refine ⟨.adt T n true hdr τs ws ηs ζ φ, out, hw, ?_, ?_, h0, hmc, hk⟩
          · simp only [Value.toBC, BC.Ty.cons.injEq, true_and]
            apply List.ext_getElem (by simp [hlen])
            intro j h1 h2
            simp only [List.getElem_map]
            obtain ⟨w, hw', hto, -⟩ := hgood j (by simpa using h1)
            rw [hto, (List.getElem?_eq_some_iff.mp hw').2.symm]
          · refine .of fun e d hp => ?_
            cases e with
            | field j =>
                simp only [Value.pinChildAt] at hp
                obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
                obtain ⟨w, -, -, hsat⟩ := hgood j hj
                refine ⟨hsat, fun hn => ?_⟩
                simp [Value.visibleChildAt, hj] at hn
            | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
      | false =>
          have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
          have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
          have hζ : ζ = none := Read.adt_anchor_none hinv.hiddenWf (p := (.named x, root)) hmem hr
            hpa.bot_not_mem
          subst hζ
          have hwfF := Value.WellFormed.read_at_spine hr (hwf.bindingsWf _ hmem)
            (Value.PinAlong.foldedSpine _ hpa)
          obtain ⟨T_d, hT, hcons, -, -, -, -, -, hflen, -, -, -, -⟩ := hwfF
          obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hdr = some (αs, θ) := by
            cases hdr with
            | none => exact absurd (hcons.mpr rfl) (by simp)
            | some h => exact ⟨h.1, h.2, rfl⟩
          simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hflen
          set fts := T_d.fieldTypesExists n αs τs (ηs.map some)
          obtain ⟨ws, out, hw, hlen, hgood, h0, hmc, hk⟩ := fieldsLoopW (D := D) (x := x)
            (fun ws => Value.adt T n false (some (αs, θ)) τs ws ηs none φ) vs
            (fun _ _ => rfl) (fun _ _ _ => rfl)
            (fun j w' => ∃ hk' : j < fts.length, w'.toBC = fts[j] ∧ Sat D w') hinv hget hr hpa
            hWP hΛ
            (fun j hj root' ws Λ' h0 hr' hlen' hwj hpa' hΛ' => by
              have hk'' : j < fts.length := hflen ▸ hj
              have hlt : vs[j].adtCount < N := by
                have h1 := (RC608.adtCount_child_lt (v := Value.adt T n false (some (αs, θ)) τs vs
                  ηs none φ) (c := vs[j]) (e := .field j) (by simp [Value.childAt, hj])).2 _ _ _ _ _ _ _ _ _ rfl
                omega
              obtain ⟨d', out, hw', hto, hsat, h0', hmc', hk'⟩ := IH _ _ (.inl hlt) W Λ' (.inr hWP)
                hΛ' rfl rfl h0.core
                (by rw [Env.curFrame_bindings_length_update]; exact hcur)
                (bindings_update_self hget)
                (pinAlong_snoc hpa' hr' (by simpa [Value.pinChildAt] using hwj))
                (.inr ⟨T, n, αs, θ, τs, ws, ηs, φ, j, T_d, hr', rfl, hwj, hT, hk'', rfl⟩)
              exact ⟨d', out, hw', ⟨hk'', hto, hsat⟩, h0', hmc', hk'⟩)
          refine ⟨.adt T n false (some (αs, θ)) τs ws ηs none φ, out, hw,
            Value.toBC_adtFolded_m605B, ?_, h0, hmc, hk⟩
          refine .of fun e d hp => ?_
          cases e with
          | field j =>
              simp only [Value.pinChildAt] at hp
              obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
              obtain ⟨hk', hto, hsat⟩ := hgood j hj
              exact ⟨hsat, fun _ => ⟨fts[j], .inr ⟨T, n, αs, θ, τs, ws, ηs, none, φ, j, T_d, rfl, rfl,
                hT, hk', rfl⟩, hto⟩⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr => simp [Value.pinSpineHead] at hh

/-- A container's content is read at the container's path extended by its child. -/
theorem cont_read {root c : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (h : RC608.Cont D root Q e c κ) : Read root (Q ++ [e]) c := by
  rcases h with ⟨X, hrX, -, rfl, hc⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrK, rfl, hck, -, -, -⟩
  · exact hrX.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  · exact hrK.append (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hck, .base rfl rfl⟩)

/-- **RC-W, the run, with its keep facts at an ancestor `W`** (`M614I.run_all`, re-done): every
    step realized at the outer loan set joined with the state's. -/
theorem run_allW (Δ : TyVarCtx) (Γ : BC.LftCtx) : ∀ N M, RunStmtW D Δ Γ N M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro Ω i x root Q e c κ W Λ hW hΛ hN hM hinv hcur hget hpa hcont
  have IH : ∀ N' M', N' < N ∨ (N' = N ∧ M' < M) → RunStmtW D Δ Γ N' M' := fun N' M' h => by
    rcases h with hlt | ⟨rfl, hlt⟩
    · exact ihN N' hlt M'
    · exact ihM M' hlt
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hcΛ : c.loanSet ⊆ Λ ∪ Ω.loanSet :=
    (EnvRead.loanSet_subset (EnvRead.base (π := ⟨i, Q ++ [e]⟩) hl (cont_read hcont))).trans
      Finset.subset_union_right
  have hQ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix hpa)
  obtain ⟨c', out, K, K', hrK, hcK, hwc, hwK, htoK, hαK, hto, hadt, h0, hmc, hcc, hKK⟩ :=
    rcStepL hinv (Λ ∪ Ω.loanSet) hcΛ hcur hget hQ hcont
  have hw : Write root (Q ++ [e]) c' out := Write.append hrK hwc hwK
  have hk₁ : KeptW D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ W root out :=
    keptW_ofStep hinv hget hpa hrK hcK hwc hwK htoK (hαK _) hW
      (fun cw hcw => ((loansIn_state hget W Λ) cw hcw).trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left) hcc hKK
  have hWP : ∃ R, Q ++ [e] = W ++ R := by
    rcases hW with rfl | ⟨R, rfl⟩
    · exact ⟨[], by simp⟩
    · exact ⟨R ++ [e], by simp⟩
  obtain ⟨c'', out₂, hw₂, hto₂, hsat, h0₂, hmc₂, hk₂⟩ := satVisW N M IH (sizeOf c') c' rfl
    W (Λ ∪ (Ω.update i out).loanSet) hWP (loansIn_state (bindings_update_self hget) W Λ) h0.core
    (by rw [Env.curFrame_bindings_length_update]; exact hcur) (bindings_update_self hget)
    (Write.pinAlong hw hpa) hw.readback (hN ▸ hadt) (by rw [hto, hM])
  obtain ⟨R, hwR⟩ := write_prefix_of hw hWP
  refine ⟨c'', out₂, write_write hw hw₂, hto₂.trans hto, hsat, ?_, hmc.trans hmc₂,
    hk₁.trans (keptW_conv h0 hwR hk₂) (loansIn_union hΛ _)⟩
  rw [update_update] at h0₂
  exact h0.trans h0₂

end RCA623

namespace M624C

/-! ## FB-FULL is empty (m624C, `Tests/M624CFbScratch.lean`, ported) -/

theorem visibleAlong_pin {v : Value} {P : PathElems} (h : v.VisibleAlong P) : v.PinAlong P :=
  Value.PinAlong.of_visibleAlong h

theorem upToFoldedChildAt_pin {v c : Value} {e : PathElem} (hc : v.upToFoldedChildAt e = some c) :
    v.pinChildAt e = some c := by
  unfold Value.upToFoldedChildAt at hc
  split at hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => cases hc

theorem visUpTo_pin {v : Value} {P : PathElems} (h : v.VisibleAlongUpToFolded P) : v.PinAlong P := by
  induction P generalizing v with
  | nil => trivial
  | cons e P ih =>
      obtain ⟨c, hc, hp⟩ := Value.visibleAlongUpToFolded_cons.mp h
      exact Value.pinAlong_cons.mpr ⟨c, upToFoldedChildAt_pin hc, ih hp⟩

/-- **The live-form premise of FKS v2 lives on pin paths of named bindings.** -/
theorem livePremise_pin {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Env.FksLivePremise 0 Ω π α₀) :
    ∃ x root, Ω.bindings[π.pos]? = some (.named x, root) ∧ root.PinAlong π.projs := by
  rcases h with ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hproj, ⟨x, root, hget, hvf⟩,
      hrf, -, hk, hυ⟩ | ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, v, -, -, hlt, -⟩ |
      ⟨-, ⟨x, root, hget, hrev⟩ | ⟨v, hlt, -⟩⟩
  · refine ⟨x, root, hpos ▸ hget, ?_⟩
    rw [hproj]
    cases hrf with
    | base hl hr =>
        have hl' : Ω.lookup π_f.pos = some root := by simp [Env.lookup, hget]
        rw [hl'] at hl
        cases hl
        exact Value.PinAlong.append_read (Q := π_f.projs)
          (Value.pinAlong_cons.mpr ⟨υ, by simpa [Value.pinChildAt] using hk, visibleAlong_pin hυ⟩)
          (visUpTo_pin hvf) hr
  · exact absurd hlt (Nat.not_lt_zero _)
  · exact ⟨x, root, hget, hrev.pinAlong_m466B⟩
  · exact absurd hlt (Nat.not_lt_zero _)

/-- **FB-FULL is empty**: at a position that is not a pin path of its (named) binding — in particular
    below a forget blocker, an `RL(false)`, a variable payload, a PMB or CMB content — the main clause of
    `Env.FksAt` owes the full form ONLY for a normalized view (`α = none`). -/
theorem fksMain_offPin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {q : Path}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (hnp : ∀ x root, Ω.bindings[q.pos]? = some (.named x, root) → ¬ root.PinAlong q.projs)
    (hfull : α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hkill : α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p) :
    ((α = none ∨ Env.FksLivePremise 0 Ω q α₀) → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p) := by
  refine ⟨fun h => ?_, hkill⟩
  rcases h with h | h
  · exact hfull h
  · obtain ⟨x, root, hget, hpa⟩ := livePremise_pin h
    exact absurd hpa (hnp x root hget)

end M624C

namespace RCA623

open M614I

variable {D : BC.DeclCtx}

/-- **The view of a subject at a pin path of a saturated content is `none`** (the views argument,
    m622I cp. 3 / m624C): a live view below a hidden unprotected `α₀` would protect it
    (`Env.prot_of_liveLe`); a hidden one is `α₀` or in its chain (`M614I.hiddenFloor`), hence named
    by the content's BC view (excluded by `hκ`) or hidden by a fold on the path
    (`M614I.sat_views`), which would block the weak pin path. -/
theorem view_none {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {c : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {μ : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hsat : Sat D c) (hpa : c.PinAlong P) (hr : Read c P (.mutBorrow ℓ α₀ μ τ_p_0 τ_p w))
    (hpw : c.PinW (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hle : BC.LftLe (Env.hctx Γ Ω) μ (some α₀)) (hval : BC.LftValid (Env.hctx Γ Ω) μ)
    (hκ : ∀ y ∈ c.toBC.lifetimes, y ∈ Ω.hidden → ¬ (y = α₀ ∨ y ∈ Ω.chain α₀)) :
    μ = none := by
  cases μ with
  | none => rfl
  | some y =>
      exfalso
      have hlive : y ∈ (Env.hctx Γ Ω).live := BC.LftValid_some.mp hval
      obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα
      rcases (Env.hctx_live_mem_iff Γ Ω y).mp hlive with hyl | hyh
      · exact hαp (Env.prot_of_liveLe hhw hyl (List.mem_toFinset.mp hαh) hle)
      · have hH : y = α₀ ∨ y ∈ Ω.chain α₀ := by
          rcases hiddenFloor hhw hle α₀ rfl hα with hd | hy | ⟨ζ, hζ, hc⟩
          · cases hd with
            | dead he hn =>
                cases he
                exact (hn hlive).elim
            | emptyDead he => cases he
          · cases hy
            exact .inl rfl
          · cases hζ
            exact .inr hc
        rcases sat_views hsat hpa hr with hm | ⟨Q, k, R, T, n, hdr, τs, vs, ηs, ζ, φ, rfl, hrQ, hη⟩
        · exact hκ y hm hyh hH
        · refine hpw Q (.field k) R _ rfl hrQ ⟨?_, rfl⟩
          simp only [Value.PinBlocks]
          exact ⟨y, by simp [Value.ownHidden, Value.foldInfo, hη], hH⟩

/-- **The first invisible prefix of a path is unique**: two visible positions `Qa`, `Q` whose
    children `a`, `e` (on a common path) are invisible are the same position, same child. -/
theorem firstInvisible_eq {v : Value} {Qa Q S U : PathElems} {a e : PathElem}
    (hQa : v.VisibleAlong Qa) (hQ : v.VisibleAlong Q) (hna : ¬ v.VisibleAlong (Qa ++ [a]))
    (hne : ¬ v.VisibleAlong (Q ++ [e])) (h : Qa ++ a :: S = Q ++ e :: U) : Qa = Q ∧ a = e := by
  rcases List.append_eq_append_iff.mp h with ⟨m, hm, hm'⟩ | ⟨m, hm, hm'⟩
  · cases m with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq] at hm hm'
        exact ⟨hm.symm, hm'.1⟩
    | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at hm'
        obtain ⟨rfl, -⟩ := hm'
        have he : Qa ++ [a] ++ m = Q := by rw [hm]; simp
        exact absurd (Value.VisibleAlong.prefix (B := m) (by rw [he]; exact hQ)) hna
  · cases m with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq] at hm hm'
        exact ⟨hm, hm'.1.symm⟩
    | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at hm'
        obtain ⟨rfl, -⟩ := hm'
        have he : Q ++ [e] ++ m = Qa := by rw [hm]; simp
        exact absurd (Value.VisibleAlong.prefix (B := m) (by rw [he]; exact hQa)) hne

/-- (round m623B) **`Env.ArlDeadRegionProtOn` across a write at an invisible position that lies
    in no visible activated reserved loan's given-back value** (`rcWrite_m617B` with its `hsub`
    replaced by that position fact: no subject of the dead-region protection is then at or below
    the write). -/
theorem adrWrite {S : String → Prop} {K : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π nt Ω')
    (hnv : ∀ v, Ω'.lookup π.pos = some v → ¬ v.VisibleAlong π.projs)
    (hnA : ∀ (v : Value) (Q R U : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty)
      (β : Option Lifetime) (τ_f : BC.Ty) (c : Value), Ω'.lookup π.pos = some v →
      v.VisibleAlong Q → Read v Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
      Q ++ .loan :: .loan :: R ≠ π.projs ++ U)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  have hnv' := hnv
  obtain ⟨hl, hwr, hΩ⟩ := hw
  rename_i root₀ out
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hro : Read r₀ π.projs old := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hnvo : ¬ out.VisibleAlong π.projs := hnv' out (Env.lookup_update_self hl)
    have hQ : ∀ U, Q ≠ π.projs ++ U := by
      intro U hU
      subst hU
      exact hnvo ((Read.visibleAlong_append hwr.readback U).mp hvis).1
    by_cases hext : ∃ U, Q ++ .loan :: .loan :: R = π.projs ++ U
    · obtain ⟨U, hU⟩ := hext
      exact (hnA out Q R U a τ_p₁ τ_c₁ β τ_f c (Env.lookup_update_self hl) hvis hrK hU).elim
    have hS : ∀ U, Q ++ .loan :: .loan :: R ≠ π.projs ++ U := fun U hU => hext ⟨U, hU⟩
    obtain ⟨rK, hrK₀, hrelK⟩ := hwr.read_back_nonext hro hQ hrK
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
      rcases hrelK with rfl | ⟨T, hT, hwT, -⟩
      · exact ⟨c, rfl⟩
      · cases T with
        | nil => exact (hQ [] (by rw [hT]; simp)).elim
        | cons e T => exact Write.cons_inv_activatedResLoan hwT
    subst hc₀
    obtain ⟨rM, hrM₀, hrelM⟩ := hwr.read_back_nonext hro hS hrM
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, rM = .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀ := by
      rcases hrelM with rfl | ⟨T, hT, hwT, -⟩
      · exact ⟨w, rfl⟩
      · cases T with
        | nil => exact (hS [] (by rw [hT]; simp)).elim
        | cons e T =>
            obtain ⟨u₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
            exact ⟨u₀, rfl⟩
    subst hw₀
    exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
      ((hwr.visibleAlong_nonext hQ).mp hvis) hrK₀ hrM₀ (hwr.pinAlong_back hpa hS) hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa hst hb hh

/-- A forget blocker blocks weak pinning (for any lifetimes). -/
theorem pinBlocksW_of_fb {H : Lifetime → Prop} {u : Value} (h : u.IsForgetBlocker) :
    u.PinBlocksW H := by
  cases u with
  | bot => exact ⟨trivial, rfl⟩
  | deadMutBorrow => exact ⟨trivial, rfl⟩
  | deadShrBorrow => exact ⟨trivial, rfl⟩
  | virtualMutLoan => exact ⟨trivial, rfl⟩
  | cyclicResLoan => exact ⟨trivial, rfl⟩
  | _ => exact absurd h (by simp [Value.IsForgetBlocker])

/-- A reserved loan entered along a pin path is reserved. -/
theorem resLoanFlag_true_of_pin {c u : Value} {P₁ P₂ : PathElems} {e : PathElem} {r : LoanId}
    (hpa : c.PinAlong (P₁ ++ e :: P₂)) (hu : Read c P₁ u) (hid : u.resLoanId = some r) :
    u.resLoanFlag = some (r, true) := by
  obtain ⟨d, hpc, -⟩ := Value.pinAlong_cons.mp (Value.PinAlong.append_left hpa hu)
  cases u with
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      simp only [Value.resLoanId, Option.some.injEq] at hid
      subst hid
      cases res with
      | true => rfl
      | false => simp [Value.pinChildAt] at hpc
  | _ => simp [Value.resLoanId] at hid

/-- Proof-only (round m623B): **the obligations of RC-ALL-X at a visible activated reserved LOAN on
    top** (ANCH-N, `reports/bc3-wI-m622.md` cp. 3 item 2, `reports/bc3-wC-m624.md` cp. 2): when the
    first opaque node of the violator's path is a VISIBLE activated reserved loan, the run's write of
    its content keeps the current frame's anchor form at `G₀ = Γ.live ∪ prot Γ Ω` and the
    dead-region protection. Explicit hypothesis of `RCA623.exitRCCand_all`, to be discharged by the
    weakened `Env.CurAnchHard_m205B` (m624C's `anchW_of_view` with m620A's `subj_view`). -/
def ArlTopGateA (A : Value → Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (root : Value) (Q : PathElems) : Prop :=
  ∀ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (c₀ c' out : Value) (κ : BC.Ty),
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) →
    (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀).actStored = some κ →
    Write root (Q ++ [.loan]) c' out → c'.toBC = κ → Sat D c' →
    Carry0 D Δ Γ Ω (Ω.update i out) →
    (A root → A out) ∧
    (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ (Ω.update i out))

/-- Proof-only (round m627B, RC-SPLIT): `Env.ExitRCOut_m613B` with its anchor-form gate abstracted
    to a predicate `A` on the root (`Env.ExitRCOut_m613B` is `ExitRCOutA` at
    `A := (·.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω))`), so the producer below does not read the
    `ExitLive` definitions. -/
def ExitRCOutA (A : Value → Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (e : PathElem) (K K' c c' : Value),
    Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c' ∧
    ((∀ a τ_p₁ τ_c₁ β τ_f c₀, K' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨ (A root → A out)) ∧
    Ω' = Ω.update i out ∧
    Ω'.rlTrueCount ≤ Ω.rlTrueCount ∧ Ω'.openMbCount ≤ Ω.openMbCount ∧
    (Ω'.rlTrueCount < Ω.rlTrueCount ∨ Ω'.openMbCount < Ω.openMbCount ∨
      ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω'.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧
        ((α₀ ∈ Ω'.hidden ∧ α₀ ∉ Env.prot Γ Ω' ∧ ¬ Ω'.InsideFoldedHidingChain π α₀) ∨
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω') ∅ v_c.toBC τ_p))

/-! ### Dead-goodness below a G_vis node (round m627B, R-a of `reports/bc3-wI-m626.md`)

`RC617.actStored_deadGood` / `Env.foldField_deadGood_m621B` start from the ROOT's dead-good view
(an `E` root); here they start from any dead-good node at a prefix of the pin path (the
`Env.TrigGVis_m471B` node of a hard root's cover). -/

/-- A node read along a pin path below a dead-good node of a named root is dead-good in `Γ^Ω`. -/
theorem deadGood_below_m627B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[p]? = some (.named x, root)) {Q₀ R : PathElems}
    {n u : Value} (hpa : root.PinAlong (Q₀ ++ R)) (hrn : Read root Q₀ n)
    (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) (hr : Read root (Q₀ ++ R) u) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) u.toBC := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  obtain ⟨m, hm, hmr⟩ := Read.split hr
  cases Read.det hm hrn
  obtain ⟨Α₂, hwfn⟩ := (hwfL.bindingsWf _ hmem).read hrn hD
  exact Value.deadGood_pinAlong_m256A hD (Value.PinAlong.append_left hpa hrn) hmr hwfn
    (Read.anchorsHidden hrn (Value.PinAlong.prefix hpa).bot_not_mem (hhw.2.2.2 _ _ hmem))
    (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨p, Q₀⟩) hl hrn).hidden_subset η hη))) hdg

/-- The stored type of a dead-good activated node is dead-good. -/
theorem actStored_deadGood_m627B {Δ : TyVarCtx} {G : BC.LftCtx} {u : Value} {τ_s : BC.Ty}
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC G u.toBC) (hs : u.actStored = some τ_s) :
    BC.Ty.DeadGood_m256A D Δ.toBC G τ_s := by
  cases u with
  | activatedResBorrow a τ_p β τ_f w =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hg ⊢
      exact hg.along (.resBorrow .nil)
  | activatedResLoan a τ_p τ_c β τ_f c =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hg ⊢
      exact hg.along (.resLoan .nil)
  | _ => simp [Value.actStored] at hs

/-- The field instance of a dead-good fold read along a pin path of a named root is dead-good
    (the tail of `Env.foldField_deadGood_m621B`, from the fold's own dead-goodness). -/
theorem foldField_deadGood_m627B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) {Q : PathElems} (hpQ : root.PinAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {k : Nat}
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hwfL.bindingsWf _ hmem
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  simp only [Value.toBC, coe_list_ofOpt_m256A] at hg
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK hwfr hQs
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -, -, -, -, -⟩ := hwfK
  cases hT.unique hT'
  have hηs : ∀ g ∈ ηs.map some, ¬ BC.LftDead (Env.hctx Γ Ω) g := by
    intro g hg' hd
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    have hlive : η ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨p, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
    cases hd with
    | emptyDead h => cases h
    | dead h hn =>
        cases h
        exact hn hlive
  exact hg.along (.adt hT (by simpa using (hex rfl).1) hηs (List.getElem?_eq_getElem hk') .nil)

/-- **RC-ALL-X at a G_vis-covered violator, `ExitLive`-free form** (round m623B's `exitRCCand_all`,
    generalized in round m627B — R-a of `reports/bc3-wI-m626.md` — and stated for RC-SPLIT on the
    walk violator's fields, with the anchor-form gate abstracted to `A`, so it reads no `ExitLive`
    definition): at EVERY current-frame walk violator whose path has a dead-good VISIBLE node at a
    prefix (`Env.TrigGVis_m471B`: the root itself at an `E` root, `RCA623.gvis_of_E`; the exit
    cover's node at a hard root, `RCA623.gvis_of_violator`), the run of RC-W at the first opaque
    node of its path (`RCA623.run_allW`) is an RC-X outcome. Every field of `Env.ExitRCWrite_m613B`
    is proved from the run: the container / content subtypings and keep facts (`KeptW` at the
    content), J-LEAF (pin-path subjects by `M614I.subj_end`, off-pin ones by `M614I.fks_end` +
    `M624C.fksMain_offPin`: FB-FULL is empty), F‴ₕ (`M614I.fb_killView`, the kept pinned / cyclic
    contents by the source's F‴ₕ), the cover (the G_vis node, at a prefix of the first opaque node,
    so its BC view is kept by the invisible write), the dead-region protection (no subject below the
    write unless the top node is a visible activated reserved loan); progress by forward tracking
    (`M`'s image normalized at a pin path with its full form — the content's stored type is
    dead-good below the G_vis node — or a count drops). Hypotheses beyond the violator:
    `Env.PmbAnchorsHidden` and F‴ₕ at the state (fields of the exit kit / End kit), and
    `ArlTopGateA` at a visible activated reserved loan on top (ANCH-N; NOT discharged by `E x`). -/
theorem exitRCOut_core {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrd : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hpaV : root.PinAlong π.projs)
    (hpnV : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hαh0 : α₀ ∈ Ω.hidden) (hαp0 : α₀ ∉ Env.prot Γ Ω) (hvh0 : α ∈ Ω.hidden)
    (hcf0 : ∀ P₁ S₁, π.projs = P₁ ++ S₁ → Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, P₁⟩)
    (hcur : ¬ Ω.OutsideCurFrame π) (hG : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root π.projs)
    (hpmb : Env.PmbAnchorsHidden Γ Ω)
    (hfvh : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (A : Value → Prop)
    (hARL : ∀ Q, root.VisibleAlong Q → ArlTopGateA A D Δ Γ Ω π.pos root Q) :
    ∃ Ω', ExitRCOutA A D Δ Γ Ω Ω' := by
  have hcore := hinv.toCore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hwf.bindingsWf _ hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hhw.2.2.1 x root hmem] at hm
    simp at hm
  have hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hαh0, hαp0⟩
  rcases RC608.frontier hrd hpaV with hvis | ⟨Q, e, P, X, c, hP, hvQ, hrX, hpc, hnF, hrc, -⟩
  · exfalso
    exact hX α hvh0 (Read.toBC_lifetimes_subset hrd hvis (view_mem_toBC (ℓ := ℓ)
      (α₀ := α₀) (y := α) (τ_p_0 := τ_p_0) (τ_p := τ_p) (w := w)))
  have hπ' : π.projs = (Q ++ [e]) ++ P := by rw [hP]; simp
  /- the G_vis node lies at a prefix of the first opaque node -/
  obtain ⟨Q₀, R₀, n, hW, hvQ₀, hrn, hdg⟩ := hG
  obtain ⟨R₀', hR₀'⟩ : ∃ R₀', Q = Q₀ ++ R₀' := by
    rcases List.append_eq_append_iff.mp (hW.symm.trans hP) with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
    · exact ⟨a', h1⟩
    · cases c' with
      | nil => exact ⟨[], by simpa using h1.symm⟩
      | cons e' c'' =>
          exfalso
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨he, -⟩ := h2
          rw [h1, ← he] at hvQ₀
          have hvis' := (Read.visibleAlong_append hrX (e :: c'')).mp hvQ₀
          obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp hvis'.2
          rw [hnF] at hd'
          cases hd'
  have hpaQ : root.PinAlong (Q ++ [e]) :=
    Value.PinAlong.prefix (B := P) (by rw [← hπ']; exact hpaV)
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := [e]) hpaQ
  obtain ⟨κ, hcont, hcomp⟩ := cont_of_opaque hcore hget hrX hpQ hpc hnF
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  have hrAll : Read root (Q ++ [e]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  obtain ⟨c'', out, hw, hto, hsat, h0, hmc, hk⟩ := run_allW (D := D) Δ Γ _ _ (Q ++ [e]) Ω.loanSet
    (.inl rfl) (fun cw hcw => EnvRead.loanSet_subset (EnvRead.base (π := ⟨π.pos, Q ++ [e]⟩) hl hcw))
    rfl rfl hcore hlt hget hpaQ hcont
  obtain ⟨c₂, hc₂, hkc⟩ := hk c hrAll
  obtain rfl := Read.det hw.readback hc₂
  have hαX : ∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α X [e] = Α := by
    intro Θ Α
    rcases hcomp with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, -, -⟩
    · cases X with
      | activatedResBorrow => rfl
      | activatedResLoan => rfl
      | _ => simp [Value.actStored] at hs
    · simp only [Value.alphaAt]
      split <;> rfl
  rw [Value.alphaAt_append hrX, hαX] at hkc
  /- the target state -/
  have hget' : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) :=
    bindings_update_self hget
  have hl' : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget']
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update π.pos out).bindings := List.mem_of_getElem? hget'
  have hcore' := h0.core
  have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.update π.pos out) := by
    simpa only [Env.consAnonList_nil] using hcore'.core.wellFormedAndLive
  have hhw' : Env.HiddenWf Γ (Ω.update π.pos out) := hcore'.hiddenWf
  have hhid : (Ω.update π.pos out).hidden = Ω.hidden := h0.hidden_m627B
  have hanc : (Ω.update π.pos out).anchors = Ω.anchors := h0.anchors_m627B
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hhid]) fun q => by rw [hanc]
  have hP' : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hpmb' : Env.PmbAnchorsHidden Γ (Ω.update π.pos out) := h0.pmb_m627B hpmb
  obtain ⟨hcomp', hpc', hnv', htoX, -⟩ := Comp.set_self (c' := c'') hpc hcomp
  have hwc : Write X [e] c'' (X.setChildTuD e c'') := Write.of_cons_tuD hcX (.base rfl rfl)
  have hwK : Write root Q (X.setChildTuD e c'') out := lift_child hrX hcX hw
  have hpaW : out.PinAlong (Q ++ [e]) := Write.pinAlong hw hpaQ
  have hvQ' : out.VisibleAlong Q := (Write.visibleAlong_iff hwK _ (fun e' S h => by
    have := congrArg List.length h
    simp at this)).mpr hvQ
  have hnvW : ¬ out.VisibleAlong (Q ++ [e]) := fun hvo => by
    have h₁ := ((Read.visibleAlong_append hwK.readback [e]).mp hvo).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h₁
    rw [hnv'] at hd
    cases hd
  have htoOut : out.toBC = root.toBC := hwK.toBC_congr hrX htoX
  /- the container facts -/
  have hct : X.IsContentContainer ∧ (X.setChildTuD e c'').IsContentContainer := by
    rcases hcomp with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, -, -⟩
    · obtain ⟨h1, h2⟩ := Value.actStored_contentContainer hs c''
      refine ⟨h1, ?_⟩
      cases X with
      | activatedResBorrow => exact h2
      | activatedResLoan => exact h2
      | _ => simp [Value.actStored] at hs
    · exact ⟨by simp [Value.IsContentContainer], by simp [Value.IsContentContainer,
        Value.setChildTuD]⟩
  have hwfX : X.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrX hwfr (Value.PinAlong.foldedSpine Q hpQ)
  have hwfK' : (X.setChildTuD e c'').WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    have h₁ := Value.WellFormed.read_at_spine hwK.readback (hwf'.bindingsWf _ hmem')
      (Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := [e]) hpaW))
    rw [hK, Value.alphaAt_write_self hwK] at h₁
    exact h₁
  have hsubK : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet X
      (X.setChildTuD e c'') := by
    rcases hcomp with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, hT, hk', rfl⟩
    · have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          c''.toBC κ := by
        rw [hto]
        exact .reflOld rfl
      have h := Subtype.actSet hs hcX hwfX hkc.1 hre
      cases X with
      | activatedResBorrow => exact h
      | activatedResLoan => exact h
      | _ => simp [Value.actStored] at hs
    · have hkv : k < vs.length := by
        simp only [Value.pinChildAt] at hpc
        exact (List.getElem?_eq_some_iff.mp hpc).1
      have hcv : c = vs[k] := by
        simp only [Value.childAt] at hcX
        exact (List.getElem?_eq_some_iff.mp hcX).2.symm
      subst hcv
      have hfty : ∀ T_d', D.HasTypeDecl T T_d' →
          ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Compat D c''.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] ∧
            BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
              c''.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
        intro T_d' hT' hk''
        obtain rfl := hT.unique hT'
        refine ⟨?_, ?_⟩
        · rw [hto]
          exact BC.Compat.reflOld rfl
        · rw [hto]
          exact .reflOld rfl
      exact (Value.WellFormed.replaceFoldedField_at_m109C hwfX hkv hfty
        (M622I.foldField_wf hkv hwfK')
        (EnvRead.loanSet_subset (EnvRead.base (π := ⟨π.pos, Q⟩) hl hrX)) hkc.1).2
  have halc : c.AllValidLifetimes (Env.hctx Γ Ω) :=
    hwf.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, Q ++ [e]⟩) hl hrAll)
  have hvl : c.VmlLive (Env.hctx Γ Ω) := VmlLive.of_allValidLifetimes halc
  have hval : c''.AllValidLifetimes (Env.hctx Γ Ω) := by
    have h₁ := hwf'.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, Q ++ [e]⟩) hl' hw.readback)
    rwa [hK] at h₁
  have hcf := hcf0 (Q ++ [e]) P hπ'
  /- the pre-wrap forms at the end of the run, and the target's current-frame positions -/
  have hfksE := fks_end hcore hinv.frozenKillSteps.preWrap hget hlt hrX hvQ hpc hcomp hpaQ hw hto
    hsat h0 hmc hpmb' (Q₀ := Q₀) (R₀ := R₀') hR₀' hrn hdg
  have hncur : ∀ U, ¬ (Ω.update π.pos out).OutsideCurFrame ⟨π.pos, (Q ++ [e]) ++ U⟩ := fun U => by
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
    exact Nat.not_le.mpr hlt
  have hpath : ∀ U : PathElems, (Q ++ [e]) ++ U = Q ++ e :: U := fun U => by simp
  have hpinOut : ∀ U, out.PinAlong ((Q ++ [e]) ++ U) → c''.PinAlong U := fun U hpa =>
    Value.PinAlong.append_left hpa hw.readback
  /- J-LEAF: pin-path subjects by (R) at the end of the run, the others by the pre-wrap forms
     (their live premise cannot hold off a pin path: FB-FULL is empty) -/
  have hjleaf : ∀ (U : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), Read c'' U (.mutBorrow ℓ' β₀ β σ_0 σ u) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) ⟨π.pos, (Q ++ [e]) ++ U⟩ β₀ β σ u := by
    intro U ℓ' β₀ β σ_0 σ u hr
    refine ⟨fun hnv hsub hhc => ?_, fun a _ _ hout => absurd hout (hncur U)⟩
    have hβ : β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) := by
      rcases hsub with h | ⟨hout, -⟩
      · exact h
      · exact absurd hout (hncur U)
    by_cases hpin : c''.PinAlong U
    · have hfull := subj_end hcore hget hrX hvQ hpc hcomp hpaQ hw hto hsat h0 (Q₀ := Q₀) (R₀ := R₀')
        hR₀' hrn hdg hpin hr hβ (by rw [← hpath]; exact hhc)
      exact ⟨fun _ => hfull, (forms_of_full hfull).2⟩
    · obtain ⟨hf, hkl⟩ := hfksE ⟨π.pos, (Q ++ [e]) ++ U⟩ ℓ' β₀ β σ_0 σ u
        ⟨.base hl' (hw.readback.append hr), hnv, .inl hβ, hhc⟩
      refine M624C.fksMain_offPin (fun x₁ r hg hpa => hpin ?_) hf hkl
      rw [hget'] at hg
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
      exact hpinOut U hpa
  /- F‴ₕ: pin-path subjects by their full form, forget-blocked ones by their kill form at the
     view, kept pinned / cyclic contents by the source's F‴ₕ -/
  have hch : ∀ a, Env.chain (Ω.update π.pos out) a = Env.chain Ω a :=
    Env.chain_congr_perm (fun a => by rw [hhid]) (fun q => by rw [hanc])
  have hfvhG : ∀ (U : PathElems) (ℓ' : LoanId) (β₀ a : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
      Read c'' U (.mutBorrow ℓ' β₀ (some a) σ_0 σ u) → β₀ ∈ Ω.hidden.toFinset →
      β₀ ∉ Env.prot Γ Ω → a ≠ β₀ →
      ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨π.pos, (Q ++ [e]) ++ U⟩ β₀ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ u σ := by
    intro U ℓ' β₀ a σ_0 σ u hr hh hp hne hhc
    have hβ : β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) := by
      rw [hhid, hP']
      exact Finset.mem_sdiff.mpr ⟨hh, hp⟩
    have hrM : Read out ((Q ++ [e]) ++ U) (.mutBorrow ℓ' β₀ (some a) σ_0 σ u) :=
      hw.readback.append hr
    by_cases hpin : c''.PinAlong U
    · have hfull := subj_end hcore hget hrX hvQ hpc hcomp hpaQ hw hto hsat h0 (Q₀ := Q₀) (R₀ := R₀')
        hR₀' hrn hdg hpin hr hβ (by rw [← hpath]; exact hhc)
      rw [hK] at hfull
      unfold HasType at hfull ⊢
      exact BC.Subtype.mono (BC.Ctx.Le.kill_self _ (some a)) hfull
    · /- a target fold on the path hiding `β₀`'s chain would make it exempt -/
      have hifhc : ∀ b, (b = β₀ ∨ b ∈ Env.chain Ω β₀) →
          out.InsideFoldedHidingAlong ((Q ++ [e]) ++ U) b → False := by
        rintro b hb ⟨Qa, ea, Sa, Ta, na, αa, τsa, υa, ηa, ζa, φa, hPa, hra, hηa⟩
        refine hhc ⟨⟨π.pos, Qa⟩, ea, Sa, Ta, na, αa, τsa, υa, ηa, ζa, φa, rfl, hPa, .base hl' hra, ?_⟩
        rcases hb with rfl | hb
        · exact .inl hηa
        · exact .inr ⟨b, hηa, by rw [hch]; exact hb⟩
      /- the source's borrow, kept: F‴ₕ at the source -/
      have hkept : ∀ Ps : PathElems, Read root Ps (.mutBorrow ℓ' β₀ (some a) σ_0 σ u) →
          ¬ root.PinW (fun η => η = β₀ ∨ η ∈ Env.chain Ω β₀) Ps →
          ¬ Ω.VisiblePath ⟨π.pos, Ps⟩ →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ u σ := by
        intro Ps hPs hnpw hinvis
        rcases (hmc.origin_m627B (fun η => η = β₀ ∨ η ∈ Env.chain Ω β₀)).1 ((Q ++ [e]) ++ U)
            ⟨ℓ', β₀, some a, σ_0, σ, u.toBC⟩ u hrM rfl with
          ⟨P₀, w₀, hr₀, hw₀, hH, -, -⟩ | ⟨P₀, α', τ', w₀, hr₀, hpw, -⟩ | hF | ⟨b, hb, hhb⟩
        · have hPP : (⟨π.pos, P₀⟩ : Path) = ⟨π.pos, Ps⟩ :=
            hwf.borrowUnique (EnvRead.base hl hPs) (EnvRead.base hl hr₀) rfl rfl
          have hPP' : P₀ = Ps := congrArg Path.projs hPP
          subst hPP'
          have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨π.pos, P₀⟩ β₀ := by
            intro hi
            obtain ⟨b', v', hb', Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩ :=
              Env.insideFoldedHidingChain_iff_value.mp hi
            have hb'' : Ω.bindings[π.pos]? = some (b', v') := hb'
            rw [hget] at hb''
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
            rcases hη with hη | ⟨η, hη, hηc⟩
            · exact hifhc β₀ (.inl rfl) (hH β₀ ⟨Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩)
            · exact hifhc η (.inr hηc) (hH η ⟨Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩)
          have ht := hfvh ⟨π.pos, P₀⟩ ℓ' β₀ a σ_0 σ w₀ (EnvRead.base hl hr₀) hinvis
            hh hp hne hex₀
          have hw' : w₀.toBC = u.toBC := hw₀
          unfold HasType at ht ⊢
          rw [← hw']
          exact ht
        · have hPP : (⟨π.pos, P₀⟩ : Path) = ⟨π.pos, Ps⟩ :=
            hwf.borrowUnique (EnvRead.base hl hPs) (EnvRead.base hl hr₀) rfl rfl
          have hPP' : P₀ = Ps := congrArg Path.projs hPP
          subst hPP'
          exact absurd hpw hnpw
        · obtain ⟨Qf, ef, Rf, uf, hPf, huf, hbf⟩ := hF
          rw [hPf] at hrM
          obtain ⟨uf', huf', hrest⟩ := Read.split hrM
          cases Read.det huf' huf
          obtain ⟨cf, hcf, hRf⟩ := Read.cons_iff.mp hrest
          have h := fb_killView hcore' hpmb' hget' huf hcf (.inl hbf) hRf hβ
          rwa [hK] at h
        · exact (hifhc b hb hhb).elim
      obtain ⟨P₁, e₂, P₂, u₁, d, rfl, -, hu, hud, hnp, hdP⟩ := not_pinAlong_split hpin hr
      have hu' : Read out ((Q ++ [e]) ++ P₁) u₁ := hw.readback.append hu
      rcases nonPin_cases hud hnp with hb | ⟨name, rfl⟩ |
          ⟨ℓp, αp, βp, a1, a2, a3, rfl, rfl⟩ | ⟨ℓc, Αc, αc, a1, a2, a3, a4, rfl, rfl⟩
      · have h := fb_killView hcore' hpmb' hget' hu' hud hb hdP hβ
        rwa [hK] at h
      · exact absurd (var_frozen hcore' hget' hu' hdP) (not_frozen hhw' hβ)
      · obtain ⟨Q₀', β₀', β'_c, σ_p, σ_c, w_c, hr₀, -, rfl⟩ := hmc.pmbExact_m627B.read hu'
        refine hkept (Q₀' ++ .deref :: P₂)
          (hr₀.append (Read.cons_iff.mpr ⟨w_c, rfl, hdP⟩)) (fun hpw => ?_) ?_
        · exact hpw Q₀' .deref P₂ _ rfl hr₀
            (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])
        · rintro ⟨x', v', hv', hvis⟩
          have hv'' : Ω.bindings[π.pos]? = some (.named x', v') := hv'
          rw [hget] at hv''
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
          exact RC608.not_visible_of_opaque hr₀ rfl hvis
      · obtain ⟨Q₀', β, σ_p_0, σ_p, σ_c_0, σ_c, hr₀⟩ := hmc.cyclic_m627B hu'
        refine hkept (Q₀' ++ .cycle :: P₂)
          (hr₀.append (Read.cons_iff.mpr ⟨d, rfl, hdP⟩)) (fun hpw => ?_) ?_
        · exact hpw Q₀' .cycle P₂ _ rfl hr₀
            (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])
        · rintro ⟨x', v', hv', hvis⟩
          have hv'' : Ω.bindings[π.pos]? = some (.named x', v') := hv'
          rw [hget] at hv''
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
          exact RC608.not_visible_of_opaque hr₀ rfl hvis
  /- the cover: the G_vis node, above the write, dead-good, its BC view kept -/
  obtain ⟨n', hrn', hton'⟩ : ∃ n', Read out Q₀ n' ∧ n'.toBC = n.toBC := by
    rw [hR₀'] at hwK hrX
    obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hwK
    obtain rfl := Read.det hr₁ hrn
    obtain ⟨m, hm, hmX⟩ := Read.split hrX
    obtain rfl := Read.det hm hrn
    exact ⟨v₁', hw₀.readback, Write.toBC_congr hw₁ hmX htoX⟩
  have hvQ₀' : out.VisibleAlong Q₀ := by
    have h₁ := hvQ'
    rw [hR₀'] at h₁
    exact ((Read.visibleAlong_append hrn' R₀').mp h₁).1
  have hcov : ∀ (U : PathElems) (ℓ' : LoanId) (β₀ α' : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
      Read c'' U (.mutBorrow ℓ' β₀ (some α') σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω →
      α' ∈ Ω.hidden → α' ∉ Env.prot Γ Ω →
      Env.CovAt_m437A D Δ (Env.hctx Γ Ω) out ((Q ++ [e]) ++ U) α' σ u :=
    fun U _ _ _ _ _ _ _ _ _ _ _ => .inr ⟨Q₀, R₀' ++ [e] ++ U, n', by rw [hR₀']; simp, hvQ₀',
      hrn', by rw [hton']; exact hdg⟩
  /- the anchor-form gate and the dead-region protection: by the top node's kind -/
  have hbot : PathElem.bot ∉ Q ++ [e] := (Value.PinAlong.foldedSpine _ hpaQ).var_bot_not_mem.2
  obtain ⟨hgate, hadr⟩ : ((∀ a τ_p₁ τ_c₁ β τ_f c₀,
        X.setChildTuD e c'' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨ (A root → A out)) ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ (Ω.update π.pos out)) := by
    by_cases hXarl : ∃ a τ_p₁ τ_c₁ β τ_f c₀, X = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀
    · obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, c₀, rfl⟩ := hXarl
      rcases hcomp with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, hX', -⟩
      · obtain ⟨hg, hd⟩ := hARL Q hvQ a τ_p₁ τ_c₁ β τ_f c₀ c'' out κ hrX hs hw hto hsat h0
        exact ⟨.inr hg, hd⟩
      · cases hX'
    · have hXK : ∀ a τ_p₁ τ_c₁ β τ_f c₀,
          X.setChildTuD e c'' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
        intro a τ_p₁ τ_c₁ β τ_f c₀ he
        rcases hcomp with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -⟩
        · cases X with
          | activatedResLoan a' τ_p' τ_c' β' τ_f' c' => exact hXarl ⟨_, _, _, _, _, _, rfl⟩
          | activatedResBorrow => simp [Value.setChildTuD] at he
          | _ => simp [Value.actStored] at hs
        · simp [Value.setChildTuD] at he
      refine ⟨.inl hXK, fun S hS => ?_⟩
      · refine adrWrite (π := ⟨π.pos, Q ++ [e]⟩) hS (.base hl hrAll) (.base hl hw rfl)
          (fun v hv' => by
            rw [hl'] at hv'
            cases hv'
            exact hnvW)
          (fun v Qa R U a τ_p₁ τ_c₁ β τ_f c₀ hv' hvQa hrA heq => ?_) hK hhid hP'
        rw [hl'] at hv'
        cases hv'
        have hnaA : ¬ out.VisibleAlong (Qa ++ [.loan]) := fun hvo => by
          have h₁ := ((Read.visibleAlong_append hrA [.loan]).mp hvo).2
          obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h₁
          simp [Value.visibleChildAt] at hd
        obtain ⟨rfl, rfl⟩ := firstInvisible_eq (S := .loan :: R) (U := U) hvQa hvQ' hnaA hnvW
          (by rw [heq]; simp)
        exact hXK _ _ _ _ _ _ (Read.det hwK.readback hrA)
  /- the counts -/
  have hsp : root.FoldedSpineAlong (Q ++ [e]) := Value.PinAlong.foldedSpine _ hpaQ
  have hrlE : (Ω.update π.pos out).rlTrueCount + c.rlTrueCount =
      Ω.rlTrueCount + c''.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨π.pos, Q ++ [e]⟩) (.base hl hrAll) (.base hl hw rfl)
  have hmbW := hw.openMbCount_add hrAll hbot hsp.noVml
  have hmbE := RC608.openMbCount_update_add (out := out) hget
  have huc : RC608.LoanUniqueIn c :=
    RC608.LoanUniqueIn.of_envRead hwf.toWellFormed (EnvRead.base (π := ⟨π.pos, Q ++ [e]⟩) hl hrAll)
  have huc' : RC608.LoanUniqueIn c'' := RC608.LoanUniqueIn.of_envRead hwf'.toWellFormed
    (EnvRead.base (π := ⟨π.pos, Q ++ [e]⟩) hl' hw.readback)
  obtain ⟨hmbc, hfwd⟩ := RC608.Subtype.fwd (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) hkc.1 hvl
  obtain ⟨hrlc, hrlS⟩ := RC608.rlTrueCount_le
    (fun r hr => (RC608.Subtype.origin hkc.1 hvl).2 r (.inl hr)) hkc.2.1 huc huc'
  /- progress: forward tracking of `M` -/
  have hpinM : c.PinW (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P :=
    RC608.pinW_of_pinnable (RC608.pinnable_suffix (by rw [← hπ']; exact hpnV) hrAll)
  have hvar : PathElem.var ∉ P := fun h' =>
    (Value.PinAlong.foldedSpine _ hpaV).var_bot_not_mem.1 (by rw [hπ']; simp [h'])
  have hpaC : c.PinAlong P := Value.PinAlong.append_left (by rw [← hπ']; exact hpaV) hrAll
  have hprog : (Ω.update π.pos out).rlTrueCount < Ω.rlTrueCount ∨
      (Ω.update π.pos out).openMbCount < Ω.openMbCount ∨
      ∃ (π₁ : Path) (x₁ : String) (root₁ : Value) (ℓ₁ : LoanId) (β₀ : Lifetime)
        (σ_0 σ : BC.Ty) (v_c : Value),
        (Ω.update π.pos out).bindings[π₁.pos]? = some (.named x₁, root₁) ∧
        Read root₁ π₁.projs (.mutBorrow ℓ₁ β₀ none σ_0 σ v_c) ∧ root₁.PinAlong π₁.projs ∧
        ¬ root₁.VisibleAlong π₁.projs ∧
        ((β₀ ∈ (Ω.update π.pos out).hidden ∧ β₀ ∉ Env.prot Γ (Ω.update π.pos out) ∧
            ¬ (Ω.update π.pos out).InsideFoldedHidingChain π₁ β₀) ∨
          BC.Subtype D Δ.toBC (Env.hctx Γ (Ω.update π.pos out)) ∅ v_c.toBC σ) := by
    rcases hfwd P ℓ α₀ (some α) τ_p_0 τ_p w hrc hpinM hvar with
      hlt' | ⟨P', μ', τ_p', w', hr', hpw', hvar', -, hRL⟩
    · exact .inr (.inl (by omega))
    by_cases hpin' : c''.PinAlong P'
    · /- `M`'s image: normalized (the views argument), with its full form (dead-goodness) -/
      obtain ⟨Α₁, hwfM⟩ := (hwf'.bindingsWf _ hmem').read (hw.readback.append hr') hD
      have hle : BC.LftLe (Env.hctx Γ Ω) μ' (some α₀) := by
        rw [← hK]
        exact hwfM.1
      have hκ : ∀ y ∈ c''.toBC.lifetimes, y ∈ Ω.hidden → ¬ (y = α₀ ∨ y ∈ Ω.chain α₀) := by
        intro y hy hyh hHy
        rw [hto] at hy
        rcases hcomp with ⟨hs, -⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, hk', rfl⟩
        · exact hX y hyh (Read.toBC_lifetimes_subset hrX hvQ (Value.actStored_lifetimes_m473A hs hy))
        · rcases Finset.mem_union.mp (FoldExLink.fieldTypesExists_lifetimes_subset (T := T)
              (List.getElem?_eq_getElem hk') hy) with h | h
          · exact hX y hyh (Read.toBC_lifetimes_subset hrX hvQ (by rw [toBC_fold]; exact h))
          · refine hpnV Q (.field k) P _ hP hrX ?_
            simp only [Value.PinBlocks]
            exact ⟨y, by simpa [Value.ownHidden, Value.foldInfo] using List.mem_toFinset.mp h, hHy⟩
      have hμ := view_none hhw hsat hpin' hr' hpw' hα hle (hval.read hr').2.1 hκ
      subst hμ
      have hgκ : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) κ := by
        rcases hcont with ⟨X₁, hrX₁, hs, -, -⟩ |
          ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrK, -, -, hT, hk', rfl⟩
        · exact actStored_deadGood_m627B
            (deadGood_below_m627B hwf hhw hget (hR₀' ▸ hpQ) hrn hdg (hR₀' ▸ hrX₁)) hs
        · exact foldField_deadGood_m627B hwf hget hpQ hrK hT hk'
            (deadGood_below_m627B hwf hhw hget (hR₀' ▸ hpQ) hrn hdg (hR₀' ▸ hrK))
      have hwfc'' : c''.WellFormed D Δ (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ out (Q ++ [e])) := by
        have h₁ := Value.WellFormed.read_at_spine hw.readback (hwf'.bindingsWf _ hmem')
          (Value.PinAlong.foldedSpine _ hpaW)
        rw [hK] at h₁
        exact h₁
      have hah : c''.AnchorsHidden := Value.AnchorsHidden.of_anchorsDead_valid hval
        (hkc.2.2 (Read.anchorsDead_of_binding (Γ' := Env.hctx Γ Ω) hhw hmem hrAll hbot)).1
      have hhl : c''.HiddenLive (Env.hctx Γ Ω) := fun η hη => by
        have h₁ := (EnvRead.base (π := ⟨π.pos, Q ++ [e]⟩) hl' hw.readback).hidden_subset η hη
        rw [hhid] at h₁
        exact (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr h₁)
      have hgN := Value.deadGood_pinAlong_m256A hD hpin' hr' hwfc'' hah hhl (hto ▸ hgκ)
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hgN
      have hfull := hgN.apply (P := []) .nil (.emptyDead rfl)
      refine .inr (.inr ⟨⟨π.pos, (Q ++ [e]) ++ P'⟩, x, out, ℓ, α₀, τ_p_0, τ_p', w', hget',
        hw.readback.append hr', Value.PinAlong.append_read hpin' hpaW hw.readback,
        fun hvo => hnvW ((Read.visibleAlong_append hw.readback P').mp hvo).1, .inr ?_⟩)
      rw [hK]
      exact hfull
    · /- off a pin path: only below an unreserved reservation of a source reservation (the others
         block weak pinning): the `RL(true)` count drops -/
      obtain ⟨P₁, e₂, P₂, u₁, d, rfl, -, hu₁, hud, hnp, -⟩ := not_pinAlong_split hpin' hr'
      rcases nonPin_cases hud hnp with hb | ⟨name, rfl⟩ |
          ⟨ℓp, a1, a2, a3, a4, a5, rfl, rfl⟩ | ⟨ℓc, a1, a2, a3, a4, a5, a6, rfl, rfl⟩
      · rcases hb with hfb | ⟨r, hrf⟩
        · exact (hpw' P₁ e₂ P₂ u₁ rfl hu₁ (pinBlocksW_of_fb hfb)).elim
        · have hid : u₁.resLoanId = some r := by
            cases u₁ with
            | resLoan res ℓ₁ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ =>
                simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hrf
                simp [Value.resLoanId, hrf.1]
            | _ => simp [Value.resLoanFlag] at hrf
          obtain ⟨P₁', e', P₂', u', hPeq, hu', hid'⟩ := hRL r ⟨P₁, e₂, P₂, u₁, rfl, hu₁, hid⟩
          have hT : r ∈ RC608.rlT c :=
            RC608.mem_rlT_of_read hu' (resLoanFlag_true_of_pin (hPeq ▸ hpaC) hu' hid')
          have hnT : r ∉ RC608.rlT c'' := fun h =>
            RC608.rlT_disjoint huc' h (Read.mem_resFalseLoans hu₁ hrf)
          have := hrlS r hT hnT
          exact .inl (by omega)
      · exfalso
        cases e₂ with
        | var => exact hvar' (by simp)
        | _ => simp [Value.childAt] at hud
      · exact (hpw' P₁ _ P₂ _ rfl hu₁ ⟨by simp [Value.PinBlocks], rfl⟩).elim
      · exact (hpw' P₁ _ P₂ _ rfl hu₁ ⟨by simp [Value.PinBlocks], rfl⟩).elim
  exact ⟨_, π.pos, x, root, out, Q, e, X, X.setChildTuD e c'', c, c'',
    { get := hget, cur := hlt, pin := hpaQ, readK := hrX, ct := hct.1, child := hcX,
      writeC := hwc, writeK := hwK, subK := hsubK, wfK := hwfK', toBC := htoX, ct' := hct.2,
      valid := hval, ack := hkc.2.2, res := hkc.2.1, varO := (RC608.Subtype.origin hkc.1 hvl).1,
      cf := hcf, jleaf := hjleaf, fvh := hfvhG, subC := ⟨_, _, hkc.1⟩, cov := hcov,
      adr := hadr },
    hgate, rfl, by omega, by omega, hprog⟩


/-! ### The consumer at EVERY current-frame violator (m626I's `Tests/M626IConsumerScratch.lean`)

P5c-H (`reports/bc3-wI-m626.md`, round R-b) redefines the exit cover `Env.WalkCov_m437A` to the
G_vis-only cover of the subject class without `ArlFml`; until then that cover is stated here as
`RCA623.WalkCovG` (m626I's `M626I.WalkCovG`, kernel-checked carried by every walk / exit step in
`Tests/M626IGCovScratch.lean`). -/

/-- The widened subject class (m626I's `M626I.CovSubjW`: `Env.CovSubj_m437A` minus `ArlFml`). -/
def CovSubjW (Γ : BC.LftCtx) (E : String → Prop) (Ω : Env) (π : Path) (x : String)
    (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π ∧ ¬ E x ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
    α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ α ∈ Ω.hidden ∧ α ∉ Env.prot Γ Ω ∧
    ¬ root.VisibleAlong π.projs

/-- The widened G_vis-only exit cover (m626I's `M626I.WalkCovG`). -/
def WalkCovG (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), CovSubjW Γ E Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root π.projs

end RCA623

/-! # Part 2 — on `ExitLive` definitions

`Env.WalkViolator`, `Env.ExitRCCand_m613B`, `Value.AnchMB(P)_m207B`: the anchor-form gate lemmas,
the `E`-root / hard-root G_vis nodes, and the wrappers of `RCA623.exitRCOut_core`. -/

namespace M622I

/-! ## The anchor-form gate (m622I cp. 1, `Tests/M622IAnchScratch.lean`) -/

/-- `Value.anchor_back_noCfgF_m477A` for a LEAF written node at an INVISIBLE position (any kind,
    activated reserved loans included). -/
theorem anchor_back_invis {root out nt : Value} {W : PathElems}
    (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none) (hnv : ¬ root.VisibleAlong W)
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value}
    (hvis' : out.VisibleAlong Q)
    (hrQ : Read out Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    ∃ Q₀ c₀, root.VisibleAlong Q₀ ∧ Read root Q₀ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∧
      (c₀ = c ∨ ∃ Z, W = Q₀ ++ .loan :: Z ∧ Write c₀ Z nt c) := by
  rcases hw.read_cases hrQ with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hWS, hSne, old', hold', hwo⟩
  · exact ⟨Q, c, (hw.visibleAlong_iff Q fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp hvis',
      hr₀, .inl rfl⟩
  · cases S with
    | nil =>
        rw [List.append_nil] at hvis'
        exact absurd ((hw.visibleAlong_iff W fun e' S' h' => by
          have := congrArg List.length h'
          simp at this).mp hvis') hnv
    | cons e T =>
        obtain ⟨-, hvS⟩ := (Read.visibleAlong_append hw.readback (e :: T)).mp hvis'
        obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvS
        rw [hv e] at hc'
        cases hc'
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwo
        refine ⟨Q, c₀, (hw.visibleAlong_iff Q fun e' S' h' => ?_).mp hvis', hold',
          .inr ⟨S, hWS, hwc⟩⟩
        have := congrArg List.length h'
        rw [hWS] at this
        simp at this

/-- `Value.AnchMB_m207B.write_noCfgGF_m477A` for a LEAF written node at an INVISIBLE position. -/
theorem anchMB_write_invis {G : Finset Lifetime} {root out nt : Value}
    {W : PathElems} (h : root.AnchMB_m207B G)
    (hw : Write root W nt out) (hv : ∀ e, nt.visibleChildAt e = none)
    (hnv : ¬ root.VisibleAlong W)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    out.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM
  obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := anchor_back_invis hw hv hnv hvis' hrQ
  rcases hrel with rfl | ⟨Z, -, hwc⟩
  · exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
  · cases Z with
    | nil =>
        have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
        exact absurd hc (hfml γ v)
    | cons e Z =>
        obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
        rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
          ⟨S, hZS, hSne, m, hm, hwm⟩
        · have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
            ((hwv.visibleAlong_iff R fun e S he => hdisj.left ⟨e :: S, he.symm⟩).mp
              hR.visibleAlong_m151D) hR.edges_m151D
          exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
        · cases S with
          | nil =>
              exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
          | cons e' S =>
              have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                hR.visibleAlong_m151D
              obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.right
              rw [hv e'] at hc'
              cases hc'
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e' S =>
              obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
              have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
                ((hwv.visibleAlong_iff R fun e'' S'' he => by
                  have := congrArg List.length he
                  rw [hZS] at this
                  simp at this).mp hR.visibleAlong_m151D) hR.edges_m151D
              exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- **A leaf write at an invisible position keeps the peeled part `mb`** (m622I's key lemma) — for
    every `G`, whatever the written node's kind (an activated reserved loan included). -/
theorem anchMBP_write_invis {G : Finset Lifetime} {root out nt : Value} {W : PathElems}
    (h : root.AnchMBP_m207B G) (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none) (hnv : ¬ root.VisibleAlong W) :
    out.AnchMBP_m207B G := by
  obtain ⟨W', hw', -, hvb⟩ := hw.peelW_m158I
  have hv' := Value.leaf_peelW_vis_m160A hv
  unfold Value.AnchMBP_m207B at h ⊢
  refine anchMB_write_invis h hw' hv' (fun h' => hnv (hvb h'))
    (fun γ v he => ?_) (fun ℓ α₀ α τ_p_0 τ_p w he => ?_)
  · have := hv' .loan
    rw [he] at this
    simp [Value.visibleChildAt] at this
  · have := hv' .deref
    rw [he] at this
    simp [Value.visibleChildAt] at this

/-- **The anchor-form gate (`hanch` of `Env.exitRCCand_of_norm_m617B`) at an INVISIBLE activated
    container** — of either kind (`RC617.anch_of_notArl` covers reserved borrows only). -/
theorem anch_of_invisible {root u : Value} {Q : PathElems} {κ : BC.Ty}
    (hs : u.actStored = some κ) (hnv : ¬ root.VisibleAlong Q) :
    ∀ c' out, Write root Q (u.actSet c') out →
      (∀ a τ_p₁ τ_c₁ β τ_f c₀, u.actSet c' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨
        ∀ G, root.AnchMBP_m207B G → out.AnchMBP_m207B G := by
  intro c' out hw
  refine .inr fun G hG => anchMBP_write_invis hG hw (fun e => ?_) hnv
  cases u with
  | activatedResBorrow =>
      cases e <;> simp [Value.actSet, Value.visibleChildAt]
  | activatedResLoan =>
      cases e <;> simp [Value.actSet, Value.visibleChildAt]
  | _ => simp [Value.actStored] at hs

/-- The same gate at a FOLD-FIELD container (any visibility: the new node is a folded ADT, no
    activated reserved loan) — the `.inl` disjunct. -/
theorem anch_fold {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    ∀ a τ_p₁ τ_c₁ β τ_f c₀,
      Value.adt T n false hd τs vs ηs ζ φ ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ :=
  fun _ _ _ _ _ _ he => by cases he

/-- (m622I cp. 8) **RC-ALL-X's head at every exit violator of an `E` root**: at a current-frame walk
    violator whose root is named in `E` (its BC view endable, hence dead-good in `Γ^Ω`: the root is the
    G_vis node), given `Env.PmbAnchorsHidden`, the run fires at the first opaque node of its path,
    with `rcw_at_trigger`'s whole conclusion (exact + saturated content, the FKS-free carry,
    `PmbAnchorsHidden`, and the FULL form of every pin-path subject of the new content). -/
theorem rcwExit_E {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x) (hpmb : Env.PmbAnchorsHidden Γ Ω) :
    ∃ (Q : PathElems) (e : PathElem) (P : PathElems) (X c : Value), π.projs = Q ++ e :: P ∧
      Read root Q X ∧ X.pinChildAt e = some c ∧ X.visibleChildAt e = none ∧ Read c P
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧
      ∃ out c' κ, Write root (Q ++ [e]) c' out ∧ M614I.Comp D X e κ ∧ c'.toBC = κ ∧ M614I.Sat D c' ∧
        Env.PostWalkCarry D Δ Γ Ω (Ω.update π.pos out) ∧
        Env.PmbAnchorsHidden Γ (Ω.update π.pos out) ∧ M614I.Carry0 D Δ Γ Ω (Ω.update π.pos out) ∧
        M614I.MbChain root out ∧
        ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
          (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
          β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) →
          ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨π.pos, Q ++ e :: S⟩ β₀ →
          HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ_p := by
  have hinv := hv.inv
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
    have hget := hv.get
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hendr : root.toBC.Endable D Δ.toBC Γ := by
    apply hv.endable x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hv.get
  have hwfr := hwfL.bindingsWf _ hmem
  have hw := (hwfr.weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hendH := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  have hdg := BC.Ty.Endable.deadGood_m256A hD hendH hw
  have hs : Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w :=
    ⟨hcur, hv.get, hv.read, hv.pinAlong, hv.pinnable, hv.init_hidden, hv.init_unprot⟩
  exact M614I.rcw_view_m622 hinv.toCore hinv.frozenKillSteps.preWrap hpmb hs hv.view_hidden
    (Q₀ := []) (R₀ := π.projs) (by simp) (Value.visibleAlong_nil _) (.base rfl rfl) hdg

end M622I

namespace RCA623

open M614I

variable {D : BC.DeclCtx}

/-- `ArlTopGateA` at the current frame's anchor form at `G₀ = Γ.live ∪ prot Γ Ω` (the gate of
    `Env.ExitRCOut_m613B`). -/
def ArlTopGate (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) (Q : PathElems) : Prop :=
  ArlTopGateA (fun v => v.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)) D Δ Γ Ω i root Q

/-- **The `E`-root G_vis node** (m622I; `M626I.gvis_of_violator`'s `E` branch,
    `Tests/M626IConsumerScratch.lean`): a current-frame walk violator of a root named in `E` has
    the root itself as its dead-good visible node (endable ⇒ dead-good in `Γ^Ω`). -/
theorem gvis_of_E {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x) :
    Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root π.projs := by
  have hinv := hv.inv
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
    have hget := hv.get
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hendr : root.toBC.Endable D Δ.toBC Γ := by
    apply hv.endable x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hv.get
  have hwfr := hwfL.bindingsWf _ hmem
  have hw := (hwfr.weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hendH := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  exact ⟨[], π.projs, root, by simp, Value.visibleAlong_nil _, .base rfl rfl,
    BC.Ty.Endable.deadGood_m256A hD hendH hw⟩

/-- **RC-ALL-X at a G_vis-covered violator** (`exitRCOut_core` at the walk violator's fields and the
    anchor form `Value.AnchMBP_m207B` at `G₀ = Γ.live ∪ prot Γ Ω`). -/
theorem exitRCCand_gvis {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S' : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hG : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root π.projs)
    (hpmb : Env.PmbAnchorsHidden Γ Ω)
    (hfvh : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hARL : ∀ Q, root.VisibleAlong Q → ArlTopGate D Δ Γ Ω π.pos root Q) :
    Env.ExitRCCand_m613B D Δ Γ Ω :=
  exitRCOut_core hv.inv hv.get hv.read hv.pinAlong hv.pinnable hv.init_hidden hv.init_unprot
    hv.view_hidden (fun _ _ hπ => hv.crossNonSubj_m230I hcur hπ) hcur hG hpmb hfvh _ hARL

/-- **RC-ALL-X at an `E` root** (round m623B's statement, kept): `exitRCCand_gvis` with the root as
    its G_vis node (`gvis_of_E`). -/
theorem exitRCCand_all {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S' : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x) (hpmb : Env.PmbAnchorsHidden Γ Ω)
    (hfvh : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hARL : ∀ Q, root.VisibleAlong Q → ArlTopGate D Δ Γ Ω π.pos root Q) :
    Env.ExitRCCand_m613B D Δ Γ Ω :=
  exitRCCand_gvis hv hcur (gvis_of_E hv hcur hE) hpmb hfvh hARL

/-- **G_vis at every current-frame exit-walk violator** (m626I's `M626I.gvis_of_violator`): `E`
    root — the root itself (`gvis_of_E`); hard root — the widened cover. -/
theorem gvis_of_violator {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hcov : WalkCovG D Δ Γ E Ω) :
    Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root π.projs := by
  by_cases hE : E x
  · exact gvis_of_E hv hcur hE
  · exact hcov π x root ℓ α₀ α τ_p_0 τ_p w ⟨hcur, hE, hv.get, hv.read, hv.pinAlong, hv.pinnable,
      hv.init_hidden, hv.init_unprot, hv.view_hidden, hv.view_unprot, hv.not_visible⟩

/-- **RC-ALL-X's head at EVERY current-frame exit violator, `E` root or hard root** (m626I's
    `M626I.rcwExit_all`; `M622I.rcwExit_E` with `E x` replaced by the widened cover). -/
theorem rcwExit_all {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hcov : WalkCovG D Δ Γ E Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) :
    ∃ (Q : PathElems) (e : PathElem) (P : PathElems) (X c : Value), π.projs = Q ++ e :: P ∧
      Read root Q X ∧ X.pinChildAt e = some c ∧ X.visibleChildAt e = none ∧ Read c P
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧
      ∃ out c' κ, Write root (Q ++ [e]) c' out ∧ M614I.Comp D X e κ ∧ c'.toBC = κ ∧ M614I.Sat D c' ∧
        Env.PostWalkCarry D Δ Γ Ω (Ω.update π.pos out) ∧
        Env.PmbAnchorsHidden Γ (Ω.update π.pos out) ∧ M614I.Carry0 D Δ Γ Ω (Ω.update π.pos out) ∧
        M614I.MbChain root out ∧
        ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
          (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
          β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) →
          ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨π.pos, Q ++ e :: S⟩ β₀ →
          HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ_p := by
  obtain ⟨Q₀, R₀, n, hW, hvQ₀, hrn, hdg⟩ := gvis_of_violator hv hcur hcov
  exact M614I.rcw_view_m622 hv.inv.toCore hv.inv.frozenKillSteps.preWrap hpmb
    ⟨hcur, hv.get, hv.read, hv.pinAlong, hv.pinnable, hv.init_hidden, hv.init_unprot⟩
    hv.view_hidden hW hvQ₀ hrn hdg

/-- **RC-ALL-X at EVERY current-frame exit violator** given the widened cover (`E` root or hard
    root; the shape R4 of `reports/bc3-wI-m626.md` deletes the residues with, once P5c-H makes
    `Env.WalkViolator.cov` this cover). -/
theorem exitRCCand_cov {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S' : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hcov : WalkCovG D Δ Γ E Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) (hfvh : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hARL : ∀ Q, root.VisibleAlong Q → ArlTopGate D Δ Γ Ω π.pos root Q) :
    Env.ExitRCCand_m613B D Δ Γ Ω :=
  exitRCCand_gvis hv hcur (gvis_of_violator hv hcur hcov) hpmb hfvh hARL

end RCA623

end BorrowCheck.LLBCA

end
