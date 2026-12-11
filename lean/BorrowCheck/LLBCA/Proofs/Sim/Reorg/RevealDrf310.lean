module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealDrf306

/-!
# The RELAXED DEAD-RIGHT-F at a callee's reveal (round m310B, KD7)

`reports/bc3-wB-m306.md` open case (A): at crate KD7 (`reports/bc3-wC-m296.md` cp. 5) the
Dead-Right-typed borrow `q` of a caller's folded value sits below a caller reservation
`RL(true, ℓ1, a, …, c, …)` whose hard initial lifetimes `{a, c}` are frozen in the callee. The
strict reveal run of round m306B (`Env.RevealDrfStep_m306B`, P37: no hard initial lifetime crossed)
does not rewrite `q`; the relaxed step (`Env.FoldDeadRightAtFH_m301B`, P37 "frozen or hidden")
does, but its caller-frame kill carry (`Env.FoldDeadRightAtFH_m301B.killCarry_guardF_m306B`) holds
only at the families whose covers' tracked sets `L d \ Φ d` avoid the crossed hard lifetimes: the
crossed node's cover is destroyed by the rewrite (its current's image becomes the Dead-Right
supertype `&∅ mut (…)`), and BC forgettability is downward closed.

The covers carry is quantified over the tracked lifetimes `L d \ Φ d` of the family, and the reveal's
consumers fix the per-depth frozen sets `Φ` (`PreparedReorgFrameResult`, `SourceExecution`'s match):
the body family of a call (`ExecutionStep`, round m304A) has at depth `0` the caller's lifetimes
not fresh at the call (`Env.FreshAtCall_m304A`), and a caller node with hard head `a` at the call
makes `a` not fresh. So this file parameterizes the reveal's run by `Φ`: the relaxed step is taken
only when every crossed hard initial lifetime (on a forget-free strict prefix of the rewritten
borrow's path) is in `Φ d` at every depth `d` whose frames' OUTER part holds the binding
(`Env.DrCrossFam_m310B`). Then the kill carry holds at every `L` for that `Φ`
(`Env.FoldDeadRightAtFH_m301B.killCarry_guardFS_m310B`). The depth condition is the sharp one
(`Call.Env.outOffset (d + 1) Ω ≤ i`, `Call.Env.RevealCarry.of_deadWrapS_m310B`): a binding of the
immediate caller's frame is read by the depth-`0` covers only.

A crossed hard lifetime NOT in `Φ` (e.g. a lifetime fresh at the call that reached the caller frame
during the body — the collapse onto a CallPtr's `γ`, `CallPtr.lean`'s `hres` — or an intermediate
caller's own lifetime at depth `1`, read by the depth-`1` reader `hr_b` of `ExecutionStep`) is NOT
crossed: the cover the consumer needs would be lost.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The sharp depth of the covers across an outer dead wrap -/

/-- The offset of the frames below depth `k + 1`: the `k`-th frame's current bindings follow the
    offset of depth `k`. -/
theorem Env.outOffset_succ_m310B (k : Nat) (Ω : Env) :
    Call.Env.outOffset (k + 1) Ω =
      Call.Env.outOffset k Ω + (Env.outFrames^[k] Ω).curFrame.bindings.length := by
  induction k generalizing Ω with
  | zero => simp [Call.Env.outOffset]
  | succ k ih =>
      rw [show Call.Env.outOffset (k + 1 + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset (k + 1) Ω.outFrames from rfl,
        ih Ω.outFrames,
        show Call.Env.outOffset (k + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset k Ω.outFrames from rfl,
        Function.iterate_succ_apply]
      omega

/-- **The covers across an outer dead wrap, at the sharp depths** (round m310B; the twin of
    `Call.Env.RevealCarry.of_deadWrap_m51A`): the crossed hard initial lifetimes are asked to avoid
    `L k` only at the depths `k` whose OUTER frames hold the binding
    (`Call.Env.outOffset (k + 1) Ω ≤ p`); at the other depths the binding is in the current frame
    of `Env.outFrames^[k] Ω`, which the covers do not read. -/
theorem Call.Env.RevealCarry.of_deadWrapS_m310B {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {K K' cK cK' n d : Value} {ek : PathElem}
    (hD : D.WellFormed) (hr : EnvRead Ω ⟨p, Q⟩ K) (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P)
    (hrc : Read cK P n) (hdw : d.DeadWrapOf n) (hwP : Write cK P d cK')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcrossF : ∀ (k : Nat), Call.Env.outOffset (k + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read cK P' y → cK.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L k) :
    Call.Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Call.Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun k _ π' hF hp' _ hr' hw' hp => by
      by_cases hcur : π'.pos < (Env.outFrames^[k] Ω).curFrame.bindings.length
      · obtain ⟨hl₀, hwr₀, hΩ₀⟩ := hw'
        refine hp.of_outFrames_eq ?_
        rw [hΩ₀]
        exact Env.outFrames_update_of_lt _ _ _ hcur
      · exact Call.Env.RevealPayload.envWrite hr' hw'
          fun _ _ hl hrd hwr => hp.childRewrite hl hrd hct hKc hwK hwr
            fun hu hff hob hmb => .inl (Call.Value.deadWrap_trackedNodes_m51A hD hwfv hP hrc hdw
              hwP (fun P' S y hS hSn hy hff' a ha haF =>
                hcrossF k (by
                  have h₁ := hp'
                  simp only at h₁
                  rw [Env.outOffset_succ_m310B]
                  omega) P' S y hS hSn hy hff' a ha (hF haF)) hu hff hob hmb)

/-- **`Call.Env.KillCarry` across an outer dead wrap with crossed hard initial lifetimes, at the
    sharp depths** (round m310B; `Call.Env.KillCarry.of_deadWrapF_m306B` with `hcrossF` asked at
    the depths whose outer frames hold the binding only). -/
theorem Call.Env.KillCarry.of_deadWrapFS_m310B {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {Q P : PathElems} {root out K K' cK cK' n d : Value} {ek : PathElem}
    (hD : D.WellFormed) (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hwRoot : Write root Q K' out) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwKP : Write K (ek :: P) d K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P) (hrc : Read cK P n)
    (hdw : d.DeadWrapOf n) (hwP : Write cK P d cK')
    (hnvR : ¬ root.VisibleAlong (Q ++ ek :: P))
    (hh : (Ω.update p out).hidden = Ω.hidden) (ha : (Ω.update p out).anchors = Ω.anchors)
    (hcrossF : ∀ (k : Nat), Call.Env.outOffset (k + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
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
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  exact Call.Env.KillCarry.ofOld
    ⟨Call.Env.KillStepsCarry.of_deadWrap_m51A (Tr := fun _ => True) hdw hl hrn hwr rfl hto hnvR
        (hctx Ξ).symm (hcrossK.any_m137A _) (fun _ _ _ _ => trivial),
      Call.Env.RevealCarry.of_deadWrapS_m310B hD hrE hwE hct hKc hwK hwfv hP hrc hdw hwP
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
    (Call.Env.OuterFormsCarry.of_deadWrap_m51A hdw hl hrn (.base hl hwr rfl) hh ha
      (hcrossK.any_m137A _))

/-! ### The family condition of a relaxed step and its kill carry -/

/-- Proof-only (round m310B): **the crossed hard initial lifetimes of an outer DEAD-RIGHT-F step are
    frozen in the family `Φ`**: for every decomposition of the step from `Ω` to `Ω'` in the named
    binding `i` (as `Env.DrOuterGuard_m172A`), every node at a forget-free strict prefix of the
    rewritten borrow's path in the field has its hard initial lifetimes in `Φ d`, at every depth `d`
    whose outer frames hold the binding. -/
def Env.DrCrossFam_m310B (Φ : Nat → Finset Lifetime) (i : Nat) (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (f : Value) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → vs[k]? = some f →
    Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write f P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
    ∀ (d : Nat), Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Φ d

/-- **The caller-frame kill carry of a guarded relaxed outer DEAD-RIGHT-F whose crossed hard
    initial lifetimes are frozen in `Φ`** (round m310B; `killCarry_guardF_m306B` with the family
    condition `Env.DrCrossFam_m310B` at the sharp depths): for EVERY `L`, at that `Φ`. -/
theorem Env.FoldDeadRightAtFH_m301B.killCarry_guardFS_m310B {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} {Φ : Nat → Finset Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω') (hg : Env.DrOuterGuard_m172A D Δ Γ i Ω Ω')
    (hfam : Env.DrCrossFam_m310B Φ i Ω Ω') (L : Nat → Finset Lifetime) :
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
  exact Call.Env.KillCarry.of_deadWrapFS_m310B hD hl hrK hwK hctK hKc hwK₁ hwKP (hwff.weak hD) hP
    hrN (.inl ⟨β, τ'_p, τ'_c, rfl⟩) hwP hnvR hhid hanc
    (fun d hd P' S y hPS hS hy hff a ha haL =>
      (Finset.mem_sdiff.mp haL).2 (hfam x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α
        τ_p_0 τ_p w β τ'_p τ'_c hget hrK hwK rfl (List.getElem?_eq_getElem hk) hrN hwP d hd P' S
        y hPS hS hy hff a ha))
    (Call.Value.containerCrossK_m133A hrK hctK hKc hwK₁ hwP
      fun P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr =>
        hgood.keptT_m188B hk hD (hwff'.weak hD).toBCWF hT hk' (hre T_d hT hk') (fun _ _ => True)
          P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr)

/-! ### Round m325B, C1: hidden crossed hard lifetimes (`reports/bc3-wC-m313.md` cp. 4, KD9H)

A crossed caller reservation whose hard lifetime is HIDDEN by the caller's own fold of the value
(crate KD9H) is never in the body family `Φ_b 0` (a subset of the caller's live set), so m310B's
family condition blocks the relaxed step although `Env.FoldDeadRightAtFH_m301B` admits it. C1
admits a crossed hard lifetime that is in `Φ d` OR hidden; the caller-frame kill carry then holds at
every family avoiding the hidden lifetimes (every family `L ⊆ Γ.frozen`, `Env.HiddenWf`). Ported
from m313C's kernel-checked scratch `int/.../Tests/M313CFixScratch.lean`. -/

/-- Proof-only (round m325B; m313C's correction C1 of `Env.DrCrossFam_m310B`): **every crossed hard
    initial lifetime of the step is in `Φ d` or hidden**, at every depth `d` whose outer frames hold
    the binding. -/
def Env.DrCrossFamH_m313C (Φ : Nat → Finset Lifetime) (i : Nat) (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (f : Value) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → vs[k]? = some f →
    Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write f P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
    ∀ (d : Nat), Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Φ d ∨ a ∈ Ω.hidden

/-- m310B's family condition is a special case of C1. -/
theorem Env.DrCrossFam_m310B.toH_m313C {Φ : Nat → Finset Lifetime} {i : Nat} {Ω Ω' : Env}
    (h : Env.DrCrossFam_m310B Φ i Ω Ω') : Env.DrCrossFamH_m313C Φ i Ω Ω' :=
  fun x root out Q T n αs θ₀ τs vs ηs φ k f P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c h1 h2 h3 h4 h5
    h6 h7 d hd P' S y hPS hS hy hff a ha =>
    .inl (h x root out Q T n αs θ₀ τs vs ηs φ k f P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c h1 h2 h3 h4
      h5 h6 h7 d hd P' S y hPS hS hy hff a ha)

/-- **The families `Call.reveal_sim_framed` concludes for avoid the hidden lifetimes**: `L k ⊆
    Γ.frozen` and `Env.HiddenWf` (`hidden ∩ Γ.lifetimes = ∅`). -/
theorem Env.HiddenWf.frozenFam_m313C {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {L : Nat → Finset Lifetime} (hL : ∀ k, L k ⊆ Γ.frozen) :
    ∀ d, ∀ a ∈ L d, a ∉ Ω.hidden := by
  intro d a ha hh
  have h₁ : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh,
      Finset.mem_union_right _ (hL d ha)⟩
  rw [hhw.2.1] at h₁
  exact Finset.notMem_empty a h₁

/-- **(C1) The caller-frame kill carry of a guarded relaxed outer DEAD-RIGHT-F whose crossed hard
    initial lifetimes are in `Φ` or hidden**, at every family `L` avoiding the hidden lifetimes
    (m313C's `killCarry_guardFSH_m313C`: m310B's proof, only the final family argument splits on
    the disjunction). -/
theorem Env.FoldDeadRightAtFH_m301B.killCarry_guardFSH_m313C {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} {Φ : Nat → Finset Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω') (hg : Env.DrOuterGuard_m172A D Δ Γ i Ω Ω')
    (hfam : Env.DrCrossFamH_m313C Φ i Ω Ω') (L : Nat → Finset Lifetime)
    (hL : ∀ d, ∀ a ∈ L d, a ∉ Ω.hidden) :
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
  exact Call.Env.KillCarry.of_deadWrapFS_m310B hD hl hrK hwK hctK hKc hwK₁ hwKP (hwff.weak hD) hP
    hrN (.inl ⟨β, τ'_p, τ'_c, rfl⟩) hwP hnvR hhid hanc
    (fun d hd P' S y hPS hS hy hff a ha haL => by
      rcases hfam x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α
        τ_p_0 τ_p w β τ'_p τ'_c hget hrK hwK rfl (List.getElem?_eq_getElem hk) hrN hwP d hd P' S
        y hPS hS hy hff a ha with hΦ | hh
      · exact (Finset.mem_sdiff.mp haL).2 hΦ
      · exact hL d a (Finset.mem_sdiff.mp haL).1 hh)
    (Call.Value.containerCrossK_m133A hrK hctK hKc hwK₁ hwP
      fun P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr =>
        hgood.keptT_m188B hk hD (hwff'.weak hD).toBCWF hT hk' (hre T_d hT hk') (fun _ _ => True)
          P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr)

/-! ### Round m325B, C2: the m176C guard (`reports/bc3-wB-m306.md` open case (B), KD10)

An outer DEAD-RIGHT-F whose crossed borrows are all EXPOSED and frozen-or-gated
(`Env.DrOuterGuard176_m306B`) keeps `sim_inv` (`fold_pass_deadRightF_outer0_176_m306B`). Its
caller-frame kill carry holds under P3-N at the step's source: a crossed borrow tracked at a depth
whose outer frames hold the binding is not exposed (P3-N), contradicting the guard, so the kill steps
read no crossed borrow (as `Env.FoldPassCarryX.wrapGuarded_m179C` for the WRAP); the outer forms read
only the crossed borrows with a hidden initial lifetime, not frozen (`hidden_wf`), so gated. -/

namespace Call

/-- **The kill-steps carry across an outer dead wrap, depth-indexed crossing fact** (round m325B; the
    twin of `Call.Env.KillStepsCarry.of_deadWrap_m51A` whose crossing fact is asked, at each depth
    `k'` whose outer frames hold the binding, only for the borrows tracked there). -/
theorem Env.KillStepsCarry.of_deadWrapT_m325B {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n d out : Value}
    (hdw : d.DeadWrapOf n) (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R d out) (hE : Ω' = Ω.update p out) (hto : out.toBC = root.toBC)
    (hnvR : ¬ root.VisibleAlong R) (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ (fun α₀ _ => α₀ ∈ L k' ∧ α₀ ∉ Φ k') (Env.hctx Ξ.thaw Ω) root R d) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write (hvw := .inr hto) (π := ⟨p, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) hE) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) hK
    fun k' F hF hk' π' hp _ => by
      obtain ⟨hl', hw'⟩ := EnvWrite.deadWrap_iterate_m51A hl hrn hwr hE k' hp
      by_cases hlt : π'.pos < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · exact Env.CallerKillStepsBelow.of_lt_curFrame
          (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          change π'.pos + Env.outOffset k' Ω = p at hp
          omega
        exact Env.CallerKillStepsBelow.of_deadWrap_m51A hdw hk'.toRun hl' hrn hw' hnvR
          (fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ hF₀ =>
            hcross k' hoff R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁
              (Finset.mem_sdiff.mp (hF hF₀)))
          (Env.hctx_thaw_le_run Ξ Ω) (Env.hctx_run_le_thaw rfl) π'

/-- **The outer-view kill-steps carry across an outer dead wrap, depth-indexed crossing fact**
    (round m325B; twin of `Call.Env.KillStepsCarryV.of_deadWrap_m51A`). -/
theorem Env.KillStepsCarryV.of_deadWrapT_m325B {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n d out : Value}
    (hdw : d.DeadWrapOf n) (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R d out) (hE : Ω' = Ω.update p out) (hto : out.toBC = root.toBC)
    (hnvR : ¬ root.VisibleAlong R) (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ (fun α₀ α => (α₀ ∈ L k' ∧ α₀ ∉ Φ k') ∨
        ∃ b, α = some b ∧ b ∈ L k' ∧ b ∉ Φ k') (Env.hctx Ξ.thaw Ω) root R d) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write (π := ⟨p, []⟩) k' (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) hE) (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (.inr hto) (fun π' hp _ _ => ?_) hk'
  obtain ⟨hl', hw'⟩ := EnvWrite.deadWrap_iterate_m51A hl hrn hwr hE k' hp
  by_cases hlt : π'.pos < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      change π'.pos + Env.outOffset k' Ω = p at hp
      omega
    exact Env.CallerKillStepsVBelow.of_deadWrap_m51A hdw hk' hl' hrn hw' hnvR
      (fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ ⟨a, ha, hpr⟩ =>
        hcross k' hoff R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁
          ((hPr α₀ a hpr).imp id fun h => ⟨a, ha, h⟩)) π'

/-- **`Call.Env.KillCarry` across an outer dead wrap, depth-indexed and hidden crossing facts**
    (round m325B; `Call.Env.KillCarry.of_deadWrapFS_m310B` with the all-borrow K-form `hcrossK`
    replaced by the K-form at the borrows tracked at each depth whose outer frames hold the binding
    (`hcrossT`, for both kill-steps halves) and at the crossed borrows with a hidden initial
    lifetime and no view (`hcrossH`, for the outer forms)). -/
theorem Env.KillCarry.of_deadWrapFST_m325B {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {Q P : PathElems} {root out K K' cK cK' n d : Value} {ek : PathElem}
    (hD : D.WellFormed) (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hwRoot : Write root Q K' out) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwKP : Write K (ek :: P) d K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P) (hrc : Read cK P n)
    (hdw : d.DeadWrapOf n) (hwP : Write cK P d cK')
    (hnvR : ¬ root.VisibleAlong (Q ++ ek :: P))
    (hh : (Ω.update p out).hidden = Ω.hidden) (ha : (Ω.update p out).anchors = Ω.anchors)
    (hcrossF : ∀ (k : Nat), Env.outOffset (k + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read cK P' y → cK.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L k \ Φ k)
    (hcrossT : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ (fun α₀ α => (α₀ ∈ L k' ∧ α₀ ∉ Φ k') ∨
        ∃ b, α = some b ∧ b ∈ L k' ∧ b ∉ Φ k') (Env.hctx Ξ.thaw Ω) root (Q ++ ek :: P) d)
    (hcrossH : Value.DWCrossK_m133A D Δ (fun α₀ α => α = none ∧ α₀ ∈ Ω.hidden)
      (Env.hctx Ξ.thaw Ω) root (Q ++ ek :: P) d) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwr : Write root (Q ++ ek :: P) d out := Write.append hrK hwKP hwRoot
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ K' (Ω.update p out) := .base hl hwRoot rfl
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.of_deadWrapT_m325B hdw hl hrn hwr rfl hto hnvR (hctx Ξ).symm
        fun k' hoff R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ htr =>
          hcrossT k' hoff R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ (.inl htr),
      Env.RevealCarry.of_deadWrapS_m310B hD hrE hwE hct hKc hwK hwfv hP hrc hdw hwP
        (hctx Ξ.thaw) hcrossF,
      Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [ha]; exact hq),
      .ofReal (Env.KillStepsCarryV.of_deadWrapT_m325B hdw hl hrn hwr rfl hto hnvR (hctx Ξ.thaw)
        hcrossT),
      Env.AnchCarryP_m155I.of_update_m167B hl (fun _ => by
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
    (Env.OuterFormsCarry.of_deadWrap_m51A hdw hl hrn (.base hl hwr rfl) hh ha hcrossH)

end Call

/-- **(C2) The caller-frame kill carry of an outer DEAD-RIGHT-F under the m176C guard**, whose
    crossed hard initial lifetimes are in `Φ` or hidden, at every family `L` avoiding the hidden
    lifetimes, under P3-N at the source (round m325B): the kill steps read no crossed borrow (a
    tracked one is not exposed by P3-N, every crossed one is by the guard); the outer forms read
    the crossed borrows with a hidden initial lifetime, which are not frozen (`hidden_wf`), hence
    gated (the gate gives their K-form, as `Env.CrossAllGood_m171C.keptT_m188B`). -/
theorem Env.FoldDeadRightAtFH_m301B.killCarry_guard176_m325B {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} {Φ : Nat → Finset Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω') (hg : Env.DrOuterGuard176_m306B D Δ Γ i Ω Ω')
    (hfam : Env.DrCrossFamH_m313C Φ i Ω Ω') (L : Nat → Finset Lifetime)
    (hL : ∀ d, ∀ a ∈ L d, a ∉ Ω.hidden) (hP3 : Env.TrackedUnexposed D L Φ Ω) :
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
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hnvR : ¬ root.VisibleAlong (Q ++ .field k :: P) := fun hv => by
    have h2 := Value.visibleAlong_append_read hv hrK
    obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h2
    simp [Value.visibleChildAt] at hc
  /- a crossed borrow tracked at a depth whose outer frames hold the binding is not exposed (P3-N),
     but every crossed borrow is exposed (the guard) -/
  have huntr : ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId)
      (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      ¬ ((β₀ ∈ L d ∧ β₀ ∉ Φ d) ∨ ∃ b, β' = some b ∧ b ∈ L d ∧ b ∉ Φ d) := by
    intro d hoff P₁ P₂ ℓ' β₀ β' σ_0 σ u hPe h₁ htr
    have hsucc := Call.Env.outOffset_succ_iterate d Ω
    refine hP3 d ⟨i - Call.Env.outOffset d Ω, Q ++ .field k :: P₁⟩ x root ℓ' β₀ β' σ_0 σ u
      ?_ ?_ (hrK.append (.fieldAdt rfl hkc rfl h₁)) htr
      ((hgood P₁ (.deref :: P₂) hPe (List.cons_ne_nil _ _)).1 vs[k] ℓ' β₀ β' σ_0 σ u hkc h₁)
    · change (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i - Call.Env.outOffset d Ω
      omega
    · rw [Env.iterate_outFrames_getElem?]
      have : Call.Env.outOffset d Ω + (i - Call.Env.outOffset d Ω) = i := by omega
      rw [this]
      exact hget
  exact Call.Env.KillCarry.of_deadWrapFST_m325B hD hl hrK hwK hctK hKc hwK₁ hwKP (hwff.weak hD) hP
    hrN (.inl ⟨β, τ'_p, τ'_c, rfl⟩) hwP hnvR hhid hanc
    (fun d hd P' S y hPS hS hy hff a ha haL => by
      rcases hfam x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α
        τ_p_0 τ_p w β τ'_p τ'_c hget hrK hwK rfl hkc hrN hwP d hd P' S
        y hPS hS hy hff a ha with hΦ | hh
      · exact (Finset.mem_sdiff.mp haL).2 hΦ
      · exact hL d a (Finset.mem_sdiff.mp haL).1 hh)
    (fun d hd => Call.Value.containerCrossK_m133A hrK hctK hKc hwK₁ hwP
      fun P₁ P₂ ℓ' β₀ β' σ_0 σ u _ hPe hr₁ _ htr =>
        absurd htr (huntr d hd P₁ P₂ ℓ' β₀ β' σ_0 σ u hPe hr₁))
    (Call.Value.containerCrossK_m133A hrK hctK hKc hwK₁ hwP
      fun P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr b ht => by
        obtain ⟨-, hβ₀⟩ := htr
        have hle : BC.Ctx.Le (Env.hctx Γ Ω) ((Env.hctx Γ.thaw Ω).killOpt b) :=
          (Env.hctx_le_thaw Γ Ω).trans (BC.Ctx.Le.kill_self _ b)
        rcases (hgood P₁ (.deref :: P₂) hPe (List.cons_ne_nil _ _)).2 with hgate | hfrz
        · exact (hgate vs[k] ℓ' β₀ β' σ_0 σ u u' hkc hr₁ hr₁' _ hle ht T_d hT hk').hasType hD
            hle (hwff'.weak hD).toBCWF (hre T_d hT hk') hr₁'
        · exact absurd (Γ.frozenLive (hfrz vs[k] ℓ' β₀ β' σ_0 σ u hkc hr₁).1)
            (hhw.not_live β₀ hβ₀))

/-! ### The reveal's run, parameterized by the family -/

/-- Proof-only (round m310B): **a RELAXED DEAD-RIGHT-F at a reveal, for the family `Φ`**: an
    `Env.FoldDeadRightAtFH_m301B` step (P37 "frozen or hidden") in a named binding outside the
    current frame, under the m172A guard, whose crossed hard initial lifetimes are frozen in `Φ`
    (`Env.DrCrossFam_m310B`). Round m325B (C1, `reports/bc3-wC-m313.md` KD9H): **or hidden**
    (`Env.DrCrossFamH_m313C`). -/
def Env.RevealDrfStepF_m310B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω' ∧
    Env.DrOuterGuard_m172A D Δ Γ i Ω Ω' ∧ Env.DrCrossFamH_m313C Φ i Ω Ω'

/-- Proof-only (round m325B, C2 = `reports/bc3-wB-m306.md` open case (B), KD10): **a DEAD-RIGHT-F at
    a reveal under the m176C guard**: an `Env.FoldDeadRightAtFH_m301B` step in a named binding
    outside the current frame whose crossed borrows are all exposed and frozen-or-gated
    (`Env.DrOuterGuard176_m306B`), the crossed hard initial lifetimes in `Φ` or hidden. -/
def Env.RevealDrfStep176_m325B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω' ∧
    Env.DrOuterGuard176_m306B D Δ Γ i Ω Ω' ∧ Env.DrCrossFamH_m313C Φ i Ω Ω'

/-- Proof-only (round m310B): **a step of the reveal's run for the family `Φ`**: a strict one
    (round m306B) or a relaxed one frozen in `Φ`. Round m325B: or one under the m176C guard
    (`Env.RevealDrfStep176_m325B`). -/
def Env.RevealDrfStepU_m310B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Env.RevealDrfStep_m306B D Δ Γ Ω Ω' ∨ Env.RevealDrfStepF_m310B D Δ Γ Φ Ω Ω' ∨
    Env.RevealDrfStep176_m325B D Δ Γ Φ Ω Ω'

/-- Proof-only (round m310B): **what the reveal's run for the family `Φ` keeps**:
    `Env.RevealDrfCarry_m306B` with the kill carry at every `L` for that `Φ`. Round m325B: the
    kill carry at every `L` avoiding the hidden lifetimes (C1) and under P3-N at the source (C2). -/
def Env.RevealDrfCarryF_m310B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
    Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
    Ω'.curFrame.bindings = Ω.curFrame.bindings ∧ Call.Env.FoldPassFramed Ω Ω' ∧
    (∀ L : Nat → Finset Lifetime, (∀ d, ∀ a ∈ L d, a ∉ Ω.hidden) →
      Env.TrackedUnexposed D L Φ Ω → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
    (∀ L Φ' : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ' Ω →
      Env.TrackedUnexposed D L Φ' Ω') ∧
    (∀ F : Finset Lifetime, Env.NCarryR_m262B D F Ω Ω')

theorem Env.RevealDrfCarryF_m310B.ofStrict {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.RevealDrfCarry_m306B D Δ Γ Ω Ω') :
    Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω' := by
  obtain ⟨hr, hi, ht, hh, ha, hc, hf, hk, hx, hn⟩ := h
  exact ⟨hr, hi, ht, hh, ha, hc, hf, fun L _ _ => hk L Φ, hx, hn⟩

theorem Env.RevealDrfCarryF_m310B.refl {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω :=
  Env.RevealDrfCarryF_m310B.ofStrict (Env.RevealDrfCarry_m306B.refl hinv)

theorem Env.RevealDrfCarryF_m310B.trans {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω₁) (h₂ : Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω₁ Ω₂) :
    Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω₂ := by
  obtain ⟨hr₁, -, ht₁, hh₁, ha₁, hc₁, hf₁, hk₁, hx₁, hn₁⟩ := h₁
  obtain ⟨hr₂, hi₂, ht₂, hh₂, ha₂, hc₂, hf₂, hk₂, hx₂, hn₂⟩ := h₂
  exact ⟨hr₁.trans hr₂, hi₂, ht₂.trans ht₁, hh₂.trans hh₁, fun q => (ha₂ q).trans (ha₁ q),
    hc₂.trans hc₁, hf₁.trans hf₂,
    fun L hL hP3 => (hk₁ L hL hP3).trans (hk₂ L (fun d a ha => by rw [hh₁]; exact hL d a ha)
      (hx₁ L Φ hP3)),
    fun L Φ' h => hx₂ L Φ' (hx₁ L Φ' h), fun F => (hn₁ F).trans (hn₂ F)⟩

/-- **One relaxed DEAD-RIGHT-F step at a reveal, frozen in `Φ`, keeps everything a reveal needs**
    and lowers `openMbCount`: as `Env.RevealDrfStep_m306B.carry`, with `sim_inv` and the
    caller-frame facts by `fold_pass_deadRightF_outer0_m301B` (which takes the relaxed step) and the
    kill carry at every `L` for `Φ` by `Env.FoldDeadRightAtFH_m301B.killCarry_guardFS_m310B`. -/
theorem Env.RevealDrfStepF_m310B.carry {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.RevealDrfStepF_m310B D Δ Γ Φ Ω Ω') :
    Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, hout, hdr, hg, hfam⟩ := h
  have hdvp : Env.DeadVisiblePinnedP (fun _ => False) Ω := fun _ _ _ _ _ _ _ _ _ h => h
  obtain ⟨⟨hreorg, hinv', hto, -, hhid, hanc, hfr⟩, hlt, -⟩ :=
    fold_pass_deadRightF_outer0_m301B hinv hdvp hdr hg
  have hkc : ∀ L : Nat → Finset Lifetime, (∀ d, ∀ a ∈ L d, a ∉ Ω.hidden) →
      Env.TrackedUnexposed D L Φ Ω → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' :=
    fun L hL _ => Env.FoldDeadRightAtFH_m301B.killCarry_guardFSH_m313C hinv hdr hg hfam L hL
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, -, hrK, hwK, -, -, hwP, -, -, -, -, -, rfl⟩ := hdr
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
  have hX : ∀ L Φ' : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ' Ω →
      Env.TrackedUnexposed D L Φ' (Ω.update i out) := fun L Φ' hP3 =>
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

/-- **One DEAD-RIGHT-F step at a reveal under the m176C guard keeps everything a reveal needs**
    and lowers `openMbCount` (round m325B, C2): as `Env.RevealDrfStepF_m310B.carry`, with `sim_inv`
    and the caller-frame facts by `fold_pass_deadRightF_outer0_176_m306B` and the kill carry by
    `Env.FoldDeadRightAtFH_m301B.killCarry_guard176_m325B` (under P3-N at the source). -/
theorem Env.RevealDrfStep176_m325B.carry {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.RevealDrfStep176_m325B D Δ Γ Φ Ω Ω') :
    Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, hout, hdr, hg, hfam⟩ := h
  have hdvp : Env.DeadVisiblePinnedP (fun _ => False) Ω := fun _ _ _ _ _ _ _ _ _ h => h
  obtain ⟨⟨hreorg, hinv', hto, -, hhid, hanc, hfr⟩, hlt, -⟩ :=
    fold_pass_deadRightF_outer0_176_m306B hinv hdvp hdr hg
  have hkc : ∀ L : Nat → Finset Lifetime, (∀ d, ∀ a ∈ L d, a ∉ Ω.hidden) →
      Env.TrackedUnexposed D L Φ Ω → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' :=
    fun L hL hP3 => Env.FoldDeadRightAtFH_m301B.killCarry_guard176_m325B hinv hdr hg hfam L hL hP3
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, -, hrK, hwK, -, -, hwP, -, -, -, -, -, rfl⟩ := hdr
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
  have hX : ∀ L Φ' : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ' Ω →
      Env.TrackedUnexposed D L Φ' (Ω.update i out) := fun L Φ' hP3 =>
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

/-- **A step of the reveal's run for `Φ` keeps everything a reveal needs** and lowers
    `openMbCount`. -/
theorem Env.RevealDrfStepU_m310B.carry {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω') :
    Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  rcases h with h | h | h
  · obtain ⟨hc, hlt⟩ := Env.RevealDrfStep_m306B.carry hinv h
    exact ⟨Env.RevealDrfCarryF_m310B.ofStrict hc, hlt⟩
  · exact Env.RevealDrfStepF_m310B.carry hinv h
  · exact Env.RevealDrfStep176_m325B.carry hinv h

/-- **A run of the reveal for `Φ` keeps everything a reveal needs.** -/
theorem Env.RevealDrfCarryF_m310B.ofRun {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Relation.ReflTransGen (Env.RevealDrfStepU_m310B D Δ Γ Φ) Ω Ω') :
    Env.RevealDrfCarryF_m310B D Δ Γ Φ Ω Ω' := by
  induction h with
  | refl => exact Env.RevealDrfCarryF_m310B.refl hinv
  | tail _ hs ih => exact ih.trans (Env.RevealDrfStepU_m310B.carry ih.2.1 hs).1

/-- **A maximal run of the reveal for `Φ` exists** from every `sim_inv` state (by `openMbCount`):
    at its end neither a strict nor a relaxed (frozen in `Φ`) guarded outer DEAD-RIGHT-F applies. -/
theorem Env.revealDrfU_maxRun_m310B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Relation.ReflTransGen (Env.RevealDrfStepU_m310B D Δ Γ Φ) Ω Ω' ∧
      ¬ ∃ Ω'', Env.RevealDrfStepU_m310B D Δ Γ Φ Ω' Ω'' := by
  induction hn : Ω.openMbCount using Nat.strong_induction_on generalizing Ω with
  | _ n ih =>
      by_cases hs : ∃ Ω'', Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω''
      · obtain ⟨Ω₁, hs₁⟩ := hs
        obtain ⟨hc, hlt⟩ := Env.RevealDrfStepU_m310B.carry hinv hs₁
        obtain ⟨Ω', hrun, hmax⟩ := ih Ω₁.openMbCount (hn ▸ hlt) hc.2.1 rfl
        exact ⟨Ω', Relation.ReflTransGen.head hs₁ hrun, hmax⟩
      · exact ⟨Ω, .refl, hs⟩

/-- At the end of a maximal run for `Φ`, no strict step applies either: the strict class of round
    m306B is closed too (`Env.revealDrf_noTrigger_m306B` applies there; scratch
    `kd5_drf_at_reveal`, KD5 / KD8). -/
theorem Env.revealDrfU_noStrict_m310B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (hmax : ¬ ∃ Ω', Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω') :
    ¬ ∃ Ω', Env.RevealDrfStep_m306B D Δ Γ Ω Ω' :=
  fun ⟨Ω', h⟩ => hmax ⟨Ω', .inl h⟩

/-! ### After a maximal run: no relaxed zero-cross Dead-Right trigger frozen in `Φ` is left -/

/-- **After a maximal run of the reveal for `Φ`, no relaxed zero-cross Dead-Right trigger frozen in
    `Φ` or hidden is left in a caller frame** (round m325B, C1: m310B's lemma with the crossed hard
    lifetimes in `Φ d` OR hidden, the KD7 and KD9H classes): inside the field `k` of a folded
    value read at `Q` along a folded spine of a named binding `i` outside the current frame, let the
    field typing reach a mutable borrow only by Dead-Right along the loan-aware path `P`
    (`Value.DeadRightAtL_m301B`), with the hard initial lifetimes at the forget-free strict prefixes
    of `P` frozen or hidden (`hP37`), every node at a strict prefix of the whole path
    `Q ++ field k :: P` with its hard initial lifetimes in `Φ d` at every depth `d` whose outer
    frames hold `i` (`hfamR`), and at most one mutable borrow crossed on the whole path (`hone`).
    Then a relaxed step frozen in `Φ` exists, contradicting maximality. -/
theorem Env.revealDrfU_noTriggerH_m325B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmax : ¬ ∃ Ω', Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω')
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
    (hP37 : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hfamR : ∀ (R : PathElems) (e : PathElem) (S : PathElems) (y : Value),
      Q ++ .field k :: P = R ++ e :: S → Read root R y →
      ∀ a ∈ y.hardInitLfts, ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → a ∈ Φ d ∨ a ∈ Ω.hidden)
    (hone : ∀ (R₁ R₂ R₁' R₂' : PathElems) (ℓ ℓ' : LoanId) (α₀ α₀' : Lifetime)
      (α α' : Option Lifetime) (τ_p_0 τ_p τ_p_0' τ_p' : BC.Ty) (w w' : Value),
      Q ++ .field k :: P = R₁ ++ .deref :: R₂ → Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Q ++ .field k :: P = R₁' ++ .deref :: R₂' →
      Read root R₁' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') → R₁ = R₁') : False := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨out, P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hP, hrC, hwA, -, hFH⟩ :=
    Env.foldDeadRightAtL_core_m306B hwf hhw hget hQ hrK hk hT hk' hdr
  have hS : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω (Ω.update i out) :=
    hFH fun P' S y hPS hy hff a ha => by
      cases S with
      | nil =>
          rw [List.append_nil] at hPS
          subst hPS
          cases Read.det hy hrC
          simp [Value.hardInitLfts] at ha
      | cons e S' => exact hP37 P' e (S' ++ .deref :: P₂) y (by rw [hP, hPS]; simp) hy hff a ha
  have hrA : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hfull : Q ++ .field k :: P = (Q ++ .field k :: P₁) ++ .deref :: P₂ := by simp [hP]
  have hlS : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- every decomposition of the step writes the same dead borrow at the same path
     (`Write.dmbWrap_path_unique_m306B`) -/
  have hsame : ∀ (x' : String) (root' out' : Value) (Q' : PathElems) (T' : String) (n' : Nat)
      (αs' : List (Option Lifetime)) (θ₀' : BC.Ty) (τs' : List BC.Ty) (vs' : List Value)
      (ηs' : List Lifetime) (φ' : Bool) (k' : Nat) (f : Value) (P' : PathElems) (f' : Value)
      (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty) (w' : Value)
      (β' : Option Lifetime) (τ''_p τ''_c : BC.Ty),
      Ω.bindings[i]? = some (.named x', root') →
      Read root' Q' (.adt T' n' false (some (αs', θ₀')) τs' vs' ηs' none φ') →
      Write root' Q' (.adt T' n' false (some (αs', θ₀')) τs' (vs'.set k' f') ηs' none φ') out' →
      Ω.update i out = Ω.update i out' → vs'[k']? = some f →
      Read f P' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      Write f P' (.deadMutBorrow β' τ''_p τ''_p τ''_c τ''_c
        (some (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w'))) f' →
      root' = root ∧ k' < vs'.length ∧ Q ++ .field k :: P₁ = Q' ++ .field k' :: P' := by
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
    exact ⟨rfl, hk₁, Write.dmbWrap_path_unique_m306B hwA hwB hrA hrB⟩
  -- the guard: zero crossing above the rewritten borrow
  have hguard : Env.DrOuterGuard_m172A D Δ Γ i Ω (Ω.update i out) := by
    intro x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ' α₀' α' τ_p_0' τ_p' w' β'
      τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    obtain ⟨hrr, hk₁, hAB⟩ := hsame x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ'
      α₀' α' τ_p_0' τ_p' w' β' τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    subst root'
    have hfk : vs'[k'] = f := (List.getElem?_eq_some_iff.mp hf).2
    subst hfk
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
  -- the family condition: the crossed nodes are at strict prefixes of the whole path
  have hfam : Env.DrCrossFamH_m313C Φ i Ω (Ω.update i out) := by
    intro x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ' α₀' α' τ_p_0' τ_p' w' β'
      τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP' d hd P'' S y hPS hSn hy _ a ha
    obtain ⟨hrr, -, hAB⟩ := hsame x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ'
      α₀' α' τ_p_0' τ_p' w' β' τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    subst root'
    obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
      cases S with
      | nil => exact absurd rfl hSn
      | cons e S' => exact ⟨e, S', rfl⟩
    have hrY : Read root (Q' ++ .field k' :: P'') y := hrK'.append (.fieldAdt rfl hf rfl hy)
    refine hfamR (Q' ++ .field k' :: P'') e (S' ++ .deref :: P₂) y ?_ hrY a ha d hd
    rw [hfull, hAB, hPS]
    simp
  exact hmax ⟨_, .inr (.inl ⟨i, hout, hS, hguard, hfam⟩)⟩

/-- **After a maximal run of the reveal for `Φ`, no Dead-Right trigger whose crossed borrows are all
    exposed and frozen is left in a caller frame** (round m325B, C2, the KD10 class: two or more
    live borrows crossed, the m172A gate failing; `Env.revealDrfU_noTriggerH_m325B` with the
    one-borrow premise `hone` replaced by `hexpF`, which gives the m176C guard): inside the field `k` of a folded
    value read at `Q` along a folded spine of a named binding `i` outside the current frame, let the
    field typing reach a mutable borrow only by Dead-Right along the loan-aware path `P`
    (`Value.DeadRightAtL_m301B`), with the hard initial lifetimes at the forget-free strict prefixes
    of `P` frozen or hidden (`hP37`), every node at a strict prefix of the whole path
    `Q ++ field k :: P` with its hard initial lifetimes in `Φ d` at every depth `d` whose outer
    frames hold `i` (`hfamR`), and at most one mutable borrow crossed on the whole path (`hone`).
    Then a relaxed step frozen in `Φ` exists, contradicting maximality. -/
theorem Env.revealDrfU_noTrigger176_m325B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmax : ¬ ∃ Ω', Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω')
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
    (hP37 : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hfamR : ∀ (R : PathElems) (e : PathElem) (S : PathElems) (y : Value),
      Q ++ .field k :: P = R ++ e :: S → Read root R y →
      ∀ a ∈ y.hardInitLfts, ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → a ∈ Φ d ∨ a ∈ Ω.hidden)
    (hexpF : ∀ (R₁ S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Q ++ .field k :: P = R₁ ++ S → S ≠ [] →
      Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      root.ExposedMB D R₁ ∧ α₀ ∈ Γ.frozen ∧ ∀ a, α = some a → a ∈ Γ.frozen) : False := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨out, P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hP, hrC, hwA, -, hFH⟩ :=
    Env.foldDeadRightAtL_core_m306B hwf hhw hget hQ hrK hk hT hk' hdr
  have hS : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω (Ω.update i out) :=
    hFH fun P' S y hPS hy hff a ha => by
      cases S with
      | nil =>
          rw [List.append_nil] at hPS
          subst hPS
          cases Read.det hy hrC
          simp [Value.hardInitLfts] at ha
      | cons e S' => exact hP37 P' e (S' ++ .deref :: P₂) y (by rw [hP, hPS]; simp) hy hff a ha
  have hrA : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hfull : Q ++ .field k :: P = (Q ++ .field k :: P₁) ++ .deref :: P₂ := by simp [hP]
  have hlS : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- every decomposition of the step writes the same dead borrow at the same path
     (`Write.dmbWrap_path_unique_m306B`) -/
  have hsame : ∀ (x' : String) (root' out' : Value) (Q' : PathElems) (T' : String) (n' : Nat)
      (αs' : List (Option Lifetime)) (θ₀' : BC.Ty) (τs' : List BC.Ty) (vs' : List Value)
      (ηs' : List Lifetime) (φ' : Bool) (k' : Nat) (f : Value) (P' : PathElems) (f' : Value)
      (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty) (w' : Value)
      (β' : Option Lifetime) (τ''_p τ''_c : BC.Ty),
      Ω.bindings[i]? = some (.named x', root') →
      Read root' Q' (.adt T' n' false (some (αs', θ₀')) τs' vs' ηs' none φ') →
      Write root' Q' (.adt T' n' false (some (αs', θ₀')) τs' (vs'.set k' f') ηs' none φ') out' →
      Ω.update i out = Ω.update i out' → vs'[k']? = some f →
      Read f P' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      Write f P' (.deadMutBorrow β' τ''_p τ''_p τ''_c τ''_c
        (some (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w'))) f' →
      root' = root ∧ k' < vs'.length ∧ Q ++ .field k :: P₁ = Q' ++ .field k' :: P' := by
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
    exact ⟨rfl, hk₁, Write.dmbWrap_path_unique_m306B hwA hwB hrA hrB⟩
  -- the m176C guard: every crossed borrow exposed and frozen (`hexpF`)
  have hguard : Env.DrOuterGuard176_m306B D Δ Γ i Ω (Ω.update i out) := by
    intro x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ' α₀' α' τ_p_0' τ_p' w' β'
      τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    obtain ⟨hrr, -, hAB⟩ := hsame x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ'
      α₀' α' τ_p_0' τ_p' w' β' τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    subst root'
    intro P₁'' R hP' hR
    have hpath : ∀ (c : Value) (ℓ'' : LoanId) (α₀'' : Lifetime) (α'' : Option Lifetime)
        (σ₀ σ : BC.Ty) (w'' : Value), vs'[k']? = some c →
        Read c P₁'' (.mutBorrow ℓ'' α₀'' α'' σ₀ σ w'') →
        root.ExposedMB D (Q' ++ .field k' :: P₁'') ∧ α₀'' ∈ Γ.frozen ∧
          ∀ a, α'' = some a → a ∈ Γ.frozen := by
      intro c ℓ'' α₀'' α'' σ₀ σ w'' hc hr''
      refine hexpF (Q' ++ .field k' :: P₁'') (R ++ .deref :: P₂) ℓ'' α₀'' α'' σ₀ σ w'' ?_
        (by simp) (hrK'.append (.fieldAdt rfl hc rfl hr''))
      rw [hfull, hAB, hP']
      simp
    exact ⟨fun c ℓ'' α₀'' α'' σ₀ σ w'' hc hr'' => (hpath c ℓ'' α₀'' α'' σ₀ σ w'' hc hr'').1,
      .inr fun c ℓ'' α₀'' α'' σ₀ σ w'' hc hr'' => (hpath c ℓ'' α₀'' α'' σ₀ σ w'' hc hr'').2⟩
  -- the family condition: the crossed nodes are at strict prefixes of the whole path
  have hfam : Env.DrCrossFamH_m313C Φ i Ω (Ω.update i out) := by
    intro x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ' α₀' α' τ_p_0' τ_p' w' β'
      τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP' d hd P'' S y hPS hSn hy _ a ha
    obtain ⟨hrr, -, hAB⟩ := hsame x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' f P' f' ℓ'
      α₀' α' τ_p_0' τ_p' w' β' τ''_p τ''_c hget' hrK' hwK' hΩ' hf hrN' hwP'
    subst root'
    obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
      cases S with
      | nil => exact absurd rfl hSn
      | cons e S' => exact ⟨e, S', rfl⟩
    have hrY : Read root (Q' ++ .field k' :: P'') y := hrK'.append (.fieldAdt rfl hf rfl hy)
    refine hfamR (Q' ++ .field k' :: P'') e (S' ++ .deref :: P₂) y ?_ hrY a ha d hd
    rw [hfull, hAB, hPS]
    simp
  exact hmax ⟨_, .inr (.inr ⟨i, hout, hS, hguard, hfam⟩)⟩

/-- **After a maximal run of the reveal for `Φ`, no relaxed zero-cross Dead-Right trigger frozen in
    `Φ` is left in a caller frame** (round m310B, the KD7 class): inside the field `k` of a folded
    value read at `Q` along a folded spine of a named binding `i` outside the current frame, let the
    field typing reach a mutable borrow only by Dead-Right along the loan-aware path `P`
    (`Value.DeadRightAtL_m301B`), with the hard initial lifetimes at the forget-free strict prefixes
    of `P` frozen or hidden (`hP37`), every node at a strict prefix of the whole path
    `Q ++ field k :: P` with its hard initial lifetimes in `Φ d` at every depth `d` whose outer
    frames hold `i` (`hfamR`), and at most one mutable borrow crossed on the whole path (`hone`).
    Then a relaxed step frozen in `Φ` exists, contradicting maximality. -/
theorem Env.revealDrfU_noTrigger_m310B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmax : ¬ ∃ Ω', Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω')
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
    (hP37 : ∀ P' e S y, P = P' ++ e :: S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hfamR : ∀ (R : PathElems) (e : PathElem) (S : PathElems) (y : Value),
      Q ++ .field k :: P = R ++ e :: S → Read root R y →
      ∀ a ∈ y.hardInitLfts, ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → a ∈ Φ d)
    (hone : ∀ (R₁ R₂ R₁' R₂' : PathElems) (ℓ ℓ' : LoanId) (α₀ α₀' : Lifetime)
      (α α' : Option Lifetime) (τ_p_0 τ_p τ_p_0' τ_p' : BC.Ty) (w w' : Value),
      Q ++ .field k :: P = R₁ ++ .deref :: R₂ → Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Q ++ .field k :: P = R₁' ++ .deref :: R₂' →
      Read root R₁' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') → R₁ = R₁') : False :=
  Env.revealDrfU_noTriggerH_m325B hinv hmax hout hget hQ hrK hk hT hk' hdr hP37
    (fun R e S y hR hy a ha d hd => .inl (hfamR R e S y hR hy a ha d hd)) hone

end BorrowCheck.LLBCA

end
