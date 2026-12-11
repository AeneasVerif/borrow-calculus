module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSameFoldKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascade

/-!
# The LOWER, P-DEMOTE and ActLOWER arms of the End exit's cascade carry the caller kill-steps (round m110A)

`reports/bc3-wA-m110.md`. Each step writes, in the field `k` of a folded value `K`, a node with
the same children and fold data as the replaced one, neither a mutable borrow, so the same-fold
kit `Call.Env.KillCarry.of_sameFold_m110A` applies, given the crossing fact of the crossed borrows
and the forgettability of the ancestors-or-self of the rewritten node:
- LOWER (`Env.LowerStepAtDepthF.killCarry_m110A`): both from the lowering itself, dead ↦ `∅`
  lowers the folded header's BC view in every context in which the lowered lifetimes are dead
  (`Call.Value.lowerHeader_le_m110A`), for every family, in every frame;
- P-DEMOTE (`Env.DemoteStepAtDepthFC.killCarry_m110A`): the crossing fact from the step's
  crossing premise, the forgettability of the demoted loan from Forgettable-ReservedLoan's loan
  half, that of its strict ancestors from the outer-frame covers clause of the cascade's copy of
  the step (round m110A);
- ActLOWER (`Env.ActLowerStep.killCarry_m110A`): both from the step's outer-frame clause (the
  crossing fact since round m105A, the forgettability since round m110A).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Two dead lifetimes compare at every variance. -/
theorem BC.LftComp.of_bothDead_m110A {G : BC.LftCtx} (p : BC.Variance) {a b : Option Lifetime}
    (ha : BC.LftDead G a) (hb : BC.LftDead G b) : BC.LftComp G p a b := by
  cases p with
  | covariant => exact .deadLe hb
  | contravariant => exact .deadLe ha
  | invariant => exact ⟨.deadLe ha, .deadLe hb⟩

namespace Call

/-- **A LOWER lowers the BC view of the folded value** (the converse direction of
    `Subtype.lowerFoldedHeader`'s BC header): each argument is kept or, dead in `Θ`, replaced by
    `∅`; in every context `G` weakening `Θ` the two are dead, so the new header is below the old
    one at every variance. -/
theorem Value.lowerHeader_le_m110A {Θ G : BC.LftCtx} {T₁ : String} {n₁ : Nat}
    {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ : List BC.Ty} {vs₁ : List Value}
    {ηs₁ : List Lifetime} {φ₁ : Bool} {T_d₁ : BC.TypeDecl} (hT₁ : D.HasTypeDecl T₁ T_d₁)
    (hlen₁ : αs₁.length = αs'₁.length)
    (hcomp : ∀ j (hj : j < αs₁.length), αs'₁[j]'(hlen₁ ▸ hj) = αs₁[j] ∨
      (BC.LftDead Θ αs₁[j] ∧ αs'₁[j]'(hlen₁ ▸ hj) = none))
    (hle : BC.Ctx.Le Θ G) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC G Α
      (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).toBC
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).toBC := by
  have hH : BC.Subtype D Δ.toBC G Α (.adt T₁ (αs'₁.map BC.LftVar.ofOpt) τs₁)
      (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) := by
    refine BC.SubtypeM.adtOld rfl rfl hT₁ hlen₁.symm (fun j hj => ?_) rfl
      fun _ _ => BC.SubtypeMV.refl_self
    have hj₁ : j < αs₁.length := hlen₁ ▸ hj
    rcases hcomp j hj₁ with he | ⟨hd, he⟩
    · rw [he]
      exact BC.LftComp.of_deadToEmpty _ (.inl rfl)
    · rw [he]
      exact BC.LftComp.of_bothDead_m110A _ (.emptyDead rfl) (hle.lftDead hd)
  simp only [Value.toBC]
  simpa only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] using hH

/-- **The LOWER at depth of the End exit's cascade carries the caller kill-steps**, for every
    tracked family, in every frame (round m110A; formerly part (A) of
    `Env.exitStep_outerKillCarry_TODO`). The lowered folded value keeps its fields and fold
    data (`Value.SameFold.adtHeader`), has no hard initial lifetime and no forgettability source,
    and its BC view lowers in every context at least as dead as `Γ^Ω`
    (`Call.Value.lowerHeader_le_m110A`): the crossed borrows' contents lower
    (`Write.subtype_back_le`) and the forgettable ancestors stay forgettable
    (`BC.Forgettable.write`), so `Call.Env.KillCarry.of_sameFold_m110A` applies. -/
theorem _root_.BorrowCheck.LLBCA.Env.LowerStepAtDepthF.killCarry_m110A {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hvw : Env.VariantsWf D Δ Ω) (L Φ : Nat → Finset Lifetime) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, hT₁, hcomp, -, -, -, -,
    rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by
    simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hlow : ∀ (G : BC.LftCtx), BC.Ctx.Le (Env.hctx Γ.thaw Ω) G → ∀ Α : BC.LftSet,
      BC.Subtype D Δ.toBC G Α
        (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).toBC
        (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).toBC :=
    fun G hG Α => Value.lowerHeader_le_m110A hT₁ hlen₁ hcomp ((Env.hctx_le_thaw Γ Ω).trans hG) Α
  refine Env.KillCarry.of_sameFold_m110A hl hrK hct hKc hwK₁ hwK hrc hwP hh hanc
    (Value.SameFold.adtHeader _ _ _ _ _ _ _ _ _ _)
    (fun e _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt])
    (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) ?_ ?_ (fun _ _ _ _ _ _ he => by cases he)
  · intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr₁ hw₁ G hG ht
    subst hP
    obtain ⟨m, hm, hmP⟩ := Read.split hrc
    obtain rfl := Read.det hm hr₁
    obtain ⟨d, hd, hdn⟩ := Read.cons_iff.mp hmP
    simp only [Value.childAt, Option.some.injEq] at hd
    subst hd
    have hsub := Write.subtype_back_le hw₁ hdn (hlow G hG)
      (((((hvw.root hl).read hrK).child hKc).read hr₁).child (e := .deref) rfl)
    unfold HasType at ht ⊢
    exact (hsub ∅).trans ht
  · intro P₁ P₂ y y' Α inside hP hy hwy hf
    subst hP
    obtain ⟨m, hm, hmP⟩ := Read.split hrc
    obtain rfl := Read.det hm hy
    exact BC.Forgettable.write hf hwy hmP (hlow _ (BC.Ctx.Le.refl _))
      ((((hvw.root hl).read hrK).child hKc).read hm)

/-- **The P-DEMOTE of the End exit's cascade carries the caller kill-steps**, for every tracked
    family, in an outer frame (round m110A; formerly part (B) of
    `Env.exitStep_outerKillCarry_TODO`). The demoted loan keeps its child and fold data
    (`Value.SameFold.demote`), its forgettability sources only grow (the demoted loan's content
    becomes one), its hard initial lifetimes shrink (`{α₀, β₀} ↦ {β₀}`); the crossed borrows are
    retyped by the step's crossing premise (every context); the demoted loan stays forgettable
    when it was (Forgettable-ReservedLoan's loan half, `BC.Forgettable.forgetHead`), and its strict
    ancestors by the step's outer-frame covers clause (`Value.ForgetKeptAbove_m110A`), so
    `Call.Env.KillCarry.of_sameFold_m110A` applies. -/
theorem _root_.BorrowCheck.LLBCA.Env.DemoteStepAtDepthFC.killCarry_m110A {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.DemoteStepAtDepthFC D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hout : Ω'.outFrames ≠ Ω.outFrames)
    (L Φ : Nat → Finset Lifetime) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, -, hrK, hwK, hwfK, -, hrc, hwP, -, -, hcr, -, -, hkeepC, -, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by
    simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hwfn := (((hwfK.foldedField hk).1.weak hD).read hrc).toBCWF
  refine Env.KillCarry.of_sameFold_m110A hl hrK hct hKc hwK₁ hwK hrc hwP hh hanc
    (Value.SameFold.demote _ _ _ _ _ _ _ _ _ _)
    (fun e he => by
      cases e with
      | loan => simp [Value.forgetSourceAt] at he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt])
    (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun P₁ P₂ ℓ' β₀' β' σ_0 σ u u' hP hr₁ hw₁ G _ ht =>
      hcr P₁ P₂ ℓ' β₀' β' σ_0 σ u u' hP hr₁ hw₁ G ht) ?_
    (fun _ _ _ _ _ _ he => by cases he)
  intro P₁ P₂ y y' Α inside hP hy hwy hf
  cases P₂ with
  | nil =>
      simp only [List.append_nil] at hP
      subst hP
      obtain rfl := Read.det hy hrc
      obtain rfl := Write.det hwy (.base rfl rfl)
      have hh' := hf.forgetHead hD hwfn
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh' ⊢
      obtain ⟨-, hside, hfF, -⟩ := hh'
      exact .mutLoan rfl hfF hside
  | cons e P₂ =>
      exact hkeepC hi P₁ (e :: P₂) y y' Α inside hP (List.cons_ne_nil _ _) hy hwy hf

/-- **The ActLOWER of the End exit's cascade carries the caller kill-steps**, for every tracked
    family, in an outer frame (round m110A; formerly part (B) of
    `Env.exitStep_outerKillCarry_TODO`). The re-chosen activated loan keeps its child and fold
    data (`Value.SameFold.arlFuture`), has no hard initial lifetime and no forgettability source;
    the step's outer-frame clause gives the crossing fact of the crossed borrows (every context)
    and the forgettability of the loan and of its strict ancestors (round m110A), so
    `Call.Env.KillCarry.of_sameFold_m110A` applies. The step has no producer. -/
theorem _root_.BorrowCheck.LLBCA.Env.ActLowerStep.killCarry_m110A {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.ActLowerStep D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hout : Ω'.outFrames ≠ Ω.outFrames)
    (L Φ : Nat → Finset Lifetime) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
    c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨-, hcl⟩, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨hcr, hself, hkeepC⟩ := hcl.1 hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by
    simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  refine Env.KillCarry.of_sameFold_m110A hl hrK hct hKc hwK₁ hwK hrc hwP hh hanc
    (Value.SameFold.arlFuture _ _ _ _ _ _ _)
    (fun e _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt])
    (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun P₁ P₂ ℓ' β₀' β' σ_0 σ u u' hP hr₁ hw₁ G _ ht =>
      hcr P₁ P₂ ℓ' β₀' β' σ_0 σ u u' hP hr₁ hw₁ G ht) ?_
    (fun _ _ _ _ _ _ he => by cases he)
  intro P₁ P₂ y y' Α inside hP hy hwy hf
  cases P₂ with
  | nil =>
      simp only [List.append_nil] at hP
      subst hP
      obtain rfl := Read.det hy hrc
      obtain rfl := Write.det hwy (.base rfl rfl)
      simp only [Value.toBC] at hf ⊢
      exact hself Α inside hf
  | cons e P₂ =>
      exact hkeepC P₁ (e :: P₂) y y' Α inside hP (List.cons_ne_nil _ _) hy hwy hf

/-- **`Call.Env.KillCarry` across an outer same-fold rewrite below a content container, with the
    anchor step given** (round m339A: `Env.KillCarry.of_sameFold_m110A` with its premise "the
    rewritten container is no activated reserved loan" replaced by the root's anchor step, which
    ActDEMOTE proves at the rewritten reservation, `Value.AnchStep_m155I.dresKept_m339A`). -/
theorem Env.KillCarry.of_sameFoldA_m339A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω : Env}
    {p : Nat} {Q P : PathElems} {root out K K' cK cK' n nv : Value} {ek : PathElem}
    (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwo : Write root Q K' out) (hrc : Read cK P n) (hwP : Write cK P nv cK')
    (hh : (Ω.update p out).hidden = Ω.hidden) (hanc : (Ω.update p out).anchors = Ω.anchors)
    (hs : n.SameFold nv) (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts ⊆ n.hardInitLfts)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnmbn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read cK P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nv w' →
      ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Ξ.thaw Ω) G →
        HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p)
    (hkeep : ∀ (P₁ P₂ : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool),
      P = P₁ ++ P₂ → Read cK P₁ x → Write x P₂ nv x' →
      BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside x.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside x'.toBC)
    (hanch : root.AnchStep_m155I out) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [hanc])
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwr : Write root (Q ++ ek :: P) nv out := Write.append hrK hwKP hwo
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ K' (Ω.update p out) := .base hl hwo rfl
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  have hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong ((Q ++ ek :: P) ++ e :: S) :=
    fun e S => Value.container_below_invisible_m110A hrK hct P e S
  have hcrossK : ∀ (Tr : Lifetime → Option Lifetime → Prop),
      Value.DWCrossAt_m51A D Δ Tr (Env.hctx Ξ.thaw Ω) root (Q ++ ek :: P) nv := fun Tr =>
    Value.containerCross_m105A hrK hct hKc hwK hwP
      fun P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ _ G hG ht =>
        hcross P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ G hG ht
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.of_sameFold_m110A hl hrn hwr rfl hs hnmb hinv hto (hctx Ξ).symm
        (fun _ _ => hcrossK _) (BC.Ctx.Le.refl _),
      Env.RevealCarry.of_sameFold_m110A hl hrK hct hKc hrc hwr (hctx Ξ.thaw) hs hfs hhard hnmbn
        hkeep,
      Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [hanc]; exact hq),
      .ofReal (Env.KillStepsCarryV.of_sameFold_m110A hl hrn hwr rfl hs hnmb hinv hto
        (hctx Ξ.thaw) (fun _ _ => hcrossK _) (BC.Ctx.Le.refl _)),
      Env.AnchCarryP_m155I.of_update_m167B hl
        (fun _ => Value.AnchRootStep_m167B.of_write hrK hwo (le_of_eq (by rw [hto]))
          (le_of_eq (by rw [Value.IsContentContainer.initLfts_eq hct',
            Value.IsContentContainer.initLfts_eq hct]))
          hanch)
        (fun q hq => by rw [hanc]; exact hq)⟩
    (Env.OuterFormsCarry.of_sameFold_m110A hl hrK hct hKc hrc hwP hwK hwo hh hanc hs hnmb
      fun P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ ht =>
        hcross P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ _ (BC.Ctx.Le.refl _) ht)



/-- **The ActDEMOTE of the End exit's cascade carries the caller kill-steps**, for every tracked
    family, in an outer frame (round m339A). The de-reserved loan keeps its child and fold data
    (`Value.SameFold.demote`), its forgettability sources only grow, its hard initial lifetimes
    shrink; the holder chain crosses no mutable borrow (`Value.HoldChainTo_m334I.noMbAbove`); the
    de-reserved loan stays forgettable when it was (Forgettable-ReservedLoan's loan half), its
    strict ancestors by the step's outer clause; the anchor step at the reservation. -/
theorem _root_.BorrowCheck.LLBCA.Env.ActDemoteStep_m334I.killCarry_m339A {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hout : Ω'.outFrames ≠ Ω.outFrames)
    (L Φ : Nat → Finset Lifetime) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
    hrK, hwK, hs, hc, -, hP, hrc, hwP, hwfn, -, -, -, hcl, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨-, -, hkeepC⟩ := hcl hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hbc := (hwfn.weak hD).toBCWF
  refine Env.KillCarry.of_sameFoldA_m339A hl hrK hctK hc (Value.actStored_write hs c') hwK hrc hwP
    hh hanc (Value.SameFold.demote _ _ _ _ _ _ _ _ _ _)
    (fun e he => by
      cases e with
      | loan => simp [Value.forgetSourceAt] at he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt])
    (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun P₁ P₂ ℓ' β₀' β' σ_0 σ w w' hPe hr₁ _ _ _ _ =>
      absurd hr₁ (hP.noMbAbove hPe (List.cons_ne_nil _ _) · ℓ' β₀' β' σ_0 σ w rfl)) ?_
    (Value.AnchStep_m155I.dresKept_m339A hrAll hwAll)
  intro P₁ P₂ y y' Α inside hPe hy hwy hf
  cases P₂ with
  | nil =>
      simp only [List.append_nil] at hPe
      subst hPe
      obtain rfl := Read.det hy hrc
      obtain rfl := Write.det hwy (.base rfl rfl)
      have hh' := hf.forgetHead hD hbc
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh' ⊢
      obtain ⟨-, hside, hfF, -⟩ := hh'
      exact .mutLoan rfl hfF hside
  | cons e P₂ =>
      exact hkeepC P₁ (e :: P₂) y y' Α inside hPe (List.cons_ne_nil _ _) hy hwy hf

end Call

end BorrowCheck.LLBCA

end
