module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDRKit

@[expose] public section

/-!
# The guarded outer NORM / DEAD-RIGHT-F of the fold pass carry from their guards (round m188B)

Port of `Tests/M184IGuardCarryScratch.lean` (investigator m184I, `reports/bc3-wI-m184.md`
cp. 1–2). The crossing record of the pass's own outer steps (`Env.FoldPassCrossOpen`,
`Reorg/FoldPass.lean`) is a theorem: `Env.FoldPassCrossOpen.of_guards`, for every family
`(L, Φ)` and every set of reached states `R`, with no P3-X premise.

* The m22 gate at the crossed positions (`Env.CrossAllGood_m171C`) gives the retyping of every
  crossed borrow's content in every context above `Γ^Ω` (`Value.DrCrossGood_m19w3.hasType`), hence
  in the killed contexts of the thawed context (`Env.hctx_le_thaw`, `BC.Ctx.Le.kill_self`): the
  kept form the kill-step kernels ask (`Env.CrossAllGood_m171C.keptT_m188B`) and the crossing fact
  of the dead hidden borrows (`Env.CrossAllGood_m171C.normCrossH_m188B`).
* **NORM** (`Env.NormStepAtDepthF.killCarry_guard_m188B`): `Call.Env.KillCarry.of_norm_m105A` at
  the fold as content container; the node gate's `Value.StructAlong` gives the loan spine, the
  absence of hard initial lifetimes strictly above the normed borrow, and the normed borrow's full
  form.
* **DEAD-RIGHT-F** (`Env.FoldDeadRightAt.killCarry_guard_m188B`): `Call.Env.KillCarry.of_deadWrap_m51A`
  at the fold as content container, its crossing fact from the gate
  (`Call.Value.containerCrossK_m133A`).

This file is downstream of both kill-carry kernels (`EndLifetimes/ExitNormKit.lean`,
`EndLifetimes/ExitWrapDRKit.lean`), which are downstream of `FoldPass.lean`; the record stays the
interface there.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The m22 gate at every crossed position gives the kept form of every crossed borrow in every
    context above `Γ^Ω` (in particular the killed contexts of the thawed context). -/
theorem Env.CrossAllGood_m171C.keptT_m188B {Γ : BC.LftCtx} {Ω : Env} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {k : Nat} (hk : k < vs.length) {f' : Value}
    {P : PathElems} (hD : D.WellFormed)
    (hg : Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P)
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (Tr : Lifetime → Option Lifetime → Prop) :
    Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ.thaw Ω) Tr vs[k] f' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr₁ hr₁' _ b ht
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) ((Env.hctx Γ.thaw Ω).killOpt b) :=
    (Env.hctx_le_thaw Γ Ω).trans (BC.Ctx.Le.kill_self _ b)
  exact (hg P₁ (.deref :: P₂) hP (List.cons_ne_nil _ _) vs[k] ℓ α₀ α τ_p_0 τ_p w w'
    (List.getElem?_eq_getElem hk) hr₁ hr₁' _ hle ht T_d hT hk').hasType hD hle hwf' hre hr₁'

/-- The same gate gives the crossing fact of the dead hidden borrows, in the thawed context. -/
theorem Env.CrossAllGood_m171C.normCrossH_m188B {Γ : BC.LftCtx} {Ω : Env} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {k : Nat} (hk : k < vs.length) {f' nv : Value}
    {P : PathElems} (hD : D.WellFormed)
    (hg : Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P)
    (hwP : Write vs[k] P nv f')
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.NormCrossHAt_m105A D Δ Ω vs[k] P nv (Env.hctx Γ.thaw Ω) := by
  intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP hr₁ hw₁ _ ht
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ.thaw Ω) := Env.hctx_le_thaw Γ Ω
  have hwb : Write vs[k] (P₁ ++ .deref :: P₂) nv f' := hP ▸ hwP
  have hr₁' : Read f' P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
    have hw₂ : Write (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (.deref :: P₂) nv
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := .derefMutBorrow rfl rfl rfl hw₁
    obtain ⟨m, hm⟩ := read_write_exists hr₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')
    have hwb' := Write.append hr₁ hw₂ hm
    cases Write.det hwb hwb'
    exact hm.readback
  exact (hg P₁ (.deref :: P₂) hP (List.cons_ne_nil _ _) vs[k] ℓ α₀ none τ_p_0 τ_p w w'
    (List.getElem?_eq_getElem hk) hr₁ hr₁' _ hle ht T_d hT hk').hasType hD hle hwf' hre hr₁'

/-- **The whole caller-frame carry of a GUARDED outer NORM, from the guard alone** (no P3-X, no
    crossing record): `Call.Env.KillCarry.of_norm_m105A` at the fold as the content container,
    with `hkept`, `hcrossH` from the m22 gate at the crossed positions and `hfull`, the loan spine
    and `hfree` from the node gate (its `Value.StructAlong`). -/
theorem Env.NormStepAtDepthF.killCarry_guard_m188B {Γ : BC.LftCtx} {i : Nat} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w f' : Value} {act : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong act P) (hact : act = true → BC.LftDead (Env.hctx Γ Ω) α)
    (hrc : Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f')
    (hP37 : Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hcwf : (.mutBorrow ℓ α₀ α τ_p_0 τ_p w : Value).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hg : Env.NormGuard_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P)
    (L Φ : Nat → Finset Lifetime) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ (Ω.update i out) := by
  obtain ⟨-, hf, -, hanc⟩ := Env.RetargetFacts.normStepAtDepthF hinv.toCore
    ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, f', act,
      hget, hQ, hrK, hwK, hwfK, hP, hact, hrc, hwP, hP37, hcwf, hre, rfl⟩
  have hhid : (Ω.update i out).hidden = Ω.hidden := hf.hidden
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hQ) (hhw.2.2.2 _ _ hmem)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f' :=
    Subtype.write_spine hD P hP (fun h _ => by
        rw [Value.toBC, Value.toBC]
        exact BC.SubtypeTF.mutBorrow_none_le_dead (hact h) hcwf.2.2.2.2)
      hwff hrc hwP hrf.loanSet_subset fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hnwf
  obtain ⟨T_d, hT, hk'⟩ : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    have hwfK'' := hwfK
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK''
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hre' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    have h' := hre T_d hT hk'
    rwa [hkill] at h'
  have hwf'BC : f'.toBC.WellFormed D Δ.toBC := (hwff'.weak hD).toBCWF
  /- the node gate: the path is structural, the normed borrow's content has its full form -/
  have hnode := hg.2 T_d hT hk'
  have hS' : f'.StructAlong P := by
    have h := hnode
    unfold Value.DrCrossGood_m19w3 at h
    exact And.left h
  have hS : vs[k].StructAlong P := Value.structAlong_back_m149A hwP hS' (fun e S h => by
    have h1 := congrArg List.length h
    simp only [List.length_append, List.length_cons] at h1
    omega)
  have hfull : HasType D Δ (Env.hctx Γ.thaw Ω) ∅ w τ_p :=
    HasType.mono (Env.hctx_le_thaw Γ Ω)
      (hnode.hasType hD (BC.Ctx.Le.refl _) hwf'BC hre' hwP.readback)
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) [.field k] f'
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  exact Call.Env.KillCarry.of_norm_m105A hD hl hrK trivial hKc hwK₁ hwK (hwff.weak hD)
    (Value.StructAlong.loanSpine P hS) hrc hwP hhid hanc hfull
    (fun P' S y hPS hSne hy => Value.StructAlong.hardInit_strict P' (hPS ▸ hS) hSne hy)
    (fun k' _ => (And.left hg).keptT_m188B hk hD hwf'BC hT hk' hre' _)
    ((And.left hg).normCrossH_m188B hk hD hwP hwf'BC hT hk' hre')

/-- **The whole caller-frame carry of a GUARDED outer DEAD-RIGHT-F, from the guard alone** (no
    P3-X, no crossing record): `Call.Env.KillCarry.of_deadWrap_m51A` at the fold as the content
    container, its `hcrossK` from the m22 gate at the crossed positions. -/
theorem Env.FoldDeadRightAt.killCarry_guard_m188B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hg : Env.DrOuterGuard_m172A D Δ Γ i Ω Ω') (L Φ : Nat → Finset Lifetime) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, rfl⟩ := h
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
  exact Call.Env.KillCarry.of_deadWrap_m51A hD hl hrK hwK hctK hKc hwK₁ hwKP (hwff.weak hD) hP hrN
    (.inl ⟨β, τ'_p, τ'_c, rfl⟩) hwP hnvR hhid hanc hhard
    (Call.Value.containerCrossK_m133A hrK hctK hKc hwK₁ hwP
      fun P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr =>
        hgood.keptT_m188B hk hD (hwff'.weak hD).toBCWF hT hk' (hre T_d hT hk') (fun _ _ => True)
          P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hPe hr₁ hr₁' htr)

/-- **The crossing record of the fold pass holds unconditionally** (round m188B; m184I's
    `Env.FoldPassCrossOpenG_m184I.of_guards`): every `L`, `Φ`, `R`; no P3-X. -/
theorem Env.FoldPassCrossOpen.of_guards {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    (L Φ : Nat → Finset Lifetime) (R : Env → Prop) :
    Env.FoldPassCrossOpen D Δ Γ₀ A L Φ R where
  norm := fun _ _ _ _ hinv _ _ h => by
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, f',
      act, -, ⟨hget, hQ, hrK, hwK, hwfK, hP, hact, hrc, hwP, hP37, hcwf, hre, rfl⟩, hg⟩ := h
    exact Env.FoldPassCarryX.ofKillCarry
      (Env.NormStepAtDepthF.killCarry_guard_m188B hinv hk hget hQ hrK hwK hwfK hP hact hrc hwP
        hP37 hcwf hre hg L Φ)
  deadRight := fun _ _ _ _ hinv _ _ h hg =>
    Env.FoldPassCarryX.ofKillCarry (Env.FoldDeadRightAt.killCarry_guard_m188B hinv h hg L Φ)

end BorrowCheck.LLBCA
