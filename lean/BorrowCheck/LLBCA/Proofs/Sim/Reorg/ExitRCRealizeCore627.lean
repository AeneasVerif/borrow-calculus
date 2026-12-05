module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRCCore627
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitRC613
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion

/-!
# RC-X at the exit: the realization exists, FKS-free — generic part (rounds m613B / m617B; split m627B)

The part of `ExitRCRealize613.lean` that does not read `ExitLive` (RC-SPLIT, `reports/bc3-wB-m627.md`):
`RC613.wfTarget`, `RC613.targetFacts_m617B`, `RC613.realizeA` / `RC613.realizeF` (the exact
realization at a current-frame container, every non-gate field of `Env.ExitRCWrite_m613B`), the END
gates `Env.ExitRCGates_m613B`, `RC617.actStored_deadGood`, `RC617.actStored_actSet`,
`Value.RcNorm_m617B` / `.solo`, `Value.RcVis_m617B` / `.norm`,
`Env.ArlDeadRegionProtOn.rcWrite_m617B`. Below `ExitLive`. Names unchanged. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace RC613

/-- The target of a container write at a current-frame binding is well formed and live (the
    Reorg-Subtype of the exit's RC write, `Env.ExitRCWrite_m613B.reorg`, from its non-gate data). -/
theorem wfTarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root out K K' c c' : Value}
    {Q P : PathElems} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q K) (hwK : Write root Q K' out)
    (hto : K'.toBC = K.toBC)
    (hsK : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K')
    (hwfK' : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hrAll : Read root P c) (hwAll : Write root P c' out) (hbot : PathElem.bot ∉ P)
    (hac : c.ACKept c') (halc' : c'.AllValidLifetimes (Env.hctx Γ Ω)) :
    Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have hs' : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsK
  have hHL : root.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := (hwf.allLive_read_hctx hrootRead).write hwAll halc'
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hbot hac)
  exact hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)

/-- Round m617B: **the target of a container write keeps the hidden lifetimes and the anchor
    pairs** (with its well-formedness, `RC613.wfTarget`; the retargeted bindings of
    `Env.ExitRCWrite_m613B.reorg`). -/
theorem targetFacts_m617B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root out K K' c c' : Value}
    {Q P : PathElems} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q K) (hwK : Write root Q K' out)
    (hto : K'.toBC = K.toBC)
    (hsK : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K')
    (hwfK' : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hrAll : Read root P c) (hwAll : Write root P c' out) (hbot : PathElem.bot ∉ P)
    (hac : c.ACKept c') (halc' : c'.AllValidLifetimes (Env.hctx Γ Ω)) :
    (Ω.update i out).hidden = Ω.hidden ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have hs' : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsK
  have hHL : root.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := (hwf.allLive_read_hctx hrootRead).write hwAll halc'
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hbot hac)
  exact ⟨hb.hidden_eq, hb.anchors_eq⟩

/-- **The exact realization at an activated container of the exit** (round m613B; the FKS-free part
    of `RC608.fold_pass_rcStepA_m608`, from `sim_inv` with pins pending). -/
theorem realizeA {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) {i : Nat} {x : String} {root u c : Value}
    {Q : PathElems} {τ_s : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hpQ : root.PinAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) :
    ∃ c' out, Write u [.loan] c' (u.actSet c') ∧ Write root Q (u.actSet c') out ∧
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet u (u.actSet c') ∧
      (u.actSet c').WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      (u.actSet c').toBC = u.toBC ∧ u.IsContentContainer ∧ (u.actSet c').IsContentContainer ∧
      c'.AllValidLifetimes (Env.hctx Γ Ω) ∧ c.ACKept c' ∧ c.ResKept c' ∧ c'.toBC = τ_s ∧
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' ∧
      c.VmlLive (Env.hctx Γ Ω) ∧ RC608.LoanUniqueIn c ∧ RC608.LoanUniqueIn c' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  have hwfc : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hty : BC.Subtype D Δ.toBC Γh ΑK c.toBC τ_s := RC608.actStored_hasType hs hc hwfK
  have hrAll : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hrc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
  have halc : c.AllValidLifetimes Γh := hwf.allLive_read_hctx hrc
  have halu : u.AllValidLifetimes Γh := hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hsp : root.FoldedSpineAlong (Q ++ [.loan]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, RC608.actStored_spine hs hc⟩
  have hbot : PathElem.bot ∉ Q ++ [.loan] := hsp.var_bot_not_mem.2
  obtain ⟨c', hsc, hto', halc', hwfc', -, -, hres, hac, -⟩ := RC608.realize (Ω := Ω)
    (Λ := Ω.loanSet) hD hty halc hwfc (hwf.mutBorrowLinked_hctx_of_envRead hrc)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrc) hrc.loanSet_subset (RC608.actStored_valid hs halu)
    hHLc (Read.anchorsDead_of_binding hhw hmem hrAll hbot)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hre : BC.Subtype D Δ.toBC Γh ΑK c'.toBC τ_s := by
    rw [hto']
    exact .reflOld rfl
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hwAll : Write root (Q ++ [.loan]) c' out := Write.append hrK (Value.actStored_write hs c') hwK
  have hl' : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  exact ⟨c', out, Value.actStored_write hs c', hwK, Subtype.actSet hs hc hwfK hsc hre,
    Value.WellFormed.actSet hs hwfK hwfc' hre, Value.actStored_toBC hs c', hctK, hctK', halc', hac,
    hres, hto', hsc, VmlLive.of_allValidLifetimes halc,
    RC608.LoanUniqueIn.of_envRead hwf.toWellFormed hrc,
    RC608.LoanUniqueIn.of_envRead (wfTarget hwf hget hQ hrK hwK (Value.actStored_toBC hs c')
      (Subtype.actSet hs hc hwfK hsc hre) (Value.WellFormed.actSet hs hwfK hwfc' hre) hrAll hwAll
      hbot hac halc').toWellFormed (EnvRead.base (π := ⟨i, Q ++ [.loan]⟩) hl' hwAll.readback)⟩

/-- **The exact realization at a fold-field container of the exit** (round m613B; the FKS-free part
    of `RC608.fold_pass_rcStepF_m608`, from `sim_inv` with pins pending). -/
theorem realizeF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {T_d : BC.TypeDecl} (hget : Ω.bindings[i]? = some (.named x, root))
    (hpQ : root.PinAlong Q) (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hk : k < vs.length) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    ∃ f' out,
      Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) [.field k] f'
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) ∧
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ).WellFormed D Δ
        (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ).toBC =
        (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC ∧
      f'.AllValidLifetimes (Env.hctx Γ Ω) ∧ vs[k].ACKept f' ∧ vs[k].ResKept f' ∧
      f'.toBC = (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet vs[k] f' ∧
      vs[k].VmlLive (Env.hctx Γ Ω) ∧ RC608.LoanUniqueIn vs[k] ∧ RC608.LoanUniqueIn f' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set K := Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ
  set τf := (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : K.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hty : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC τf := (hfield T_d hT hk').2
  have hrAll : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [K, Value.childAt, hk], .base rfl rfl⟩)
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
  obtain ⟨f', hsf, hto', half', hwff', -, -, hres, hac, -⟩ := RC608.realize (Ω := Ω)
    (Λ := Ω.loanSet) hD hty half hwff (hwf.mutBorrowLinked_hctx_of_envRead hrf)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrf) hrf.loanSet_subset hvτ hHLf
    (Read.anchorsDead_of_binding hhw hmem hrAll hbot)
  set K' := Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ
  obtain ⟨out, hwK⟩ := read_write_exists hrK K'
  have hwKe : Write K [.field k] f' K' :=
    Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hwAll : Write root (Q ++ [.field k]) f' out := Write.append hrK hwKe hwK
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
  have hto : K'.toBC = K.toBC := Value.toBC_wrapFoldedField k _
  have hl' : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  exact ⟨f', out, hwKe, hwK, hsK, hwfK', hto, half', hac, hres, hto', hsf,
    VmlLive.of_allValidLifetimes half, RC608.LoanUniqueIn.of_envRead hwf.toWellFormed hrf,
    RC608.LoanUniqueIn.of_envRead (wfTarget hwf hget hQ hrK hwK hto hsK hwfK' hrAll hwAll hbot hac
      half').toWellFormed (EnvRead.base (π := ⟨i, Q ++ [.field k]⟩) hl' hwAll.readback)⟩

end RC613

/-- Proof-only (round m613B): **the END gates of an RC write at its realized content** (the gate
    fields of `Env.ExitRCWrite_m613B`, m611C's C1 / C2). Round m617B: the gates `pmb` / `phi` /
    `rb` are gone (they follow from the realization's subtyping, `Env.ExitRCWrite_m613B.subC`). -/
structure Env.ExitRCGates_m613B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (out : Value) (Q : PathElems) (e : PathElem) (c c' : Value) : Prop where
  jleaf : ∀ (U : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
    (σ_0 σ : BC.Ty) (u : Value), Read c' U (.mutBorrow ℓ β₀ β σ_0 σ u) →
    Env.FksAt D Δ Γ (Ω.update i out) ⟨i, (Q ++ [e]) ++ U⟩ β₀ β σ u
  fvh : ∀ (U : PathElems) (ℓ : LoanId) (β₀ a : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    Read c' U (.mutBorrow ℓ β₀ (some a) σ_0 σ u) → β₀ ∈ Ω.hidden.toFinset →
    β₀ ∉ Env.prot Γ Ω → a ≠ β₀ →
    ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, (Q ++ [e]) ++ U⟩ β₀ →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ u σ
  cov : ∀ (U : PathElems) (ℓ : LoanId) (β₀ α : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    Read c' U (.mutBorrow ℓ β₀ (some α) σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω →
    α ∈ Ω.hidden → α ∉ Env.prot Γ Ω →
    Env.CovAt_m437A D Δ (Env.hctx Γ Ω) out ((Q ++ [e]) ++ U) α σ u
  adr : ∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ (Ω.update i out)

/-! ## Round m617B: the image full form from the dead-good stored type (m611C's C4) and the normal gate

`reports/bc3-wB-m617.md`. m611C's C4 (the IMAGE full form from endability), taken — as m618I
(`reports/bc3-wI-m618.md`) prescribes — from the tree's `BC.Ty.DeadGood_m256A` rather than from a
port of m611C's scratch `EPath` (which has no ADT step): at a root named in `E` the stored type of
EVERY activated node on a pin path is dead-good in `Γ^Ω` (`RC617.actStored_deadGood`, m618I's T3);
dead-goodness goes down any pin path of the realized content (`Value.deadGood_pinAlong_m256A`), so
a normalized borrow `MB(…, none, …, σ, u)` at a pin path of the content has the dead clause
`toBC u ≤ σ` — its image full form (`Value.RcNorm_m617B.solo`). Hence J-LEAF, F‴ₕ and the cover gate
hold as soon as every hidden-unprotected borrow of the realized content is normalized at a pin path
(`Value.RcNorm_m617B`), and RC-X then fires (`Env.exitRCCand_of_norm_m617B`); at a VISIBLE container
it is enough that such borrows are BC-visible (`Value.RcVis_m617B.norm`,
`Env.exitRCCand_of_vis_m617B`). -/

namespace RC617

/-- **The stored type of an activated node on a pin path of an endable root is dead-good in
    `Γ^Ω`** (m618I's T3, `Tests/M618IDeadClauseScratch.lean`, ported verbatim: ED-1
    `Env.deadGood_arlFutureLoan_m256A` generalized to every activated node, invisible ones
    included): the root's BC view is endable in `Γ^Ω` (`hidden_wf`: hidden-free), hence dead-good
    (`BC.Ty.Endable.deadGood_m256A`), down the pin path (`Value.deadGood_pinAlong_m256A`), along the
    node's stored-type step. -/
theorem actStored_deadGood {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpa : root.PinAlong Q)
    {u : Value} {τ_s : BC.Ty} (hr : Read root Q u) (hs : u.actStored = some τ_s) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ_s := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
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
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hg := Value.deadGood_pinAlong_m256A hD hpa hr hwfr (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl Γ) (BC.Ty.Endable.deadGood_m256A hD hendH hw)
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

theorem actStored_actSet {u c' : Value} {κ : BC.Ty} (hs : u.actStored = some κ) :
    (u.actSet c').actStored = some κ := by
  cases u with
  | activatedResBorrow => simpa [Value.actSet, Value.actStored] using hs
  | activatedResLoan => simpa [Value.actSet, Value.actStored] using hs
  | _ => simp [Value.actStored] at hs

end RC617

/-- Proof-only (round m617B): **normal realized content** — every mutable borrow of `c'` whose
    initial lifetime is hidden and unprotected is normalized (view `none`) at a pin path of `c'`.
    The single remaining condition of RC-X at an activated container of an endable root
    (`Env.exitRCCand_of_norm_m617B`). -/
def Value.RcNorm_m617B (Γ : BC.LftCtx) (Ω : Env) (c' : Value) : Prop :=
  ∀ (U : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty)
    (u : Value), Read c' U (.mutBorrow ℓ β₀ β σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω →
    β = none ∧ c'.PinAlong U

/-- **Normal content of a dead-good type is SOLO** (m611C's C4 through m618I's route): each such
    borrow `MB(ℓ, β₀, none, σ_0, σ, u)` at a pin path of `c'` has a dead-good BC view
    (`Value.deadGood_pinAlong_m256A`), i.e. its dead clause `toBC u ≤ σ` at `∅` in `Γ^Ω` — its IMAGE
    full form. -/
theorem Value.RcNorm_m617B.solo {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {c' : Value} {κ : BC.Ty} {Α : BC.LftSet} {ad : Bool} (hD : D.WellFormed)
    (h : c'.RcNorm_m617B Γ Ω) (hto : c'.toBC = κ)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) κ)
    (hwf : c'.WellFormed D Δ (Env.hctx Γ Ω) Α ad) (hah : c'.AnchorsHidden)
    (hhl : c'.HiddenLive (Env.hctx Γ Ω)) : Value.RcSolo_m613B D Δ Γ Ω c' := by
  intro U ℓ β₀ β σ_0 σ u hr hh hp
  obtain ⟨rfl, hpa⟩ := h U ℓ β₀ β σ_0 σ u hr hh hp
  refine ⟨rfl, ?_⟩
  have hgN := Value.deadGood_pinAlong_m256A hD hpa hr hwf hah hhl (hto ▸ hg)
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hgN
  exact hgN.apply (P := []) .nil (.emptyDead rfl)

/-- Proof-only (round m617B): **visible realized content** — every mutable borrow of `c'` whose
    initial lifetime is hidden and unprotected lies at a BC-visible path of `c'` (positional only:
    its view is then `none` by itself, `Value.RcVis_m617B.norm`). -/
def Value.RcVis_m617B (Γ : BC.LftCtx) (Ω : Env) (c' : Value) : Prop :=
  ∀ (U : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty)
    (u : Value), Read c' U (.mutBorrow ℓ β₀ β σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω →
    c'.VisibleAlong U

/-- **A hidden-unprotected borrow at a visible path of a hidden-free content is normalized**: its
    view is a lifetime of the content's BC view (`Read.toBC_lifetimes_subset`), so not hidden;
    valid, so live in `Γ`; below the borrow's initial lifetime (the MB clause of `WellFormed`),
    which it would protect (`Env.prot_of_liveLe`). -/
theorem Value.RcVis_m617B.norm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {c' : Value} {κ : BC.Ty} {Α : BC.LftSet} {ad : Bool} (hhw : Env.HiddenWf Γ Ω)
    (h : c'.RcVis_m617B Γ Ω) (hto : c'.toBC = κ) (hX : ∀ z ∈ Ω.hidden, z ∉ κ.lifetimes)
    (hwf : c'.WellFormed D Δ (Env.hctx Γ Ω) Α ad) (hval : c'.AllValidLifetimes (Env.hctx Γ Ω)) :
    c'.RcNorm_m617B Γ Ω := by
  intro U ℓ β₀ β σ_0 σ u hr hh hp
  have hvis := h U ℓ β₀ β σ_0 σ u hr hh hp
  refine ⟨?_, Value.PinAlong.of_visibleAlong hvis⟩
  cases β with
  | none => rfl
  | some y =>
      exfalso
      have hyκ : y ∈ κ.lifetimes := by
        rw [← hto]
        exact hr.toBC_lifetimes_subset hvis (by simp [Value.toBC, BC.Ty.lifetimes])
      have hwfN := Value.WellFormed.read_at_spine hr hwf
        (Value.PinAlong.foldedSpine U (Value.PinAlong.of_visibleAlong hvis))
      have hle : BC.LftLe (Env.hctx Γ Ω) (some y) (some β₀) := hwfN.1
      have hyv := (hval.read hr).2.1
      rcases (Env.hctx_live_mem_iff Γ Ω y).mp (BC.LftValid_some.mp hyv) with hyl | hyh
      · exact hp (Env.prot_of_liveLe hhw hyl hh hle)
      · exact hX y hyh hyκ

/-- **`Env.ArlDeadRegionProtOn` across a write at an invisible position** (round m617B; the twin of
    `Env.ArlDeadRegionProtOn.of_write` for a new node that may hold mutable borrows): the activated
    reserved loan is visible, so not at or below the written position; a subject borrow at or below
    it is a borrow of the new node, which `hsub` protects; any other one is read back with the same
    signature (crossed above: `Write.cons_inv_mutBorrow`), its pin path going back across the
    write. -/
theorem Env.ArlDeadRegionProtOn.rcWrite_m617B {S : String → Prop} {K : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π nt Ω')
    (hnv : ∀ v, Ω'.lookup π.pos = some v → ¬ v.VisibleAlong π.projs)
    (hsub : ∀ (U : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read nt U (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot K Ω)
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
      rw [hU] at hrM
      obtain ⟨m, hm, hmU⟩ := hrM.split
      obtain rfl := Read.det hm hwr.readback
      exact hsub U ℓ α₀ α τ_p_0 τ_p w hmU hh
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

end BorrowCheck.LLBCA

end
