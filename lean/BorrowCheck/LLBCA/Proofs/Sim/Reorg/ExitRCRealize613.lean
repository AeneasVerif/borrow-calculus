module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRC606
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExitRCRealizeCore627

/-!
# RC-X at the exit: the realization exists, FKS-free (round m613B)

`reports/bc3-wB-m613.md`. m611C's correction C1: the per-step facts of the exit's retarget cascade
are the FKS-FREE core — no FKS v2 is read or owed until the end of the run. Here: at a state of
`sim_inv` with pins pending, at ANY current-frame container of the retarget cascade
(`RC608.Cont`: an activated reserved node, or a field of an unanchored headed fold, at a pin path),
the exact realization of the content against its component (`RC608.realize`) exists and supplies
every non-gate field of the exit's composite RC write `Env.ExitRCWrite_m613B`, with the counts
(no more `RL(true)`, no more open mutable borrows) and the forward tracking of the borrows
(`RC608.Fwd`). So RC-X (`Env.ExitRCCand_m613B`) fires at every such container whose realized
content meets the END gates (`Env.exitRCCand_of_gates_m613B`): the gates are the ONLY obstruction.
Proof-only. Round m627B (RC-SPLIT): the generic part (everything not reading `ExitLive`) moved,
names unchanged, to `ExitRCRealizeCore627.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **RC-X fires at every container whose exact realization meets the END gates** (round m613B;
    m611C's C1: the realization itself is FKS-free, `RC613.realizeA` / `RC613.realizeF`). At a
    current-frame container of the retarget cascade (`RC608.Cont`) at a pin path, with (CF) at its
    content position: the realization `c ↦ c'` (`c'.toBC` the component exactly) keeps the
    `RL(true)` and open-borrow counts from growing (`RC608.rlTrueCount_le`, `RC608.Subtype.fwd`);
    if at the realized content the END gates, the anchor-form gate and a strict progress (a count
    drops or a dead borrow is left to PIN) hold, the state has an RC-X outcome. -/
theorem Env.exitRCCand_of_gates_m613B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) {i : Nat} {x : String} {root c : Value}
    {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hpa : root.PinAlong (Q ++ [e])) (hcont : RC608.Cont D root Q e c κ)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ [e]⟩)
    (hG : ∀ (K K' c' out : Value), Read root Q K → K.childAt e = some c → Write K [e] c' K' →
      Write root Q K' out → K'.IsContentContainer →
      K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) →
      c'.AllValidLifetimes (Env.hctx Γ Ω) → c.ACKept c' → c'.toBC = κ →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' →
      c.VmlLive (Env.hctx Γ Ω) →
      (Ω.update i out).hidden = Ω.hidden → (Ω.update i out).anchors = Ω.anchors →
      Env.ExitRCGates_m613B D Δ Γ Ω i out Q e c c' ∧
      ((∀ a τ_p₁ τ_c₁ β τ_f c₀, K' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨
        (root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) → out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω))) ∧
      ((Ω.update i out).rlTrueCount < Ω.rlTrueCount ∨
        (Ω.update i out).openMbCount < Ω.openMbCount ∨
        ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
          (τ_p_0 τ_p : BC.Ty) (v_c : Value),
          (Ω.update i out).bindings[π.pos]? = some (.named x, root) ∧
          Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
          ¬ root.VisibleAlong π.projs ∧
          ((α₀ ∈ (Ω.update i out).hidden ∧ α₀ ∉ Env.prot Γ (Ω.update i out) ∧
              ¬ (Ω.update i out).InsideFoldedHidingChain π α₀) ∨
            BC.Subtype D Δ.toBC (Env.hctx Γ (Ω.update i out)) ∅ v_c.toBC τ_p))) :
    Env.ExitRCCand_m613B D Δ Γ Ω := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix hpa
  have hsp : root.FoldedSpineAlong (Q ++ [e]) := Value.PinAlong.foldedSpine _ hpa
  have hbot : PathElem.bot ∉ Q ++ [e] := hsp.var_bot_not_mem.2
  /- the realization, at either container kind -/
  obtain ⟨K, K', c', out, hrK, hct, hch, hwKe, hwK, hsK, hwfK', hto, hct', halc', hac, hres, hex,
      hsc, hvl, hu, hu'⟩ :
      ∃ K K' c' out, Read root Q K ∧ K.IsContentContainer ∧ K.childAt e = some c ∧
        Write K [e] c' K' ∧ Write root Q K' out ∧
        Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K' ∧
        K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
        K'.toBC = K.toBC ∧ K'.IsContentContainer ∧ c'.AllValidLifetimes (Env.hctx Γ Ω) ∧
        c.ACKept c' ∧ c.ResKept c' ∧ c'.toBC = κ ∧
        Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' ∧
        c.VmlLive (Env.hctx Γ Ω) ∧ RC608.LoanUniqueIn c ∧ RC608.LoanUniqueIn c' := by
    rcases hcont with ⟨X, hrX, hs, rfl, hc⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrX, rfl, hck,
      hT, hk', rfl⟩
    · obtain ⟨c', out, hwKe, hwK, hsK, hwfK', hto, hct, hct', halc', hac, hres, hex, hsc, hvl, hu,
        hu'⟩ := RC613.realizeA hinv hget hpQ hrX hs hc
      exact ⟨X, _, c', out, hrX, hct, hc, hwKe, hwK, hsK, hwfK', hto, hct', halc', hac, hres, hex,
        hsc, hvl, hu, hu'⟩
    · obtain ⟨hkv, hck'⟩ := List.getElem?_eq_some_iff.mp hck
      subst hck'
      obtain ⟨f', out, hwKe, hwK, hsK, hwfK', hto, half', hac, hres, hex, hsc, hvl, hu, hu'⟩ :=
        RC613.realizeF hinv hget hpQ hrX hkv hT hk'
      exact ⟨_, _, f', out, hrX, by simp [Value.IsContentContainer],
        by simp [Value.childAt, hkv], hwKe, hwK, hsK, hwfK', hto,
        by simp [Value.IsContentContainer], half', hac, hres, hex, hsc, hvl, hu, hu'⟩
  have hrAll : Read root (Q ++ [e]) c := hrK.append (Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩)
  have hwAll : Write root (Q ++ [e]) c' out := Write.append hrK hwKe hwK
  /- the counts -/
  have hrlE : (Ω.update i out).rlTrueCount + c.rlTrueCount = Ω.rlTrueCount + c'.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ [e]⟩) (.base hl hrAll) (.base hl hwAll rfl)
  have hmbW := hwAll.openMbCount_add hrAll hbot hsp.noVml
  have hmbE := RC608.openMbCount_update_add (out := out) hget
  obtain ⟨hmbc, -⟩ := RC608.Subtype.fwd (fun _ => True) hsc hvl
  obtain ⟨hrlc, -⟩ := RC608.rlTrueCount_le (fun r hr => (RC608.Subtype.origin hsc hvl).2 r (.inl hr))
    hres hu hu'
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hhid, hanc⟩ := RC613.targetFacts_m617B hwf hget (Value.PinAlong.foldedSpine Q hpQ) hrK
    hwK hto hsK hwfK' hrAll hwAll hbot hac halc'
  obtain ⟨hgates, hanchG, hprog⟩ := hG K K' c' out hrK hch hwKe hwK hct' hwfK' halc' hac hex hsc hvl hhid
    hanc
  exact ⟨_, i, x, root, out, Q, e, K, K', c, c',
    { get := hget, cur := hcur, pin := hpa, readK := hrK, ct := hct, child := hch, writeC := hwKe,
      writeK := hwK, subK := hsK, wfK := hwfK', toBC := hto, ct' := hct', valid := halc',
      ack := hac, res := hres, varO := (RC608.Subtype.origin hsc hvl).1, cf := hcf,
      jleaf := hgates.jleaf, fvh := hgates.fvh, subC := ⟨_, _, hsc⟩, cov := hgates.cov,
      adr := hgates.adr },
    hanchG, rfl, by omega, by omega, hprog⟩


/-- **RC-X fires at an activated container of an endable root whose realized content is normal**
    (round m617B; m611C's C4 through m618I's dead-good route + the source-side gates). At a
    current-frame walk violator `M` of a root named in `E` (endable at the End, `Env.ExitEndable`),
    below an activated reserved node `u` on its path (`M` at `Q ++ .loan :: P`; visible or not): if
    every exact realization `c ↦ c'` of `u`'s content (`c'.toBC` the stored type, `c'` well formed
    and valid) leaves its hidden-unprotected borrows normalized at pin paths (`Value.RcNorm_m617B`),
    and the new container keeps the anchor form (automatic for a reserved BORROW, `hanch`), the state
    has an RC-X outcome. Every END gate is PROVED: J-LEAF / F‴ₕ / cover by `Value.RcNorm_m617B.solo`
    (the IMAGE full form: the stored type is dead-good, `RC617.actStored_deadGood`), the dead-region
    protection by `Env.ArlDeadRegionProtOn.rcWrite_m617B`, the anchor-free / φ-fold / `rb` facts by
    the content's subtyping (`Env.ExitRCWrite_m613B.subC`), (CF) from the violator; and the
    PROGRESS: forward tracking of `M` (`RC608.Subtype.fwd`) — `M` is no longer counted (`mb ↓`), or
    it is a borrow of `c'` with `M`'s hidden unprotected initial lifetime, hence normalized at a pin
    path with its full form: a dead invisible borrow at a pin path for the live step's PIN. -/
theorem Env.exitRCCand_of_norm_m617B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x)
    {Q P : PathElems} {u c : Value} {κ : BC.Ty}
    (hπ : π.projs = Q ++ .loan :: P) (hrK : Read root Q u)
    (hs : u.actStored = some κ) (hc : u.childAt .loan = some c)
    (hanch : ∀ c' out, Write root Q (u.actSet c') out →
      (∀ a τ_p₁ τ_c₁ β τ_f c₀, u.actSet c' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨
        (root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) → out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)))
    (hVN : ∀ c', Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' →
      c'.toBC = κ → c'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) →
      c'.AllValidLifetimes (Env.hctx Γ Ω) → c'.RcNorm_m617B Γ Ω) :
    Env.ExitRCCand_m613B D Δ Γ Ω := by
  have hinv := hv.inv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hπ' : π.projs = (Q ++ [.loan]) ++ P := by rw [hπ]; simp
  have hpa : root.PinAlong (Q ++ [.loan]) :=
    Value.PinAlong.prefix (B := P) (by rw [← hπ']; exact hv.pinAlong)
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := [.loan]) hpa
  have hsp : root.FoldedSpineAlong (Q ++ [.loan]) := Value.PinAlong.foldedSpine _ hpa
  have hbot : PathElem.bot ∉ Q ++ [.loan] := hsp.var_bot_not_mem.2
  have hcf := hv.crossNonSubj_m230I hcur (P₁ := Q ++ [.loan]) (S₁ := P) hπ'
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hv.get
  /- the stored type is dead-good in `Γ^Ω` -/
  have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
    have hget := hv.get
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hEroot : root.toBC.Endable D Δ.toBC Γ := by
    apply hv.endable x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hκ := RC617.actStored_deadGood hwf hhw hv.get hEroot hpQ hrK hs
  /- `M` in the content -/
  have hrAll : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hrM : Read root ((Q ++ [.loan]) ++ P) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    rw [← hπ']
    exact hv.read
  obtain ⟨m, hm, hmP⟩ := hrM.split
  obtain rfl := Read.det hm hrAll
  have hpin : m.PinW (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P :=
    RC608.pinW_of_pinnable (RC608.pinnable_suffix (by rw [← hπ']; exact hv.pinnable) hrAll)
  have hvar : PathElem.var ∉ P := fun h' =>
    (Value.PinAlong.foldedSpine _ hv.pinAlong).var_bot_not_mem.1 (by rw [hπ']; simp [h'])
  refine Env.exitRCCand_of_gates_m613B hinv hlt hv.get hpa (.inl ⟨u, hrK, hs, rfl, hc⟩) hcf ?_
  intro K K' c' out hrK' hch hwKe hwK hct' hwfK' halc' hac hex hsc hvl hhid hanc
  obtain rfl := Read.det hrK hrK'
  obtain rfl := Write.det hwKe (Value.actStored_write hs c')
  have hwfc' := Value.actStored_wellFormed (RC617.actStored_actSet hs)
    (Value.actSet_childAt_m152A hs) hwfK'
  have hVN' := hVN c' hsc hex hwfc' halc'
  have hwAll : Write root (Q ++ [.loan]) c' out := Write.append hrK hwKe hwK
  have hah : c'.AnchorsHidden :=
    Value.AnchorsHidden.of_anchorsDead_valid halc'
      (hac (Read.anchorsDead_of_binding (Γ' := Env.hctx Γ Ω) hhw hmem hrAll hbot)).1
  have hhl : c'.HiddenLive (Env.hctx Γ Ω) := fun η hη => by
    have h₁ := (EnvRead.base (π := ⟨π.pos, Q ++ [.loan]⟩) (Env.lookup_update_self hl)
      hwAll.readback).hidden_subset η hη
    rw [hhid] at h₁
    exact (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr h₁)
  have hsolo := hVN'.solo hD hex hκ hwfc' hah hhl
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hP : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hnvo : ¬ out.VisibleAlong (Q ++ [.loan]) := by
    intro hvo
    have h₁ := ((Read.visibleAlong_append hwK.readback [.loan]).mp hvo).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h₁
    rw [hct'.visibleChildAt_none] at hd
    cases hd
  have hgates : Env.ExitRCGates_m613B D Δ Γ Ω π.pos out Q .loan m c' :=
    { jleaf := hsolo.jleaf hlt hhid hanc
      fvh := fun U ℓ' β₀ a σ_0 σ u' hr hh hp _ _ => hsolo.fvh U ℓ' β₀ a σ_0 σ u' hr hh hp
      cov := fun U ℓ' β₀ a σ_0 σ u' hr hh hp _ _ => hsolo.cov U ℓ' β₀ a σ_0 σ u' hr hh hp
      adr := fun S hS => hS.rcWrite_m617B (π := ⟨π.pos, Q ++ [.loan]⟩) (.base hl hrAll)
        (.base hl hwAll rfl)
        (fun v hv' => by
          rw [Env.lookup_update_self hl] at hv'
          cases hv'
          exact hnvo)
        (fun U ℓ' β₀ a σ_0 σ u' hr hh => by
          by_contra hnp
          exact absurd (hVN' U ℓ' β₀ (some a) σ_0 σ u' hr hh hnp).1 (by simp))
        hK hhid hP }
  refine ⟨hgates, hanch c' out hwK, ?_⟩
  /- progress: forward tracking of `M` -/
  obtain ⟨-, hfwd⟩ := RC608.Subtype.fwd (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) hsc hvl
  rcases hfwd P ℓ α₀ (some α) τ_p_0 τ_p w hmP hpin hvar with hlt' | ⟨P', μ', τ_p', w', hr', -, -, -, -⟩
  · have hmbW := hwAll.openMbCount_add hrAll hbot hsp.noVml
    have hmbE := RC608.openMbCount_update_add (out := out) hv.get
    exact .inr (.inl (by omega))
  · obtain ⟨rfl, hpa'⟩ := hVN' P' ℓ α₀ μ' τ_p_0 τ_p' w' hr' hv.init_hidden hv.init_unprot
    have hfull := (hsolo P' ℓ α₀ none τ_p_0 τ_p' w' hr' hv.init_hidden hv.init_unprot).2
    have hgetOut : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
      rw [Env.bindings_update Ω π.pos out hv.get]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv.get).1
    refine .inr (.inr ⟨⟨π.pos, (Q ++ [.loan]) ++ P'⟩, x, out, ℓ, α₀, τ_p_0, τ_p', w', hgetOut,
      hwAll.readback.append hr',
      Value.PinAlong.append_read hpa' (hwAll.pinAlong hpa) hwAll.readback,
      fun hvo => hnvo ((Read.visibleAlong_append hwAll.readback P').mp hvo).1 |>.elim, .inr ?_⟩)
    rw [hK]
    exact hfull

/-- **RC-X fires at a VISIBLE activated container of an endable root whose realized content keeps
    its hidden-unprotected borrows BC-visible** (round m617B): `Env.exitRCCand_of_norm_m617B`, the
    normal gate following from visibility (`Value.RcVis_m617B.norm`: the stored type of a visible
    node is hidden-free, `Env.activated_region_visible`). -/
theorem Env.exitRCCand_of_vis_m617B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x)
    {Q P : PathElems} {u c : Value} {κ : BC.Ty}
    (hπ : π.projs = Q ++ .loan :: P) (hrK : Read root Q u) (hvisQ : root.VisibleAlong Q)
    (hs : u.actStored = some κ) (hc : u.childAt .loan = some c)
    (hanch : ∀ c' out, Write root Q (u.actSet c') out →
      (∀ a τ_p₁ τ_c₁ β τ_f c₀, u.actSet c' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨
        (root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) → out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)))
    (hVN : ∀ c', Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' →
      c'.toBC = κ → c'.RcVis_m617B Γ Ω) :
    Env.ExitRCCand_m613B D Δ Γ Ω := by
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hdis := Env.activated_region_visible hhw hv.get hrK hvisQ hs
  have hX : ∀ z ∈ Ω.hidden, z ∉ κ.lifetimes := by
    intro z hz hzl
    have hm : z ∈ Ω.hidden.toFinset ∩ κ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hzl⟩
    rw [hdis] at hm
    exact Finset.notMem_empty z hm
  exact Env.exitRCCand_of_norm_m617B hv hcur hE hπ hrK hs hc hanch
    fun c' hsc hex hwfc' halc' => (hVN c' hsc hex).norm hhw hex hX hwfc' halc'

/-- The anchor form of a reserved-BORROW container is automatic (the new container is no
    activated reserved loan). -/
theorem RC617.anch_of_notArl {Γ : BC.LftCtx} {Ω : Env} {root u : Value} {Q : PathElems}
    {κ : BC.Ty}
    (hs : u.actStored = some κ)
    (hnarl : ∀ a τ_p₁ τ_c₁ β τ_f c₀, u ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) :
    ∀ c' out, Write root Q (u.actSet c') out →
      (∀ a τ_p₁ τ_c₁ β τ_f c₀, u.actSet c' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨
        (root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) → out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)) := by
  intro c' out _
  refine .inl fun a τ_p₁ τ_c₁ β τ_f c₀ he => ?_
  cases u with
  | activatedResLoan a' τ_p' τ_c' β' τ_f' c'' => exact hnarl a' τ_p' τ_c' β' τ_f' c'' rfl
  | activatedResBorrow => simp [Value.actSet] at he
  | _ => simp [Value.actStored] at hs

/-- **The leftover of RC-X at an activated reserved BORROW of an endable root** (round m617B; the
    contrapositive of `Env.exitRCCand_of_norm_m617B`): at a current-frame walk violator of a root
    named in `E` with no RC-X outcome (the premise `hnRC` of both exit residues,
    `Env.exitLiveWalk_folded_descRes_m398A` and `Env.ActOtherOpen.rest`), EVERY activated reserved
    borrow on the violator's path (visible or not) has a well-formed exact realization of its
    content (an LLBCα subtype realizing the stored type) that leaves some hidden-unprotected mutable
    borrow un-normalized or off every pin path (below a `⊥`, a dead borrow's retained value, a
    virtual / non-reserved loan, …). -/
theorem Env.rcLeft_norm_m617B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x) (hnRC : ¬ Env.ExitRCCand_m613B D Δ Γ Ω)
    {Q P : PathElems} {u c : Value} {κ : BC.Ty}
    (hπ : π.projs = Q ++ .loan :: P) (hrK : Read root Q u)
    (hs : u.actStored = some κ) (hc : u.childAt .loan = some c)
    (hnarl : ∀ a τ_p₁ τ_c₁ β τ_f c₀, u ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) :
    ∃ c', Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' ∧
      c'.toBC = κ ∧ c'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      c'.AllValidLifetimes (Env.hctx Γ Ω) ∧ ¬ c'.RcNorm_m617B Γ Ω := by
  by_contra hno
  push Not at hno
  exact hnRC (Env.exitRCCand_of_norm_m617B hv hcur hE hπ hrK hs hc
    (RC617.anch_of_notArl hs hnarl) hno)

/-- **The leftover of RC-X at a visible activated reserved BORROW of an endable root** (round
    m617B; the contrapositive of `Env.exitRCCand_of_vis_m617B`, the anchor form being automatic for
    a reserved borrow): at a current-frame walk violator of a root named in `E` with no RC-X outcome
    (the premise `hnRC` of both exit residues, `Env.exitLiveWalk_folded_descRes_m398A` and
    `Env.ActOtherOpen.rest`), EVERY visible activated reserved borrow on the violator's path has an
    exact realization of its content (an LLBCα subtype realizing the stored type) that leaves some
    hidden-unprotected mutable borrow at a position BC does not see (below a `⊥`, a dead borrow's
    retained value, a virtual / reserved loan's content, an activated node's content or a folded
    field). So the residues contain no state where some realization of such a container keeps
    every hidden-unprotected borrow BC-visible. -/
theorem Env.rcLeft_vis_m617B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) (hE : E x) (hnRC : ¬ Env.ExitRCCand_m613B D Δ Γ Ω)
    {Q P : PathElems} {u c : Value} {κ : BC.Ty}
    (hπ : π.projs = Q ++ .loan :: P) (hrK : Read root Q u) (hvisQ : root.VisibleAlong Q)
    (hs : u.actStored = some κ) (hc : u.childAt .loan = some c)
    (hnarl : ∀ a τ_p₁ τ_c₁ β τ_f c₀, u ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) :
    ∃ c', Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' ∧
      c'.toBC = κ ∧ ¬ c'.RcVis_m617B Γ Ω := by
  by_contra hno
  push Not at hno
  exact hnRC (Env.exitRCCand_of_vis_m617B hv hcur hE hπ hrK hvisQ hs hc
    (RC617.anch_of_notArl hs hnarl) hno)

end BorrowCheck.LLBCA

end
