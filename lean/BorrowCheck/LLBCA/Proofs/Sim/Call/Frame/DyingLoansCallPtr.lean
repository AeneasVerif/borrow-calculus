module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProtCallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DyingLoans

/-!
# Discharge of `hdying` at the fresh-lifetime End of Eval-CallPtr-Body-Return

`reports/bc3-inv-g19.md` §3.1–§3.2, `reports/bc3-w1-v9-hdying.md`: `Env.DyingLoansIfHard` at the End
of `γ` after a call through a function pointer, in `Γ = kill(Γ.freshBelow γ, {γ})`. A named binding of
the caller's frame after the call is either a binding the callee kept, or one in which the output was
written at a visible path (`OutcomeCallerFrame`). Off the output, a loan or reserved node at a visible
path has its initial lifetimes among those of the kept binding, which the G-19 carry
(`CallerInitProt`, at `Z = Γ.live`) roots at `Γ.live`: they are live, and the loan facts hold
vacuously. Inside the output, they follow from the covariant views of the output's BC view, the
instantiated output type `≤` the all-live `τ_out` in mode `fnptr`: they are live in `Γ`
(`callPtr_output_covLive`, from `BC.SubtypeM.fnptr_covView`; `reports/bc3-inv-g19-residue.md`
§2–§3).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The covariant views of the output's BC view are live in `Γ`**: the instantiated output is
    `fnptr`-below the all-live `τ_out` in `Γ.freshBelow γ` (`BC.FunDecl.callPtr_collapse`), which
    keeps a view `x ≤ g` of `τ_out` below each covariant view `g` (`BC.SubtypeM.fnptr_covView`);
    `x` is live in `Γ` (`BC.Value.CovView.live`), so `g` is live in `Γ.freshBelow γ`, and neither
    `γ` nor `∅` (`BC.LftLe.freshBelow_live_not_le`). -/
theorem callPtr_output_covLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolId → SymbolId} {f : String} {lγ : List Lifetime}
    {τs_i : List BC.Value} {v : Value} {f_d : BC.FunDecl} {τ_out : BC.Value}
    (hD : D.WellFormed) (hγ : γ ∉ Γ.live) (hdecl : D.HasFunDecl f f_d)
    (hτsym : ∀ τ ∈ τs_i, τ.symbols = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ.freshBelow γ) ∅ .fnptr
      (BC.Value.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.AllLiveLifetimes Γ)
    (hPv : CallOutputValue D Δ (Γ.freshBelow γ) ν f lγ τs_i v) :
    CovLive D Γ.live v.toBC := by
  have hτsγ : τs_i.map (BC.Value.substSymbols ν) = τs_i :=
    (List.map_congr_left (fun τ hτ =>
      BC.Value.substSymbols_eq_self_of_symbols τ (hτsym τ hτ))).trans (List.map_id _)
  have heq := hPv.2 f_d hdecl
  rw [hτsγ, Value.toBCWithSymbols] at heq
  refine ⟨ν, fun g hg => ?_⟩
  rw [heq] at hg
  obtain ⟨t, ht, hle⟩ := hsigF.fnptr_covView hD hg
  obtain ⟨x, rfl, hx⟩ := BC.Value.CovView.live hD τ_out hwout hliveout ht
  cases g with
  | none => exact (BC.LftLe.freshBelow_live_not_le hγ hx (.inl rfl) hle).elim
  | some y =>
      refine ⟨y, rfl, ?_⟩
      have hy : BC.LftLive (Γ.freshBelow γ) y := hle.live (Finset.mem_insert_of_mem hx)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (BC.LftLe.freshBelow_live_not_le hγ hx (.inr rfl) hle).elim
      · exact hy

/-- **`hdying` at the CallPtr End**, from the G-19 carry of the call (`CallerFacts`), L7.1 at the
    caller's environment, and the `fnptr`-mode output subtyping `hsigF` of the pin with the
    all-live `τ_out` (`callPtr_output_covLive`). -/
theorem callPtr_dyingLoansIfHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {γ : Lifetime} {Ω Ω₁ Ωr : Env} {op : BC.Operand} {f : String} {τs_v : List BC.Value}
    {τ_fn τ_fn_0 : BC.Value} {ν : SymbolId → SymbolId} {lγ : List Lifetime}
    {τs_i : List BC.Value} {f_d : BC.FunDecl} {τ_out : BC.Value} (hD : D.WellFormed)
    (hi : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh γ)
    (heop : EvalOp D Δ (Γ.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hcaller : OutcomeCallerFrame (Γ.freshBelow γ).live
      (CallOutputValue D Δ (Γ.freshBelow γ) ν f lγ τs_i)
      (CallerFacts D Δ (Γ.freshBelow γ) Ω₁) Ω₁ (.state .unit Ξ Ωr))
    (hdecl : D.HasFunDecl f f_d) (hτsym : ∀ τ ∈ τs_i, τ.symbols = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ.freshBelow γ) ∅ .fnptr
      (BC.Value.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.AllLiveLifetimes Γ) :
    Env.DyingLoansIfHard D Δ Γ Ωr := by
  have hcov : ∀ v, CallOutputValue D Δ (Γ.freshBelow γ) ν f lγ τs_i v →
      CovLive D Γ.live v.toBC := fun _ hPv =>
    callPtr_output_covLive hD hfresh.1 hdecl hτsym hsigF hwout hliveout hPv
  intro _ π r hpos hvis hr
  have hlive : Γ.live ⊆ (Γ.freshBelow γ).live := fun _ h => Finset.mem_insert_of_mem h
  have hroot := Env.NamedInitRooted.of_fnPtr_operand hi heop
  have hL : Γ.live ⊆ (Env.hctx Γ Ωr).live := fun _ h => Finset.mem_union_left _ h
  /- an initial lifetime of a binding carrying the facts is live in `Γ ∪ hidden(Ωr)` -/
  have hrooted : ∀ u, CallerFacts D Δ (Γ.freshBelow γ) Ω₁ Ωr u → ∀ a ∈ u.initLfts,
      a ∈ (Env.hctx Γ Ωr).live := by
    intro u hu a ha
    rcases Finset.mem_union.mp (hu.2 Γ.live hlive hroot ha) with hz | hr
    · exact hL hz
    · exact Finset.mem_union_right _ (Env.reach_subset_hidden Ωr Γ.live hr)
  obtain ⟨x, root, hb, hal⟩ := hvis
  have hmem : (BC.Binder.named x, root) ∈ Ωr.curFrame.bindings := by
    have hb' := hb
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_left hpos] at hb'
    exact List.mem_of_getElem? hb'
  obtain ⟨hl, hrd⟩ := hr
  have hl' : Ωr.lookup π.pos = some root := by simp [Env.lookup, hb]
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  obtain ⟨_, _, _, _, hcase⟩ := hcaller hmem
  rcases hcase with ⟨-, hPb⟩ | ⟨u_c, P, v, -, hPb, hPv, hvisP, hwr⟩
  · exact DyingLoanOK.of_ownInitLfts fun a ha => hrooted _ hPb a
      (Read.initLfts_subset hrd hal (Value.ownInitLfts_subset_initLfts r ha))
  · by_cases hpre : P <+: π.projs
    · obtain ⟨S, hS⟩ := hpre
      rw [← hS] at hal hrd
      have hrS : Read v S r := by
        obtain ⟨mid, hmid, hrest⟩ := hrd.split
        rw [Read.det hmid hwr.readback] at hrest
        exact hrest
      exact DyingLoanOK.of_dyingNodeOK (DyingNodeOK.of_covLive_read
        (CovLive.mono hL (hcov v hPv)) (Value.visibleAlong_append_read hal hwr.readback) hrS)
    · have hvis_c : u_c.VisibleAlong π.projs :=
        (hwr.visibleAlong_iff π.projs fun e S h => hpre ⟨e :: S, h.symm⟩).mp hal
      refine DyingLoanOK.of_ownInitLfts fun a ha => hrooted _ hPb a ?_
      rcases hwr.read_cases hrd with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, -, hne, old, hold, hwo⟩
      · exact Read.initLfts_subset hs hvis_c (Value.ownInitLfts_subset_initLfts r ha)
      · exact absurd ⟨S, hS.symm⟩ hpre
      · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [hwo.ownInitLfts_cons] at ha
        exact Read.initLfts_subset hold hvis_c (Value.ownInitLfts_subset_initLfts old ha)

end BorrowCheck.LLBCA.Call

end
