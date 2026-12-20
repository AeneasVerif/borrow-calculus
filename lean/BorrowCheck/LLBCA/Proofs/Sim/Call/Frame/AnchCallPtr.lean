module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.FnptrCovRes
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchProt

/-!
# The current frame's anchor form at the fresh-lifetime End of Eval-CallPtr-Body-Return (plan 7c′ step D, round m205B)

`reports/bc3-wI-m198.md` (CA), `reports/bc3-wI-m201.md` Checkpoint 2, `reports/bc3-wI-m204.md`
Checkpoint 2. A named binding of the caller's frame after the call through a function pointer is
either kept by the callee, and then carries the anchor half of the caller facts
(`CallerAnchProt_m201I`, read at `Z = Γ.live`, `γ` excluded), or the output was written into it at
a visible path. The output has no activated reserved loan at a visible path (R2,
`Call.callPtr_output_no_arl_m204I`, from N2), so the write keeps the per-root form
(`Value.AnchStoredP_m155I.write_visNoArl_m205B`: a visible path crosses no anchor, so every visible
anchor of the result is one of the source off the written position).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A visible anchor of the peeled target of a write at a visible path, read back** in the peeled
    source, with the same header and content, when the written value has no visible anchor. -/
theorem Write.anchorBack_visNoArl_m205B {root out nt : Value} {W : PathElems}
    (hw : Write root W nt out) (hvis : root.VisibleAlong W)
    (hnt : ∀ (S : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), nt.VisibleAlong S →
        ¬ Read nt S (.activatedResLoan a τ_p τ_c β τ_f c))
    {Q' : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c' : Value} (hv' : out.peelW_m155I.VisibleAlong Q')
    (hr' : Read out.peelW_m155I Q' (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c')) :
    ∃ Q'', root.peelW_m155I.VisibleAlong Q'' ∧
      Read root.peelW_m155I Q'' (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c') := by
  obtain ⟨Q, x, hrQ, hvQ, hpx, hsl, hite⟩ := Read.peelW_back_vis_m160A hr' hv'
  obtain ⟨c, rfl, hcp⟩ := (Value.peelW_inv_m160A hsl hite).1 _ _ _ _ _ _ hpx
  rcases hw.read_cases hrQ with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hWS, hSne, old, hold, hwo⟩
  · have hv₀ : root.VisibleAlong Q :=
      (hw.visibleAlong_iff Q fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp hvQ
    obtain ⟨Q'', hr'', hv''⟩ := Read.peelW_vis_m155I hr₀ hv₀
    simp only [Value.peelW_m155I, hcp] at hr''
    exact ⟨Q'', hv'', hr''⟩
  · exact absurd hnS (hnt S a τ_p₁ τ_c₁ β τ_f c
      ((Read.visibleAlong_append hw.readback S).mp hvQ).2)
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨c₀, rfl, -, rfl⟩ := Write.cons_inv_arl_m154D hwo
    rw [hWS] at hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
      ((Read.visibleAlong_append hold (.loan :: S')).mp hvis).2
    simp [Value.visibleChildAt] at hd

/-- **Step D, the write lemma** (m201I's `Call.StepD_write_stmt_m201I`, proved): writing, at a
    visible path, a value with no visible activated reserved loan keeps the peeled per-root form.
    The output of a call has visible children, which the existing write lemmas (leaf writes,
    wraps) do not cover. -/
theorem Value.AnchStoredP_m155I.write_visNoArl_m205B {G : Finset Lifetime} {root out nt : Value}
    {W : PathElems} (h : root.AnchStoredP_m155I G) (hw : Write root W nt out)
    (hvis : root.VisibleAlong W)
    (hnt : ∀ (S : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), nt.VisibleAlong S →
        ¬ Read nt S (.activatedResLoan a τ_p τ_c β τ_f c)) :
    out.AnchStoredP_m155I G := by
  unfold Value.AnchStoredP_m155I at h ⊢
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hv' hr' => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv' hr' hR hm => ?_⟩
  · obtain ⟨Q'', hv'', hr''⟩ := hw.anchorBack_visNoArl_m205B hvis hnt hv' hr'
    exact h.child Q'' a τ_p₁ τ_c₁ β τ_f c hv'' hr''
  · obtain ⟨Q'', hv'', hr''⟩ := hw.anchorBack_visNoArl_m205B hvis hnt hv' hr'
    exact h.mb Q'' a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv'' hr'' hR hm

namespace Call

/-- **Step D: the current frame's anchor form at the fresh-lifetime End** (twin of
    `callPtr_visibleHiddenProtIfHard`): after a call through a function pointer made in
    `Γ.freshBelow γ` from `Ω₁`, every named binding of the caller's frame satisfies the peeled
    per-root form against `Γ.live` and what it protects. A kept binding by the anchor half of the
    caller facts (`CallerAnchProt_m201I` at `Z = Γ.live`, with the three rooted forms of `Ω₁`:
    the G-19 carry's `Env.NamedInitRooted.of_fnPtr_operand` and step B's
    `Env.anchViewRooted_of_fnPtr_operand_m205B`); a binding written by the output by the write
    lemma, the output having no visible activated reserved loan (R2,
    `callPtr_output_no_arl_m204I`). -/
theorem callPtr_curAnchIfHard_m205B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l Γ_out Γ_kill : BC.LftCtx}
    {γ : Lifetime} {Ω Ω₁ Ωr : Env} {op : BC.Operand} {f : String} {τs_v : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty} {ν : SymbolicId → SymbolicId} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {f_d : BC.FunDecl} (hD : D.WellFormed)
    (hi : Env.SimInvariant D Δ Γ_l [] Ω) (hγ_bc : γ ∉ Γ_bc.live)
    (hbc_l : Γ_bc.live ⊆ Γ_l.live)
    (hbc_kill : Γ_bc.live ⊆ Γ_kill.live) (hl_kill : Γ_l.live ⊆ Γ_kill.live)
    (heop : EvalOp D Δ (Γ_l.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hcaller : OutcomeCallerFrame (Γ_l.freshBelow γ).live
      (CallOutputValue D Δ (Γ_l.freshBelow γ) ν f lγ τs_i)
      (CallerFacts D Δ (Γ_l.freshBelow γ) Ω₁) Ω₁ (.state .unit Γ_out Ωr))
    (hdecl : D.HasFunDecl f f_d) (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    {τ_out : BC.Ty}
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc) :
    Env.CurAnchIfHard_m201I D Δ Γ_kill Ωr := by
  intro _
  have hlive : Γ_l.live ⊆ (Γ_l.freshBelow γ).live := fun _ h => Finset.mem_insert_of_mem h
  have hroot := Env.NamedInitRooted.of_fnPtr_operand hi heop
  obtain ⟨hview, hanch⟩ := Env.anchViewRooted_of_fnPtr_operand_m205B hi heop
  have hfacts : ∀ u, CallerFacts D Δ (Γ_l.freshBelow γ) Ω₁ Γ_out Ωr u →
      u.AnchStoredP_m155I (Γ_kill.live ∪ Env.prot Γ_kill Ωr) := fun u hu =>
    (hu.2.2.1 Γ_l.live hlive hroot hview hanch).mono
      (Finset.union_subset_union hl_kill (Env.reach_mono hl_kill))
  refine ⟨fun x root hmem => ?_, ?_⟩
  · obtain ⟨_, _, _, _, hcase⟩ := hcaller hmem
    rcases hcase with ⟨-, hPb⟩ | ⟨u_c, P, v, -, hPb, hPv, hvisP, hwr⟩
    · exact hfacts root hPb
    · exact (hfacts u_c hPb).write_visNoArl_m205B hwr hvisP
        fun S a τ_p τ_c β τ_f c hvS hrS =>
          callPtr_output_no_arl_m204I hD hγ_bc (hbc_l.trans hlive) hdecl hτsym hsigF hwout
            hliveout hPv hvS hrS
  · have hL : Γ_kill.live ⊆ (Env.hctx Γ_kill Ωr).live := fun _ h => Finset.mem_union_left _ h
    have hcov : ∀ v, CallOutputValue D Δ (Γ_l.freshBelow γ) ν f lγ τs_i v →
        CovResLive_m207B D (Env.hctx Γ_kill Ωr).live v.toBC := fun v hPv =>
      ⟨ν, fun g hg => by
        obtain ⟨a, rfl, ha⟩ := callPtr_output_covRes_not_fresh_m204I hD hγ_bc hdecl hτsym hsigF
          hwout hliveout hPv (S := []) trivial (.base rfl rfl) hg
        exact ⟨a, rfl, hL (hbc_kill ha)⟩⟩
    have hrooted : ∀ u, CallerFacts D Δ (Γ_l.freshBelow γ) Ω₁ Γ_out Ωr u → ∀ a ∈ u.initLfts,
        a ∈ (Env.hctx Γ_kill Ωr).live := by
      intro u hu a ha
      rcases Finset.mem_union.mp (hu.2.1 Γ_l.live hlive hroot ha) with hz | hr
      · exact hL (hl_kill hz)
      · exact Finset.mem_union_right _ (Env.reach_subset_hidden Ωr Γ_l.live hr)
    intro π r hpos hvis hr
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
    · exact DyingLoanRes_m207B.of_ownInitLfts fun a ha => hrooted _ hPb a
        (Read.initLfts_subset hrd hal (Value.ownInitLfts_subset_initLfts r ha))
    · by_cases hpre : P <+: π.projs
      · obtain ⟨S, hS⟩ := hpre
        rw [← hS] at hal hrd
        have hrS : Read v S r := by
          obtain ⟨mid, hmid, hrest⟩ := hrd.split
          rw [Read.det hmid hwr.readback] at hrest
          exact hrest
        exact DyingLoanRes_m207B.of_covRes_read (hcov v hPv)
          (Value.visibleAlong_append_read hal hwr.readback) hrS
      · have hvis_c : u_c.VisibleAlong π.projs :=
          (hwr.visibleAlong_iff π.projs fun e S h => hpre ⟨e :: S, h.symm⟩).mp hal
        refine DyingLoanRes_m207B.of_ownInitLfts fun a ha => hrooted _ hPb a ?_
        rcases hwr.read_cases hrd with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, -, hne, old, hold, hwo⟩
        · exact Read.initLfts_subset hs hvis_c (Value.ownInitLfts_subset_initLfts r ha)
        · exact absurd ⟨S, hS.symm⟩ hpre
        · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
          rw [hwo.ownInitLfts_cons] at ha
          exact Read.initLfts_subset hold hvis_c (Value.ownInitLfts_subset_initLfts old ha)

end Call

end BorrowCheck.LLBCA

end
