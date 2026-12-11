module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset

/-!
# The carries across an outer-frame walk

The `reveal` and `frz` components of `Env.KillCarry` across an outer-frame P7d′ walk
(`reports/bc3-hcs-design-v16.md` §6.7, corrected by `reports/bc3-g3-refute.md`, w1 Round 26).
The walk rewrites the content `c` of a typed container `K` into `c'`.
- `Env.RevealPayload.walk` / `Env.RevealCarry.walk`: the covers of the `RevealCarry` payload,
  as `Env.OuterRevealedCovered.walk`, given P37 (b) for the tracked lifetimes (`hP37b`, a
  hypothesis: P37 is paper, stage 8).
- `Env.FrzCarry.walk`: a typed container contributes no initial lifetime, whatever its content.

The `steps` component (`CallerKillSteps` through the walk) is not here: see the w1 Round 28 report.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A typed container contributes no initial lifetime. -/
theorem _root_.BorrowCheck.LLBCA.Value.IsContentContainer.initLfts_eq {K : Value} (hct : K.IsContentContainer) :
    K.initLfts = ∅ := by
  cases K with
  | adt T n cons => cases cons with | false | true => simp_all [Value.IsContentContainer, Value.initLfts]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | variants | bot | fnPtr | ifThenElse =>
      simp_all [Value.IsContentContainer, Value.initLfts]

/-- **The `RevealCarry` payload across a walk**, in one environment. -/
theorem Env.RevealPayload.walk {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {E : Env} {i : Nat} {root root' K c c' : Value} {Q : PathElems}
    {e : PathElem} (h : Env.RevealPayload D Δ G F E) (hD : D.WellFormed)
    (hwf : ∀ p ∈ E.bindings, ∃ Α ad, p.2.WellFormed D Δ G Α ad)
    (hah : ∀ p ∈ E.bindings, p.2.AnchorsHidden) (hFz : ∀ a ∈ F, a ∉ G.frozen)
    (hl : E.lookup i = some root) (hK : Read root Q K) (hctK : K.IsContentContainer)
    (hKc : K.childAt e = some c) (hw : Write root (Q ++ [e]) c' root')
    (t : Value.WalkTree c c')
    (hP37b : ∀ Pc x, t.Crossed Pc → Read c Pc x → c.ForgetFreeAlong Pc →
      ∀ a ∈ x.hardInitLfts, a ∉ F) :
    Env.RevealPayload D Δ G F (E.update i root') := by
  intro x r' Q₀ e₀ R y' c₀' u' hmem hvis hy' hct' hyc' hu' hfree hmb hau
  rcases Env.mem_outFrames_bindings_update E i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e₀ R y' c₀' u' hmem₀ hvis hy' hct' hyc' hu' hfree hmb hau
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hmemB := Env.mem_bindings_of_mem_outFrames hmem₀
  obtain ⟨Α, ad, hwf₀⟩ := hwf _ hmemB
  exact Value.OrcCovered.walk (P := (· ∈ F)) hD
    (fun Q₀ e R y c u hv hy hct hyc hu hff hmbu hau =>
      h x root Q₀ e R y c u hmem₀ hv hy hct hyc hu hff hmbu hau)
    hwf₀ (hah _ hmemB) hFz hK hctK hKc hw t
    (fun Pc x hc hx hff a ha haF => hP37b Pc x hc hx hff a ha haF)
    Q₀ e₀ R y' c₀' u' hvis hy' hct' hyc' hu' hfree hmb hau

/-- **`Env.RevealCarry` across an outer-frame walk**, at every depth. The walk replaces the
    typed container `K` at `π` by `K'`, whose content `c'` is the walk of `c`; it keeps the
    context `Ξ^Ω`. P37 (b) for the tracked lifetimes is a hypothesis (`hP37b`). -/
theorem Env.RevealCarry.walk {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {K K' c c' : Value} {e : PathElem}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, ∃ Α ad, p.2.WellFormed D Δ (Env.hctx Ξ.thaw Ω) Α ad)
    (hah : ∀ p ∈ Ω.bindings, p.2.AnchorsHidden)
    (hr : EnvRead Ω π K) (hctK : K.IsContentContainer) (hKc : K.childAt e = some c)
    (hwK : Write K [e] c' K') (hw : EnvWrite Ω π K' Ω') (t : Value.WalkTree c c')
    (hP37b : ∀ k Pc x, t.Crossed Pc → Read c Pc x → c.ForgetFreeAlong Pc →
      ∀ a ∈ x.hardInitLfts, a ∉ L k)
    (hFz : ∀ k, ∀ a ∈ L k, a ∉ (Env.hctx Ξ.thaw Ω).frozen)
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F hF hp
  rw [hW]
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', -, -, hr', hw'⟩
  · rw [heq]
    exact hp
  obtain ⟨root, hl, hrK⟩ : ∃ root, (Env.outFrames^[k] Ω).lookup π'.pos = some root ∧
      Read root π'.projs K := by
    cases hr' with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨root₀, root', hl₀, hwr, hE⟩ : ∃ root₀ root',
      (Env.outFrames^[k] Ω).lookup π'.pos = some root₀ ∧ Write root₀ π'.projs K' root' ∧
      Env.outFrames^[k] Ω' = (Env.outFrames^[k] Ω).update π'.pos root' := by
    cases hw' with
    | base hl₀ hwr hE => exact ⟨_, _, hl₀, hwr, hE⟩
  obtain rfl : root = root₀ := Option.some.inj (hl.symm.trans hl₀)
  rw [hE]
  exact Env.RevealPayload.walk hp hD
    (fun p hp' => hwf p (Env.mem_bindings_of_mem_iterate_outFrames k hp'))
    (fun p hp' => hah p (Env.mem_bindings_of_mem_iterate_outFrames k hp'))
    (fun a ha => hFz k a (hF ha)) hl hrK hctK hKc (Write.append hrK hwK hwr) t
    (fun Pc x hc hx hff a ha haF => hP37b k Pc x hc hx hff a ha (hF haF))

/-- **`Env.FrzCarry` across a walk**: the written typed container has no initial lifetime, and
    the walk keeps the anchor pairs. -/
theorem Env.FrzCarry.walk {L : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path} {K K' : Value}
    (hr : EnvRead Ω π K) (hctK' : K'.IsContentContainer) (hw : EnvWrite Ω π K' Ω') (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.FrzCarry L Ω Ω' :=
  Env.FrzCarry.of_write hr hw (by rw [hctK'.initLfts_eq]; exact Finset.empty_subset _) ha

/-- **`Env.KillCarry` across an outer-frame walk, given the clauses below the container.** The walk
    replaces the typed container `K` at `π` by `K'`, whose content `c'` is the walk of `c`. `K'`
    keeps `K`'s BC view (`Write.toBC_container`), so the kill-steps above and beside `K` carry
    (`Env.KillStepsCarry.one_write`). The clauses of the mutable borrows inside `K'` (`hin`) are the
    walk's own obligation:
    - crossed borrows are untracked (P37a);
    - borrows below an endpoint have their clause from the endpoint's Forgettable (EST);
    - borrows of an opened activated reserved borrow or loan get the live form from the F2
      restoration (`reports/bc3-assess-g3-item7.md`);
    - every other borrow is an unchanged node with its pre-state clause.

    The outer-view kill-steps carry the same way, given their clauses inside `K'` (`hinV`).
    See the w1 Round 29 report. The lemma has no caller yet; the outer forms (`ho`, round 13) are
    a premise until it has one (a write below an outer content container touches the caller
    subjects of the written subtree); so is the anchor carry (`hanch`, round m167B). -/
theorem Env.KillCarry.walk_of_below {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {K K' c c' : Value} {e : PathElem}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, ∃ Α ad, p.2.WellFormed D Δ (Env.hctx Ξ.thaw Ω) Α ad)
    (hah : ∀ p ∈ Ω.bindings, p.2.AnchorsHidden)
    (hr : EnvRead Ω π K) (hctK : K.IsContentContainer) (hKc : K.childAt e = some c)
    (hwK : Write K [e] c' K') (hw : EnvWrite Ω π K' Ω') (t : Value.WalkTree c c')
    (hP37b : ∀ k Pc x, t.Crossed Pc → Read c Pc x → c.ForgetFreeAlong Pc →
      ∀ a ∈ x.hardInitLfts, a ∉ L k)
    (hFz : ∀ k, ∀ a ∈ L k, a ∉ (Env.hctx Ξ.thaw Ω).frozen)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hin : Env.KillCarryBelow D Δ L Φ Ξ Ω Ω' π) (hinV : Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π)
    (ho : Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω') (hanch : Env.AnchCarryP_m155I L Ω Ω') :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hto : K'.toBC = K.toBC := Write.toBC_container hctK hwK
  have hctK' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hctK
  have hold : Env.KillCarryOld D Δ L Φ Ξ Ω Ξ Ω' := by
    refine ⟨Env.KillStepsCarry.one_write hr hw (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
        hK hin (.inr hto), (Env.RevealCarry.walk hD hwf hah hr hctK hKc hwK hw t hP37b hFz hW).mono
        fun _ => Finset.sdiff_subset,
      Env.FrzCarry.walk hr hctK' hw ha,
      .ofReal (Env.KillStepsCarryV.one_write hr hw (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
        hK hinV (.inr hto)), hanch⟩
  exact Env.KillCarry.ofOld hold ho

end BorrowCheck.LLBCA.Call

end
