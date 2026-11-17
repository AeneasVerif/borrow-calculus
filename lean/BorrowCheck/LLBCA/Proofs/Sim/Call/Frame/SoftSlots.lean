module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt

@[expose] public section

/-! # The soft slots of the End run (proof layer)

Round 48 (`reports/bc3-inv-gbcyc.md` §2–3): `Env.SoftSlotsLanded` at every state of the End's
runtime cleanup, from `outer_frozen` and the absence of visible outer cycle entries, which hold at
every state of the run (`Env.OuterFrozen.reorgEnd_exit_cycleFree`). A soft slot at a visible
position is excluded: a cyclic mutable loan or cyclic reserved borrow is a cycle entry; the
trigger lifetime of the others is an initial lifetime of the binding (`Read.initLfts_subset`),
hence frozen. At an invisible position the slot is off every folded spine, in activated content,
or inside a folded value (Lemma V, `Value.visible_or_landedFree_tuD`): the last case is the
Q-FOLD residue `Env.P3DTransportOpen.softSlotFold`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- A folded-spine step that is not a visible step enters activated content or a folded value. -/
theorem Value.spineStep_invisible_tuD {v : Value} {e : PathElem}
    (hs : v.FoldedSpineAlong [e]) (hv : v.visibleChildAt e = none) :
    (e = .loan ∧ ((∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (c : Value), v = .activatedResBorrow α τ_p β τ_f c) ∨
      (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), v = .activatedResLoan α τ_p τ_c β τ_f c))) ∨
    ∃ (T : String) (m : Nat) (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      v = .adt T m false αs τs υs ηs ζ φ := by
  cases v with
  | activatedResBorrow α τ_p β τ_f c =>
      cases e with
      | loan => exact .inl ⟨rfl, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | activatedResLoan α τ_p τ_c β τ_f c =>
      cases e with
      | loan => exact .inl ⟨rfl, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | adt T m b αs τs υs ηs ζ φ =>
      cases b with
      | false => exact .inr ⟨T, m, αs, τs, υs, ηs, ζ, φ, rfl⟩
      | true =>
          cases e with
          | field i =>
              simp only [Value.FoldedSpineAlong] at hs
              obtain ⟨w, hw, -⟩ := hs
              simp [Value.visibleChildAt, hw] at hv
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.FoldedSpineAlong] at hs
          obtain ⟨w, hw, -⟩ := hs
          simp [Value.visibleChildAt, hw] at hv
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | box c =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | fakeMutLoan α c =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | shrLoan vis ℓ α c =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.visibleChildAt] at hv
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hs
  | ifThenElse s b c τ τ' =>
      cases e with
      | ifThenElse => simp [Value.visibleChildAt] at hv
      | var | deref | loan | cycle | bot | field => simp [Value.FoldedSpineAlong] at hs
  | _ =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- **Lemma V** (`reports/bc3-inv-gbcyc.md` §2, claim GB-3): a node is read at a visible
    position, off every folded spine, in activated content, or inside a folded value. -/
theorem Value.visible_or_landedFree_tuD : ∀ {P : PathElems} {root n : Value}, Read root P n →
    root.VisibleAlong P ∨ ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨
      ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (m : Nat)
        (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool), P = Q ++ e :: S ∧
          Read root Q (.adt T m false αs τs υs ηs ζ φ)
  | [], root, _, _ => .inl (Value.visibleAlong_nil root)
  | e :: P, root, n, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases hvc : root.visibleChildAt e with
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hvc).symm.trans hc)
          rcases Value.visible_or_landedFree_tuD hcr with hvis | hns | ⟨Q₀, R, u, hP, hru, hu⟩ |
              ⟨Q, e', S, T, m, αs, τs, υs, ηs, ζ, φ, hP, hrQ⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hvc, hvis⟩)
          · refine .inr (.inl fun hs => hns ?_)
            obtain ⟨-, c'', hc'', h''⟩ := Value.foldedSpineAlong_cons_iff.mp hs
            rw [hc] at hc''
            cases hc''
            exact h''
          · exact .inr (.inr (.inl ⟨e :: Q₀, R, u, by simp [hP], Read.cons_iff.mpr ⟨c', hc, hru⟩,
              hu⟩))
          · exact .inr (.inr (.inr ⟨e :: Q, e', S, T, m, αs, τs, υs, ηs, ζ, φ, by simp [hP],
              Read.cons_iff.mpr ⟨c', hc, hrQ⟩⟩))
      | none =>
          by_cases hs : root.FoldedSpineAlong [e]
          · rcases Value.spineStep_invisible_tuD hs hvc with ⟨rfl, hu⟩ |
                ⟨T, m, αs, τs, υs, ηs, ζ, φ, rfl⟩
            · exact .inr (.inr (.inl ⟨[], P, root, rfl, .base rfl rfl, hu⟩))
            · exact .inr (.inr (.inr ⟨[], e, P, T, m, αs, τs, υs, ηs, ζ, φ, rfl, .base rfl rfl⟩))
          · exact .inr (.inl fun hs' => hs (Value.FoldedSpineAlong.of_append_tuD (A := [e]) hs'))

/-- **The soft slots that are not landing subjects are landed chain-free in a state with
    `outer_frozen` and no visible outer cycle entry**, the frozen set of `Γ^Ω` in `F`; inside a
    folded value it is the Q-FOLD residue (`Env.P3DTransportOpen.softSlotFold`). Round m132D
    (plan R3, `reports/m130I-part-A.md` A4): only the kinds of `Value.SoftSlotB_m130I` (the
    consumers read the soft subjects `RL(false)` / `CRL` only at a dying lifetime, where
    `Env.DyingOuterLanded` gives them); before, all five kinds of `Value.SoftSlotD`
    (`Env.SoftSlotsLanded.of_outerFrozen`). -/
theorem Env.BorrowSlotsLanded_m130I.of_outerFrozen {Γ : BC.LftCtx} {F : Finset Lifetime}
    {Ω : Env} (hF : Env.OuterFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hFF : (Env.hctx Γ Ω).frozen ⊆ F) : Env.BorrowSlotsLanded_m130I D F Ω := by
  intro i x root P n hi hb hr hn
  have hlu : Ω.lookup i = some root := by simp [Env.lookup, hb]
  by_cases hvis : root.VisibleAlong P
  · exfalso
    have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
      have h := Env.outFrames_getElem?_of_ge hi
      rw [hb] at h
      exact List.mem_of_getElem? h
    have hlf : ∀ a ∈ n.initLfts, a ∈ F := fun a ha =>
      hFF (hF x root hmem (Finset.mem_union_right _ (hr.initLfts_subset hvis ha)))
    have hcyc : n.isCycleEntry = false :=
      hC (π := ⟨i, P⟩) (.base hlu hr) ⟨x, root, hb, hvis⟩ hi
    rcases hn with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, α₀, _, _, _, _, _, _, _, rfl, hα⟩
    · simp [Value.isCycleEntry] at hcyc
    · simp [Value.isCycleEntry] at hcyc
    · exact hα (hlf α₀ (by simp [Value.initLfts]))
  · rcases Value.visible_or_landedFree_tuD hr with hv | hns | harl | hfold
    · exact absurd hv hvis
    · exact .inl hns
    · exact .inr (.inr harl)
    · by_cases hsp : root.FoldedSpineAlong P
      · by_cases harl : root.InArlArbContent P
        · exact .inr (.inr harl)
        · exact Env.P3DTransportOpen.residue_TODO
            (.softSlotFold (π := ⟨i, P⟩) hF hFF hi hb hr hn hvis hsp harl hfold)
      · exact .inl hsp

/-- **The soft slots are landed chain-free at every state of the End's runtime cleanup**, at the
    frozen set of `Γ^Ω`: `outer_frozen` and the absence of visible outer cycle entries hold at
    every state of the run (`Env.OuterFrozen.reorgEnd_exit_cycleFree`), which keeps `Γ^Ω`. Round
    m132D: the borrow-slot kinds only (`Env.BorrowSlotsLanded_m130I`). -/
theorem ReorgEnd.Checked.softSlotsLanded {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω a : Env} (houter : Env.OuterFrozen Γ Ω)
    (hclosed : Ω.ClosedCycles) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (ha : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a) :
    Env.BorrowSlotsLanded_m130I D (Env.hctx Γ Ω).frozen a := by
  have hsteps : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω a :=
    (ShrEnvEnd.reorgEnd (Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
      (fun _ hα => BC.LftDead.dead rfl hα) Ω)).trans ha.toReorgEnd
  obtain ⟨hF, hC⟩ := houter.reorgEnd_exit_cycleFree hgroup hclosed hsteps
  exact Env.BorrowSlotsLanded_m130I.of_outerFrozen hF hC fun x hx => by
    rwa [ReorgEnd.hctx_eq hsteps] at hx

/-- The frozen lifetimes of `Γ^Ω` are live in `kill(Γ, Α)^Ω`: `Γ`'s survive the kill
    (`BC.NoOutliveFrozen`), the others are hidden. -/
theorem Env.hctx_frozen_live_tuD {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    ∀ x ∈ (Env.hctx Γ Ω).frozen, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live := fun a ha =>
  (Env.hctx_live_mem_iff _ _ a).2 ((Finset.mem_union.mp
    (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp (hgroup a)
      fun h => List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h))

end BorrowCheck.LLBCA

end
