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
or inside a folded value (Lemma V, `Value.visible_or_landedFree_tuD`): the last case was the
Q-FOLD residue `Env.P3DTransportOpen.softSlotFold`. Round m284A: the producer built on it
(`Env.BorrowSlotsLanded_m130I.of_outerFrozen`, `ReorgEnd.Checked.softSlotsLanded`) and the row are
deleted; the End run carries `Env.SoftSlotsC_m210C` (`Call/Frame/SoftSlotsRun284.lean`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- A folded-spine step that is not a visible step enters activated content or a folded value. -/
theorem Value.spineStep_invisible_tuD {v : Value} {e : PathElem}
    (hs : v.FoldedSpineAlong [e]) (hv : v.visibleChildAt e = none)
    (hg : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length) :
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
  | variants T m τs υs V =>
      have hm := hg T m τs υs V rfl
      cases e with
      | field i =>
          simp only [Value.FoldedSpineAlong] at hs
          obtain ⟨w, hw, -⟩ := hs
          simp [Value.visibleChildAt, hw, hm] at hv
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | _ =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- **Lemma V** (`reports/bc3-inv-gbcyc.md` §2, claim GB-3): a node is read at a visible
    position, off every folded spine, in activated content, or inside a folded value. -/
theorem Value.visible_or_landedFree_tuD : ∀ {P : PathElems} {root n : Value}, Read root P n →
    root.VariantsGuarded_m637 → root.VisibleAlong P ∨ ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨
      ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (m : Nat)
        (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool), P = Q ++ e :: S ∧
          Read root Q (.adt T m false αs τs υs ηs ζ φ)
  | [], root, _, _, _ => .inl (Value.visibleAlong_nil root)
  | e :: P, root, n, hr, hg => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      have hgc : c.VariantsGuarded_m637 := fun Q T m τs vs V hq =>
        hg (e :: Q) T m τs vs V (Read.cons_iff.mpr ⟨c, hc, hq⟩)
      cases hvc : root.visibleChildAt e with
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hvc).symm.trans hc)
          rcases Value.visible_or_landedFree_tuD hcr hgc with hvis | hns | ⟨Q₀, R, u, hP, hru, hu⟩ |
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
          · rcases Value.spineStep_invisible_tuD hs hvc (fun T m τs vs V he =>
                hg [] T m τs vs V (by subst he; exact .base rfl rfl)) with ⟨rfl, hu⟩ |
                ⟨T, m, αs, τs, υs, ηs, ζ, φ, rfl⟩
            · exact .inr (.inr (.inl ⟨[], P, root, rfl, .base rfl rfl, hu⟩))
            · exact .inr (.inr (.inr ⟨[], e, P, T, m, αs, τs, υs, ηs, ζ, φ, rfl, .base rfl rfl⟩))
          · exact .inr (.inl fun hs' => hs (Value.FoldedSpineAlong.of_append_tuD (A := [e]) hs'))

/- Round m284A: `Env.BorrowSlotsLanded_m130I.of_outerFrozen` (the borrow slots landed chain-free at
   a state with `outer_frozen` and no visible outer cycle entry, but for the Q-FOLD residue
   `Env.P3DTransportOpen.softSlotFold` inside a folded value) and its End-run instance
   `ReorgEnd.Checked.softSlotsLanded` are DELETED with that row: the End run carries the soft-slot
   fact `Env.SoftSlotsC_m210C` instead (`ReorgEnd.Checked.dyingSoftC_m284A`,
   `Call/Frame/SoftSlotsRun284.lean`), whose entry is a theorem. -/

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
