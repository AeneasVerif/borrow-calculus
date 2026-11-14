module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlots
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldP3

@[expose] public section

/-! # Chains for the `outer_loans_landed` producers (proof layer)

Round 49 (`reports/bc3-w1-r49.md`): standalone lemmas for the adopted `sim_inv` field
`outer_loans_landed` (`Env.OuterLoansLandedD D (fun _ => Γ.frozen)`), wired with the K11′ package.

* **Unfold** (`Env.ChainSubTuD.unfold_outer`, `Env.OuterLoansLandedD.unfold_tuD`): the plain
  unfold of a current-frame fold `K` (anchor `none`, hiding `γ⃗`) keeps the frames below the current
  one, hence their chains; at depth 0 a landing witness of an outer loan is a lifetime hidden by a
  fold of the loan's binding, which stays hidden, and its chain loses no pair (`γ⃗` is hidden by
  `K` alone, which has no anchor pair, `Env.chain_of_hidden`).
* **Call entry** (`Env.P3D.callEntry_held`): since round 49 (Fix B of
  `reports/bc3-inv-entrycut.md`) the landing reads the whole environment, so the entry needs the
  caller's chains (with its held arguments) in the callee's entry environment.
  `Env.ChainSubTuD.of_dropHeld_tuD` (the chains without the arguments) is no longer used. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Unfold -/

/-- **The plain unfold keeps the anchor chains of the frames below the current one**: it updates
    a current-frame binding only. -/
theorem Env.ChainSubTuD.unfold_outer {Ω : Env} {i : Nat} {root' : Value}
    (hi : i < Ω.curFrame.bindings.length) (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k + 1] Ω) (Env.outFrames^[k + 1] (Ω.update i root')) := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Env.outFrames_update_of_lt Ω i
    root' hi]
  exact fun _ _ h => h

/-- **The landing of the outer loans across the plain unfold** of a current-frame binding `i`
    (the unfolded fold `(γ⃗, none)`, the anchor pairs kept, `γ⃗` no longer hidden; the facts of
    `Env.LoansLanded.of_unfold`), at every depth and every family. -/
theorem Env.OuterLoansLandedD.unfold_tuD {Φ : Nat → Finset Lifetime} {γs : List Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value} (h : Env.OuterLoansLandedD D Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hi : i < Ω.curFrame.bindings.length)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs) :
    Env.OuterLoansLandedD D Φ (Ω.update i root') := by
  /- The landing of a named binding of the target read in `Ω` is one read in the target: a
     hiding-chain witness stays hidden (its fold is in the binding) and its chain loses no pair. -/
  have key : ∀ (j : Nat) (x : String) (r : Value) (P : PathElems) (α₀ : Lifetime),
      (Ω.update i root').bindings[j]? = some (.named x, r) → r.LandedAt D Ω P α₀ →
      r.LandedAt D (Ω.update i root') P α₀ := by
    intro j x r P α₀ hb' hL
    have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb']
    rcases hL with hL | hL | hL | ⟨Q, e, S, T, m, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
    · exact .inl hL
    · exact .inr (.inl hL)
    · exact .inr (.inr (.inl hL))
    · refine .inr (.inr (.inr ⟨Q, e, S, T, m, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩))
      rcases hη with hη | ⟨η, hm, hch⟩
      · exact .inl hη
      · refine .inr ⟨η, hm, ?_⟩
        have hηH : η ∈ (Ω.update i root').hidden :=
          EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
        exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
          (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
            Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH
  intro k π x r α₀ ho hb hl hn
  cases k with
  | zero =>
      have hcur := Env.curFrame_bindings_length_update Ω i root'
      have ho' : Ω.curFrame.bindings.length ≤ π.pos := by
        have : (Ω.update i root').curFrame.bindings.length ≤ π.pos := ho
        omega
      have hne : π.pos ≠ i := by omega
      have hb' : (Ω.update i root').bindings[π.pos]? = some (.named x, r) := hb
      have hb₀ : Ω.bindings[π.pos]? = some (.named x, r) := by
        rwa [Env.bindings_update Ω i root' hget, List.getElem?_set_ne (Ne.symm hne)] at hb'
      exact key π.pos x r π.projs α₀ hb' (h 0 π x r α₀ ho' hb₀ hl hn)
  | succ k =>
      obtain ⟨j, hj, -⟩ := Env.outer_index_kst (k + 1) hb ho
      have he : Env.outFrames^[k + 1] (Ω.update i root') = Env.outFrames^[k + 1] Ω := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Env.outFrames_update_of_lt Ω i root' hi]
      rw [he] at ho hb
      exact key j x r π.projs α₀ hj (h (k + 1) π x r α₀ ho hb hl hn)

/-! ### Call entry -/

/-- **The chains of the caller with its held arguments are kept without them** (the call entry's
    `hC` of `Env.P3D.callEntry`, the arguments moved into the callee's frame) when no chain step
    crosses the boundary: no anchor pair of an argument's fold has a hidden anchor (`hA`), and no
    anchor pair of the rest is anchored at a lifetime that only an argument hides (`hB`). Both can
    fail (crate InvFH8, `reports/bc3-inv-chaincut.md` §1: a fold hiding the anchor of an outer
    fold's pair moved into the callee's frame). -/
theorem Env.ChainSubTuD.of_dropHeld_tuD {held : List Value} {Ω : Env}
    (hA : ∀ v ∈ held, ∀ p ∈ v.anchorList, p.1 ∉ (Env.consAnonList held Ω).hidden)
    (hB : ∀ p ∈ Ω.anchors, p.1 ∈ (Env.consAnonList held Ω).hidden → p.1 ∈ Ω.hidden) :
    Env.ChainSubTuD (Env.consAnonList held Ω) Ω := by
  refine Env.ChainSubTuD.of_step_tuD fun ζ η ⟨hp, hζ⟩ => ?_
  rw [Env.anchors_consAnonList, List.mem_append, List.mem_flatMap] at hp
  rcases hp with ⟨v, hv, hpv⟩ | hp
  · exact absurd hζ (hA v hv _ hpv)
  · exact ⟨hp, hB _ hp hζ⟩

/-- **P3D at the entry of a call body from the caller's state with its held arguments**
    (`Env.P3D.callEntry` with the caller environment `consAnonList held Ω_args`). Fix B of
    `reports/bc3-inv-entrycut.md`: the chain premise reads the callee's whole entry environment
    (`hC`, TRUE when the entry keeps the arguments' folds, claim EC-3), no longer the arguments-free
    `Ω_args` (`Env.ChainSubTuD.of_dropHeld_tuD`, FALSE at callee depth 1, crate InvEC1). -/
theorem Env.P3D.callEntry_held {L L_b Φ Φ_b : Nat → Finset Lifetime} {held : List Value}
    {Ω_args Ω_e : Env} (hcaller : Env.P3D D L Φ (Env.consAnonList held Ω_args))
    (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (hentryΦ : ∀ k, Φ k ⊆ Φ_b (k + 1))
    (h₀ : Env.P3D D (fun _ => L_b 0) (fun _ => Φ_b 0) Ω_e)
    (hC : Env.ChainSubTuD (Env.consAnonList held Ω_args) Ω_e) :
    Env.P3D D L_b Φ_b Ω_e :=
  Env.P3D.callEntry hcaller (Env.outFrames_consAnonList held Ω_args).symm he_out hentry hentryΦ
    h₀ hC

end BorrowCheck.LLBCA

end
