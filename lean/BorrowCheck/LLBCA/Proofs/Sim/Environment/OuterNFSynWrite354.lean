module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SubjA402
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynKit354

@[expose] public section

/-! # `outer_nf_syn` across the write of one binding (round m354A)

Proof-only. The write transports of the stored clause `Env.OuterNFSyn_m349I` (field
`Env.SimInvariant.outerNFSyn`) for the steps writing a binding of any frame (`reports/bc3-wA-m354.md`,
round H4 of `reports/bc3-wI-m349.md`): a subject not below the write is the old one, and its three
syntactic disjuncts (off the folded spine, in activated content, chain-landed) are kept by the write
(`Value.FoldedSpineAlong.write_tuD`, `Value.InArlArbContent.write_tuD`,
`Value.InsideFoldedHidingChainAlong.write_tuD`); a subject below the write is one of the written
node, for which the step supplies the landing (`Env.OuterNFSyn_m349I.update_m354A`). A leaf no
folded spine leaves and which is no landing subject needs nothing (`Env.OuterNFSyn_m349I.leaf_m354A`).
-/

namespace BorrowCheck.LLBCA

/-- The hiding-chain disjunct only reads the anchor chains of the environment. -/
theorem Value.InsideFoldedHidingChainAlong.of_chain_m354A {E E' : Env} {root : Value}
    {P : PathElems} {a : Lifetime} (h : root.InsideFoldedHidingChainAlong E P a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) : root.InsideFoldedHidingChainAlong E' P a := by
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  refine ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩
  rcases hη with hη | ⟨η, hm, hc⟩
  · exact .inl hη
  · exact .inr ⟨η, hm, hC a hc⟩

/-- **The two syntactic disjuncts are kept by a write not above the path** (round m402A: V1's
    form, no activated-content disjunct). -/
theorem Value.synLanded_write_m354A {E : Env} {root root' x u : Value} {W P : PathElems}
    {a : Lifetime} (hw : Write root W x root') (hm : Read root W u) (hW : ¬ W <+: P)
    (h : ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a) :
    ¬ root'.FoldedSpineAlong P ∨ root'.InsideFoldedHidingChainAlong E P a := by
  rcases h with hns | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hm)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (hfc.write_tuD hw hW)

/-- **`outer_nf_syn` across the update of one binding by a write** (any frame): the subjects not
    below the write are the old ones; a subject below it (in the written node `x`), when the binding
    is outside the current frame, is landed by `hx`; the anchor chains do not shrink. -/
theorem Env.OuterNFSyn_m349I.update_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : Ω.curFrame.bindings.length ≤ i → ∀ Y a,
      ((x.LandSubjectAt Y a ∧ a ∉ Γ.frozen) ∨
        (x.RbNeAt_m402A Y a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ (Ω.update i out))) →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨
        out.InsideFoldedHidingChainAlong (Ω.update i out) (W ++ Y) a)
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterNFSyn_m349I Γ (Ω.update i out) := by
  intro j x' r P a hj hb hs
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      rcases hs with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
      · obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hl
        obtain ⟨w, hrw, hwn⟩ := Read.split hrn
        obtain rfl := Read.det hrw hw.readback
        exact hx hj Y a (.inl ⟨Value.LandSubjectAt.of_read_tuD hwn hn, hf⟩)
      · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr_rb, hne⟩ := hr
        obtain ⟨w, hrw, hwn⟩ := Read.split hr_rb
        obtain rfl := Read.det hrw hw.readback
        exact hx hj Y a (.inr ⟨⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hwn, hne⟩, hf, hfrz⟩)
    · have hs₀ : (root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
          (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
        rcases hs with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
        · exact .inl ⟨hl.write_tuD (Write.reverse_tuD hw hm) hWP, hf⟩
        · exact .inr ⟨hr.write (Write.reverse_tuD hw hm) hWP, hf, fun h' => hfrz (hfz h')⟩
      rcases Value.synLanded_write_m354A hw hm hWP (h j x' root P a hj hget hs₀) with h1 | h3
      · exact .inl h1
      · exact .inr (h3.of_chain_m354A hC)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    have hs₀ : (r.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
        (r.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
      rcases hs with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
      · exact .inl ⟨hl, hf⟩
      · exact .inr ⟨hr, hf, fun h' => hfrz (hfz h')⟩
    rcases h j x' r P a hj hb hs₀ with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A hC)

/-- **`outer_nf_syn` across the write of a leaf at a binding of any frame** (twin of
    `Env.MembersUnexposed_m210C.leaf_m248B`): a node no folded spine leaves and which is no subject;
    `frz` and the anchor chains do not shrink. -/
theorem Env.OuterNFSyn_m349I.leaf_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ x.SubjA_m402A [] a)
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterNFSyn_m349I Γ (Ω.update i out) := by
  refine h.update_m354A hget hm hw (fun _ Y a hl => ?_) hfz hC
  cases Y with
  | nil =>
      rcases hl with ⟨hL, -⟩ | ⟨hR, -⟩
      · exact absurd (.inl hL) (hxL a)
      · exact absurd (.inr hR) (hxL a)
  | cons e T =>
      exact .inl fun hs => hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2

/-- A node that is no (virtual) mutable loan, reserved loan or cyclic reserved loan is no landing
    subject. -/
theorem Value.not_landSubjectAt_nil_m354A {x : Value}
    (hML : ∀ vis ℓ α₀ α τ_f τs, x ≠ .mutLoan vis ℓ α₀ α τ_f τs)
    (hVML : ∀ α₀ α v τ_f τs, x ≠ .virtualMutLoan α₀ α v τ_f τs)
    (hRL : ∀ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, x ≠ .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
    (hCRL : ∀ vis ℓ Α_c a β τ_f τs v_c, x ≠ .cyclicResLoan vis ℓ Α_c a β τ_f τs v_c) :
    ∀ a, ¬ x.LandSubjectAt [] a := by
  rintro a (((⟨vis, ℓ, α, τ_f, τs, h⟩ | ⟨α, v, τ_f, τs, h⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, h, -⟩) |
    (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, h⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, h⟩))
  · exact hML vis ℓ a α τ_f τs (Read.det (.base rfl rfl) h)
  · exact hVML a α v τ_f τs (Read.det (.base rfl rfl) h)
  · exact hRL true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs (Read.det (.base rfl rfl) h)
  · exact hRL false ℓ a α τ_p v_c vis β₀ β τ_f τs (Read.det (.base rfl rfl) h)
  · exact hCRL vis ℓ Α_c a β τ_f τs v_c (Read.det (.base rfl rfl) h)

/-- **`outer_nf_syn` across a `⊥`-wrap** (the write of `⊥(some c)` at a binding of any frame): no
    folded spine enters `⊥`. -/
theorem Env.OuterNFSyn_m349I.botWrap_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u c : Value} {τ : BC.Ty} {W : PathElems}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W (.bot (some c) τ) out)
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterNFSyn_m349I Γ (Ω.update i out) :=
  h.leaf_m354A hget hm hw
    (fun e Y hs => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs)
    (Value.noSubjA_of_m402A rfl) hfz hC

end BorrowCheck.LLBCA

end
