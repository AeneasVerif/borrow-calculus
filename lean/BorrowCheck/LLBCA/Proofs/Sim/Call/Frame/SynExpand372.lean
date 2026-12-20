module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSymbolicSwitch

@[expose] public section

/-! # The per-depth syntactic clauses across a symbolic simplification (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). Rounds m354A / m367B's simplification transports
(`Env.OuterNFSyn_m349I.expandFn_m354A`, `Env.OuterMbSyn_m353I.expandFn_m367B`) from a binding offset
on, at any gate: a subject of the simplified value is the simplification of a subject; the spines
and activated contents are kept and the chains only grow. The simplification keeps the frames, the
hidden lifetimes and the anchor pairs, so the per-depth step holds.
-/

namespace BorrowCheck.LLBCA

/-- **`outer_mb_syn` from an offset on across a simplification.** -/
theorem Env.MbSynN_m372B.expandFn_m372B {n : Nat} {g : Lifetime → Prop} {E E' Ω : Env}
    {s : SymbolicId} {c : Bool} (h : Env.MbSynN_m372B n g E Ω)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    Env.MbSynN_m372B n g E' (Ω.expandFn s c) := by
  intro i x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨P₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hr
  obtain ⟨p0, p, w₀, rfl, -, -, -⟩ := Value.expand_eq_mutBorrow hx.symm hy
  have h' := h i x root P₀ ℓ α₀ α p0 p w₀ hle hget hry
  refine ⟨fun hg => ?_, fun a ha hg => ?_⟩
  · rcases h'.1 hg with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19 (hC α₀))
  · rcases h'.2 a ha hg with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19 (hC a))

/-- **`outer_nf_syn` from an offset on across a simplification.** -/
theorem Env.NfSynN_m372B.expandFn_m372B {n : Nat} {gL gR : Lifetime → Prop} {E E' Ω : Env}
    {s : SymbolicId} {c : Bool} (h : Env.NfSynN_m372B n gL gR E Ω)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    Env.NfSynN_m372B n gL gR E' (Ω.expandFn s c) := by
  intro i x r P a hle hb hsub
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases hsub with ⟨hl, hg⟩ | ⟨hrb, hg⟩
  · obtain ⟨P₀, y, hry, rfl, hsub₀⟩ := Value.LandSubjectAt.of_expand_m19 hl
    rcases h i x root P₀ a hle hget (.inl ⟨hsub₀, hg⟩) with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19 (hC a))
  · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
    obtain ⟨P₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hr
    obtain ⟨τ_p₀, τs₀, τ_f_00, τ_f₀, rfl, -, -, -, -⟩ := Value.expand_eq_resBorrow hx.symm hy
    rcases h i x root P₀ a hle hget
        (.inr ⟨⟨res, ℓ, α, τ_p₀, τs₀, β₀, β, τ_f_00, τ_f₀, hry, hne⟩, hg⟩) with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19 (hC a))

/-- **The per-depth step across a simplification.** -/
theorem Env.SynStep_m372B.expandFn_m372B (Ω : Env) (s : SymbolicId) (c : Bool) :
    Env.SynStep_m372B Ω (Ω.expandFn s c) := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hR : ∀ F : Finset Lifetime, Ω.reach F ⊆ (Ω.expandFn s c).reach F := fun F =>
    Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp
  have hoff : ∀ k, Call.Env.outOffset k (Ω.expandFn s c) = Call.Env.outOffset k Ω := fun k =>
    Call.Env.outOffset_of_frames k (Env.expand_frames s c Ω).symm
  refine ⟨fun F k hK => ?_, fun F k hK => ?_⟩
  · have h' := Env.MbSynN_m372B.expandFn_m372B (s := s) (c := c) hK (Env.chain_expandFn_m19 s c Ω)
    unfold Env.MbSynK_m372B
    rw [hoff]
    exact h'.mono_m372B le_rfl (fun _ hg => ⟨hg.1, fun hm => hg.2 (hR F hm)⟩) (fun _ => subset_rfl)
  · have h' := Env.NfSynN_m372B.expandFn_m372B (s := s) (c := c) hK (Env.chain_expandFn_m19 s c Ω)
    unfold Env.NfSynK_m372B
    rw [hoff]
    exact h'.mono_m372B le_rfl (fun _ hg => hg)
      (fun _ hg => ⟨hg.1, fun hm => hg.2 (hR F hm)⟩) (fun _ => subset_rfl)

end BorrowCheck.LLBCA

end
