module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372

@[expose] public section

/-! # The per-depth syntactic clauses across a lifetime substitution (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). Rounds m354A / m367B's substitution transports of
`outer_nf_syn` / `outer_mb_syn` (`Env.OuterNFSyn_m349I.substLifetimes_m354A`,
`Env.OuterMbSyn_m353I.substLifetimes_m367B`, `Reorg/RenameInv.lean`) for the clauses from a binding
offset on, with any gate (`Env.MbSynN_m372B`, `Env.NfSynN_m372B`): a subject of the image is the
image of a subject at the same position; spines and activated contents are kept, the hiding-chain
folds map. At depth `k` and a frozen set `F` fixed by the substitution's preimage (`σ a ∉ F → a ∉ F`;
`reach(F)` maps along it, `Env.reach_substLifetimes_of`), the frames are kept.
-/

namespace BorrowCheck.LLBCA

/-- The substitution keeps the frames. -/
theorem Env.frames_substLifetimes_m372B (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).frames = Ω.frames :=
  Env.frames_map _ (fun _ _ => ⟨_, _, rfl⟩) rfl Ω

/-- **`outer_mb_syn` from an offset on at the image of a lifetime substitution.** -/
theorem Env.MbSynN_m372B.substLifetimes_m372B {n : Nat} {g g' : Lifetime → Prop} {E Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.MbSynN_m372B n g E Ω) (hg : ∀ a, g' (σ a) → g a) :
    Env.MbSynN_m372B n g' (E.substLifetimes σ) (Ω.substLifetimes σ) := by
  intro i x root' P ℓ α₀ α τ_p_0 τ_p w hle hb hr hgg
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨nd, hrn, hn⟩ := hM.read_back hr
  obtain ⟨ℓ', α₀', α', p0', p', w', rfl⟩ := hM.mbB nd ℓ α₀ α τ_p_0 τ_p w hn
  obtain ⟨ℓ'', p0'', p'', he⟩ := hH.mbHead ℓ' α₀' α' p0' p' w'
  have hα : α₀ = σ α₀' := by
    rw [he] at hn
    simp only [Value.mutBorrow.injEq] at hn
    exact hn.2.1.symm
  subst hα
  rcases h i x root P ℓ' α₀' α' p0' p' w' hle hb₀ hrn (hg α₀' hgg) with hns | harl | hfc
  · exact .inl fun hs => hns (hM.spine_iff.mp hs)
  · exact .inr (.inl (harl.map_tuD hM hH))
  · exact .inr (.inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη))

/-- **`outer_nf_syn` from an offset on at the image of a lifetime substitution.** -/
theorem Env.NfSynN_m372B.substLifetimes_m372B {n : Nat} {g g' : Lifetime → Prop} {E Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.NfSynN_m372B n g E Ω) (hg : ∀ a, g' (σ a) → g a) :
    Env.NfSynN_m372B n g' (E.substLifetimes σ) (Ω.substLifetimes σ) := by
  intro i x root' P α₀ hle hb hl hgg
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨α₀', hl₀, rfl⟩ : ∃ α₀', root.LandSubjectAt P α₀' ∧ α₀ = σ α₀' := by
    obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
    obtain ⟨nd, hrn, rfl⟩ := hM.read_back hrm
    rcases hm with hm | hm
    · obtain ⟨α₀', hn, rfl⟩ := hH.loanB nd α₀ hm
      exact ⟨α₀', .inl (Value.HardLoanAt.of_read_tuD hrn hn), rfl⟩
    · obtain ⟨m', hm', hs⟩ := Value.softLoanAt_iff.mp hm
      obtain rfl := Read.det hm' (.base rfl rfl)
      obtain ⟨α₀', hn, rfl⟩ := Value.softNode_substLifetimes_back hs
      exact ⟨α₀', .inr (Value.softLoanAt_iff.mpr ⟨nd, hrn, hn⟩), rfl⟩
  rcases h i x root P α₀' hle hb₀ hl₀ (hg α₀' hgg) with hns | harl | hfc
  · exact .inl fun hs => hns (hM.spine_iff.mp hs)
  · exact .inr (.inl (harl.map_tuD hM hH))
  · exact .inr (.inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη))

/-- **`outer_mb_syn` at depth `k` and frozen set `F` at the image of a substitution** whose
    preimage of a lifetime outside `F` is outside `F` and which maps `F` into itself. -/
theorem Env.MbSynK_m372B.substLifetimes_m372B {F : Finset Lifetime} {k : Nat} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.MbSynK_m372B F k Ω) (hF : ∀ a, σ a ∉ F → a ∉ F)
    (hFF : ∀ a ∈ F, σ a ∈ F) : Env.MbSynK_m372B F k (Ω.substLifetimes σ) := by
  have h' := Env.MbSynN_m372B.substLifetimes_m372B σ h
    (g' := fun a => a ∉ F ∧ a ∉ (Ω.substLifetimes σ).reach F) fun a hg =>
      ⟨hF a hg.1, fun hr => hg.2 (Env.reach_substLifetimes_of hFF hr)⟩
  have hoff : Call.Env.outOffset k (Ω.substLifetimes σ) = Call.Env.outOffset k Ω :=
    Call.Env.outOffset_of_frames k (Env.frames_substLifetimes_m372B σ Ω).symm
  unfold Env.MbSynK_m372B
  rw [hoff]
  exact h'

/-- **`outer_nf_syn` at depth `k` and frozen set `F` at the image of a substitution.** -/
theorem Env.NfSynK_m372B.substLifetimes_m372B {F : Finset Lifetime} {k : Nat} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.NfSynK_m372B F k Ω) (hF : ∀ a, σ a ∉ F → a ∉ F) :
    Env.NfSynK_m372B F k (Ω.substLifetimes σ) := by
  have h' := Env.NfSynN_m372B.substLifetimes_m372B σ h (g' := fun a => a ∉ F) fun a hg => hF a hg
  have hoff : Call.Env.outOffset k (Ω.substLifetimes σ) = Call.Env.outOffset k Ω :=
    Call.Env.outOffset_of_frames k (Env.frames_substLifetimes_m372B σ Ω).symm
  unfold Env.NfSynK_m372B
  rw [hoff]
  exact h'

/-- **The per-depth carry across a lifetime substitution fixing every frozen set below `B`.** -/
theorem Env.SynCarry_m372B.substLifetimes_m372B {B : Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (hfix : ∀ a ∈ B, σ a = a) :
    Env.SynCarry_m372B B Ω (Ω.substLifetimes σ) := by
  have hF : ∀ F, F ⊆ B → ∀ a, σ a ∉ F → a ∉ F := fun F hFB a hn ha => by
    rw [hfix a (hFB ha)] at hn
    exact hn ha
  have hFF : ∀ F, F ⊆ B → ∀ a ∈ F, σ a ∈ F := fun F hFB a ha => by
    rw [hfix a (hFB ha)]
    exact ha
  exact ⟨fun F hFB k h => h.substLifetimes_m372B σ (hF F hFB) (hFF F hFB),
    fun F hFB k h => h.substLifetimes_m372B σ (hF F hFB)⟩

end BorrowCheck.LLBCA

end
