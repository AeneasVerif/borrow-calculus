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
  Env.frames_map (fun e => match e with | .binding b v => .binding b (v.substLifetimes σ) | .frame => .frame)
    (fun b v => ⟨b, v.substLifetimes σ, rfl⟩) rfl Ω _

/-- **`outer_mb_syn` from an offset on at the image of a lifetime substitution.** -/
theorem Env.MbSynN_m372B.substLifetimes_m372B {n : Nat} {g g' : Lifetime → Prop} {E Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.MbSynN_m372B n g E Ω) (hg : ∀ a, g' (σ a) → g a) :
    Env.MbSynN_m372B n g' (E.substLifetimes σ) (Ω.substLifetimes σ) := by
  intro i x root' P ℓ α₀ α τ_p_0 τ_p w hle hb hr
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨nd, hrn, hn⟩ := hM.read_back hr
  obtain ⟨ℓ', α₀', α', p0', p', w', rfl⟩ := hM.mbB nd ℓ α₀ α τ_p_0 τ_p w hn
  obtain ⟨ℓ'', p0'', p'', he⟩ := hH.mbHead ℓ' α₀' α' p0' p' w'
  rw [he] at hn
  simp only [Value.mutBorrow.injEq] at hn
  have hα : α₀ = σ α₀' := hn.2.1.symm
  have hαv : α = α'.map σ := hn.2.2.1.symm
  subst hα
  have h' := h i x root P ℓ' α₀' α' p0' p' w' hle hb₀ hrn
  refine ⟨fun hgg => ?_, fun a ha hgg => ?_⟩
  · rcases h'.1 (hg α₀' hgg) with hns | hfc
    · exact .inl fun hs => hns (hM.spine_iff.mp hs)
    · exact .inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη)
  · rw [hαv] at ha
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp ha
    rcases h'.2 a' ha' (hg a' hgg) with hns | hfc
    · exact .inl fun hs => hns (hM.spine_iff.mp hs)
    · exact .inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη)

/-- **`outer_nf_syn` from an offset on at the image of a lifetime substitution.** -/
theorem Env.NfSynN_m372B.substLifetimes_m372B {n : Nat} {gL gL' gR gR' : Lifetime → Prop}
    {E Ω : Env} (σ : Lifetime → Lifetime) (h : Env.NfSynN_m372B n gL gR E Ω)
    (hgL : ∀ a, gL' (σ a) → gL a) (hgR : ∀ a, gR' (σ a) → gR a) :
    Env.NfSynN_m372B n gL' gR' (E.substLifetimes σ) (Ω.substLifetimes σ) := by
  intro i x root' P α₀ hle hb hs
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  have hsub₀ : ∃ α₀', α₀ = σ α₀' ∧
      ((root.LandSubjectAt P α₀' ∧ gL α₀') ∨ (root.RbNeAt_m402A P α₀' ∧ gR α₀')) := by
    rcases hs with ⟨hl, hgg⟩ | ⟨hrb, hgg⟩
    · obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
      obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
      rcases hm with hm | hm
      · obtain ⟨α₀', hn, rfl⟩ := hH.loanB n α₀ hm
        exact ⟨α₀', rfl, .inl ⟨.inl (Value.HardLoanAt.of_read_tuD hrn hn), hgL α₀' hgg⟩⟩
      · obtain ⟨m', hm', hsn⟩ := Value.softLoanAt_iff.mp hm
        obtain rfl := Read.det hm' (.base rfl rfl)
        obtain ⟨α₀', hn, rfl⟩ := Value.softNode_substLifetimes_back hsn
        exact ⟨α₀', rfl, .inl ⟨.inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), hgL α₀' hgg⟩⟩
    · obtain ⟨m, hrm, hm⟩ := hrb.split
      obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
      obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hn, hne⟩ := hm.nil_cases
      cases n with
      | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
          simp only [Value.substLifetimes, Value.resBorrow.injEq] at hn
          obtain ⟨-, -, rfl, -, -, -, rfl, -, -, -⟩ := hn
          exact ⟨α₀', rfl, .inr ⟨⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrn,
            fun he => hne (by rw [he])⟩, hgR α₀' hgg⟩⟩
      | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at hn
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
          simp [Value.substLifetimes] at hn
  obtain ⟨α₀', rfl, hs₀⟩ := hsub₀
  rcases h i x root P α₀' hle hb₀ hs₀ with hns | hfc
  · exact .inl fun hsp => hns (hM.spine_iff.mp hsp)
  · exact .inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη)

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
    (σ : Lifetime → Lifetime) (h : Env.NfSynK_m372B F k Ω) (hF : ∀ a, σ a ∉ F → a ∉ F)
    (hFF : ∀ a ∈ F, σ a ∈ F) :
    Env.NfSynK_m372B F k (Ω.substLifetimes σ) := by
  have h' := Env.NfSynN_m372B.substLifetimes_m372B σ h (gL' := fun a => a ∉ F)
    (gR' := fun a => a ∉ F ∧ a ∉ (Ω.substLifetimes σ).reach F)
    (fun a hg => hF a hg)
    (fun a hg => ⟨hF a hg.1, fun hr => hg.2 (Env.reach_substLifetimes_of hFF hr)⟩)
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
    fun F hFB k h => h.substLifetimes_m372B σ (hF F hFB) (hFF F hFB)⟩

end BorrowCheck.LLBCA

end
