module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKit360
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkLand285

@[expose] public section

/-! # `outer_nf_syn` along the post-phase walk (round m360A)

Proof-only (`reports/bc3-wA-m360.md`, goal 1). The syntactic twin of the landing carry
`Env.LoansLandedOuter.postWalkStep_m289A` (`Cleanup/WalkLand285.lean`), without the deep-`⊥`
disjunct (so with no certificate): every step of the post-phase walk keeps `Env.OuterNFSyn_m349I`,
the hidden lifetimes and anchor pairs being kept (`Env.PostWalkStep.carry`).
* W: the raise is its leaf write followed by a chain of header writes; across the leaf write
  (`Value.synGate_write_m360A`): a subject off the leaf is an old one, below the leaf it is off
  every folded spine or in the ARL's activated content (`Value.WrapLeaf.belowBuried_m289A`), at the
  leaf a `⊥` / ARL is no subject, `RL(false)` is the soft twin of the de-reserved `RL(true)` (same
  initial lifetime, same path), a VML of hidden `ρ` lies inside a fold hiding its chain (the step's
  conjunct `Env.WalkLeafEncl_m286C`) and one of unhidden `ρ` at an outer binding has `ρ` frozen
  (`Env.WalkLeafOk`); along the header chain spines pull back, activated contents and hiding folds
  are kept (`Value.HdrChain.syn_m360A`);
* DEAD-RIGHT-F writes a dead borrow (a leaf); ARL-LIFT writes `SL(…SL(ARL(N)))` (no subject at it,
  the rest in the ARL's activated content); AW updates a current-frame binding.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m360A): **the gated syntactic landing of a root value** (the value-level
    form of `Env.OuterNFSyn_m349I` at one binding, the chain read in `E`). -/
def Value.SynLandedG_m360A (G : Lifetime → Prop) (E : Env) (root : Value) : Prop :=
  ∀ X a, root.LandSubjectAt X a → G a →
    ¬ root.FoldedSpineAlong X ∨ root.InArlArbContent X ∨ root.InsideFoldedHidingChainAlong E X a

/-- **`Env.OuterNFSynIn_m360A` across a one-binding update from a value-level carry.** -/
theorem Env.OuterNFSynIn_m360A.updateOf_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root new : Value} (h : Env.OuterNFSynIn_m360A Γ E Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hv : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      Value.SynLandedG_m360A (· ∉ Γ.frozen) E root → Value.SynLandedG_m360A (· ∉ Γ.frozen) E new) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i new) := by
  intro j x' r P a hj hb hs hf
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i new hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact hv hj x' rfl (fun X a' hl hg => h j x' root X a' hj hget hl hg) P a hs hf
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hj hb hs hf

/-- The three disjuncts at a written path are kept by the write. -/
theorem Value.syn_write_at_m360A {E : Env} {root out x u : Value} {W : PathElems} {a : Lifetime}
    (hm : Read root W u) (hw : Write root W x out)
    (h : ¬ root.FoldedSpineAlong W ∨ root.InArlArbContent W ∨
      root.InsideFoldedHidingChainAlong E W a) :
    ¬ out.FoldedSpineAlong W ∨ out.InArlArbContent W ∨ out.InsideFoldedHidingChainAlong E W a := by
  rcases h with hns | harl | hfc
  · exact .inl fun hs => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs)
  · exact .inr (.inl (harl.write_at_m1w3 hw))
  · exact .inr (.inr (hfc.write_at_m1w3 hw))

/-- **Gated syntactic landing across the write of a node** (the twin of
    `Value.landedGate_write_m289A`; no live-reservation premise: the deep-`⊥` disjunct is not read). -/
theorem Value.synGate_write_m360A {E : Env} {G : Lifetime → Prop} {root new x old : Value}
    {W : PathElems} (h : Value.SynLandedG_m360A G E root)
    (hrd : Read root W old) (hwr : Write root W x new)
    (hbelow : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ a, x.LandSubjectAt [] a → G a →
      ¬ new.FoldedSpineAlong W ∨ new.InArlArbContent W ∨ new.InsideFoldedHidingChainAlong E W a) :
    Value.SynLandedG_m360A G E new := by
  intro X a hl hg
  by_cases hWX : W <+: X
  · obtain ⟨T, rfl⟩ := hWX
    obtain ⟨n, hrn, hn⟩ := hl.split_tuD
    obtain ⟨m, hm, hmT⟩ := Read.split hrn
    obtain rfl := Read.det hm hwr.readback
    cases T with
    | nil =>
        obtain rfl := Read.det hmT (.base rfl rfl)
        rw [List.append_nil]
        exact hat a hn hg
    | cons e Y =>
        rcases hbelow e Y a (Value.LandSubjectAt.of_read_tuD hmT hn) with hns | harl
        · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
        · obtain ⟨Q₀, R, u, hEq, hru, hu⟩ := harl
          exact .inr (.inl ⟨W ++ Q₀, R, u, by rw [hEq, List.append_assoc],
            hwr.readback.append hru, hu⟩)
  · have hl₀ : root.LandSubjectAt X a :=
      Value.LandSubjectAt.write_tuD hl (Write.reverse_tuD hwr hrd) hWX
    exact Value.synLanded_write_m354A hwr hrd hWX (h X a hl₀ hg)

/-- **The three disjuncts are kept along a chain of header writes** (spines pull back,
    `Value.FoldedSpineAlong.hdr` reversed; activated contents and hiding folds are kept). -/
theorem Value.HdrChain.syn_m360A {r out : Value} (hch : Value.HdrChain r out) {E : Env} :
    ∀ {X : PathElems} {a : Lifetime},
      (¬ r.FoldedSpineAlong X ∨ r.InArlArbContent X ∨ r.InsideFoldedHidingChainAlong E X a) →
      ¬ out.FoldedSpineAlong X ∨ out.InArlArbContent X ∨
        out.InsideFoldedHidingChainAlong E X a := by
  induction hch with
  | refl => exact fun h => h
  | step hr hx hw _ ih =>
      intro X a h
      apply ih
      rcases h with hns | harl | hfc
      · exact .inl fun hs' => hns (Value.FoldedSpineAlong.hdr (Write.reverse_tuD hw hr)
          hw.readback hx.symm hs')
      · exact .inr (.inl (harl.hdr hw hr hx))
      · exact .inr (.inr (hfc.hdr hw hr hx))

/-- Gated syntactic landing is kept along a chain of header writes. -/
theorem Value.SynLandedG_m360A.hdrChain_m360A {E : Env} {G : Lifetime → Prop} {r out : Value}
    (h : Value.SynLandedG_m360A G E r) (hch : Value.HdrChain r out) :
    Value.SynLandedG_m360A G E out :=
  fun X a hl hg => hch.syn_m360A (h X a (hch.landSubject_back_m289A hl) hg)

/-! ### The walk steps -/

/-- **`outer_nf_syn` across a W step of the post-phase walk** (twin of
    `Env.LoansLandedOuter.postWalkStepW_m289A`). -/
theorem Env.OuterNFSyn_m349I.postWalkStepW_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSyn_m349I Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    -, hleaf, hencl, -, -, -, -, hwK, rfl, -⟩ := hs
  obtain ⟨K'', hwKK, hchK⟩ := hrw.hdrChainKB_m252B T n αs θ₀ τs τs vs vs' ηs ζ φ rfl rfl
  obtain ⟨r, hwr⟩ := read_write_exists hrK K''
  have hwl : Write root (Q ++ P) (lf.node c) r := Write.append hrK hwKK hwr
  have hch : Value.HdrChain r out :=
    (hchK.lift hwr.readback (Write.overwrite hwr hwK)).toHdrChain
  obtain ⟨hrc, hres⟩ := hrw.leaf_m289A
  have hru : Read root (Q ++ P) c := hrK.append hrc
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
  refine ((h.toIn_m360A.updateOf_m360A hget fun hi x' hx hroot => ?_).chain_m360A hC).toNF_m360A
  cases hx
  refine (Value.synGate_write_m360A hroot hru hwl
    (fun e Y a hl => Value.WrapLeaf.belowBuried_m289A lf c hl) fun a hn hg => ?_).hdrChain_m360A
    hch
  cases lf with
  | bot τ_b =>
      exfalso
      rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
      · cases he
      · cases he
      · cases he
      · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn
  | vml ρ τ_N =>
      obtain rfl : a = ρ := by
        rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · simp only [Value.WrapLeaf.node, Value.virtualMutLoan.injEq] at he
          exact he.1.symm
        · cases he
        · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn
      by_cases hh : a ∈ Ω.hidden
      · exact .inr (.inr ((hencl hi a τ_N rfl hh).write_at_m1w3 hwl))
      · exact absurd ((hleaf hi).resolve_right hh) hg
  | res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l =>
      obtain rfl : a = α₀ := by
        rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · cases he
        · cases he
        · simp only [Value.WrapLeaf.node, Value.SoftNode] at hsn
          exact hsn.symm
      obtain ⟨α, rfl⟩ := hres ℓ a τ_p v_c vis β₀ β τ_f τs_l rfl
      have hl₀ : root.LandSubjectAt (Q ++ P) a :=
        .inl (.inr ⟨ℓ, a, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hru, .inl rfl⟩)
      exact Value.syn_write_at_m360A hru hwl (hroot _ a hl₀ hg)
  | arl α' τ_p' τ_c' β' X₀ =>
      exfalso
      rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
      · cases he
      · cases he
      · cases he
      · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn

/-- **`outer_nf_syn` across a DEAD-RIGHT-F step** (the written dead borrow is a leaf). -/
theorem Env.OuterNFSyn_m349I.foldDeadRight_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.OuterNFSyn_m349I Γ' Ω) : Env.OuterNFSyn_m349I Γ' Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
  exact ((h.toIn_m360A.leaf_m360A hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
    (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he))).chain_m360A hC).toNF_m360A

/-- **`outer_nf_syn` across an ARL-LIFT step** (`SL(…SL(ARL(N)))`, `Value.shrWrapArl_buried_m289A`). -/
theorem Env.OuterNFSyn_m349I.arlLift_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.OuterNFSyn_m349I Γ' Ω) : Env.OuterNFSyn_m349I Γ' Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := hs
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) N :=
    .fieldAdt rfl hget' rfl hrN
  obtain ⟨hxl, hxb, -⟩ := Value.shrWrapArl_buried_m289A α' β' τ_p' τ_c' X N L
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
  exact ((h.toIn_m360A.writeGate_m360A hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun e Y a hl => .inr (hxb e Y a hl)) fun a hl => absurd hl (hxl a)).chain_m360A hC).toNF_m360A

/-- **`outer_nf_syn` across a step of the post-phase walk** (W, gated DEAD-RIGHT-F, ARL-LIFT, AW).
    No row. -/
theorem Env.OuterNFSyn_m349I.postWalkStep_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSyn_m349I Γ Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD
  · exact h.postWalkStepW_m360A hW hH hA
  · exact h.foldDeadRight_m360A hfd hH hA
  · exact h.arlLift_m360A hAL hH hA
  · /- an AW step updates a current-frame binding -/
    obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hAW.rootData
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toIn_m360A.of_outFrames_m360A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m360A hC).toNF_m360A
  · /- a RAISE-DR step updates a current-frame binding -/
    obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hRD.rootData
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toIn_m360A.of_outFrames_m360A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m360A hC).toNF_m360A

/-- **`outer_nf_syn` along the post-phase walk**, the hidden lifetimes and anchor pairs kept by
    `Env.PostWalkStep.carry`. -/
theorem Env.OuterNFSyn_m349I.postWalk_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSyn_m349I Γ Ω_w := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih =>
      obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
      obtain ⟨-, -, -, -, hh, ha, -⟩ := hstep.carry hinv₁ hfks₁
      exact ih.postWalkStep_m360A hstep hh ha

end BorrowCheck.LLBCA

end
