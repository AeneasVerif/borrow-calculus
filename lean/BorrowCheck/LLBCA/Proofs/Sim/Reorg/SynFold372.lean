module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynReveal372
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaise

@[expose] public section

/-! # The per-depth syntactic clauses along the fold pass (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). Every move of the fold pass (`Env.FoldPassMove`,
any frame) keeps the hidden lifetimes and the anchor pairs (`Env.FoldPassStep0`) and is one
binding update of one of the shapes the kits carry at every offset and gate: a current-frame step
(`cur`), a leaf (the pins, every `⊥`-wrap, DEAD-RIGHT-F), a same-shape rewrite (NORM as a cascade
step, the certified RAISE), or a write in activated content (the activated WRAP / W-DR). So the
pass carries the per-depth clauses (`Env.FoldPassReach.synStep_m372B`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The per-depth step across a leaf write in a folded field** (a `⊥`-wrap): the written node has
    no folded spine below it, is no mutable borrow and no landing subject. -/
theorem Env.SynStep_m372B.of_fieldLeaf_m372B {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {c d f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P d f')
    (hdS : ∀ e Y, ¬ d.FoldedSpineAlong (e :: Y))
    (hdM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      d ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hdL : ∀ a, ¬ d.LandSubjectAt [] a)
    (hH : ∀ x ∈ Ω.hidden, x ∈ (Ω.update i out).hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ (Ω.update i out).anchors) :
    Env.SynStep_m372B Ω (Ω.update i out) := by
  obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
  exact ⟨fun F k' hK => Env.MbSynK_m372B.of_N_m372B (hK.leaf_m372B hget hr hw hdS hdM)
      (Env.outOffset_update_m372B _ Ω i out) hH hA,
    fun F k' hK => Env.NfSynK_m372B.of_N_m372B (hK.leaf_m372B hget hr hw hdS hdL)
      (Env.outOffset_update_m372B _ Ω i out) hH hA⟩

/-- `⊥` is no mutable borrow. -/
theorem Value.bot_notMb_m372B (o : Option Value) (τ : BC.Ty) :
    ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Value.bot o τ ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w :=
  fun _ _ _ _ _ _ he => by cases he

/-- **The per-depth step across a certified RAISE** (a same-shape header rewrite of a folded value,
    in any frame; as `Env.RaiseStepOuter_m174C.outerMbSyn_m367B` /
    `Env.RaiseStepOuter_m174C.outerNFSyn_m354A`). -/
theorem Env.RaiseStepOuter_m174C.synStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω')
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.SynStep_m372B Ω Ω' := by
  obtain ⟨hstep, hcert, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨-, -, -, hloc⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  obtain ⟨hrd, hwr⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
  have hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S :=
    fun _ h' => ((Value.HeadFwd_m224B.raise hloc) _ _ _ _ hwr hrd).2 h'
  exact ⟨fun F k' hK => Env.MbSynK_m372B.of_N_m372B
      (hK.update_same_m372B hget hwr hrd Value.walkHeadEq_adtHdr_m224B
        Value.walkHeadEq_adtHdr_m224B hArl fun _ _ _ _ _ _ he => by cases he)
      (Env.outOffset_update_m372B _ Ω i out) hH hA,
    fun F k' hK => Env.NfSynK_m372B.of_N_m372B
      (hK.update_same_m372B hget hwr hrd Value.walkHeadEq_adtHdr_m224B
        Value.walkHeadEq_adtHdr_m224B hArl (fun a hl => absurd hl (Value.adt_not_hardLoanAt_m224B a))
        fun _ h' => by simp [Value.SoftNode] at h')
      (Env.outOffset_update_m372B _ Ω i out) hH hA⟩

/-- **The per-depth step across a pin** (a pinned borrow written over a mutable borrow: a leaf). -/
theorem Env.SynStep_m372B.of_pinWrite_m372B {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω') :
    Env.SynStep_m372B Ω Ω' := by
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw hr (by simp only [Value.anchorList, Value.folds])
  have hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden := fun x hx => by rw [hhid]; exact hx
  have hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := fun p hp => hanc.mem_iff.mpr hp
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B
      (hK.leaf_m372B hget hu hwr (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ _ _ _ _ _ he => by cases he)
      (Env.outOffset_update_m372B _ Ω _ out) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B
      (hK.leaf_m372B hget hu hwr (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ _ _ _ he => by cases he)))
      (Env.outOffset_update_m372B _ Ω _ out) hH hA⟩

/-- **The per-depth step across a NORM at depth** (a mutable borrow's view rewritten, its initial
    lifetime kept: a same-shape rewrite). -/
theorem Env.SynStep_m372B.of_norm_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hn : Env.NormStepAtDepthF D Δ Γ i Ω Ω') (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hn
  obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
  have hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S := fun S hS =>
    hS.write_same_tuD hw hr Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
  exact ⟨fun F k' hK => Env.MbSynK_m372B.of_N_m372B
      (hK.update_same_m372B hget hw hr Value.walkHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD hArl fun _ _ _ _ _ _ he => by
          simp only [Value.mutBorrow.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact ⟨_, _, _, _, rfl⟩)
      (Env.outOffset_update_m372B _ Ω i out) hH hA,
    fun F k' hK => Env.NfSynK_m372B.of_N_m372B
      (hK.update_sameNo_m372B hget hw hr Value.walkHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD hArl
        (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ _ _ _ he => by cases he)))
      (Env.outOffset_update_m372B _ Ω i out) hH hA⟩

/-- **The per-depth step across one move of the fold pass** (the hidden lifetimes and the anchor
    pairs kept, `Env.FoldPassStep0`). -/
theorem Env.FoldPassMove.synStep_m372B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldPassMove D Δ Γ₀ Ω Ω') (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
  cases h with
  | cur hout => exact Env.SynStep_m372B.of_outFramesAnc_m372B hout hA
  | pin hr hw _ => exact Env.SynStep_m372B.of_pinWrite_m372B hr hw
  | wrap hw _ =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget,
        -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hw
      exact Env.SynStep_m372B.of_fieldLeaf_m372B hk hget hrK hwK hrc hwP (Value.bot_leaf_m360A _ _).1
        (Value.bot_notMb_m372B _ _) (Value.bot_leaf_m360A _ _).2 hH hA
  | norm hn _ => exact Env.SynStep_m372B.of_norm_m372B hn hH hA
  | deadRight hd _ => exact Env.SynStep_m372B.of_foldDeadRightFH_m372B hd.toFH_m301B hH hA
  | actWrap hw => exact Env.ExitWrapStep.synStep_m372B (.inl hw) hH hA
  | wrapRt hw =>
      obtain ⟨i, W, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -,
        hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hw
      exact Env.SynStep_m372B.of_fieldLeaf_m372B hk hget hrK hwK hrc hwP (Value.bot_leaf_m360A _ _).1
        (Value.bot_notMb_m372B _ _) (Value.bot_leaf_m360A _ _).2 hH hA
  | raise hr => exact hr.synStep_m372B hH hA
  | actWrapDR hw _ => exact Env.ExitWrapDRStep.synStep_m372B (.inl hw) hH hA
  | wrapLeaf hw =>
      obtain ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, -,
        hrK, hwK, -, hrc, hwP, -, rfl⟩ := hw
      exact Env.SynStep_m372B.of_fieldLeaf_m372B hk hget hrK hwK hrc hwP (Value.bot_leaf_m360A _ _).1
        (Value.bot_notMb_m372B _ _) (Value.bot_leaf_m360A _ _).2 hH hA

/-- **The per-depth step along the states the fold pass reaches.** -/
theorem Env.FoldPassReach.synStep_m372B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {E Ω₁ : Env} (h : Env.FoldPassReach D Δ Γ₀ A E Ω₁) : Env.SynStep_m372B E Ω₁ := by
  induction h with
  | refl => exact Env.SynStep_m372B.refl _
  | @tail Y Z _ hs ih =>
      exact ih.trans (hs.2.synStep_m372B (fun x hx => by rw [hs.1.2.2.2.2.1]; exact hx)
        fun p hp => (hs.1.2.2.2.2.2.1 p).mpr hp)

end BorrowCheck.LLBCA

end
