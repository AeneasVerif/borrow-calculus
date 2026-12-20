module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassChain435
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533a

/-! # The fold pass under R10.3: the structural P-RELAX chain walk (round m533B)

Proof-only (`reports/bc3-wB-m533.md`, R10.3 round I). The walk `fold_pass_chainS_m435A` (the
P-RELAX chain of `Env.ExitChainFP_m432A`, analysed at the current state) with its R10.3
implication. Without a NUNFOLD candidate (`Env.UnfoldCand_m533B`) every level of the chain is a
non-struct fold (`Env.ExitChainFP_m432A.toNS_m533B`), so each P-RELAX is a good one
(`Env.RelaxStepGood_m529B.ff`: carried, or an R10.3-keeping alternative exists at that state, which
the walk then takes and stops); a Dead-Right crossing at a level or at the leaf is, under R10.3, an
alternative (`Env.DRAtEmptyAt_m500A.alt_m503A`). -/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Proof-only (round m533B): **`Env.ExitChainFP_m432A` whose levels are non-struct folds**
    (`BC.TypeDecl.NonStruct_m529B`). -/
inductive Env.ExitChainFPNS_m533B (D : BC.DeclCtx) : Value → BC.Ty → PathElems → Prop
  | leaf {f : Value} {τ : BC.Ty} {Q : PathElems} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
      (hQ : f.StructAlong Q)
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c)) :
      Env.ExitChainFPNS_m533B D f τ Q
  | step {f : Value} {τ : BC.Ty} {R S : PathElems} {k : Nat} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {f' : Value} {T_d : BC.TypeDecl}
      (hR : f.StructAlong R)
      (hK : Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
      (hτ : BC.Ty.StructAt τ (PathElems.toBCS R)
        (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
      (hf' : vs[k]? = some f') (hT : D.HasTypeDecl T T_d) (hns : T_d.NonStruct_m529B)
      (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length)
      (hnext : Env.ExitChainFPNS_m533B D f' (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] S) :
      Env.ExitChainFPNS_m533B D f τ (R ++ .field k :: S)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Without a NUNFOLD candidate the chain's levels are non-struct** (round m533B): each level is
    a fold at a structural path of the field of the level above in a current-frame binding, so a
    one-constructor existential-free structure there is a NUNFOLD candidate
    (`Env.UnfoldCand_m533B.of_structW`). -/
theorem Env.ExitChainFP_m432A.toNS_m533B :
    ∀ {f : Value} {τ : BC.Ty} {rest : PathElems}, Env.ExitChainFP_m432A D f τ rest →
      ∀ {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root : Value} {P : PathElems}
        {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
        {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat},
      Env.WellFormedAndLive D Δ Γ Ω → Env.HiddenWf Γ Ω → i < Ω.curFrame.bindings.length →
      Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong P →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      ¬ Env.UnfoldCand_m533B D Ω → Env.ExitChainFPNS_m533B D f τ rest := by
  intro f τ rest h
  induction h with
  | leaf hQ hτ => exact fun _ _ _ _ _ _ _ _ => .leaf hQ hτ
  | @step f τ R S k₁ T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ f₁ T_d₁ hR hK hτ _ hf₁ hT₁ hk₁ _ ih =>
      intro Γ Ω i x root P T n αs θ τs vs ηs φ k hwf hhw hcur hget hQ hrK hf hnc
      have hns : T_d₁.NonStruct_m529B := fun hst => by
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
        exact hnc (Env.UnfoldCand_m533B.of_structW hwf hhw hk hcur hget hQ hrK
          (Value.StructAlong.loanSpine (act := false) R hR) hK hT₁ fun h => h hst)
      have hrK' := hrK.append (.fieldAdt rfl hf rfl hK)
      have hQ' := (Value.FoldedSpineAlong.append_iff_tuD (B := .field k :: R) hrK).mpr
        ⟨hQ, ⟨_, hf, Value.LoanSpineAlong.foldedSpine _
          (Value.StructAlong.loanSpine (act := false) R hR)⟩⟩
      exact .step hR hK hτ hf₁ hT₁ hns hk₁ (ih hwf hhw hcur hget hQ' hrK' hf₁ hnc)

/-- **The structural P-RELAX chain under R10.3** (round m533B; `fold_pass_chainS_m435A` on a chain
    of non-struct levels, `Env.ExitChainFPNS_m533B`): the same run of P-RELAX steps, each with its
    R10.3 implication (`Env.RelaxStepGood_m529B.ff`, from `fold_pass_relaxS_m435A`'s data) — or, at
    a state of the run where R10.3 holds and an R10.3-keeping alternative exists, that alternative
    instead (progress: `openMbCount` down). A Dead-Right crossing at a level or at the leaf is
    exported with "under R10.3 an alternative" (`Env.DRAtEmptyAt_m500A.alt_m503A`). -/
theorem fold_pass_chainSFF_m533B {Γ : BC.LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs)
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hA : A α₀) :
    ∀ {f : Value} {τ : BC.Ty} {rest : PathElems},
      Env.ExitChainFPNS_m533B D f τ rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τ →
      BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root P) →
      (∀ y ∈ τ.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) →
      (∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁) ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧
        ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            ∃ Ω₂, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω₁ Ω₂ ∧
              (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁ →
                Env.PassAltFF_m503A D Δ (hideBase Γ γs) Ω₁))) ∨
      (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
        (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω_n) ∧
        Ω_n.rlTrueCount = Ω.rlTrueCount ∧ Ω_n.openMbCount < Ω.openMbCount) := by
  intro f τ rest hch
  induction hch with
  | @leaf f τ Q β τ'_p τ'_c hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv _ hdvp _ _ _ hcur hget hrr hpa hpin hP hK
        hf hT hk hτ hΑ hτok
      subst hτ
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine .inl ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, id, rfl, rfl, hcur, x,
        root, hget, hrr, hpa, ?_, hpin, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      · refine (Value.normReadyAlong_of_normOK hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hQ hΑ
          fun T_d' hT' hk' => ?_).imp (Value.NormReadyGuarded_m171C.of_cur hcur)
          fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
          have hpa₀ := hpa
          rw [hP] at hpa₀
          have hQs := Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQs hK hkv
            hQd hT' hk' hdr
          exact ⟨_, hdrs, fun hff => Env.DRAtEmptyAt_m500A.alt_m503A hwf hhw hff hcur
            ⟨x, root, P, T, n, αs, θ, τs, vs, ηs, φ, k, hkv, Q ++ [.deref], T_d', hT', hk', hget,
              hQs, hK, hQd, BC.SubtypeTF.DeadRightAlong.toEmpty_m503A hdr⟩⟩
        cases hT'.unique hT
        refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
        subst hy
        refine hτok y (hst.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @step f τ R S k₁ T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ f₁ T_d₁ hR hK₁ hst' hf₁ hT₁ hns hk₁
      _ ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hΑ hτok
      subst hτ
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hpa₀ := hpa
      rw [hP] at hpa₀
      have hQ₀s : root.FoldedSpineAlong P :=
        Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
      have hbot : PathElem.bot ∉ P := fun hb => hpa.bot_not_mem (by
        rw [hP]
        exact List.mem_append_left _ hb)
      have hnv : ¬ Ω.VisiblePath π_b := by
        have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k (R ++ .field k₁ :: S)
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      rcases Env.chainRelax_m432A hwf hhw hget hQ₀s hbot hK hkv hT hk hR hK₁ hst' with
        hdr | ⟨T_d', f₀', hT', hdata, hτval, hαval, hwP, hre⟩
      · -- a Dead-Right crossing of `K₀`'s field typing along `R`: DEAD-RIGHT-F at `K₀`; under
        -- R10.3 the crossing is one at `∅`, an alternative
        obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ₀s hK hkv
          hR hT hk hdr
        exact .inl ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
          fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, id, rfl, rfl, hcur, x,
          root, hget, hrr, hpa, hnv, hpin, .inr ⟨_, hdrs, fun hff =>
            Env.DRAtEmptyAt_m500A.alt_m503A hwf hhw hff hcur
              ⟨x, root, P, T, n, αs, θ, τs, vs, ηs, φ, k, hkv, R, T_d, hT, hk, hget, hQ₀s, hK, hR,
                BC.SubtypeTF.DeadRightAlong.toEmpty_m503A hdr⟩⟩⟩
      cases hT'.unique hT₁
      have hP' : π_b.projs = P ++ .field k :: (R ++ .field k₁ :: S) := hP
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΑ₁, hgood⟩ :=
        fold_pass_relaxS_m435A hinv hcur hget hrr hpa hpin hP' hK hkv hR hK₁ hT₁ hdata hτval
          hαval hwP hre hΑ
      obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      /- under R10.3 with an alternative at `Ω`: the alternative, and stop -/
      by_cases hALT : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω ∧
          Env.PassAltFF_m503A D Δ (hideBase Γ γs) Ω
      · obtain ⟨Ω₂, hst₂, hlt, hrl, hff₂⟩ := fold_pass_altFF_m503A hinv hdvp hALT.1 hALT.2
        exact .inr ⟨Ω₂, hst₂.withFF_m503A fun _ => hff₂, fun _ => hff₂, hrl, hlt⟩
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hF₁ : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] (Ω.update π_b.pos out) := fun hff =>
        (hgood hns).toGood.ff hinv hcur (fun x' r hg' => by
          rw [hget] at hg'
          cases hg'
          exact ⟨hrr, hpa⟩) (Env.hctx_congr (fun a => by rw [hhid₁]) hanc₁) hff
          fun halt => hALT ⟨hff, halt⟩
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: S := by simp [hP]
      -- no lifetime of the next field type is bad
      have hrK : Read root (P ++ .field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up
        (hAr α₀ hA) hnp haα hfoldsK hupper hk₁
      rw [← hΘ₁] at hτok₁ hΑ₁
      rcases ih hstep₁.2.1 (by simpa only [Env.upConstraints_update] using hγ_up)
          hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁
          hT₁ hk₁ rfl hΑ₁ hτok₁ with
        ⟨Ω₂, hstep₂, hF₂, hrl₂, hmb₂, hrest⟩ | ⟨Ω₂, hstep₂, hF₂, hrl₂, hmb₂⟩
      · refine .inl ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun h => hF₂ (hF₁ h),
          fun h => hF₂ (hF₁ h), ?_, ?_, hrest⟩
        · rw [hrl₂, hrelax.rlTrueCount_eq]
        · rw [hmb₂, hmb₁]
      · refine .inr ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun h => hF₂ (hF₁ h),
          fun h => hF₂ (hF₁ h), ?_, ?_⟩
        · rw [hrl₂, hrelax.rlTrueCount_eq]
        · rw [← hmb₁]
          exact hmb₂

end BorrowCheck.LLBCA

end
