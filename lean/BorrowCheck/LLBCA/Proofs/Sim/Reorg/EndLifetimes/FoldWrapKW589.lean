module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResWrap518
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DescTrack457
public import BorrowCheck.BC.Proofs.BotPremises

/-!
# WRAP-K / WRAP-BOX in a fold field through live reservations, below the End exit (round m589A)

`reports/bc3-wA-m589.md`. Round m588A's `Env.foldWrapKCandW_m588A` (moved here unchanged from
`Reorg/FoldPassWrapK588.lean`, name kept) so that BOTH the fold pass and the End exit's loan-spine
chain walk through reservations (`Env.exitLiveWalk_chainAtLR_m527B`, `ExitLive.lean`) can use it: at
an (LS1) level — a node `N` judged by Subtype-Bot / Dead-Right above the nested unanchored fold `K`,
no mutable borrow on `N`'s `SLPathFP` continuation — the `⊥`-wrap of `K` (WRAP-K, index-free:
`BC.Forgettable.adtIndexFree_m464I`) or of the first box below `N` (WRAP-BOX) is an (R) candidate of
the field, unless `K` is a one-constructor existential-free struct reached below no box. Its proof
reads only ResWrap518 / ChainWrapK476 / ResDesc515.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **WRAP-K / WRAP-BOX in a fold field through live reservations** (round m588A; the fold-field
    twin of `Env.actWrapKCandW_m582A`): inside the field `k` (value `f`) of the unanchored fold
    read at `Q₀`, the node `N` at the loan-spine prefix `R₁` is judged by Subtype-Bot / Dead-Right
    (`t`, index `Α'`, `Write`-based rebuild), the nested unanchored fold `K` lies at the loan spine
    `R₂` below `N`, and no mutable borrow lies on `N`'s `SLPathFP` continuation along `R₂ ++ U`.
    Then the `⊥`-wrap of `K` (WRAP-K, `K`'s view forgettable at every index:
    `BC.Forgettable.adtIndexFree_m464I`) or of the first box below `N` (WRAP-BOX) is an (R)
    candidate of the field — unless `K` is a one-constructor existential-free struct reached below
    no box. A live reservation on the segment is impossible below no box (it is not forgettable
    outside an indirection: `BC.resLoan_not_forg_out_m515I`). -/
theorem Env.foldWrapKCandW_m588A {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R₁ R₂ U : PathElems} {k : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} {f N : Value} {T_d₀ : BC.TypeDecl} {t : BC.Ty}
    {Α' : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf : vs₀[k]? = some f) (hls₁ : f.LoanSpineAlong false R₁) (hrN : Read f R₁ N)
    (hls₂ : N.LoanSpineAlong false R₂)
    (hrX : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hT : D.HasTypeDecl T T_d)
    (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk' : k < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' f'', Write f R₁ N'' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k])
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
      Env.FoldWrapCandR_m230I D Δ Γ Ω root Q₀ T₀ n₀ αs₀ τs₀ ηs₀ none k f (R₁ ++ Rm) c₀ τ_b f') ∨
    (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] ∧
      ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK₀ := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem) hQ₀
  have hKspineN : (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs₀[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hls₁⟩
  have hnwfN := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs₀[k], by simp [Value.childAt, hkv], hrN⟩) hwfK₀ hKspineN
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  -- the node's forgettability at the descent's index and the leaf
  obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
      ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
    rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
    · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
    · exfalso
      rcases hsh with ⟨A, hA⟩ | ⟨β, τ'_p, τ'_c, hb | hb⟩
      · cases hA
      · cases hb
      · cases hb
    · exact ⟨hfB, fun N' _ hf' hc' =>
        BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩
  have hkv' : vs₀[k]? = some vs₀[k] := List.getElem?_eq_getElem hkv
  rcases Value.LoanSpineAlong.splitRes_m515I R₂ N hls₂ hnwfN.variantsGuarded_m638 with ⟨P₂, hsp⟩ |
    ⟨Rr, Rrest, Pr, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, rfl, hsr, hru, -⟩
  · /- no reservation on the segment: WRAP-K, WRAP-BOX, or the struct -/
    rcases hsp.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, hRb, -, hnd, hsb, hrb, hdk⟩
    · by_cases hst : T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []
      · exact .inr ⟨hst.1, hst.2, P₂, hsp, hnd⟩
      · obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsp hrX
          hnd
          (fun hwC Α'' hfC Α => by
            rw [Value.toBC_adt_folded_m460A] at hwC hfC ⊢
            exact BC.Forgettable.adtIndexFree_m464I hD hT hst hwC hfC Α)
          hT₀ hk' hfN hJ hreb
        exact .inl ⟨R₂, [], _, _, f', by simp, hcand⟩
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hfC Α => by
            simp only [Value.toBC] at hwC hfC ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hfC Α)
          hT₀ hk' hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr', _, _, f', hRb, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc, by rw [hRb]; simp,
          hsb, hrb⟩ hno
  · /- a live reservation on the segment: a box lies above it (WRAP-BOX) -/
    rcases hsr.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, rfl, -, hnd, hsb, hrb, hdk⟩
    · exfalso
      obtain ⟨Α'', hfu⟩ := (hsr.read_toBC hru).forgettableND_m476A hD hnd hwN hfN
      have hwu := (hsr.read_toBC hru).wellFormed hwN
      rw [Value.toBC_resLoanTrue_m515I] at hfu hwu
      obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hrK₀ hkv'
        (Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsr.loanSpine) (hrN.append hru)
      exact BC.resLoan_not_forg_out_m515I hD hwu (BC.LftLive.not_dead_m518B hb') hfu
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨f', hcand⟩ := Env.wrapIdxCoreW_m518B hwf hhw hget hQ₀ hrK₀ hkv' hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hfC Α => by
            simp only [Value.toBC] at hwC hfC ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hfC Α)
          hT₀ hk' hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr' ++ .loan :: Rrest, _, _, f', by simp, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ .loan :: Rrest ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc,
          by simp, hsb, hrb⟩ hno

end BorrowCheck.LLBCA

end
