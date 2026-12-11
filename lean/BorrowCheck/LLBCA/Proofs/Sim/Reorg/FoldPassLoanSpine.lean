module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLoanSpineCore250
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF529d

/-!
# #15 (b′-deep), the loan-spine case: the invisible fold reached through loans (proof layer)

`reports/bc3-w2-kc2.md` Checkpoint 5, `reports/bc3-w2-r3.md`. As `FoldPassInvisible.lean`, but the
path `R` from the field of the BC-visible folded value `K₀` to the invisible folded value `K`
crosses, besides structural heads, fake mutable loans and shared loans (visible or hidden).

* **BC side.** `BC.Ty.LoanAtFP` (a path through structural heads and mutable / shared loans),
  `BC.Ty.LoanReplaceFP` (the replacement along it), and `BC.LoanCongrFP` (a trans-free subtyping
  decomposed by congruences along such a path, down to the leaf `u ≤ t` at the tracked index).
  `BC.SubtypeTF.loanPath_inv_FP`: a trans-free subtyping whose source and target both follow the
  path decomposes by congruences, or at some loan node of the path the congruence premises
  (Subtype-MutableLoan / Subtype-SharedLoan) fail (`BC.LoanOneSidedFP`: the node is related only
  by a one-sided rule, Subtype-SharedLoan-Subsumed, `*-Dead-Left`, `*-Right`, `*-RightForget`).
* **LLBCα side.** `Value.SLPathFP v R R'`: `R` crosses structural heads, fake mutable loans and
  shared loans of `v`, and `R'` is the corresponding path of `v.toBC` (a hidden shared loan is
  transparent). Reads and writes along `R` are reads and replacements of `v.toBC` along `R'`, and
  the index `Value.alphaAt` along `R` stays `NormIdxOK` when every visible shared loan crossed is.
* **The steps.** `fold_pass_relax_level`: one P-RELAX of `K`'s header (any enclosing fold);
  `Env.FoldChainFP` / `Env.FoldPassInvisibleFoldDeep`: the chain of invisible folds below a
  BC-visible fold, consumed by `fold_pass_chain` (`FoldPassRun.lean`);
  `Env.foldPass_fieldType_not_normBad`: no lifetime of a fold's field type is bad.

Proof-only; no rule or invariant changed.

Round m250A: the BC side and `Value.SLPathFP` with its read / write lemmas moved, unchanged, to
`Reorg/FoldLoanSpineCore250.lean` (below the End exit's walk); this file keeps
`BC.NormBad.mono_foldPassL`, `Value.SLPathFP.alphaAt_normIdxOK` and the steps.
-/

@[expose] public section


namespace BorrowCheck.LLBCA

/-- A `NormBad` lifetime keeps being bad above. -/
theorem _root_.BorrowCheck.BC.NormBad.mono_foldPassL {Θ₀ : BC.LftCtx} {a : Lifetime}
    {α β : Option Lifetime} (h : BC.NormBad Θ₀ a α) (hle : BC.LftLe Θ₀ α β) :
    BC.NormBad Θ₀ a β := by
  obtain ⟨γ, hγ, hγa, hγα⟩ := h
  exact ⟨γ, hγ, hγa, .trans hγα hle⟩

namespace Value.SLPathFP

/-- **`NormIdxOK` along the path**: the index grows only at the visible shared loans (the shared
    loans of the BC view along `P'`), and shrinks at the borrows; so it stays safe when each of
    those loans' lifetimes is not `NormBad`. -/
theorem alphaAt_normIdxOK {Θ₀ : BC.LftCtx} {a : Lifetime} {v : Value} {P : PathElems}
    {P' : BC.PathElems} (h : v.SLPathFP P P') :
    (∀ (P₁ P₂ : BC.PathElems) (α : Option Lifetime) (σ₂ : BC.Ty), P' = P₁ ++ .loan :: P₂ →
      BC.Ty.LoanAtFP v.toBC P₁ (.shrLoan α σ₂) → ¬ BC.NormBad Θ₀ a α) →
    ∀ {Α : BC.LftSet}, BC.NormIdxOK Θ₀ a Α → BC.NormIdxOK Θ₀ a (Value.alphaAt Θ₀ Α v P) := by
  induction h with
  | @nil v =>
      intro _ Α hA
      cases v with
      | _ => simpa only [Value.alphaAt] using hA
  | box _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.deref :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .box hr
  | mutBorrow _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.deref :: P₁) P₂ α σ₂ (by simp [hP]) ?_)
        (hA.filterLe (BC.CtxBelow.refl Θ₀) _)
      simp only [Value.toBC]
      exact .mutBorrow hr
  | @tuple vs i v P P' hget _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, hget]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field i :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) hr
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, hget]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field i :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) hr
  | @variants T n τs vs V i v P P' hn hget _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, hget]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field n :: .field i :: P₁) P₂ α σ₂ (by simp [hP]) ?_)
        hA
      simp only [Value.toBC]
      exact .variants (BC.Variants.lookup_set_self hn) (by rw [List.getElem?_map, hget]; rfl) hr
  | fakeMutLoan _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.loan :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .mutLoan hr
  | @shrLoanVis ℓ α v P P' _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, if_true]
      have hα : ¬ BC.NormBad Θ₀ a α :=
        hs [] P' α v.toBC (by simp) (by simp only [Value.toBC]; exact .nil)
      refine ih (fun P₁ P₂ α' σ₂ hP hr => hs (.loan :: P₁) P₂ α' σ₂ (by simp [hP]) ?_)
        (hA.insert hα)
      simp only [Value.toBC]
      exact .shrLoan hr
  | shrLoanHid _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, Bool.false_eq_true, if_false]
      exact ih (fun P₁ P₂ α σ₂ hP hr => hs P₁ P₂ α σ₂ hP (by simpa only [Value.toBC] using hr)) hA
  | iteT _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field 0 :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC, if_true]
      exact .ite0 hr
  | iteF _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field 1 :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC, Bool.false_eq_true, if_false]
      exact .ite1 hr

end Value.SLPathFP

/-! ### The invisible folds through loans -/

/-- **One level of P-RELAX below a folded value, through loans** (the recursion step of #15
    (b′-deep)): in a current-frame binding, a folded value `K₀` (any visibility) read at `P`, an
    unanchored folded value `K` read in its field `k₀` along `R` (`Value.SLPathFP`), `K₀`'s
    declared field type following `R'` to the instance `K'` of `K`'s ADT, congruently, `K`'s ADT
    not a single-constructor existential-free structure: P-RELAX of `K`'s header to `K'` is a step
    keeping the pass's borrow (read, pin path, pinnability) and the index along the path, and the
    index at `K'` stays safe when `K₀`'s is and no lifetime of `K₀`'s field type is bad. -/
theorem fold_pass_relax_level_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {R' : BC.PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].SLPathFP R R')
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d₀ : BC.TypeDecl} (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length) {Α' : BC.LftSet}
    (hcg : BC.LoanCongrFP D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
      vs₀[k₀].toBC (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC
      (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC Α')
    (hcov : (∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])) ∨
      BC.AlphaRetarget (Env.hctx Γ₀ Ω) Α'
        (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R))
    (hτok : ∀ y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) ∧
      ((∀ T_d, D.HasTypeDecl T T_d → T_d.NonStruct_m529B) →
        Env.RelaxStepGood_m529B D Δ Γ₀ π_b Ω (Ω.update π_b.pos out)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (P ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  obtain ⟨T_d, hT, -, -, -, hn, -, hηs, -, -, -, -, hτwf⟩ := id hwfK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hst' := hcg.tgt
  have hsub := hcg.leaf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hsub
  have hdata : Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs := by
    rcases BC.SubtypeTF.relaxData_foldPass hT hτwf hsub with
      ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, hlen, hlenτ, hcτ, hτ'wf, hfs⟩
    · exact .inl ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩
    · rcases hcov with hns | hAR
      · exact absurd ⟨hone, hex⟩ (hns T_d hT)
      · replace hηs := hηs rfl
        have hn0 : n = 0 := by omega
        subst hn0
        have hηs0 : ηs = [] := List.eq_nil_of_length_eq_zero (by rw [hηs.1, hex]; rfl)
        subst hηs0
        exact .inr ⟨hlen, hlenτ, hcτ, hτ'wf, (hsub.retarget_alpha hAR).toSubtype,
          fun k hk => by
            have he := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
            have he' := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs' τs' 0
            simp only [List.replicate_zero] at he he'
            simp only [List.map_nil, he, he']
            exact ((hfs k (he ▸ hk)).retarget_alpha hAR).toSubtype⟩
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hal₀ : Value.AllValidLifetimes Γh (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) :=
    hwf.allLive_read_hctx (.base (π := ⟨π_b.pos, P⟩) hl hK₀)
  obtain ⟨hαs₀, hτs₀, -, -, -⟩ := hal₀
  have hηs₀ : ∀ γ ∈ ηs₀.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π_b.pos, P⟩) hl hK₀).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n₀
    (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk₀')
  have hK'v := hst'.allValid hτf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hK'v
  obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
  have hlive' : ∀ a ∈ αs', BC.LftValid Γh a := by
    intro a' ha'
    exact BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
  have hcwfK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R) := by
    have h := hwfK
    rw [Value.alphaAt_append hK₀] at h
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using h
  have hreK : ∀ T_d', D.HasTypeDecl T₀ T_d' →
      ∀ (hk' : k₀ < (T_d'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Γh.killOpt none) (Value.alphaAt Γh ∅ root P) f₀'.toBC
          (T_d'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    intro T_d' hT' hk'
    cases hT'.unique hT₀
    have hrep := hR.write_toBC hK hwP
    rw [hkill]
    exact (hcg.replace hrep (.refl rfl)).toSubtype
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR.loanSpine, hK, hwP, hT, hdata, hlive', hτ'v,
      fun h => absurd h (Nat.not_le.mpr hcur), hcwfK, hreK, rfl⟩
  /- round m529B: the data of a carried P-RELAX (`Env.RelaxStepGood_m529B`) -/
  have hgood : (∀ T_d, D.HasTypeDecl T T_d → T_d.NonStruct_m529B) →
      Env.RelaxStepGood_m529B D Δ Γ₀ π_b Ω (Ω.update π_b.pos out) := fun hns =>
    ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, .field k :: Q, R', T,
      n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hR, hP, hK, hwP, hT,
      hns T_d hT, hdata, hcwfK, hreK, rfl⟩
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hidx : Value.alphaAt Γh ∅ out (P ++ .field k₀ :: R) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    rw [Value.alphaAt_write_self hwP]
    have hnp' : ¬ (P ++ .field k₀ :: R) <+: P := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
  have hsl : ∀ (P₁ P₂ : BC.PathElems) (α' : Option Lifetime) (σ₂ : BC.Ty),
      R' = P₁ ++ .loan :: P₂ → BC.Ty.LoanAtFP vs₀[k₀].toBC P₁ (.shrLoan α' σ₂) →
      ¬ BC.NormBad Γh a α' := by
    intro P₁ P₂ α' σ₂ hR' hr hbad
    obtain ⟨β, τ₂, hle, ht⟩ := hcg.shrLoan_upper P₁ P₂ α' σ₂ hR' hr
    have hbβ := hbad.mono_foldPassL hle
    cases β with
    | none => exact BC.NormBad.not_none hbβ
    | some y =>
        refine hτok y (ht.lifetimes_subset ?_) hbβ
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ BC.mem_freeLifetimes_some
  refine ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx, ?_, hgood⟩
  rw [hidx]
  exact hR.alphaAt_normIdxOK hsl hΑ

/-- **One level of P-RELAX** (`fold_pass_relax_level_of`), the decomposition derived from the
    field typing and the round-trip shapes excluded. -/
theorem fold_pass_relax_level {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {R' : BC.PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].SLPathFP R R')
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hns : ∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    {T_d₀ : BC.TypeDecl} (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hst' : BC.Ty.LoanAtFP (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R'
      (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
    (hnos : ¬ BC.LoanOneSidedFP D Δ.toBC (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀].toBC
      (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R')
    (hτok : ∀ y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) ∧
      Env.RelaxStepGood_m529B D Δ Γ₀ π_b Ω (Ω.update π_b.pos out) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmemΩ) hspK₀
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨hwff, hfield⟩ := hwfK₀.foldedField hk₀
  obtain ⟨-, hty⟩ := hfield T_d₀ hT₀ hk₀'
  have hwfσ : vs₀[k₀].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have htf := hty.toTransFree hD hwfσ
  rw [hkill] at htf
  rcases BC.SubtypeTF.loanPath_inv_FP hD (hR.read_toBC hK) hwfσ htf hst' with ⟨Α', hcg⟩ | h
  · obtain ⟨out, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fold_pass_relax_level_of hinv hcur hget hrr
      hpa hpin hP hK₀ hk₀ hR hK hT₀ hk₀' hcg (.inl hns) hτok hΑ
    exact ⟨out, h1, h2, h3, h4, h5, h6, h7, h8, h9 hns⟩
  · exact absurd h hnos

/-- Proof-only: **the chain of invisible folds below a folded value's field** (#15 (b′-deep)):
    `FoldChainFP Θ Α f τ rest` — `f` is a field typed against `τ` at the index `Α`, and `rest`
    reaches the pass's borrow: either structurally, `τ` having a mutable borrow there (`leaf`), or
    through a path `R` (`Value.SLPathFP`) to an unanchored folded value `K` whose header `τ`
    instantiates to `K'` at `R'`, congruently (`¬ BC.LoanOneSidedFP`), `K`'s ADT not a
    single-constructor existential-free structure, and the chain continues in `K`'s field `k`,
    typed against `K'`'s field type (`step`); or, at the last fold, any ADT with the borrow
    reached structurally in its field (`stepRT`). -/
inductive Env.FoldChainFP (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) :
    BC.LftSet → Value → BC.Ty → PathElems → Prop
  | leaf {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {Q : PathElems} {β : Option Lifetime}
      {τ'_p τ'_c : BC.Ty} :
      f.StructAlong Q → BC.Ty.StructAt τ (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c) →
      Env.FoldChainFP D Δ Θ Α f τ Q
  | step {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      (∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])) →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          Env.FoldChainFP D Δ Θ (Value.alphaAt Θ Α f R) f'
            (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] Q) →
      Env.FoldChainFP D Δ Θ Α f τ (R ++ .field k :: Q)
  /-- The last fold of the chain, any ADT (structure round trip included, #15 (b′-loan-rt)),
      with the pass's borrow reached structurally in its field: P-RETYPE
      (`fold_pass_retype_level`) then NORM. -/
  | stepRT {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' → f'.StructAlong Q →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
            BC.Ty.StructAt (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] (PathElems.toBCS Q)
              (.mutBorrow β τ'_p τ'_c)) →
      Env.FoldChainFP D Δ Θ Α f τ (R ++ .field k :: Q)
  /-- A round-trip fold at an **intermediate** level of the chain (census C1 (b′-loan-rt), round
      m6): P-RETYPE (`fold_pass_retype_level`, any ADT) then the rest of the chain, at the index
      the raise produces; the raise is not known when the chain is stated, so the rest of the chain
      is asked at every index. -/
  | stepRTMid {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length) (Α'' : BC.LftSet),
          Env.FoldChainFP D Δ Θ Α'' f' (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] Q) →
      Env.FoldChainFP D Δ Θ Α f τ (R ++ .field k :: Q)

/-- Proof-only: **the shape of #15 (b′-deep)** (current frame, binding not written by the Fold):
    the pass's borrow lies in the field `k₀` of a BC-visible folded value `K₀`, along a chain of
    invisible folds (`Env.FoldChainFP`, any depth). -/
def Env.FoldPassInvisibleFoldDeep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (π : BC.Path) (x : String) (root : Value) (π_b : Path) : Prop :=
  π_b.pos < Ω.curFrame.bindings.length ∧ (∀ τ₀, Ω.toBC.bindings[π.pos]? ≠ some (x, τ₀)) ∧
  ∃ (Q₀ rest : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value),
    π_b.projs = Q₀ ++ .field k₀ :: rest ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧
    ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        Env.FoldChainFP D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀
          (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] rest

end BorrowCheck.LLBCA

end
