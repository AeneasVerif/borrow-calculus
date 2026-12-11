module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ChainWrapK476
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNUnfold468
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFF487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

/-!
# The R10.3 bridge for NUNFOLD (m482I, ported in round m487A)

`reports/bc3-wI-m482.md` cp. 2 (kernel-checked there in scratch, ported unchanged): the index facts
of a loan-spine path (`Value.SLPathFP.alphaAtV_le_alphaAt_m482I`,
`BC.AlphaRetarget.filterLe_mono_m482I`) and the class-B bridge: under R10.3's node fact NUNFOLD's
node relation holds at every index (`Value.unfold_toBC_sub_ff_m482I`), so its parent re-checks
along any loan-spine segment (`Env.nunfoldRecheckFF_m482I`) and the exit cascade's kind 10 fires
from R10.3 alone (`Env.nestedUnfoldLSF_m482I`). Round m487A adds the re-check at `∅` and the
preservation of R10.3 by that step (`Env.nestedUnfoldLSF_ff_m487A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

/-- **`Ιb ⊑ Ιv`** along a loan-spine path: every member of the BC congruence index (views) is below
    a member of the LLBCα index (initial lifetimes), when every crossed view is below its initial
    lifetime (well-formedness) and the start indices are so related. -/
theorem Value.SLPathFP.alphaAtV_le_alphaAt_m482I {Γ : BC.LftCtx} {c : Value} {R : PathElems}
    {R' : BC.PathElems} (h : c.SLPathFP R R') :
    ∀ {Α Α' : BC.LftSet},
      (∀ R₁ R₂ ℓ α₀ α τ_p_0 τ_p w, R = R₁ ++ .deref :: R₂ →
        Read c R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftLe Γ α (some α₀)) →
      (∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) →
      ∀ β ∈ Value.alphaAtV_m476A Γ Α c R, ∃ γ ∈ Value.alphaAt Γ Α' c R, BC.LftLe Γ β γ := by
  induction h with
  | nil =>
      intro Α Α' _ hA
      simpa only [Value.alphaAtV_m476A, Value.alphaAt] using hA
  | @box v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.deref :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' _ ih =>
      intro Α Α' hv hA
      have hα := hv [] P ℓ α₀ α τ_p_0 τ_p v rfl (.base rfl rfl)
      simp only [Value.alphaAtV_m476A, Value.alphaAt]
      refine ih (fun R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w hR hr =>
        hv (.deref :: R₁) R₂ ℓ' α₀' α' τ_p_0' τ_p' w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) fun β hβ => ⟨β, ?_, .reflOld rfl⟩
      obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
      obtain ⟨γ', hγ', hγγ'⟩ := hA γ hγ
      exact BC.LftSet.mem_filterLe.mpr ⟨hl, .trans hle hα, γ', hγ', .trans hβγ hγγ'⟩
  | @tuple vs i v P P' hget _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt, hget]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.field i :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩)) hA
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt, hget]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.field i :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩)) hA
  | @variants T n τs vs V i v P P' _ hget _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt, hget]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.field i :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩)) hA
  | @fakeMutLoan α v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.loan :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @shrLoanVis ℓ α v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt, if_true]
      refine ih (fun R₁ R₂ ℓ' α₀ α' τ_p_0 τ_p w hR hr =>
        hv (.loan :: R₁) R₂ ℓ' α₀ α' τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) fun β hβ => ?_
      rcases Finset.mem_insert.mp hβ with rfl | hβ
      · exact ⟨β, Finset.mem_insert_self _ _, .reflOld rfl⟩
      · obtain ⟨γ, hγ, hle⟩ := hA β hβ
        exact ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩
  | @shrLoanHid ℓ α v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt, Bool.false_eq_true, if_false]
      exact ih (fun R₁ R₂ ℓ' α₀ α' τ_p_0 τ_p w hR hr =>
        hv (.loan :: R₁) R₂ ℓ' α₀ α' τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @iteT s v τ_i_0 τ P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.ifThenElse :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @iteF s v τ_i_0 τ P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.alphaAtV_m476A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.ifThenElse :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA

/-- **Class A survives a mutable borrow**: if the descent's index retargets to the value index
    above the borrow, it does below it (the descent filters by the view `α`, the value by the
    initial `α₀ ≥ α`). The only class-A obstruction is therefore a target-side shared-loan region. -/
theorem BC.AlphaRetarget.filterLe_mono_m482I {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {α : Option Lifetime} {α₀ : Lifetime} (h : BC.AlphaRetarget Γ Α Α')
    (hα : BC.LftLe Γ α (some α₀)) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ α Α) (BC.LftSet.filterLe Γ (some α₀) Α') := by
  intro β hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | ⟨γ', hγ', hγγ'⟩
  · exact ((hl.of_le hβγ).not_dead hd).elim
  · exact .inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hl, .trans hle hα, γ', hγ', .trans hβγ hγγ'⟩,
      .reflOld rfl⟩

/-! ## The bridge for class B: R10.3 (fold fields typed at `∅`) -/

/-- **NUNFOLD's node relation at EVERY index** from the R10.3 node fact (fields typed at `∅`):
    Subtype-Cons-Adt at `∅`, then retargeted (the empty index retargets to anything). Only the
    fold's shape is read off its well-formedness (at any index). -/
theorem Value.unfold_toBC_sub_ff_m482I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α₂ : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hwf : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).WellFormed D Δ Γ Α₂ ad)
    (hff : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ Γ)
    (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC Γ Α (Value.adt T n true none τs vs [] none false).toBC
      (Value.adt T n false (some (αs, θ)) τs vs [] none φ).toBC := by
  obtain ⟨T_d', hT', -, hhdr, hτl, hn, -, -, hlen, -, -, -, -⟩ := hwf
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some, List.map_nil]
    at hlen
  obtain ⟨hαlen, -, -, -⟩ := hhdr αs θ rfl
  have heq := BC.TypeDecl.fieldTypes_of_ctorExists_nil hex αs τs []
  simp only [Value.toBC]
  refine BC.SubtypeM.consAdtOld (αs' := αs) (τf := T_d.fieldTypesExists n αs τs []) rfl
    (by rw [coeLft_eq_map]) hT hαlen rfl (fun _ _ => BC.Compat.reflOld rfl) hn heq.symm
    (by simpa only [List.length_map] using hlen) ?_ hτl hex
  intro k hk
  have hk' : k < vs.length := by simpa only [List.length_map] using hk
  simp only [List.getElem_map]
  have h := hff T n αs θ τs vs [] none φ T_d rfl hT k hk' (by simpa using (hlen ▸ hk'))
  have h' : BC.Subtype D Δ.toBC Γ ∅ vs[k].toBC (T_d.fieldTypesExists n αs τs [])[k] := by
    simpa only [HasType, BC.LftCtx.killOpt, List.map_nil] using h
  exact BC.Subtype.retarget_alpha h' fun β hβ => absurd hβ (Finset.notMem_empty β)

/-- **NUNFOLD's parent re-check along ANY loan-spine segment** (mutable borrows included), from the
    R10.3 node fact: `Env.nunfoldRecheckV_m476A` with "`K` well formed at `alphaAtV`" replaced by
    "`K`'s fields typed at `∅`". Gap (ii) does not arise. -/
theorem Env.nunfoldRecheckFF_m482I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α₀ Α₂ : BC.LftSet} {ad ad' : Bool} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {k₀ : Nat} (hD : D.WellFormed) (hk₀ : k₀ < vs₀.length)
    (hwfK₀ : (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).WellFormed D Δ Γh Α₀ ad)
    {R : PathElems} {R' : BC.PathElems} (hR : vs₀[k₀].SLPathFP R R') {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hwfN : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).WellFormed D Δ Γh Α₂ ad')
    (hff : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ Γh)
    {f₀' : Value} (hwP : Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f₀') :
    ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC Γh Α₀ f₀'.toBC (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
  intro T_d₀ hT₀ hk'
  obtain ⟨hwfk, hfield⟩ := hwfK₀.foldedField hk₀
  have hnode := Value.unfold_toBC_sub_ff_m482I hT hex hwfN hff
    (Value.alphaAtV_m476A Γh Α₀ vs₀[k₀] R)
  have hcong := hR.toBC_subV_m476A (D := D) (Δ := Δ.toBC) (Γ := Γh) (Α := Α₀)
    (hwfk.weak hD).toBCWF hrN hwP hnode
  obtain ⟨-, hty⟩ := hfield T_d₀ hT₀ hk'
  have hty' : BC.Subtype D Δ.toBC Γh Α₀ vs₀[k₀].toBC
      (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    simpa only [HasType, BC.LftCtx.killOpt] using hty
  exact .trans hcong hty'

/-- **NUNFOLD (exit cascade kind 10) along ANY loan spine from the R10.3 carry**: the twin of
    `Env.nestedUnfoldLSV_m476A` whose only index premise (`K` well formed at `alphaAtV`) is replaced
    by the binding's `Value.FoldedFieldsAtEmpty`. -/
theorem Env.nestedUnfoldLSF_m482I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R : PathElems} {R' : BC.PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k₀ :: R⟩)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].SLPathFP R R')
    (hffe : root.FoldedFieldsAtEmpty D Δ (Env.hctx Γ Ω))
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    ∃ f₀' out, Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f₀' ∧
      Write root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) out ∧
      Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.NestedUnfoldStep_m468A D Δ Γ i Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hrAll : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrN)
  have hff := hffe.read hrAll |>.root
  have hwfN := Value.WellFormed.read_at_spine hrN (hwfK₀.foldedField hk₀).1
    (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
  obtain ⟨f₀', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hre := Env.nunfoldRecheckFF_m482I hwf.declsWf hk₀ hwfK₀ hR hT hex hrN hwfN hff hwP
  refine ⟨f₀', out, hwP, hwK,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK,
    x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, (αs, θ), τs, vs,
    φ, T_d, f₀', hget, hQ₀, hrK, hwK, hwfK₀, hR.loanSpine, hrN, hwP, hT, hex, ?_, ?_, hcur, hcf,
    rfl⟩
  · exact fun h => absurd hcur (Nat.not_lt.mpr h)
  · intro T_d' hT' hk'
    simpa only [BC.LftCtx.killOpt] using hre T_d' hT' hk'


/-- **NUNFOLD (exit cascade kind 10) from R10.3, keeping R10.3** (round m487A): the step of
    `Env.nestedUnfoldLSF_m482I` from the environment's R10.3, and R10.3 after it — the unfolded
    node keeps its fields (`Value.FFAR.unfoldNode_m487A`) and the parent `K₀` re-checks at `∅`
    (`Value.unfold_toBC_sub_ff_m482I` at the BC congruence index of the segment from `∅`, lifted by
    `Value.SLPathFP.toBC_subV_m476A`, composed with `K₀`'s own field typing at `∅`). -/
theorem Env.nestedUnfoldLSF_ff_m487A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R : PathElems} {R' : BC.PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k₀ :: R⟩)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].SLPathFP R R')
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    ∃ f₀' out, Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f₀' ∧
      Write root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) out ∧
      Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.NestedUnfoldStep_m468A D Δ Γ i Ω (Ω.update i out) ∧
      (Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
        Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out)) := by
  have hroot := hff.root_m487A hget
  have hffe : root.FoldedFieldsAtEmpty D Δ (Env.hctx Γ Ω) :=
    Value.foldedFieldsAtEmpty_iff_ffar.mpr hroot
  obtain ⟨f₀', out, hwP, hwK, hwA, hstep⟩ := Env.nestedUnfoldLSF_m482I hwf hk₀ hget hcur hcf hQ₀
    hrK hR hffe hrN hT hex
  refine ⟨f₀', out, hwP, hwK, hwA, hstep, fun hW => ?_⟩
  have hK₀ := hroot.read hrK
  have hvk : vs₀[k₀].FFAR D Δ (Env.hctx Γ Ω) := hK₀.2.get k₀ hk₀
  have hf' : f₀'.FFAR D Δ (Env.hctx Γ Ω) :=
    hvk.write_spine hR.loanSpine hwP (hvk.read hrN).unfoldNode_m487A
  refine hff.foldField_m487A hget hrK hwK hk₀ hf' (fun T_d₀ hT₀ hk' => ?_) hW
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfN := Value.WellFormed.read_at_spine hrN (hwfK₀.foldedField hk₀).1
    (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
  have hrAll : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrN)
  have hffN := (hffe.read hrAll).root
  have hnode := Value.unfold_toBC_sub_ff_m482I hT hex hwfN hffN
    (Value.alphaAtV_m476A (Env.hctx Γ Ω) ∅ vs₀[k₀] R)
  have hcong := hR.toBC_subV_m476A (D := D) (Δ := Δ.toBC) (Γ := Env.hctx Γ Ω) (Α := ∅)
    (((hwfK₀.foldedField hk₀).1.weak hwf.declsWf).toBCWF) hrN hwP hnode
  have hty := (Value.FFAR_iff_children.mp hK₀).1 αs₀ θ₀ T_d₀ rfl rfl hT₀ k₀ hk₀ hk'
  have hty' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ vs₀[k₀].toBC
      (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    simpa only [HasType, BC.LftCtx.killOpt] using hty
  simpa only [BC.LftCtx.killOpt] using BC.Subtype.trans hcong hty'

end BorrowCheck.LLBCA

end
