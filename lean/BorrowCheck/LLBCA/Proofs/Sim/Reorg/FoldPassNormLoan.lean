module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassLoanSpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight

/-!
# NORM of the fold pass below a loan spine, at the folded value's own index (#15 (d1), (c))

`reports/bc3-w2-r16.md` part 2. `Value.normReadyAlong_of_normOK` (`FoldPassNorm.lean`) re-checks
the field of a folded value `K` after the pass's NORM of `M = MB(ℓ, α₀, some a, …)` when the path
from the field to `M` is structural. Here the path crosses fake mutable loans and shared loans too
(`Value.SLPathFP`), and the field type follows the BC path through mutable and shared loan types
(`BC.Ty.LoanAtFP`). When the field typing decomposes by congruences along that path
(`BC.SubtypeTF.loanPath_inv_FP`, no `BC.LoanOneSidedFP` node), the leaf `M ≤ &β mut …` is re-checked
at the reached index as in the structural case (the index only grows by the field type's shared-loan
lifetimes and shrinks at borrows, `BC.LoanCongrFP.normIdxOK`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m5): **a Dead-Right leaf below a loan path**. The trans-free `σ ≤ τ`
    decomposes by congruences along the loan path `Q'` (`LoanCongrFP`) to the leaf
    `&a mut (τ_p | c) ≤ &β mut (τ'_p | τ'_c)` at the reached index `Α'`, related only by
    Subtype-MutableBorrow-Dead-Right (`OnlyDeadRight`); with the rebuild of `σ ≤ τ` for any
    replacement of the leaf typed at the target leaf. -/
def SubtypeTF.LoanLeafDR_fnl (D : DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q' : PathElems) (a : Lifetime) (τ_p c : Ty) : Prop :=
  ∃ (Α' : LftSet) (β : Option Lifetime) (τ'_p τ'_c : Ty),
    Ty.LoanAtFP τ Q' (.mutBorrow β τ'_p τ'_c) ∧
    SubtypeTF.OnlyDeadRight D Δ Θ Α' (some a) β τ_p c τ'_p τ'_c ∧
    SubtypeTF D Δ Θ Α' (.mutBorrow (some a : Option Lifetime) τ_p c) (.mutBorrow β τ'_p τ'_c) ∧
    ∀ w σ', Ty.LoanReplaceFP σ Q' (.mutBorrow (some a : Option Lifetime) τ_p c) w σ' →
      SubtypeTF D Δ Θ Α' w (.mutBorrow β τ'_p τ'_c) → SubtypeTF D Δ Θ Α σ' τ

/-- **The index reached by a congruent decomposition stays safe** when the index is safe and the
    target's shared-loan lifetimes crossed are not `NormBad`. -/
theorem LoanCongrFP.normIdxOK {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ Θ : LftCtx} {a : Lifetime}
    (hΘ : CtxBelow Θ₀ Θ) {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Θ Α σ τ P u t Α') :
    (∀ (P₁ P₂ : PathElems) (β : Option Lifetime) (t₂ : Ty), P = P₁ ++ .loan :: P₂ →
      Ty.LoanAtFP τ P₁ (.shrLoan β t₂) → ¬ NormBad Θ₀ a β) →
    NormIdxOK Θ₀ a Α → NormIdxOK Θ₀ a Α' := by
  induction h with
  | nil _ => exact fun _ hA => hA
  | box _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.deref :: P₁) P₂ β t₂ (by simp [hP]) (.box hr)) hA
  | mutBorrow _ _ _ _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.deref :: P₁) P₂ β t₂ (by simp [hP]) (.mutBorrow hr))
        (hA.filterLe hΘ _)
  | tuple _ hget' _ _ _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.field _ :: P₁) P₂ β t₂ (by simp [hP])
        (.tuple hget' hr)) hA
  | cons _ hget' _ _ _ _ _ _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.field _ :: P₁) P₂ β t₂ (by simp [hP])
        (.cons hget' hr)) hA
  | mutLoan _ _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.loan :: P₁) P₂ β t₂ (by simp [hP]) (.mutLoan hr)) hA
  | ite0 _ _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.field 0 :: P₁) P₂ β t₂ (by simp [hP]) (.ite0 hr)) hA
  | ite1 _ _ ih =>
      intro hs hA
      exact ih (fun P₁ P₂ β t₂ hP hr => hs (.field 1 :: P₁) P₂ β t₂ (by simp [hP]) (.ite1 hr)) hA
  | @shrLoan _ _ _ β _ _ _ _ P _ _ ih =>
      intro hs hA
      refine ih (fun P₁ P₂ β' t₂ hP hr => hs (.loan :: P₁) P₂ β' t₂ (by simp [hP]) (.shrLoan hr))
        (hA.insert (hs [] P β _ rfl .nil))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The nodes strictly above the end of a `Value.SLPathFP` path have no hard initial lifetime
    (structural heads, fake mutable loans, shared loans). -/
theorem Value.SLPathFP.hardInit_strict {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathFP P P') :
    ∀ (P₁ S : PathElems) {x : Value}, P = P₁ ++ S → S ≠ [] → Read v P₁ x → x.hardInitLfts = ∅ := by
  induction h with
  | nil =>
      intro P₁ S x hP hS _
      exact absurd (List.append_eq_nil_iff.mp hP.symm).2 hS
  | box _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | mutBorrow _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | tuple hget _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact ih P₁ S hP hS hrc
  | adt hget _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact ih P₁ S hP hS hrc
  | fakeMutLoan _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | shrLoanVis _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | shrLoanHid _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | iteT _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | iteF _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc

/-- **NORM below a loan spine at a safe target region, at the folded value's own index** (#15
    (d1)/(c), the congruent case): as `Value.normReadyAlong_of_normOK`, the path from the field
    crossing fake mutable loans, shared loans and if-then-else nodes (`Value.SLPathFP`), the field type followed through
    loan types, and the field typing decomposing by congruences along the path (`hcg`) — or
    (round m5) the leaf is related to the field type's borrow only by
    Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.LoanLeafDR_fnl`), where NORM is not a re-check
    (CEX-N, `reports/bc3-atk-fnorm.md`) and the pass uses DEAD-RIGHT-F
    (`Env.FoldDeadRightStep.of_loanLeaf`). -/
theorem Value.normReadyAlong_of_normOK_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {root : Value} {P Q₀ Q : PathElems} {Q' : BC.PathElems} {k : Nat}
    {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {H : Lifetime → Prop} (hsQ : f.SLPathFP Q Q')
    (hΑ : BC.NormIdxOK Γh a (Value.alphaAt Γh ∅ root Q₀))
    (hreg : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
          BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
            (.mutBorrow β τ'_p τ'_c) ∧ ∀ x, β = some x → ¬ BC.NormBad Γh a (some x)) ∧
        (∀ (P₁ P₂ : BC.PathElems) (β : Option Lifetime) (t₂ : BC.Ty),
          Q' = P₁ ++ .loan :: P₂ →
          BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ (.shrLoan β t₂) →
          ¬ BC.NormBad Γh a β) ∧
        ¬ BC.LoanOneSidedFP D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q₀) f.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q') :
    root.NormReadyAlong D Δ Γh H P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      ∃ T_d, D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.SubtypeTF.LoanLeafDR_fnl D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q₀) f.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' a τ_p w.toBC := by
  by_cases hdr : ∃ T_d, D.HasTypeDecl T T_d ∧
      ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF.LoanLeafDR_fnl D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q₀) f.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' a τ_p w.toBC
  · exact .inr hdr
  refine .inl ?_
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  subst hP
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨K', hK', hrc⟩ := Read.split hrr
  cases Read.det hK' hK
  obtain ⟨f₀, hf₀, hrc'⟩ := Read.cons_iff.mp hrc
  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hf₀
  subst hf₀
  obtain ⟨f', hwP⟩ := read_write_exists hrc' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hH : ∀ P' S x, Q = P' ++ S → S ≠ [] → Read vs[k] P' x → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a := fun P' S x hPS hS hx _ a ha => by
    rw [hsQ.hardInit_strict P' S hPS hS hx] at ha
    exact absurd ha (Finset.notMem_empty a)
  refine ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, vs[k], f', false, rfl, hK,
    List.getElem?_eq_getElem hk, hsQ.loanSpine, (fun h => by cases h), hH, hwP,
    fun T_d hT hk' => ?_⟩
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hold⟩ := hfield T_d hT hk'
  obtain ⟨⟨β, τ'_p, τ'_c, hτQ, hb⟩, hs, hcg⟩ := hreg T_d hT hk'
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrc'
  have hrep := hsQ.write_toBC hrc' hwP
  simp only [Value.toBC] at hσQ hrep
  have hΘ := (BC.CtxBelow.refl Γh).kill ζ
  rcases BC.SubtypeTF.loanPath_inv_FP hσQ hwfσ (hold.toTransFree hD hwfσ) hτQ with
    ⟨Α', hc⟩ | h1s
  · have hwfu := hσQ.wellFormed hwfσ
    rcases BC.SubtypeTF.mutBorrow_none_of_normOK hc.leaf hΘ hb
        (hc.normIdxOK hΘ hs hΑ) (BC.Ty.WellFormed.mutBorrow_iff.mp hwfu).2.1 with hleaf | hodr
    · exact (hc.replace hrep hleaf).toSubtype
    · exact absurd ⟨T_d, hT, hk', Α', β, τ'_p, τ'_c, hτQ, hodr, hc.leaf,
        fun _ _ hr hw => hc.replace hr hw⟩ hdr
  · exact absurd h1s hcg

/-- **NORM below a loan spine, at the folded value's own index, by the full NORM crossing**
    (#15 one-sided loan nodes, `reports/bc3-w2-r17.md` Part 3): as
    `Value.normReadyAlong_of_normOK_loan`, but the field typing need not decompose along the
    path. The re-check is `BC.SubtypeTF.normPath` on the whole trans-free field typing (one-sided
    loan rules, misaligned loans, Subtype-Cons-Adt, Subtype-Bot and
    Subtype-MutableLoan-RightForget included), given `M`'s full form `Γ^Ω ⊢ w : τ_p` (`hfull`),
    safe crossed promises and visible shared-loan regions of the source (`hok`), and a field type
    naming no bad lifetime (`htgt`). -/
theorem Value.normReadyAlong_of_fullForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {root : Value} {P Q₀ Q : PathElems} {Q' : BC.PathElems} {k : Nat}
    {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {H : Lifetime → Prop} (hsQ : f.SLPathFP Q Q')
    (hok : f.NormSpineOK (BC.NormTgtOK Γh a) (fun β => ¬ BC.NormBad Γh a β) Q)
    (hfull : HasType D Δ Γh ∅ w τ_p)
    (hΑ : BC.NormIdxOK Γh a (Value.alphaAt Γh ∅ root Q₀))
    (htgt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.NormTgtOK Γh a (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    root.NormReadyAlong D Δ Γh H P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  subst hP
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨K', hK', hrc⟩ := Read.split hrr
  cases Read.det hK' hK
  obtain ⟨f₀, hf₀, hrc'⟩ := Read.cons_iff.mp hrc
  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hf₀
  subst hf₀
  obtain ⟨f', hwP⟩ := read_write_exists hrc' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hH : ∀ P' S x, Q = P' ++ S → S ≠ [] → Read vs[k] P' x → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a := fun P' S x hPS hS hx _ a ha => by
    rw [hsQ.hardInit_strict P' S hPS hS hx] at ha
    exact absurd ha (Finset.notMem_empty a)
  refine ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, vs[k], f', false, rfl, hK,
    List.getElem?_eq_getElem hk, hsQ.loanSpine, (fun h => by cases h), hH, hwP,
    fun T_d hT hk' => ?_⟩
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hold⟩ := hfield T_d hT hk'
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrc'
  simp only [Value.toBC] at hσQ
  have hτp := (BC.Ty.WellFormed.mutBorrow_iff.mp (hσQ.wellFormed hwfσ)).2.1
  exact (BC.SubtypeTF.normPath hD hfull hτp (Write.toBC_normPath Q hsQ.loanSpine hok hrc' hwP)
    hwfσ ((BC.CtxBelow.refl Γh).kill ζ) hΑ (htgt T_d hT hk')
    (hold.toTransFree hD hwfσ)).toSubtype

/-- **DEAD-RIGHT-F below a loan spine** (round m5): the pass's borrow `M = MB(ℓ, α₀, some a, …)`
    at the loan path `Q` of the field `k` of a folded value (`Value.SLPathFP`: structural heads, fake
    mutable loans, shared loans, if-then-else branches), whose field typing decomposes by congruences
    to `M`'s image with a leaf related only by Subtype-MutableBorrow-Dead-Right
    (`BC.SubtypeTF.LoanLeafDR_fnl`). `M` is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)`
    (`Env.FoldFieldRewrite` lifts the LLBCα leaf along the loan spine, `Subtype.write_spine`): the
    leaf is LLBCα Subtype-MutableBorrow-Dead-Right (`M`'s forgettability is index-free:
    Forgettable-MutableBorrow's premises do not read the index), and the field re-checks by the
    decomposition's rebuild with the reflexive leaf. -/
theorem Env.FoldDeadRightAt.of_loanLeaf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafDR_fnl D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' a τ_p w.toBC) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ ∃ nv, Write root Q₀ nv out := by
  obtain ⟨Α', β, τ'_p, τ'_c, hτQ, hodr, hleaf, hreb⟩ := hdr
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwN hleaf hodr
  -- the node's forgettability is index-free
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q)
      false (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hrAll : Read root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  have hwτ₁ := hτQ.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτQ.allValid hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrM (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrM hwP
  rw [hCto] at hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hhard : ∀ P' S y, Q = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrM
      rfl
    · exact hsQ.hardInit_strict P' S hPS hS hy
  exact ⟨out, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', ℓ, α₀, some a, τ_p_0,
    τ_p, w, β, τ'_p, τ'_c, hget, hQ₀, hrK, hwK, hsQ.loanSpine, hrM, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, _, hwK⟩

/-- **DEAD-RIGHT-F below a loan spine** in the current frame (`Env.FoldDeadRightAt.of_loanLeaf`). -/
theorem Env.FoldDeadRightStep.of_loanLeaf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafDR_fnl D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' a τ_p w.toBC) :
    ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) :=
  (Env.FoldDeadRightAt.of_loanLeaf hwf hhw hget hQ₀ hrK hk hsQ hrM hT hk' hdr).imp
    fun _ h => h.1.toStep hcur

end BorrowCheck.LLBCA

end
