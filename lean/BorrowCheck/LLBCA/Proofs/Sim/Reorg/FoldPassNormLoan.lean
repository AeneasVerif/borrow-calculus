module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassLoanSpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm

/-!
# NORM of the fold pass below a loan spine, at the folded value's own index (#15 (d1), (c))

`reports/bc3-w2-r16.md` part 2. `Value.normReadyAlong_of_normOK` (`FoldPassNorm.lean`) re-checks
the field of a folded value `K` after the pass's NORM of `M = MB(ℓ, α₀, some a, …)` when the path
from the field to `M` is structural. Here the path crosses fake mutable loans and shared loans too
(`Value.SLPathFP`), and the field type follows the BC path through mutable and shared loan types
(`BC.Value.LoanAtFP`). When the field typing decomposes by congruences along that path
(`BC.SubtypeTF.loanPath_inv_FP`, no `BC.LoanOneSidedFP` node), the leaf `M ≤ &β mut …` is re-checked
at the reached index as in the structural case (the index only grows by the field type's shared-loan
lifetimes and shrinks at borrows, `BC.LoanCongrFP.normIdxOK`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **The index reached by a congruent decomposition stays safe** when the index is safe and the
    target's shared-loan lifetimes crossed are not `NormBad`. -/
theorem LoanCongrFP.normIdxOK {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ Θ : LftCtx} {a : Lifetime}
    (hΘ : CtxBelow Θ₀ Θ) {Α Α' : LftSet} {σ τ u t : Value} {P : PathElems}
    (h : LoanCongrFP D Δ Θ Α σ τ P u t Α') :
    (∀ (P₁ P₂ : PathElems) (β : Option Lifetime) (t₂ : Value), P = P₁ ++ .loan :: P₂ →
      Value.LoanAtFP τ P₁ (.shrLoan β t₂) → ¬ NormBad Θ₀ a β) →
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
    loan types, and the field typing decomposing by congruences along the path (`hcg`). -/
theorem Value.normReadyAlong_of_normOK_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {root : Value} {P Q₀ Q : PathElems} {Q' : BC.PathElems} {k : Nat}
    {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {H : Lifetime → Prop} (hsQ : f.SLPathFP Q Q')
    (hΑ : BC.NormIdxOK Γh a (Value.alphaAt Γh ∅ root Q₀))
    (hreg : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypes n αs τs (ηs.map some)).length),
        (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Value),
          BC.Value.LoanAtFP (T_d.fieldTypes n αs τs (ηs.map some))[k] Q'
            (.mutBorrow β τ'_p τ'_c) ∧ ∀ x, β = some x → ¬ BC.NormBad Γh a (some x)) ∧
        (∀ (P₁ P₂ : BC.PathElems) (β : Option Lifetime) (t₂ : BC.Value),
          Q' = P₁ ++ .loan :: P₂ →
          BC.Value.LoanAtFP (T_d.fieldTypes n αs τs (ηs.map some))[k] P₁ (.shrLoan β t₂) →
          ¬ BC.NormBad Γh a β) ∧
        ¬ BC.LoanOneSidedFP D Δ.toBC (Γh.kill ζ) (Value.alphaAt Γh ∅ root Q₀) f.toBC
          (T_d.fieldTypes n αs τs (ηs.map some))[k] Q') :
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
  obtain ⟨⟨β, τ'_p, τ'_c, hτQ, hb⟩, hs, hcg⟩ := hreg T_d hT hk'
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrc'
  have hrep := hsQ.write_toBC hrc' hwP
  simp only [Value.toBC] at hσQ hrep
  have hΘ := (BC.CtxBelow.refl Γh).kill ζ
  rcases BC.SubtypeTF.loanPath_inv_FP hσQ hwfσ (hold.toTransFree hD hwfσ) hτQ with
    ⟨Α', hc⟩ | h1s
  · have hwfu := hσQ.wellFormed hwfσ
    have hleaf := BC.SubtypeTF.mutBorrow_none_of_normOK hc.leaf hΘ hb
      (hc.normIdxOK hΘ hs hΑ) (BC.Value.WellFormed.mutBorrow_iff.mp hwfu).2.1
    exact (hc.replace hrep hleaf).toSubtype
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
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {H : Lifetime → Prop} (hsQ : f.SLPathFP Q Q')
    (hok : f.NormSpineOK (BC.NormTgtOK Γh a) (fun β => ¬ BC.NormBad Γh a β) Q)
    (hfull : HasType D Δ Γh ∅ w τ_p)
    (hΑ : BC.NormIdxOK Γh a (Value.alphaAt Γh ∅ root Q₀))
    (htgt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypes n αs τs (ηs.map some)).length),
        BC.NormTgtOK Γh a (T_d.fieldTypes n αs τs (ηs.map some))[k]) :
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
  have hτp := (BC.Value.WellFormed.mutBorrow_iff.mp (hσQ.wellFormed hwfσ)).2.1
  exact (BC.SubtypeTF.normPath hD hfull hτp (Write.toBC_normPath Q hsQ.loanSpine hok hrc' hwP)
    hwfσ ((BC.CtxBelow.refl Γh).kill ζ) hΑ (htgt T_d hT hk')
    (hold.toTransFree hD hwfσ)).toSubtype

end BorrowCheck.LLBCA

end
