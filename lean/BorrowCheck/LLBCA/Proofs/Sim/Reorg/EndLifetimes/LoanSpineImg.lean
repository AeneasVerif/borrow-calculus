module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SpineImage
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LowerCross

/-!
# The NORM crossing with the path-image target condition, LLBCα side (R0′ item 2)

`Write.toBC_spinePathT` generalizes `Write.toBC_spinePath` to node conditions that read the
crossed borrow's content before and after the write (`Value.SpineNodeS`), as `BC.ImgOK` needs.
`Value.LoanSpineCrossFact.of_normImg` and `Env.NormStepAtDepthF.crossTracked_img` are
`of_normSafe` and `crossTracked_normSafe` with the target condition restricted to the path image
(`BC.NormImgOK`): the crossed promise is constrained only at `M`'s image (its region is not bad)
and at the target shared loans on the image. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Every crossed mutable borrow strictly above the end of `P` satisfies `S₃` on its content's
    BC view before and after the write of `new` at `P`, and its promise. -/
def Value.SpineNodeS (S₃ : BC.Ty → BC.Ty → BC.Ty → Prop) (source : Value)
    (P : PathElems) (new : Value) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ → Read source P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ∀ w', Write w P₂ new w' → S₃ w.toBC w'.toBC τ_p

theorem Value.SpineNodeS.child {S₃ : BC.Ty → BC.Ty → BC.Ty → Prop} {source c new : Value}
    {e : PathElem} {P : PathElems} (h : source.SpineNodeS S₃ (e :: P) new)
    (hc : source.childAt e = some c) : c.SpineNodeS S₃ P new :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr =>
    h (e :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.SpineNodeS.of_read {S₃ : BC.Ty → BC.Ty → BC.Ty → Prop} {source x new : Value}
    {P₁ P₂ : PathElems} (h : source.SpineNodeS S₃ (P₁ ++ P₂) new) (hr : Read source P₁ x) :
    x.SpineNodeS S₃ P₂ new :=
  fun Q₁ Q₂ ℓ α₀ α τ_p_0 τ_p w hP hy =>
    h (P₁ ++ Q₁) Q₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hP, List.append_assoc]) (hr.append hy)

/-- **The BC view of a write along a loan spine is a spine path**, with node conditions on the
    crossed borrows' contents before and after (`Value.SpineNodeS`). -/
theorem Write.toBC_spinePathT {S₃ : BC.Ty → BC.Ty → BC.Ty → Prop}
    {R : Option Lifetime → Prop} {E : BC.Ty → BC.Ty → BC.Ty → Prop} {act : Bool}
    {old new : Value} :
    ∀ (P : PathElems) {source target : Value},
      source.LoanSpineAlong act P → source.NormSpineOK (fun _ => True) R P →
      Value.SpineNodeS S₃ source P new →
      Read source P old → Write source P new target →
      BC.Ty.SpinePath S₃ R E old.toBC new.toBC source.toBC target.toBC
  | [], source, target, _, _, _, hr, hw => by
      obtain rfl := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho =>
          subst ho
          exact .here
      | _ => simp_all
  | e :: P, source, target, hP, hok, hS, hr, hw => by
      have hroot := hok.root
      cases source with
      | box w =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .box (Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ' α₀' α' τ0' τ' w =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutBorrow (hS [] P _ _ _ _ _ _ rfl (.base rfl rfl) _ hin)
                    (Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutLoan (Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ' β w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases vis with
                  | true =>
                      simp only [Value.toBC]
                      exact .shrLoan hroot (Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC]
                      exact Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ' α₀' α' τ_p' w vis β₀ β τ_f τs =>
          cases res with
          | true => exact hroot.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases b with
                  | true =>
                      simp only [Value.toBC, if_true]
                      exact .iteLeft (Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC, Bool.false_eq_true, if_false]
                      exact .iteRight (Write.toBC_spinePathT P hP (hok.child rfl) (hS.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, List.map_set]
                  exact .tuple (by simp [hv])
                    (Write.toBC_spinePathT P hPv (hok.child (by simp [Value.childAt, hv]))
                      (hS.child (by simp [Value.childAt, hv])) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC, List.map_set]
                      exact .cons (by simp [hv])
                        (Write.toBC_spinePathT P hPv (hok.child (by simp [Value.childAt, hv]))
                          (hS.child (by simp [Value.childAt, hv])) hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  have ih := Write.toBC_spinePathT (E := E) P hPv
                    (hok.child (by simp [Value.childAt, hv])) (hS.child (by simp [Value.childAt, hv]))
                    hrc hin
                  simp only [Value.toBC, List.map_set]
                  /- round m639A: the present variant `n` is in the BC view when `n < V.length`;
                     otherwise the view drops it and the write is invisible -/
                  by_cases hn : n < V.length
                  · have h := BC.Ty.SpinePath.variants (T := T) (τs := τs) (k := i)
                      (BC.Variants.lookup_set_self (x := some (vs.map Value.toBC)) hn)
                      (by simp [hv]) ih
                    rwa [List.set_set] at h
                  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
                    exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim



/-- **The crossing fact of a NORM, path-image form** (R0′ item 2): as
    `Value.LoanSpineCrossFact.of_normSafe`, with the target condition `BC.NormImgOK` on the
    crossed promise and on the spine's crossed promises (relative to their contents before and
    after), instead of no bad lifetime in the whole promise. -/
theorem Value.LoanSpineCrossFact.of_normImg {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Θ₀ Θ : LftCtx} (hΘ : BC.CtxBelow Θ₀ Θ) {w : Value} {S : PathElems}
    {τ : BC.Ty} {act : Bool} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τp : BC.Ty} {v : Value}
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.LoanSpineAlong act S)
    (hR : w.NormSpineOK (fun _ => True) (fun β => ¬ BC.NormBad Θ₀ a β) S)
    (hN : w.SpineNodeS (BC.NormImgOK D Θ₀ a τp v.toBC) S (.mutBorrow ℓ α₀ none τ_p_0 τp v))
    (hr : Read w S (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v))
    (hfull : HasType D Δ Θ₀ ∅ v τp) (hτp : τp.WellFormed D Δ.toBC)
    (hτ : ∀ w', Write w S (.mutBorrow ℓ α₀ none τ_p_0 τp v) w' → w.toBC ≠ w'.toBC →
      BC.NormImgOK D Θ₀ a τp v.toBC w.toBC w'.toBC τ) :
    Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τp v) τ := by
  intro w' hw h
  have hp := Write.toBC_spinePathT (E := fun _ _ _ => False) S hS hR hN hr hw
  simp only [Value.toBC] at hp
  exact (BC.SubtypeTF.normPathImg hD hfull hτp hp hwfσ hΘ BC.SpineIdxOK.empty (hτ w' hw)
    (h.toTransFree hD hwfσ)).toSubtype

/-- **The NORM-at-depth crossing, path-image form** (R0′ item 2): as
    `Env.NormStepAtDepthF.crossTracked_normSafe`, with the narrower premise: the spine's visible
    shared-loan regions are not bad, and every crossed borrow's promise satisfies
    `BC.NormImgOK` relative to its content before and after (`Value.SpineNodeS`): only its region
    at `M`'s image and the shared-loan regions on the image are constrained. -/
theorem Env.NormStepAtDepthF.crossTracked_img {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (act : Bool) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong act P ∧ Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
      ∀ (a : Lifetime), α = some a → D.WellFormed →
        f.NormSpineOK (fun _ => True) (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) P →
        f.SpineNodeS (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC) P
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
        (∀ P₁ ℓ' α₀' α' τ0' τ' w', Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC) →
        HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → τ_p.WellFormed D Δ.toBC →
        ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
          (Θs : Lifetime → Option Lifetime → LftCtx → Prop),
          (∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow (Env.hctx Γ Ω) Θ) →
          f.LoanSpineCrossTracked D Δ Sel Θs P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, hΩ⟩ := h
  refine ⟨vs[k], f', P, act, ℓ, α₀, α, τ_p_0, τ_p, w,
    ⟨x, root, out, Q, T, n, _, τs, vs, ηs, ζ, φ, k, hk, hget, hrK, rfl, hwK, hΩ⟩, hP, hrc, hwP,
    fun a ha hD hR hN hwf hfull hτp Sel Θs hΘs => ?_⟩
  subst ha
  intro P₁ P₂ ℓ' α₀' α' τ0' τ' w' hPe hr₁ _ Θ hΘ
  subst hPe
  have hrw : Read vs[k] (P₁ ++ [.deref]) w' :=
    hr₁.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
  have hP' : vs[k].LoanSpineAlong act ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
  have hR' : vs[k].NormSpineOK (fun _ => True)
      (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) ((P₁ ++ [.deref]) ++ P₂) := by simpa using hR
  have hN' : vs[k].SpineNodeS (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC) ((P₁ ++ [.deref]) ++ P₂)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by simpa using hN
  have hr' : Read vs[k] ((P₁ ++ [.deref]) ++ P₂) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    simpa using hrc
  obtain ⟨y, hy, hyr⟩ := Read.split hr'
  cases Read.det hy hrw
  exact Value.LoanSpineCrossFact.of_normImg hD (hΘs _ _ _ hΘ) (hwf P₁ _ _ _ _ _ _ hr₁)
    (Value.LoanSpineAlong.read_suffix _ hP' hrw) (hR'.of_read hrw) (hN'.of_read hrw) hyr hfull hτp
    (fun w'' hw'' _ => hN P₁ P₂ _ _ _ _ _ _ rfl hr₁ w'' hw'')

end BorrowCheck.LLBCA

end
