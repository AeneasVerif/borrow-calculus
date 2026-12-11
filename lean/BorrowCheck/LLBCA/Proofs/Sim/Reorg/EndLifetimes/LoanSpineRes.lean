module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineImg

/-!
# Reserved loans with a current on a NORM spine, LLBCα side (R27.8.2, item 3)

`Value.NormSpineOKR` is `Value.NormSpineOK` without the exclusion of `RL(true)`; such a node
carries, through `Value.SpineResS`, its promise's path-image condition and the re-choice `E` of
Subtype-ReservedLoan-Left's intermediate type on its content. `Write.toBC_spinePathR`,
`Value.LoanSpineCrossFact.of_normImgR` and `Env.NormStepAtDepthF.crossTracked_imgR` extend the
path-image NORM crossing to such spines, **given** the re-choice (`BC.SpineResRechoiceT`), which is
the open residue (iv) of R27.8.2: its discharges are `BC.SpineResRechoice.of_safe` and
`BC.SpineResRechoiceT.of_promise`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The node condition of a spine allowing reserved loans with a current. -/
def Value.NormNodeOKR (R : Option Lifetime → Prop) : Value → Prop
  | .shrLoan true _ β _ => R β
  | _ => True

/-- Every node strictly above the end of `P` satisfies `Value.NormNodeOKR`. -/
def Value.NormSpineOKR (R : Option Lifetime → Prop) (source : Value) (P : PathElems) : Prop :=
  ∀ P₁ P₂ x, P = P₁ ++ P₂ → P₂ ≠ [] → Read source P₁ x → x.NormNodeOKR R

theorem Value.NormSpineOKR.root {R : Option Lifetime → Prop} {source : Value} {e : PathElem}
    {P : PathElems} (h : source.NormSpineOKR R (e :: P)) : source.NormNodeOKR R :=
  h [] (e :: P) source rfl (by simp) (.base rfl rfl)

theorem Value.NormSpineOKR.child {R : Option Lifetime → Prop} {source c : Value} {e : PathElem}
    {P : PathElems} (h : source.NormSpineOKR R (e :: P)) (hc : source.childAt e = some c) :
    c.NormSpineOKR R P :=
  fun P₁ P₂ x hP hne hr =>
    h (e :: P₁) P₂ x (by rw [hP]; rfl) hne (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.NormSpineOKR.of_read {R : Option Lifetime → Prop} {source x : Value}
    {P₁ P₂ : PathElems} (h : source.NormSpineOKR R (P₁ ++ P₂)) (hr : Read source P₁ x) :
    x.NormSpineOKR R P₂ :=
  fun Q₁ Q₂ y hP hne hy => h (P₁ ++ Q₁) Q₂ y (by rw [hP, List.append_assoc]) hne (hr.append hy)

/-- Every reserved loan with a current strictly above the end of `P` satisfies `S₃` on its
    promise and `E₃` (the re-choice), relative to its current's BC view before and after. -/
def Value.SpineResS (S₃ E₃ : BC.Ty → BC.Ty → BC.Ty → Prop) (source : Value)
    (P : PathElems) (new : Value) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty), P = P₁ ++ .loan :: P₂ →
    Read source P₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) →
    ∀ v_c', Write v_c P₂ new v_c' → S₃ v_c.toBC v_c'.toBC τ_p ∧ E₃ τ_p v_c.toBC v_c'.toBC

theorem Value.SpineResS.child {S₃ E₃ : BC.Ty → BC.Ty → BC.Ty → Prop}
    {source c new : Value} {e : PathElem} {P : PathElems} (h : source.SpineResS S₃ E₃ (e :: P) new)
    (hc : source.childAt e = some c) : c.SpineResS S₃ E₃ P new :=
  fun P₁ P₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hP hr =>
    h (e :: P₁) P₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.SpineResS.of_read {S₃ E₃ : BC.Ty → BC.Ty → BC.Ty → Prop}
    {source x new : Value} {P₁ P₂ : PathElems} (h : source.SpineResS S₃ E₃ (P₁ ++ P₂) new)
    (hr : Read source P₁ x) : x.SpineResS S₃ E₃ P₂ new :=
  fun Q₁ Q₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hP hy =>
    h (P₁ ++ Q₁) Q₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs (by rw [hP, List.append_assoc]) (hr.append hy)

/-- **The BC view of a write along a loan spine with reserved loans** is a spine path. -/
theorem Write.toBC_spinePathR {S₃ : BC.Ty → BC.Ty → BC.Ty → Prop}
    {R : Option Lifetime → Prop} {E : BC.Ty → BC.Ty → BC.Ty → Prop} {act : Bool}
    {old new : Value} :
    ∀ (P : PathElems) {source target : Value},
      source.LoanSpineAlong act P → source.NormSpineOKR R P →
      Value.SpineNodeS S₃ source P new → Value.SpineResS S₃ E source P new →
      Read source P old → Write source P new target →
      BC.Ty.SpinePath S₃ R E old.toBC new.toBC source.toBC target.toBC
  | [], source, target, _, _, _, _, hr, hw => by
      obtain rfl := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho =>
          subst ho
          exact .here
      | _ => simp_all
  | e :: P, source, target, hP, hok, hS, hRs, hr, hw => by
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
                  exact .box (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin)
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
                    (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin)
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
                  exact .mutLoan (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin)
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
                      exact .shrLoan hroot (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC]
                      exact Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ' α₀' α' τ_p' w vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                      obtain ⟨hS', hE'⟩ := hRs [] P _ _ _ _ _ _ _ _ _ _ rfl (.base rfl rfl) _ hin
                      simp only [Value.toBC]
                      exact .resLoan hS' hE'
                        (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl)
                          hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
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
                      exact .iteLeft (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC, Bool.false_eq_true, if_false]
                      exact .iteRight (Write.toBC_spinePathR P hP (hok.child rfl) (hS.child rfl) (hRs.child rfl) hrc hin)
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
                    (Write.toBC_spinePathR P hPv (hok.child (by simp [Value.childAt, hv]))
                      (hS.child (by simp [Value.childAt, hv])) (hRs.child (by simp [Value.childAt, hv]))
                      hrc hin)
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
                        (Write.toBC_spinePathR P hPv (hok.child (by simp [Value.childAt, hv]))
                          (hS.child (by simp [Value.childAt, hv]))
                          (hRs.child (by simp [Value.childAt, hv])) hrc hin)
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
                  have ih := Write.toBC_spinePathR P hPv (hok.child (by simp [Value.childAt, hv]))
                    (hS.child (by simp [Value.childAt, hv]))
                    (hRs.child (by simp [Value.childAt, hv])) hrc hin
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




/-- **The crossing fact of a NORM, path-image form, with reserved loans** (R27.8.2): as
    `Value.LoanSpineCrossFact.of_normImg`, the spine may cross `RL(true)` nodes whose promise
    satisfies the path-image condition and whose intermediate type can be re-chosen. -/
theorem Value.LoanSpineCrossFact.of_normImgR {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Θ₀ Θ : LftCtx} (hΘ : BC.CtxBelow Θ₀ Θ) {w : Value} {S : PathElems}
    {τ : BC.Ty} {act : Bool} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τp : BC.Ty} {v : Value}
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.LoanSpineAlong act S)
    (hR : w.NormSpineOKR (fun β => ¬ BC.NormBad Θ₀ a β) S)
    (hN : w.SpineNodeS (BC.NormImgOK D Θ₀ a τp v.toBC) S (.mutBorrow ℓ α₀ none τ_p_0 τp v))
    (hRs : w.SpineResS (BC.NormImgOK D Θ₀ a τp v.toBC)
      (BC.SpineResRechoiceT D Δ.toBC Θ₀ (BC.NormImgOK D Θ₀ a τp v.toBC)) S
      (.mutBorrow ℓ α₀ none τ_p_0 τp v))
    (hr : Read w S (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v))
    (hfull : HasType D Δ Θ₀ ∅ v τp) (hτp : τp.WellFormed D Δ.toBC)
    (hτ : ∀ w', Write w S (.mutBorrow ℓ α₀ none τ_p_0 τp v) w' → w.toBC ≠ w'.toBC →
      BC.NormImgOK D Θ₀ a τp v.toBC w.toBC w'.toBC τ) :
    Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τp v) τ := by
  intro w' hw h
  have hp := Write.toBC_spinePathR S hS hR hN hRs hr hw
  simp only [Value.toBC] at hp
  exact (BC.SubtypeTF.normPathImgE hD hfull hτp (fun _ _ _ h => h) hp hwfσ hΘ BC.SpineIdxOK.empty
    (hτ w' hw) (h.toTransFree hD hwfσ)).toSubtype

/-- **The NORM-at-depth crossing, path-image form, with reserved loans** (R27.8.2): as
    `Env.NormStepAtDepthF.crossTracked_img`, the spine may cross `RL(true)` nodes given the
    re-choice of their intermediate type (`Value.SpineResS`). Otherwise as
    `Env.NormStepAtDepthF.crossTracked_normSafe`, with the narrower premise: the spine's visible
    shared-loan regions are not bad, and every crossed borrow's promise satisfies
    `BC.NormImgOK` relative to its content before and after (`Value.SpineNodeS`): only its region
    at `M`'s image and the shared-loan regions on the image are constrained. -/
theorem Env.NormStepAtDepthF.crossTracked_imgR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (act : Bool) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong act P ∧ Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
      ∀ (a : Lifetime), α = some a → D.WellFormed →
        f.NormSpineOKR (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) P →
        f.SpineNodeS (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC) P
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
        f.SpineResS (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC)
          (BC.SpineResRechoiceT D Δ.toBC (Env.hctx Γ Ω) (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC))
          P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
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
    fun a ha hD hR hN hRs hwf hfull hτp Sel Θs hΘs => ?_⟩
  subst ha
  intro P₁ P₂ ℓ' α₀' α' τ0' τ' w' hPe hr₁ _ Θ hΘ
  subst hPe
  have hrw : Read vs[k] (P₁ ++ [.deref]) w' :=
    hr₁.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
  have hP' : vs[k].LoanSpineAlong act ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
  have hR' : vs[k].NormSpineOKR
      (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) ((P₁ ++ [.deref]) ++ P₂) := by simpa using hR
  have hRs' : vs[k].SpineResS (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC)
      (BC.SpineResRechoiceT D Δ.toBC (Env.hctx Γ Ω) (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC))
      ((P₁ ++ [.deref]) ++ P₂) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by simpa using hRs
  have hN' : vs[k].SpineNodeS (BC.NormImgOK D (Env.hctx Γ Ω) a τ_p w.toBC) ((P₁ ++ [.deref]) ++ P₂)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by simpa using hN
  have hr' : Read vs[k] ((P₁ ++ [.deref]) ++ P₂) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    simpa using hrc
  obtain ⟨y, hy, hyr⟩ := Read.split hr'
  cases Read.det hy hrw
  exact Value.LoanSpineCrossFact.of_normImgR hD (hΘs _ _ _ hΘ) (hwf P₁ _ _ _ _ _ _ hr₁)
    (Value.LoanSpineAlong.read_suffix _ hP' hrw) (hR'.of_read hrw) (hN'.of_read hrw)
    (hRs'.of_read hrw) hyr hfull hτp
    (fun w'' hw'' _ => hN P₁ P₂ _ _ _ _ _ _ rfl hr₁ w'' hw'')

end BorrowCheck.LLBCA

end
