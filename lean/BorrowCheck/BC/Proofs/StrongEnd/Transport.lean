/-
  BorrowCheck.BC.Proofs.StrongEnd.Transport — transporting subtyping,
  shared subtyping and forgettability along lifetime ending, and the
  comparison of regular with strong lifetime ending.

  **These theorems exist solely to support strong ending.** That is what
  licenses them to assume `Ty.WellFormed`: since `End-Bottom` may replace a
  bottom's annotation by any compatible type, relating two endings of the same
  ADT needs the declaration to exist. Do not use `BC.Ty.WellFormed` outside
  this development.
-/
module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.EndReopen
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.StrongEnd.EndLayout
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.BC.StrongReorganization
public import BorrowCheck.BC.Proofs.EnvLegacy

@[expose] public section

namespace BorrowCheck.BC

private theorem Ty.EndLifetimes.symbolic_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolicId} {l : Literal.Ty} {out : Ty}
    (h : (Ty.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | ifThenElse he | fnPtr he | variants he => cases he

private theorem Ty.EndLifetimes.ifThenElse_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolicId} {τ₀ τ₁ out : Ty}
    (h : (Ty.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | symbolic he | fnPtr he | variants he => cases he

attribute [local simp] LftLiveOpt.not_dead

private theorem Ty.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f out : Ty}
    (h : (Ty.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (LftCtx.endLft Ξ α) p c (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_free
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Ty.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_f out : Ty}
    (h : (Ty.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (LftCtx.endLft Ξ α) p (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_free
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

theorem Ty.EndLifetimes.variants_inv {D : DeclCtx} {Ξ : LftCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} {out : Ty}
    (h : (Ty.variants T τs V).EndLifetimes D Ξ out) :
    ∃ τs' V', out = .variants T τs' V' ∧ τs.length = τs'.length ∧
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), Compat D τs[j] τs'[j]) ∧
      V.length = V'.length ∧
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) ∧
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        υs.length = υs'.length) ∧
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), υs[k].EndLifetimes D Ξ υs'[k]) := by
  cases h with
  | variants hs ho hlenτ hτ hV hnone hlenυ hends =>
      injection hs with hT hτs hVeq
      subst hT hτs hVeq
      exact ⟨_, _, ho, hlenτ, fun j hj _ => hτ j hj, hV, hnone,
        fun n υs υs' h h' => hlenυ n υs υs' ⟨h, h'⟩,
        fun n υs υs' h h' => hends n υs υs' ⟨h, h'⟩⟩
  | _ => simp only [reduceCtorEq] at *

/-- Ending is preserved by overwriting the same variant on both sides with fields that end
    pointwise. -/
theorem Ty.EndLifetimes.variants_set {D : DeclCtx} {Ξ : LftCtx} {T : String}
    {τs τs' : List Ty} {V V' : List (Option (List Ty))} {n : Nat} {υs υs' : List Ty}
    (h : (Ty.variants T τs V).EndLifetimes D Ξ (.variants T τs' V'))
    (hlen : υs.length = υs'.length)
    (hends : ∀ k (hk : k < υs.length) (hk' : k < υs'.length), υs[k].EndLifetimes D Ξ υs'[k]) :
    (Ty.variants T τs (V.set n (some υs))).EndLifetimes D Ξ
      (.variants T τs' (V'.set n (some υs'))) := by
  obtain ⟨τs₁, V', heq, hlenτ, hτ, hV, hnone, hlenυ, hendsV⟩ := Ty.EndLifetimes.variants_inv h
  cases heq
  by_cases hn : n < V.length
  · have hn' : n < V'.length := hV ▸ hn
    have hlk : ∀ m, Variants.lookup (V.set n (some υs)) m =
        if m = n then some υs else Variants.lookup V m := by
      intro m
      by_cases hm : m = n
      · subst hm
        rw [ite_eq_left rfl]
        simp [Variants.lookup, hn]
      · rw [ite_eq_right hm]
        simp only [Variants.lookup, List.getElem?_set_ne (Ne.symm hm)]
    have hlk' : ∀ m, Variants.lookup (V'.set n (some υs')) m =
        if m = n then some υs' else Variants.lookup V' m := by
      intro m
      by_cases hm : m = n
      · subst hm
        rw [ite_eq_left rfl]
        simp [Variants.lookup, hn']
      · rw [ite_eq_right hm]
        simp only [Variants.lookup, List.getElem?_set_ne (Ne.symm hm)]
    refine .variants rfl rfl hlenτ (fun j hj => hτ j hj (hlenτ ▸ hj))
      (by simp only [List.length_set, hV]) (fun m => ?_) (fun m ws ws' hm => ?_)
      (fun m ws ws' hm => ?_)
    · rw [hlk, hlk']
      by_cases hmn : m = n
      · simp only [hmn, ite_true, reduceCtorEq]
      · simp only [hmn, ite_false]
        exact hnone m
    · rw [hlk, hlk'] at hm
      by_cases hmn : m = n
      · simp only [hmn, ite_true, Option.some.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hlen
      · simp only [hmn, ite_false] at hm
        exact hlenυ m ws ws' hm.1 hm.2
    · rw [hlk, hlk'] at hm
      by_cases hmn : m = n
      · simp only [hmn, ite_true, Option.some.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hends
      · simp only [hmn, ite_false] at hm
        exact hendsV m ws ws' hm.1 hm.2
  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
    exact h

/-- Ending is preserved by removing the same variant on both sides. -/
theorem Ty.EndLifetimes.variants_set_none {D : DeclCtx} {Ξ : LftCtx} {T : String}
    {τs τs' : List Ty} {V V' : List (Option (List Ty))} (n : Nat)
    (h : (Ty.variants T τs V).EndLifetimes D Ξ (.variants T τs' V')) :
    (Ty.variants T τs (V.set n none)).EndLifetimes D Ξ (.variants T τs' (V'.set n none)) := by
  obtain ⟨τs₁, V₁, heq, hlenτ, hτ, hV, hnone, hlenυ, hendsV⟩ := Ty.EndLifetimes.variants_inv h
  cases heq
  have hlk : ∀ (W : List (Option (List Ty))) m υs,
      Variants.lookup (W.set n none) m = some υs → m ≠ n ∧ Variants.lookup W m = some υs := by
    intro W m υs hm
    by_cases hmn : m = n
    · subst hmn
      by_cases hn : m < W.length
      · simp [Variants.lookup, hn] at hm
      · rw [List.set_eq_of_length_le (by omega)] at hm
        simp only [Variants.lookup, List.getElem?_eq_none (show W.length ≤ m by omega),
          Option.join_none, reduceCtorEq] at hm
    · refine ⟨hmn, ?_⟩
      simpa only [Variants.lookup, List.getElem?_set_ne (Ne.symm hmn)] using hm
  refine .variants rfl rfl hlenτ (fun j hj => hτ j hj (hlenτ ▸ hj))
    (by simp only [List.length_set, hV]) (fun m => ?_) (fun m ws ws' hm => ?_)
    (fun m ws ws' hm => ?_)
  · by_cases hmn : m = n
    · subst hmn
      have h₁ : Variants.lookup (V.set m none) m = none := by
        cases hlk' : Variants.lookup (V.set m none) m with
        | none => rfl
        | some υs => exact absurd rfl (hlk V m υs hlk').1
      have h₂ : Variants.lookup (V'.set m none) m = none := by
        cases hlk' : Variants.lookup (V'.set m none) m with
        | none => rfl
        | some υs => exact absurd rfl (hlk V' m υs hlk').1
      simp only [h₁, h₂]
    · simp only [Variants.lookup, List.getElem?_set_ne (Ne.symm hmn)]
      exact hnone m
  · exact hlenυ m ws ws' (hlk V m ws hm.1).2 (hlk V' m ws' hm.2).2
  · exact hendsV m ws ws' (hlk V m ws hm.1).2 (hlk V' m ws' hm.2).2

/-- Overwriting a set of variants at an index with what it already holds. -/
theorem Variants.set_of_lookup_some {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (h : Variants.lookup V n = some υs) : V.set n (some υs) = V := by
  have hn : n < V.length := by
    by_contra hn
    simp only [Variants.lookup, List.getElem?_eq_none (show V.length ≤ n by omega),
      Option.join_none, reduceCtorEq] at h
  have hV : V[n] = some υs := by
    simpa [Variants.lookup, List.getElem?_eq_getElem hn] using h
  rw [← hV, List.set_getElem_self]

/-- Clearing an absent variant of a set of variants changes nothing. -/
theorem Variants.set_none_of_lookup_none {V : List (Option (List Ty))} {n : Nat}
    (h : Variants.lookup V n = none) : V.set n none = V := by
  by_cases hn : n < V.length
  · have hV : V[n] = none := by
      simpa [Variants.lookup, List.getElem?_eq_getElem hn] using h
    rw [← hV, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

/-- A family of existentials over the fields of the variants of a set of variants yields a
    set of variants of witnesses (as `SnapErasure.exists_variants`). -/
private theorem Variants.exists_choice {P : Nat → Nat → Ty → Prop} :
    ∀ {V : List (Option (List Ty))},
    (∀ n υs, Variants.lookup V n = some υs → ∀ k, k < υs.length → ∃ y, P n k y) →
    ∃ W : List (Option (List Ty)), W.length = V.length ∧
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup W n = none) ∧
      ∀ n υs ws, Variants.lookup V n = some υs → Variants.lookup W n = some ws →
        ws.length = υs.length ∧ ∀ k (hk : k < ws.length), P n k ws[k] := by
  intro V
  induction V generalizing P with
  | nil =>
      intro _
      exact ⟨[], rfl, fun n => by simp [Variants.lookup], fun n υs ws h => by
        simp [Variants.lookup] at h⟩
  | cons o V ih =>
      intro h
      obtain ⟨W, hW, hnone, hP⟩ := ih (P := fun n k y => P (n + 1) k y)
        (fun n υs hn k hk => h (n + 1) υs (by simpa [Variants.lookup] using hn) k hk)
      cases o with
      | none =>
          refine ⟨none :: W, by simp [hW], fun n => ?_, fun n υs ws h₁ h₂ => ?_⟩
          · cases n with
            | zero => simp [Variants.lookup]
            | succ n => simpa [Variants.lookup] using hnone n
          · cases n with
            | zero => simp [Variants.lookup] at h₁
            | succ n =>
                exact hP n υs ws (by simpa [Variants.lookup] using h₁)
                  (by simpa [Variants.lookup] using h₂)
      | some υs₀ =>
          have hc : ∀ k, k < υs₀.length → ∃ y, P 0 k y :=
            fun k hk => h 0 υs₀ (by simp [Variants.lookup]) k hk
          refine ⟨some (List.ofFn fun k : Fin υs₀.length => Classical.choose (hc k k.2)) :: W,
            by simp [hW], fun n => ?_, fun n υs ws h₁ h₂ => ?_⟩
          · cases n with
            | zero => simp [Variants.lookup]
            | succ n => simpa [Variants.lookup] using hnone n
          · cases n with
            | zero =>
                simp only [Variants.lookup, List.getElem?_cons_zero, Option.join_some,
                  Option.some.injEq] at h₁ h₂
                subst h₁ h₂
                refine ⟨by simp, fun k hk => ?_⟩
                simp only [List.getElem_ofFn]
                exact Classical.choose_spec (hc k (by simpa using hk))
            | succ n =>
                exact hP n υs ws (by simpa [Variants.lookup] using h₁)
                  (by simpa [Variants.lookup] using h₂)

private theorem Ty.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {p p' c c' : Ty}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Ty.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (LftCtx.endLft Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [LftCtx.endLft, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveOpt.of_not_dead hd) hp hc

private theorem Ty.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {τ τ' : Ty} (h : τ.EndLifetimes D Ξ τ') :
    (Ty.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (LftCtx.endLft Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [LftCtx.endLft, hd]) hd h
  · exact .mutLoanLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveOpt.of_not_dead hd) h

private theorem Ty.EndLifetimes.compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {τ τ₀ τ₁ : Ty} (hw : τ.WellFormedL D Δ)
    (h₀ : τ.EndLifetimes D Ξ τ₀)
    (h₁ : τ.EndLifetimes D Ξ τ₁) (hc : τ.Closed := by lcv_close) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormedL_compat hD (Δ := Δ)).2 hw)

theorem Compat.endLifetimesRec (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) (hc : τ₀.Closed := by lcv_close) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormedL_compat hD (Δ := Δ)).2
      ((Compat.wellFormedL_iff hD h).mp hw)))

/-- **Two endings of the same type are layout equivalent.** Ending is
    deterministic except for `End-Bottom`, which may replace a bottom's
    annotation by any compatible type. Induction on the number of nodes (the
    opened children of a function pointer are not subterms). -/
private theorem Ty.EndLifetimes.layoutEquivalentAux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (N : Nat) :
    ∀ {Ξ : LftCtx} {τ τ₀ : Ty}, τ.EndLifetimes D Ξ τ₀ → τ.nodes ≤ N →
      τ.WellFormedL D Δ → τ.ClosedIn [] → ∀ {τ₁ : Ty}, τ.EndLifetimes D Ξ τ₁ →
      Ty.LayoutEquivalent D τ₀ τ₁ := by
  induction N with
  | zero =>
      intro Ξ τ τ₀ _ hn
      cases τ with
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | bot | fnPtr | symbolic | ifThenElse | variants =>
          simp only [Ty.nodes] at hn
          omega
  | succ N IH =>
    intro Ξ τ τ₀ h₀
    induction h₀ with
    | symbolic he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        rw [h₁.symbolic_inv]
        exact .refl rfl
    | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
        subst_vars
        intro hn hw hl out hend
        obtain ⟨τ'₀, τ'₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
        subst ho
        have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
        exact .ifThenElse rfl rfl
          (ih₀ (by simp only [Ty.nodes] at hn; omega) hr.2.1 (by lcv_close) he₀)
          (ih₁ (by simp only [Ty.nodes] at hn; omega) hr.2.2 (by lcv_close) he₁)
    | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, c₁, f₁, ho, hp₁, hc₁, hf₁⟩ := h₁.resLoan_inv
        subst ho
        have hr := Ty.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl rfl
          (ihp (by simp only [Ty.nodes] at hn; omega) hr.2.2.1 (by lcv_close) hp₁)
          (ihc (by simp only [Ty.nodes] at hn; omega) hr.2.2.2.1 (by lcv_close) hc₁)
          (ihf (by simp only [Ty.nodes] at hn; omega) hr.2.2.2.2 (by lcv_close) hf₁)
    | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, f₁, ho, hp₁, hf₁⟩ := h₁.resBorrow_inv
        subst ho
        have hr := Ty.WellFormedL.resBorrow_iff.mp hw
        exact .resBorrow rfl rfl
          (ihp (by simp only [Ty.nodes] at hn; omega) hr.2.1 (by lcv_close) hp₁)
          (ihf (by simp only [Ty.nodes] at hn; omega) hr.2.2 (by lcv_close) hf₁)
    | lit he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | lit hs ho =>
            injection hs with hs
            subst_vars
            exact .refl rfl
        | _ => simp only [reduceCtorEq] at *
    | var he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | var hs ho =>
            injection hs with hs
            subst_vars
            exact .refl rfl
        | _ => simp only [reduceCtorEq] at *
    | bot he₀ he₁ hc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | bot hs ho hc' =>
            injection hs with hs
            subst_vars
            exact .bot rfl rfl (hc.symm.trans hc')
        | _ => simp only [reduceCtorEq] at *
    | box he₀ he₁ _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | box hs ho hi =>
            injection hs with hs
            subst_vars
            exact .box rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
              (Ty.WellFormedL.box_iff.mp hw) (by lcv_close) hi)
        | _ => simp only [reduceCtorEq] at *
    | mutBorrowDead he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Ty.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Ty.EndLifetimes.mutBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_left hm]
        exact .mutBorrow rfl rfl
          (ihp (by simp only [Ty.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁)
          (ihc (by simp only [Ty.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁)
    | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Ty.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Ty.EndLifetimes.mutBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_right hm.not_dead]
        exact .mutBorrow rfl rfl
          (ihp (by simp only [Ty.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁)
          (ihc (by simp only [Ty.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁)
    | shrBorrowDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Ty.EndLifetimes.shrBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_left hm]
        exact .shrBorrow rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
          (Ty.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close) hb)
    | shrBorrowLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Ty.EndLifetimes.shrBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_right hm.not_dead]
        exact .shrBorrow rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
          (Ty.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close) hb)
    | mutLoanDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Ty.EndLifetimes.mutLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_left hm]
        exact .mutLoan rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
          (Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hb)
    | mutLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Ty.EndLifetimes.mutLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_right hm.not_dead]
        exact .mutLoan rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
          (Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hb)
    | shrLoanDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Ty.EndLifetimes.shrLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_left hm]
        exact .shrLoan rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
          (Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hb)
    | shrLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Ty.EndLifetimes.shrLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, ite_eq_right hm.not_dead]
        exact .shrLoan rfl rfl (ih (by simp only [Ty.nodes] at hn; omega)
          (Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hb)
    | tuple he₀ he₁ hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | tuple hs ho hlen₁ hends₁ =>
            injection hs with hs
            subst_vars
            exact .tuple rfl rfl (by omega) (fun i hi' =>
              have hi : i < _ := by omega
              ih i hi (by have := Tys.nodes_getElem_le _ i hi; simp only [Ty.nodes] at hn; omega)
                (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)) (by lcv_close)
                (hends₁ i hi))
        | _ => simp only [reduceCtorEq] at *
    | adt he₀ he₁ hlenα hαs hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe, ho, hlen₁, hends₁⟩ := Ty.EndLifetimes.adt_inv h₁
        subst ho
        rw [← endLftArgs_of_pointwise hlenα hαs]
        obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Ty.WellFormedL.adt_iff.mp hw
        exact .adt rfl rfl hd (by omega) (fun j hj' =>
          have hj : j < _ := by omega
          ih j hj (by have := Tys.nodes_getElem_le _ j hj; simp only [Ty.nodes] at hn; omega)
            (hargs _ (List.getElem_mem hj)) (by lcv_close) (hends₁ j hj))
    | cons he₀ he₁ hlenτ hcompat hlenυ _ ihυ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe₁, υe₁, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
          Ty.EndLifetimes.cons_inv h₁
        subst ho
        have hwc := Ty.WellFormedL.cons_iff.mp hw
        exact .cons rfl rfl (by omega)
          (fun j hj => (hcompat j (by omega)).symm.trans (hendsτ₁ j (by omega)))
          (by omega) (fun k hk' =>
            have hk : k < _ := by omega
            ihυ k hk (by have := Tys.nodes_getElem_le _ k hk; simp only [Ty.nodes] at hn; omega)
              (hwc.2.2 _ (List.getElem_mem hk)) (by lcv_close) (hendsυ₁ k hk))
    | @variants Ξ' τ τ' T τs τs' V V' he₀ he₁ hlenτ hcompat hV hnone hlenυ _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τs₁, V₁, ho, hlenτ₁, hτ₁, hV₁, hnone₁, hlenυ₁, hends₁⟩ :=
          Ty.EndLifetimes.variants_inv h₁
        subst ho
        have hwV := Ty.WellFormedL.variants_iff.mp hw
        simp only [Ty.ClosedIn] at hl
        simp only [Ty.nodes] at hn
        have base : ∀ n υs₀, Variants.lookup V' n = some υs₀ →
            ∃ υs, Variants.lookup V n = some υs := fun n υs₀ h =>
          Option.ne_none_iff_exists'.mp fun e => by simp [(hnone n).mp e] at h
        refine .variants rfl rfl (by omega)
          (fun j hj => (hcompat j (by omega)).symm.trans (hτ₁ j (by omega) (by omega)))
          (by omega) (fun n => (hnone n).symm.trans (hnone₁ n))
          (fun n υs₀ υs₁ h₀ h₁ => ?_) (fun n υs₀ υs₁ h₀ h₁ k hk hk' => ?_)
        · obtain ⟨υs, h⟩ := base n υs₀ h₀
          exact (hlenυ n υs υs₀ ⟨h, h₀⟩).symm.trans (hlenυ₁ n υs υs₁ h h₁)
        · obtain ⟨υs, h⟩ := base n υs₀ h₀
          have hl₀ := hlenυ n υs υs₀ ⟨h, h₀⟩
          have hm := Variants.lookup_mem h
          have hk₀ : k < υs.length := by omega
          exact ih n υs υs₀ ⟨h, h₀⟩ k hk₀ hk
            (by
              have := Tys.nodes_getElem_le _ k hk₀
              have := Variants.nodes_le_of_mem hm
              omega)
            (hwV.2.2 υs hm _ (List.getElem_mem hk₀))
            (Variants.LC_iff.mp hl.2 υs hm _ (List.getElem_mem hk₀))
            (hends₁ n υs υs₁ h h₁ k hk₀ (by omega))
    | @fnPtr Ξ' Γ'' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs₀ he₀ he₁ hfr₀ hΓ'' hlen hlen' hends hτs'
        hend hτ'₀ hC hC' _ _ =>
        intro hn hw hl τ₁ h₁
        have h₀ : τ.EndLifetimes D Ξ' τ' :=
          .fnPtrOld he₀ he₁ hfr₀ hΓ'' hlen hlen' hends hτs' hend hτ'₀ hC hC'
        subst he₀
        have hwf : (Ty.fnPtr n C τs τ₀).WellFormedLayout D Δ :=
          Ty.WellFormedLayout.iff_closed_L.mpr ⟨hl, hw⟩
        simp only [Ty.nodes] at hn
        obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ'.lifetimes ∪
          (Ty.fnPtr n C τs τ₀).lifetimes ∪ τ'.fullLifetimes ∪ τ₁.fullLifetimes) n
        obtain ⟨es, e₀, hlenE, hendsE, hendE₀, -, hτ'eq⟩ := h₀.fnPtr_at hD hw hl (βs := βs)
          (hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx])))
        obtain ⟨ss, s₀, hlenS, hendsS, hendS₀, -, hτ₁eq⟩ := h₁.fnPtr_at hD hw hl (βs := βs)
          (hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx])))
        obtain ⟨-, hwS, hwS₀⟩ := hwf.fnPtr_at hD hfr.1
        have hnodes : ∀ c : Ty, (c.open (βs.map some)).nodes = c.nodes := fun c => by
          simp only [Ty.nodes_openLft]
        have key : ∀ k (hk : k < τs.length),
            Ty.LayoutEquivalent D (es[k]'(hlenE ▸ hk)) (ss[k]'(hlenS ▸ hk)) :=
          fun k hk => IH (hendsE k hk)
            (by rw [hnodes]; have := Tys.nodes_getElem_le τs k hk; omega)
            (hwS _ (List.getElem_mem hk)).toL (hwS _ (List.getElem_mem hk)).closed (hendsS k hk)
        have key₀ := IH hendE₀ (by rw [hnodes]; omega) hwS₀.toL hwS₀.closed hendS₀
        have hce : ∀ k (hk : k < τs.length), (es[k]'(hlenE ▸ hk)).Closed := fun k hk =>
          (hendsE k hk).closed hD (hwS _ (List.getElem_mem hk)).closed
        have hcs : ∀ k (hk : k < τs.length), (ss[k]'(hlenS ▸ hk)).Closed := fun k hk =>
          (hendsS k hk).closed hD (hwS _ (List.getElem_mem hk)).closed
        have hce₀ : e₀.Closed := hendE₀.closed hD hwS₀.closed
        have hcs₀ : s₀.Closed := hendS₀.closed hD hwS₀.closed
        have hlE : τs.length = es.length := hlenE
        have hlS : τs.length = ss.length := hlenS
        subst hτ'eq hτ₁eq
        -- the pointers are closed at `β⃗`, which therefore occurs nowhere in them
        have hfr' : ∀ a ∈ βs, a ∉ (Ty.fnPtr n (LftOptConstraint.close βs
              (endConstraints (Ξ'.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
            (es.map (Ty.close βs)) (e₀.close βs)).fullLifetimes ∪
            (Ty.fnPtr n (LftOptConstraint.close βs
              (endConstraints (Ξ'.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
            (ss.map (Ty.close βs)) (s₀.close βs)).fullLifetimes := fun a ha h => by
          rcases Finset.mem_union.mp h with h | h
          · exact Ty.not_mem_fullLifetimes_fnPtr_closeBody ha n _ _ _ h
          · exact Ty.not_mem_fullLifetimes_fnPtr_closeBody ha n _ _ _ h
        refine Ty.LayoutEquivalent.fnPtr_fresh (by simp; omega) βs hfr.1 hfr.2.1 hfr'
          (fun k hk => ?_) ?_
        · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
          simp only [List.getElem_map]
          rw [Ty.openBody_closeBody βs (hce k hk'), Ty.openBody_closeBody βs (hcs k hk')]
          exact key k hk'
        · rw [Ty.openBody_closeBody βs hce₀, Ty.openBody_closeBody βs hcs₀]
          exact key₀

/-- Ending lifetimes preserves well-formedness, closedness included. -/
theorem Ty.EndLifetimes.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : τ.EndLifetimes D Γ τ') (hD : D.WellFormed) (hw : τ.WellFormed D Δ) :
    τ'.WellFormed D Δ :=
  Ty.WellFormed.iff_closed_L.mpr
    ⟨h.closed hD hw.closed, (h.wellFormedL_compat hD).1.mp hw.toL⟩

/-- `AnnOk` for the endings of the arguments of a declared type (endings keep
    well-formedness). -/
theorem AnnOk.of_ends {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {Γ : LftCtx} {τs τs' : List Ty}
    (hlenT : T_d.typeVars.length = τs.length) (hlen : τs.length = τs'.length)
    (hwf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (hends : ∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) :
    AnnOk D T_d T_d.tyVarCtx Δ τs' :=
  AnnOk.of_positional (hlenT.trans hlen)
    (fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (hends j (by omega)).wf_fwd hD (hwf j (by omega)))
/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.** `End-Bottom` may replace a bottom's annotation by
    any compatible type, so two endings of the same type need not be syntactically equal,
    but they are layout equivalent (`Ty.EndLifetimes.layoutEquivalentAux`); the type is
    closed outside its layout annotations. -/
theorem Ty.EndLifetimes.relatedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Ty}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedL D Δ → τ.ClosedIn [] →
      ∀ {τ₁ : Ty}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  intro hw hl τ₁ h₁
  have hle := Ty.EndLifetimes.layoutEquivalentAux hD (Δ := Δ) τ.nodes h₀ (Nat.le_refl _)
    hw hl h₁
  have hw₀ := (h₀.wellFormedL_compat hD).1.mp hw
  have hw₁ := (h₁.wellFormedL_compat hD).1.mp hw
  have hl₀ := h₀.closed hD hl
  have hl₁ := h₁.closed hD hl
  obtain ⟨s₀, s₁⟩ := hle.subtypeRecCS hD .regular Δ Γ ∅ hl₀ hl₁ hw₀ hw₁
  obtain ⟨t₀, t₁⟩ := hle.subtypeRecCS hD .shared Δ Γ ∅ hl₀ hl₁ hw₀ hw₁
  exact ⟨s₀, s₁, t₀, t₁⟩


/-- Every value has *some* ending: `Ty.EndLifetimes` is total. This is what
    lets `Subtype-Forgettable` pick an ending for the intermediate type it
    quantifies over. -/
private theorem Tys.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ (τs : List Ty), (∀ τ ∈ τs, ∃ τ', Ty.EndLifetimes D Ξ τ τ') →
      ∃ τs' : List Ty, ∃ _hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), Ty.EndLifetimes D Ξ τs[i] τs'[i] := by
  intro τs
  induction τs with
  | nil => intro _; exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | cons τ τs ihTail =>
      intro hs
      obtain ⟨τ', hτ⟩ := hs τ (by simp)
      obtain ⟨τs', hlen, hends⟩ := ihTail (fun w hw => hs w (by simp [hw]))
      refine ⟨τ' :: τs', by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact hτ
      | succ i =>
          simpa only [List.getElem_cons_succ] using hends i (by simpa using hi)

private theorem Ty.exists_endLifetimesAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Ξ : LftCtx) :
    ∀ τ : Ty, τ.LCv [] → τ.WellFormed D Δ → ∃ τ', Ty.EndLifetimes D Ξ τ τ' := by
  intro τ
  revert Ξ
  induction τ using Ty.induct_open with
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      have hw' := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.2.1
      obtain ⟨p, hp⟩ := ihp Ξ hl.2.1 hw'.2.2.1
      obtain ⟨c, hc⟩ := ihc Ξ hl.2.2.1 hw'.2.2.2.1
      obtain ⟨f, hf⟩ := ihf Ξ hl.2.2.2.2 hw'.2.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resLoan (LftCtx.endLft Ξ a) p c (LftCtx.endLft Ξ b) f,
        .resLoan rfl rfl rfl rfl hp hc hf⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      have hw' := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.1
      obtain ⟨p, hp⟩ := ihp Ξ hl.2.1 hw'.2.1
      obtain ⟨f, hf⟩ := ihf Ξ hl.2.2.2 hw'.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resBorrow (LftCtx.endLft Ξ a) p (LftCtx.endLft Ξ b) f,
        .resBorrow rfl rfl rfl rfl hp hf⟩
  | lit l => intro Ξ _ _; exact ⟨.lit l, .lit rfl rfl⟩
  | symbolic s l => intro Ξ _ _; exact ⟨.symbolic s l, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      have hw' := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨τ'₀, h₀⟩ := ih₀ Ξ hl.1 hw'.2.1
      obtain ⟨τ'₁, h₁⟩ := ih₁ Ξ hl.2 hw'.2.2
      exact ⟨.ifThenElse s τ'₀ τ'₁, .ifThenElse rfl rfl h₀ h₁⟩
  | var name => intro Ξ _ _; exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      intro Ξ hl hw
      simp only [Ty.LCv, Tys.LCv_iff] at hl
      have hw' := Ty.WellFormed.tuple_iff.mp hw
      obtain ⟨τs', hlen, hends⟩ :=
        Tys.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ Ξ (hl τ hτ) (hw' τ hτ))
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      have hw' := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨p', hp⟩ := ihp Ξ hl.2.1 hw'.2.1
      obtain ⟨c', hc⟩ := ihc Ξ hl.2.2 hw'.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow a p' c', .mutBorrowLive rfl rfl (LftLiveOpt.of_not_dead hm) hp hc⟩
  | shrBorrow α τ₀ ih =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2 (Ty.WellFormed.shrBorrow_iff.mp hw).1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow a τ', .shrBorrowLive rfl rfl (LftLiveOpt.of_not_dead hm) h⟩
  | mutLoan α τ₀ ih =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2 (Ty.WellFormed.mutLoan_iff.mp hw).1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan a τ', .mutLoanLive rfl rfl (LftLiveOpt.of_not_dead hm) h⟩
  | shrLoan α τ₀ ih =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2 (Ty.WellFormed.shrLoan_iff.mp hw).1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan a τ', .shrLoanLive rfl rfl (LftLiveOpt.of_not_dead hm) h⟩
  | box τ₀ ih =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      obtain ⟨τ', h⟩ := ih Ξ hl (Ty.WellFormed.box_iff.mp hw)
      exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      intro Ξ hl hw
      simp only [Ty.LCv, Tys.LCv_iff] at hl
      have hw' := (Ty.WellFormed.adt_iff.mp hw).2.1
      rw [← LftVar.map_ofOpt_toFree?_of_closed hl.1]
      obtain ⟨τs', hlen, hends⟩ :=
        Tys.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ Ξ (hl.2 τ hτ) (hw' τ hτ))
      exact ⟨.adt T (((αs.map LftVar.toFree?).map (LftCtx.endLft Ξ)).map LftVar.ofOpt) τs',
        .adt rfl rfl (by simp) (fun i hi => by simp) hlen hends⟩
  | cons T n τs υs ihτ ihυ =>
      intro Ξ hl hw
      simp only [Ty.LCv, Tys.LCv_iff] at hl
      have hw' := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨υs', hlenυ, hendsυ⟩ :=
        Tys.exists_endLifetimes Ξ υs (fun υ hυ => ihυ υ hυ Ξ (hl υ hυ) (hw'.2.2 υ hυ))
      exact ⟨.cons T n τs υs',
        .cons rfl rfl rfl (fun _ _ => .refl) hlenυ hendsυ⟩
  | variants T τs V _ ihV =>
      intro Ξ hl hw
      simp only [Ty.LCv] at hl
      have hlV := Variants.LCv_iff.mp hl
      have hw' := (Ty.WellFormed.variants_inv hw).2
      obtain ⟨W, hW, hnone, hP⟩ := Variants.exists_choice (V := V)
        (P := fun n k y => ∀ υs, Variants.lookup V n = some υs → ∀ hk : k < υs.length,
          Ty.EndLifetimes D Ξ υs[k] y)
        (fun n υs hn k hk => by
          have hm := Variants.lookup_mem hn
          obtain ⟨y, hy⟩ := ihV υs hm _ (List.getElem_mem hk) Ξ
            (hlV υs hm _ (List.getElem_mem hk)) (hw' n υs hn k hk)
          refine ⟨y, fun υs₁ e _ => ?_⟩
          obtain rfl := Option.some.inj (hn.symm.trans e)
          exact hy)
      exact ⟨.variants T τs W, .variants rfl rfl rfl (fun _ _ => .refl) hW.symm hnone
        (fun n υs ws h => ((hP n υs ws h.1 h.2).1).symm)
        (fun n υs ws h k hk hk' => (hP n υs ws h.1 h.2).2 k hk' υs h.1 hk)⟩
  | bot τ₀ _ =>
      intro Ξ _ hw
      exact ⟨.bot τ₀, .bot rfl rfl (.refl)⟩
  | fnPtr n C τs τ₀ _ _ hopen =>
      intro Ξ hl hw
      simp only [Ty.LCv, Tys.LCv_iff] at hl
      obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ.lifetimes ∪ (Ty.fnPtr n C τs τ₀).lifetimes) n
      have hβ : (βs.map some).length = n := by simp [hfr.1]
      have hwo := Ty.WellFormed.fnPtr_at hD hw hfr.1
      obtain ⟨hopens, hopen₀⟩ := hopen 0 (βs.map some)
      obtain ⟨τs'', hlen, hends⟩ := Tys.exists_endLifetimes (D := D) (Ξ.addLives βs)
        (τs.map (·.open (βs.map some))) (fun τ hτ => by
          obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hτ
          exact hopens τ' hτ' _ (Ty.LCv_openBody hβ (hl.2.1 τ' hτ')) (hwo.2.1 τ' hτ'))
      obtain ⟨τ''₀, hend₀⟩ := hopen₀ (Ξ.addLives βs) (Ty.LCv_openBody hβ hl.2.2) hwo.2.2
      simp only [List.length_map] at hlen
      exact ⟨_, .fnPtrOld rfl rfl hfr rfl hlen (τs' := τs''.map (Ty.close βs)) (by simp [hlen])
        (fun k hk => by
          have := hends k (by simpa using hk)
          rwa [List.getElem_map] at this)
        (fun k hk => by simp only [List.getElem_map]) hend₀ rfl
        (LftVarConstraint.closed_openBody_of_closedIn hfr.1 hl.1) rfl⟩

/-- Every well-formed value has *some* ending: End-Cons and End-Bottom ask their
    annotations to be well formed. -/
theorem Ty.exists_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Ξ : LftCtx) (τ : Ty) (hw : τ.WellFormed D Δ) : ∃ τ', Ty.EndLifetimes D Ξ τ τ' :=
  Ty.exists_endLifetimesAux hD Ξ τ (Ty.ClosedIn.toLCv hw.closed) hw

/-! ### Closedness of endings

Compatible and shared-subtyping-related types are closed together
(`Compat.closed_iff`, `SharedSubtype.closed_iff`, in `BC/Proofs/CompatClosed.lean`). -/

/-! ### Endings of sanitized values -/


/-- Ending contexts are invariant under renaming along a permutation. -/
private theorem EndCtx.substLifetimes (ρ : Equiv.Perm Lifetime) {Γ Γ' Ξ : LftCtx}
    (h : EndCtx Γ Γ' Ξ) :
    EndCtx (Γ.substLifetimes ρ) (Γ'.substLifetimes ρ) (Ξ.substLifetimes ρ) := by
  refine ⟨fun {a b} hle => ?_, fun {a} hd => ?_⟩
  · have hle' : LftLe Γ (a.map ρ.symm) (b.map ρ.symm) := by
      simpa using LftLe.substLifetimes ρ.symm hle
    have := LftLe.substLifetimes ρ (h.lftLe hle')
    rw [← LftCtx.endLft_substLifetimes, ← LftCtx.endLft_substLifetimes] at this
    simpa [Option.map_map] using this
  · have hd' : LftDead Γ (a.map ρ.symm) := by
      simpa using LftDead.substLifetimes ρ.symm hd
    have := LftDead.substLifetimes ρ (h.lftDead hd')
    rw [← LftCtx.endLft_substLifetimes] at this
    simpa [Option.map_map] using this

/-- Opening a binder with lifetimes fresh for the ending context: the ending of the
    opened context relates the opened source context to the opened target context
    under the ended constraints. -/
private theorem EndCtx.extend {Γ Γt Ξ : LftCtx} (h : EndCtx Γ Γt Ξ) {ηs : List Lifetime}
    (hηΞ : ∀ η ∈ ηs, η ∉ Ξ.live) (hηΓ : ∀ η ∈ ηs, η ∉ Γ.live) (C : List LftOptConstraint) :
    EndCtx (Γ.extend ηs C) (Γt.extend ηs (endConstraints (Ξ.addLives ηs) C))
      (Ξ.addLives ηs) := by
  have himg : ∀ (a : Option Lifetime), ∀ η ∈ ηs, Ξ.endLft a ≠ some η := by
    intro a η hη heq
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.emptyDead] at heq
    · by_cases hd : LftDead Ξ (some x)
      · simp [LftCtx.endLft, hd] at heq
      · simp only [LftCtx.endLft, ite_eq_right hd, Option.some.injEq] at heq
        subst heq
        exact hηΞ x hη (by simpa [LftLive] using hd)
  have hagree : ∀ (a : Option Lifetime), (∀ η ∈ ηs, a ≠ some η) →
      (Ξ.addLives ηs).endLft a = Ξ.endLft a := by
    intro a ha
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.emptyDead]
    · have hx : x ∉ ηs := fun hx => ha x hx rfl
      have hiff : LftDead (Ξ.addLives ηs) (some x) ↔ LftDead Ξ (some x) := by
        simp only [LftDead.some_iff, LftLive, LftCtx.addLives, LftCtx.extend_nil_live]
        tauto
      simp only [LftCtx.endLft, hiff]
  have hfree : ∀ x, (Ξ.addLives ηs).endLft (some x) = none ∨
      ∃ y, (Ξ.addLives ηs).endLft (some x) = some y := by
    intro x
    rcases (Ξ.addLives ηs).endLft (some x) with _ | y
    · exact Or.inl rfl
    · exact Or.inr ⟨y, rfl⟩
  have hm := LftCtx.extend_map (Γ_d := Γ) (Γ := Γt) (βs := ηs) (C := C)
    ((Ξ.addLives ηs).endLft) Ξ.endLft h.lftLe h.lftDead himg hagree hfree hηΓ
  exact ⟨hm.1, hm.2⟩

/-! ### Transporting subtyping along lifetime ending

The theorems in this section exist solely to support the strong-ending
development below (`Ty.endLifetimes_strongEnd` and
`Env.regularEndingBelowStrongEnding`); they have no other consumers.

`End-Bottom` may replace a bottom's annotation by any compatible type, so two
endings of the same type need not be equal and these transport theorems can no
longer rely on determinism. They need the source to be well formed: the
`Compat` premises of the borrow rules are only derivable for a constructor
application whose fields match its declaration. **Do not use
`BC.Ty.WellFormed` outside the strong-ending development.**

    Proven together with `Subtype.endTransport`, as `SharedSubtype` and `Subtype`
    are defined in the same mutual block. -/
/-- The instantiated field types of a well-formed, locally closed ADT are
    locally closed. -/
private theorem fieldTypes_LC_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs τf : List Ty} (hd : D.HasTypeDecl T T_d)
    (hl : (Ty.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hf : T_d.fieldTypes n αs τs = τf) :
    ∀ k (hk : k < τf.length), τf[k].ClosedIn [] := by
  subst hf
  intro k hk
  exact (TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hl) k hk).closed

set_option hygiene false in
/-- The well-formedness of the target-side component of a premise, read from
    the well-formedness `hwT` of the target. -/
local macro "wfr_close" : tactic => `(tactic| first
  | assumption
  | (simp only [Ty.WellFormedL.tuple_iff, Ty.WellFormedL.mutBorrow_iff,
      Ty.WellFormedL.shrBorrow_iff, Ty.WellFormedL.mutLoan_iff,
      Ty.WellFormedL.shrLoan_iff, Ty.WellFormedL.box_iff,
      Ty.WellFormedL.resLoan_iff, Ty.WellFormedL.resBorrow_iff,
      Ty.WellFormedL.bot_iff, Ty.WellFormedL.fnPtr_iff,
      Ty.WellFormedL.ifThenElse_iff] at hwT ⊢
     first | assumption | simp_all))

/-- `Ty.EndLifetimes.relatedRec`, in every mode and at every `Α`. -/
private theorem Ty.EndLifetimes.relatedRecM {D : DeclCtx} (hD : D.WellFormed)
    (m : SubtypeMode) {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {Ξ : LftCtx} {τ τ₀ : Ty}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedL D Δ → τ.ClosedIn [] →
      ∀ {τ₁ : Ty}, τ.EndLifetimes D Ξ τ₁ →
      SubtypeM D Δ Γ Α m τ₀ τ₁ ∧ SubtypeM D Δ Γ Α m τ₁ τ₀ := by
  intro hw hl τ₁ h₁
  have hle := Ty.EndLifetimes.layoutEquivalentAux hD (Δ := Δ) τ.nodes h₀ (Nat.le_refl _)
    hw hl h₁
  exact hle.subtypeRecCS hD m Δ Γ Α (h₀.closed hD hl) (h₁.closed hD hl)
    ((h₀.wellFormedL_compat hD).1.mp hw) ((h₁.wellFormedL_compat hD).1.mp hw)

/-- `Subtype.fnPtr_endTransport`, in every mode. -/
private theorem SubtypeM.fnPtr_endTransportM {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} {Α : LftSet} {m : SubtypeMode} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ₀ τ'₀ σ₀ σ₁ : Ty}
    (hsrc : ∀ Α₀ : LftSet, SubtypeM D Δ Γ Α₀ m (.fnPtr n C τs τ₀) (.fnPtr n' C' τs' τ'₀))
    (hctx : EndCtx Γ Γ' Ξ)
    (hw₀ : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ) (hl₀ : (Ty.fnPtr n C τs τ₀).ClosedIn [])
    (hw₁ : (Ty.fnPtr n' C' τs' τ'₀).WellFormedL D Δ)
    (hl₁ : (Ty.fnPtr n' C' τs' τ'₀).ClosedIn [])
    (h₀ : (Ty.fnPtr n C τs τ₀).EndLifetimes D Ξ σ₀)
    (h₁ : (Ty.fnPtr n' C' τs' τ'₀).EndLifetimes D Ξ σ₁) :
    SubtypeM D Δ Γ' (Α.image Ξ.endLft) m σ₀ σ₁ := by
  obtain ⟨ρ, hρ, hcof⟩ := EndCollapse.exists Γ' Ξ
  have hfix : (Α.image Ξ.endLft).image (Option.map ρ) = Α.image Ξ.endLft := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun a _ => hρ.map_endLft a)
  have hXY := (hsrc (Α.image Ξ.endLft)).collapse (LftMorph.ofEndCollapse hctx hρ hcof)
  rw [hfix] at hXY
  exact SubtypeM.trans (hρ.subtype_fnPtr hD hw₀ hl₀ h₀ _ m).1
    (SubtypeM.trans hXY (hρ.subtype_fnPtr hD hw₁ hl₁ h₁ _ m).2)

/-- Eliminating an induction hypothesis of a split recursor at a mode index that is not a
    constructor (`adt_mode(T_d, j, m)`), into a statement indexed by the mode. -/
private theorem SubtypeMode.casesOn_elimEnd {Q : SubtypeMode → Prop} {M : SubtypeMode}
    {x : Q M} {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    {R : SubtypeMode → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hr : ∀ x, pr x → R .regular) (hs : ∀ x, ps x → R .shared)
    (hf : ∀ x, pf x → R .fnptr) : R M := by
  cases M with
  | regular => exact hr x h
  | shared => exact hs x h
  | fnptr => exact hf x h

/-- **Transport along lifetime ending, between sanitized endpoints.** The
    induction runs on derivations between well-formed, locally closed values
    (`subtypeBlock_closedRec`): the closedness of the compared values is what
    relates two endings of the same value (`Ty.EndLifetimes.relatedRec`).
    `Subtype-Trans` picks an ending of the intermediate value
    (`Ty.exists_endLifetimes`), which is closed. -/
private theorem subtypeBlock_endTransportSanitized {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Ty}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Ty}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ τ'₀ → (w.sanitize []).EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, SubtypeM D Δ Γ Α .fnptr v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        SubtypeM D Δ Γ' (Α.image (LftCtx.endLft Ξ)) .fnptr σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ))
          inside σ₁) := by
  refine subtypeBlock_closedRecD (Δ := Δ) hD
      (fun Γ τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ τ'₀ → τ₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁)
      (fun Γ p τ τ' =>
        ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
      (fun Γ p τ τ' =>
        ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        SubtypeM D Δ Γ' (Α.image (LftCtx.endLft Ξ)) .fnptr σ₀ σ₁)
      (fun Γ p τ τ' =>
        ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeMV D Δ Γ' .fnptr p σ₀ σ₁)
      (fun Γ Α inside τ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ₁)
      (fun hwu hwv _ hcu hcv _ d h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        have hwm := d.wf_fwd hD (hwu.toWF hcu)
        obtain ⟨m, hm⟩ := Ty.exists_endLifetimes hD Ξ _ hwm
        exact SubtypeM.trans (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      (fun hwu hwv _ hcu hcv _ d h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        have hwm := d.wf_fwd hD (hwu.toWF hcu)
        obtain ⟨m, hm⟩ := Ty.exists_endLifetimes hD Ξ _ hwm
        exact SubtypeM.trans (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      (fun hwu hwv _ hcu hcv _ d h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        have hwm := d.wf_fwd hD (hwu.toWF hcu)
        obtain ⟨m, hm⟩ := Ty.exists_endLifetimes hD Ξ _ hwm
        exact SubtypeM.trans (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sVariants ?sConsVariants ?sVariantsCons ?sVariantsAdt
          ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight
            ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
          ?consVariants ?variantsCons ?variantsAdt ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnVariants ?fnConsVariants
          ?fnVariantsCons ?fnVariantsAdt ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse ?fVariants
  case sVariants | variants | fnVariants =>
    intros; intros
    rename_i T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen0
      hcomp ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
    subst he₀ he₁ hσ
    obtain ⟨τe₀, Ve₀, ho₀, hlenτ₀, hτ₀, hV₀, hnone₀, hlenυ₀, hends₀⟩ :=
      Ty.EndLifetimes.variants_inv h₀
    obtain ⟨τe₁, Ve₁, ho₁, hlenτ₁, hτ₁, hV₁, hnone₁, hlenυ₁, hends₁⟩ :=
      Ty.EndLifetimes.variants_inv h₁
    subst ho₀ ho₁
    have hwV := Ty.WellFormedL.variants_iff.mp hw
    have hwV' := Ty.WellFormedL.variants_iff.mp hwT
    have hlS' := hlS
    have hlT' := hlT
    simp only [Ty.ClosedIn] at hlS' hlT'
    have hcτ' := Tys.LC_iff.mp hlT'.1
    have base₀ : ∀ n υe, Variants.lookup Ve₀ n = some υe →
        ∃ υs, Variants.lookup V n = some υs := fun n υe h =>
      Option.ne_none_iff_exists'.mp fun e => by simp [(hnone₀ n).mp e] at h
    have base₁ : ∀ n υe, Variants.lookup Ve₁ n = some υe →
        ∃ υs', Variants.lookup V' n = some υs' := fun n υe h =>
      Option.ne_none_iff_exists'.mp fun e => by simp [(hnone₁ n).mp e] at h
    have hwτe : ∀ v ∈ τe₁, v.WellFormedLayout D Δ := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hj' : j < τs'.length := by omega
      have hc := (Compat.closed_iff hD (hτ₁ j hj' hj)).mp (hcτ' _ (List.getElem_mem hj'))
      exact ((Compat.wellFormedL_iff hD (hτ₁ j hj' hj) (hcτ' _ (List.getElem_mem hj'))).mp
        (hwV'.1 _ (List.getElem_mem hj'))).toLayout hc
    have hFF : ∀ n k (hk' : k < (T_d.ctor n).fields.length),
        Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τe₁) (T_d.ctor n).fields[k])
          (Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor n).fields[k]) := by
      intro n k hk'
      have hkf : k < (T_d.fieldTypes n T_d.emptyLftArgs τe₁).length := by
        rw [TypeDecl.length_fieldTypes]
        exact hk'
      have hkf' : k < (T_d.fieldTypes n T_d.emptyLftArgs τs').length := by
        rw [TypeDecl.length_fieldTypes]
        exact hk'
      have h := TypeDecl.fieldTypes_compat_of_args hD hd (by omega) (by omega) hwτe
        (fun v hv => (hwV'.1 v hv).toLayout (hcτ' v hv)) (fun j hj => (hτ₁ j (by omega) hj).symm)
        k hkf hkf'
      rwa [TypeDecl.getElem_fieldTypes hkf hk', TypeDecl.getElem_fieldTypes hkf' hk'] at h
    refine .variants rfl rfl hd (by omega) (by omega)
      (fun j hj => (hτ₀ j (by omega) hj).symm.trans
        ((hargs j (by omega)).trans (hτ₁ j (by omega) (by omega))))
      (by omega) (by omega)
      (fun n h e => ?_) (fun n υe₀ υe₁ h => ?_)
      (fun n υe₀ υe₁ h k hk hk' => ?_) rfl (fun n υe₁ h => ?_) (fun n υe₁ h k hk hk' => ?_)
    · exact hnone n (fun e' => h ((hnone₀ n).mp e')) ((hnone₁ n).mpr e)
    · obtain ⟨υs, e₀⟩ := base₀ n υe₀ h.1
      obtain ⟨υs', e₁⟩ := base₁ n υe₁ h.2
      exact (hlenυ₀ n υs υe₀ e₀ h.1).symm.trans
        ((hlenυ n υs υs' ⟨e₀, e₁⟩).trans (hlenυ₁ n υs' υe₁ e₁ h.2))
    · obtain ⟨υs, e₀⟩ := base₀ n υe₀ h.1
      obtain ⟨υs', e₁⟩ := base₁ n υe₁ h.2
      have l₀ := hlenυ₀ n υs υe₀ e₀ h.1
      have l₁ := hlenυ₁ n υs' υe₁ e₁ h.2
      have hk₀ : k < υs.length := by omega
      have hk₁ : k < υs'.length := by omega
      have hm := Variants.lookup_mem e₀
      have hm' := Variants.lookup_mem e₁
      exact ih n υs υs' ⟨e₀, e₁⟩ k hk₀ hk₁ (hwV.2.2 υs hm _ (List.getElem_mem hk₀))
        (hwV'.2.2 υs' hm' _ (List.getElem_mem hk₁))
        (Variants.LC_iff.mp hlS'.2 υs hm _ (List.getElem_mem hk₀))
        (Variants.LC_iff.mp hlT'.2 υs' hm' _ (List.getElem_mem hk₁)) hctx
        (hends₀ n υs υe₀ e₀ h.1 k hk₀ hk) (hends₁ n υs' υe₁ e₁ h.2 k hk₁ hk')
    · have e₀ : Variants.lookup V n = none := (hnone₀ n).mpr h.1
      obtain ⟨υs', e₁⟩ := base₁ n υe₁ h.2
      rw [← hlenυ₁ n υs' υe₁ e₁ h.2]
      exact hlen0 n υs' ⟨e₀, e₁⟩
    · have e₀ : Variants.lookup V n = none := (hnone₀ n).mpr h.1
      obtain ⟨υs', e₁⟩ := base₁ n υe₁ h.2
      have l₁ := hlenυ₁ n υs' υe₁ e₁ h.2
      have hk₁ : k < υs'.length := by omega
      have hm' := Variants.lookup_mem e₁
      exact (hFF n k hk').trans ((hcomp n υs' ⟨e₀, e₁⟩ k hk₁ hk').trans
        (((hends₁ n υs' υe₁ e₁ h.2 k hk₁ hk).wellFormedL_compat hD (Δ := Δ)
          (Variants.LC_iff.mp hlT'.2 υs' hm' _ (List.getElem_mem hk₁))).2
          (hwV'.2.2 υs' hm' _ (List.getElem_mem hk₁))))
  case sConsVariants | consVariants | fnConsVariants =>
    intros; intros
    rename_i T T_d n τs υs V he₀ he₁ hd hV hn hnone hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨τe₀, υe₀, ho₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ := Ty.EndLifetimes.cons_inv h₀
    obtain ⟨τe₁, Ve₁, ho₁, hlenτ₁, hτ₁, hV₁, hnone₁, hlenυ₁, hends₁⟩ :=
      Ty.EndLifetimes.variants_inv h₁
    subst ho₀ ho₁
    obtain ⟨υe₁, he⟩ := Option.ne_none_iff_exists'.mp
      (show Variants.lookup Ve₁ n ≠ none from fun e => by simp [(hnone₁ n).mpr e] at hn)
    have hl₁ := hlenυ₁ n υs υe₁ hn he
    have hwc := Ty.WellFormedL.cons_iff.mp hw
    have hlS' := hlS
    simp only [Ty.ClosedIn, Tys.LC_iff] at hlS'
    refine SubtypeM.trans (SubtypeM.cons rfl rfl (by omega)
      (fun j hj => (hendτ₀ j (by omega)).symm.trans (hτ₁ j (by omega) (by omega))) (by omega)
      (fun k hk => ?_))
      (SubtypeM.consVariants rfl rfl hd (by omega) he
        (fun n' hn' => (hnone₁ n').mp (hnone n' hn')))
    exact (Ty.EndLifetimes.relatedRecM hD _ (hendυ₀ k (by omega))
      (hwc.2.2 _ (List.getElem_mem (by omega))) (hlS'.2 _ (List.getElem_mem (by omega)))
      (hends₁ n υs υe₁ hn he k (by omega) (by omega))).1
  case sVariantsCons | variantsCons | fnVariantsCons =>
    intros; intros
    rename_i T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ _ ih hw hwT hlS hlT
      Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
    subst he₀ he₁
    obtain ⟨τe₀, Ve₀, ho₀, hlenτ₀, hτ₀, hV₀, hnone₀, hlenυ₀, hends₀⟩ :=
      Ty.EndLifetimes.variants_inv h₀
    obtain ⟨τe₁, υe₁, ho₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ := Ty.EndLifetimes.cons_inv h₁
    subst ho₀ ho₁
    obtain ⟨υe₀, he⟩ := Option.ne_none_iff_exists'.mp
      (show Variants.lookup Ve₀ n ≠ none from fun e => by simp [(hnone₀ n).mpr e] at hn)
    have hl₀ := hlenυ₀ n υs υe₀ hn he
    have hwV := Ty.WellFormedL.variants_iff.mp hw
    have hwc := Ty.WellFormedL.cons_iff.mp hwT
    have hlS' := hlS
    have hlT' := hlT
    simp only [Ty.ClosedIn] at hlS'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hlT'
    have hm := Variants.lookup_mem hn
    refine .variantsCons rfl rfl hd (by omega) (by omega)
      (fun j hj => (hτ₀ j (by omega) hj).symm.trans
        ((hargs j (by omega)).trans (hendτ₁ j (by omega))))
      he (fun n' hn' => (hnone₀ n').mp (hnone n' hn')) (by omega) (fun k hk => ?_)
    exact ih k (by omega) (hwV.2.2 υs hm _ (List.getElem_mem (by omega)))
      (hwc.2.2 _ (List.getElem_mem (by omega)))
      (Variants.LC_iff.mp hlS'.2 υs hm _ (List.getElem_mem (by omega)))
      (hlT'.2 _ (List.getElem_mem (by omega))) hctx
      (hends₀ n υs υe₀ hn he k (by omega) hk) (hendυ₁ k (by omega))
  case sVariantsAdt | variantsAdt | fnVariantsAdt =>
    intros; intros
    rename_i T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw hwT hlS
      hlT
      Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
    subst he₀ he₁ hσ
    obtain ⟨τe₀, Ve₀, ho₀, hlenτ₀, hτ₀, hV₀, hnone₀, hlenυ₀, hends₀⟩ :=
      Ty.EndLifetimes.variants_inv h₀
    obtain ⟨τe₁, ho₁, hlen₁, hend₁⟩ := Ty.EndLifetimes.adt_inv h₁
    subst ho₀ ho₁
    have hwV := Ty.WellFormedL.variants_iff.mp hw
    have hwa := Ty.WellFormedL.adt_iff.mp hwT
    obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
    obtain rfl := hda.unique hd
    have hlS' := hlS
    have hlT' := hlT
    simp only [Ty.ClosedIn] at hlS'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hlT'
    have hokf : SubstWfOk D T_da Δ _ _ :=
      ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
        (fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          exact ((hend₁ j (by omega)).wellFormedL_iff hD (hlT'.2 _ (List.getElem_mem
              (by omega)))).mp
            (hwa.2 _ (List.getElem_mem (by omega)))),
        List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
          simp only [List.getElem_map]
          exact ((hend₁ j (by simpa using hj)).shape).symm),
        hlT'.2,
        (fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          exact Ty.EndLifetimes.closed hD (hend₁ j (by omega))
            (hlT'.2 _ (List.getElem_mem (by omega))))⟩
    have hann := AnnOk.of_ends hD hlena hlen₁
      (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (hlT'.2 _ (List.getElem_mem hj))) hend₁
    have base₀ : ∀ n υe, Variants.lookup Ve₀ n = some υe →
        ∃ υs, Variants.lookup V n = some υs := fun n υe h =>
      Option.ne_none_iff_exists'.mp fun e => by simp [(hnone₀ n).mp e] at h
    refine .variantsAdt rfl rfl hd (by simpa [endLftArgs] using hα) (by omega) (by omega)
      (fun j hj => (hτ₀ j (by omega) hj).symm.trans ((hargs j (by omega)).trans
        (((hend₁ j (by omega)).wellFormedL_compat hD (Δ := Δ)
          (hlT'.2 _ (List.getElem_mem (by omega)))).2 (hwa.2 _ (List.getElem_mem (by omega))))))
      (by omega) (fun n υe h => ?_) rfl
      (fun n υe h => ?_) (fun n υe h k hk hk' => ?_)
    · obtain ⟨υs, e₀⟩ := base₀ n υe h
      exact hex n υs e₀
    · obtain ⟨υs, e₀⟩ := base₀ n υe h
      exact (hlenυ₀ n υs υe e₀ h).symm.trans (hlen n υs e₀)
    · obtain ⟨υs, e₀⟩ := base₀ n υe h
      have l₀ := hlenυ₀ n υs υe e₀ h
      have hk₀ : k < υs.length := by omega
      have hm := Variants.lookup_mem e₀
      have hkf : k < (T_da.fieldTypes n αs' τs').length := by
        rw [TypeDecl.length_fieldTypes]
        exact hk'
      have hkf' : k < (T_da.fieldTypes n (endLftArgs Ξ αs') τe₁).length := by
        rw [TypeDecl.length_fieldTypes]
        exact hk'
      obtain ⟨_, hendf⟩ := TypeDecl.fieldTypes_endLifetimes (n := n) (αs := αs')
        (hD.wellFormedCtors hd) hokf hann hlen₁ hend₁ rfl
      have hE := hendf k hkf
      have hwf := TypeDecl.fieldTypes_wellFormedL hD hd hwT k hkf (Tys.LC_iff.mpr hlT'.2)
      have hcf := fieldTypes_LC_of hD hd hlT hwT rfl k hkf
      rw [TypeDecl.getElem_fieldTypes hkf hk', TypeDecl.getElem_fieldTypes hkf' hk'] at hE
      rw [TypeDecl.getElem_fieldTypes hkf hk'] at hwf hcf
      exact ih n υs e₀ k hk₀ hk' (hwV.2.2 υs hm _ (List.getElem_mem hk₀)) hwf
        (Variants.LC_iff.mp hlS'.2 υs hm _ (List.getElem_mem hk₀)) hcf hctx
        (hends₀ n υs υe e₀ h k hk₀ hk) hE
  case fVariants =>
    intros; intros
    rename_i V hv hd hlenτd hVd hlend _ ih hw hlS Ξ _ _ _ hctx hend heq
    subst heq
    subst hv
    obtain ⟨τe, Ve, hout, hlenτ, _, hV, hnone, hlenυ, hends⟩ := Ty.EndLifetimes.variants_inv hend
    subst hout
    have hwV := Ty.WellFormedL.variants_iff.mp hw
    have hlS' := hlS
    simp only [Ty.ClosedIn] at hlS'
    have base : ∀ n υe, Variants.lookup Ve n = some υe →
        ∃ υs, Variants.lookup V n = some υs := fun n υe h =>
      Option.ne_none_iff_exists'.mp fun e => by simp [(hnone n).mp e] at h
    refine .variants rfl hd (hlenτd.trans hlenτ) (by omega) (fun n υe h => ?_)
      (fun n υe h k hk => ?_)
    · obtain ⟨υs, e⟩ := base n υe h
      exact (hlenυ n υs υe e h).symm.trans (hlend n υs e)
    · obtain ⟨υs, e⟩ := base n υe h
      have l := hlenυ n υs υe e h
      have hk₀ : k < υs.length := by omega
      have hm := Variants.lookup_mem e
      exact ih n υs e k hk₀ (hwV.2.2 υs hm _ (List.getElem_mem hk₀))
        (Variants.LC_iff.mp hlS'.2 υs hm _ (List.getElem_mem hk₀)) hctx
        (hends n υs υe e h k hk₀ hk) rfl
  case sLiteralValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      have ho₀ := h₀.lit_inv
      have ho₁ := h₁.lit_inv
      rw [ho₀, ho₁]
      exact .literalValue rfl rfl
  case sSymbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl (by decide)
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl (by decide)
        (ih (by simp) (by simp) (by simp [Ty.ClosedIn]) (by simp [Ty.ClosedIn]) hctx (.lit rfl
            rfl)
          (.lit rfl rfl))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀
          hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case sSharedResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hpc hc hf ihc ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀
          h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      exact .sharedResLoan rfl rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
        (ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀
            hec₁).of_empty_alpha
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀
            hep₁).of_empty_alpha
        (ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx
            hef₁ hef₀)
  case sSharedResLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      exact SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close) hef₁).2.2.1)
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      exact SubtypeM.trans (.resBorrowActivate rfl rfl (by decide) (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).2.2.1.of_empty_alpha)
  case sResLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Ty.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact SubtypeM.trans
        (.mutLoan rfl rfl (.refl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).2.2.1)
        (.resLoanDeadRight rfl rfl (by decide) (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.mutBorrow_iff.mp hw
      exact SubtypeM.trans
        (.mutBorrow rfl rfl (.refl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).2.2.1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case sRefl =>
      intros; intros; rename_i heq hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (h₀.relatedRec hD hw (by lcv_close) h₁).2.2.1
  case sMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp hinner ihp ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Ty.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp ((hp.wellFormedL_iff hD).mpr hwb.2.1) (by wfr_close) (by lcv_close) (by lcv_close) hctx
            hb_p ha_p)
        (ih hwb.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha_c
            hb_c).of_empty_alpha
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih (Ty.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
            hctx ha hb)
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx
            ha hb)
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ _ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact SubtypeM.shrLoan_shared (ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha hb)
  case sBox =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₀ with
      | box hsource hout₀ ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | box hsource hout₁ hb =>
          injection hsource
          subst_vars
          exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
            (by lcv_close) hctx ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sTuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₀ with
      | tuple hsource hout₀ hlenA ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | tuple hsource hout₁ hlenB hb =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenA.symm.trans (hlen.trans hlenB))
            (fun i hi =>
              ih i (by grind) (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (by wfr_close) (by lcv_close) (by lcv_close) hctx
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sSharedBot =>
      intros; intros; rename_i he₀ he₁ hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .sharedBotOld rfl rfl rfl
          (Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  case sSharedMutBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl (hctx.lftDead hdead)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case sSharedShrBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl (hctx.lftDead hdead)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeftOld rfl rfl (by decide)
        (hctx.lftDead hdead) (ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case sSharedShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SubtypeM.sharedShrLoanLeftOld rfl
      · rfl
      · rfl
      · exact ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
          hctx ha h₁
  case sSharedMutLoanRight =>
      intros; intros; rename_i v₀ v₁ α τ τ' he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SubtypeM.sharedMutLoanRightOld rfl
      · rfl
      · rfl
      · by_cases hm : LftDead Ξ α
        · have hkill := hctx.kill α
          simp [LftCtx.endLft, hm] at hkill
          simpa [LftCtx.endLft, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill
              h₀ hb
        · have hkill := hctx.kill α
          simp [LftCtx.endLft, hm] at hkill
          simpa [LftCtx.endLft, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill
              h₀ hb
  case sMutLoanRight =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutLoanRightOld rfl rfl
        (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRightOld rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close)
          hctx h₀ hb).of_empty_alpha
  case sAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Ty.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Ty.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adtOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · have hwj := (Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (n := j) (by omega))
        have hwj' := (Ty.WellFormedL.adt_iff.mp hwT).2 _
          (List.getElem_mem (n := j) (by omega))
        exact SubtypeMode.casesOn_elimEnd (R := fun a => SubtypeMV D Δ Γ' a _ _ _)
          (Q := fun a => SubtypeMV D Δ _ a _ _ _) (ih j (by omega))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁
        hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Ty.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Ty.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Ty.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case sConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ harity hex hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      -- The declared field types are instantiated at the *current* arguments,
      -- and `TypeDecl.fieldTypes_endLifetimes` says instantiation commutes
      -- with ending. No bottom-freedom condition is needed: `End-Bottom` may
      -- replace a bottom annotation by any compatible type, and
      -- instantiation preserves the layout.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Ty.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Ty.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      have hwa := Ty.WellFormedL.adt_iff.mp
        ((SubtypeM.consAdtOld rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields (by simpa using harity) hex).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₁
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₁) hlen₁
          hend₁ hf
      refine .consAdtOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_) (by omega) hex
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case sAdtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ harity hex hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Ty.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Ty.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Ty.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₀
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₀) hlen₀
          hend₀ hf
      refine .adtStructOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_) (by omega) hex
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Ty.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case sCovariant =>
      intros; intros; rename_i _ ih hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .covariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₀ hs₁)
  case sContravariant =>
      intros; intros; rename_i hs ih hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .contravariant (ih ((hs.wellFormedL_iff hD).mpr hwv) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx' hs₁ hs₀)
  case sInvariant =>
      intros; intros; rename_i hs _ ih ih' hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .invariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₀ hs₁)
        (ih' ((hs.wellFormedL_iff hD).mp hwv) (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₁
            hs₀)
  case sFnPtr =>
    intros; intros
    rename_i hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _
      hw₀ hw₁ hl₀ hl₁ Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    have hsrc := SubtypeM.fnPtrOld (Α := ∅) (m := .shared) hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ
      hΓ₃ hιlen hιlive hC hsat hargs hret
    obtain ⟨C₀, τs₀, τ₀, rfl, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hr₀
    obtain ⟨C₁, τs₁, τ₁, rfl, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hr₁
    exact SharedSubtype.fnPtr_endTransport hD hsrc hctx hw₀ hl₀ hw₁ hl₁ h₀ h₁
  case literalValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl (by decide)
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl (by decide)
        (ih (by simp) (by simp) (by simp [Ty.ClosedIn]) (by simp [Ty.ClosedIn]) hctx (.lit rfl
            rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀
          hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case fSymbolic =>
      intros; intros; rename_i he hw hlS Ξ Γ' σ₀ σ₁ hctx hend heq
      subst he; subst heq
      rw [hend.symbolic_inv]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; intros; rename_i he hs₀ hs₁ ih₀ ih₁ hw hlS Ξ Γ' σ₀ σ₁ hctx hend heq
      subst he; subst heq
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) hctx ha₀ rfl) (ih₁ hr.2.2 (by lcv_close) hctx
          ha₁ rfl)
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedL_iff hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case resBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hguard ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hfg := ih (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by
          lcv_close) hctx
        (Ty.EndLifetimes.mutBorrow_normalize hep₀ hec₀) rfl
      rw [Finset.image_empty] at hfg
      exact SubtypeM.trans (.resLoanActivate rfl rfl (by decide) (hctx.lftDead hd)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close)
            hef₁).1.of_empty_alpha)
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      exact SubtypeM.trans (.resBorrowActivate rfl rfl (by decide) (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).1.of_empty_alpha)
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Ty.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact SubtypeM.trans
        (.mutLoan rfl rfl (.refl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).1.of_empty_alpha)
        (.resLoanDeadRight rfl rfl (by decide) (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.mutBorrow_iff.mp hw
      exact SubtypeM.trans
        (.mutBorrow rfl rfl (.refl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case fResLoan =>
      intros; intros; rename_i hv _ _ ihc ihf hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := hend.resLoan_inv
      rw [ho]
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) hctx
          (Ty.EndLifetimes.mutBorrow_normalize hp hc) rfl)
        (ihf (Ty.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) hctx
          (Ty.EndLifetimes.mutLoan_normalize hf) rfl)
  case fResBorrow =>
      intros; intros; rename_i hv _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := hend.resBorrow_inv
      rw [ho]
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close) hctx
          (Ty.EndLifetimes.mutBorrow_normalize hf hp) rfl)
  case refl =>
      intros; intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.relatedRec hD hw (by lcv_close) h₁).1.of_empty_alpha
  case mutBorrow =>
      intros; intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((SubtypeM.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff hD).mp hw
      have hsp : _ := ihp (Ty.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hb_p ha_p
      have hsc : _ := ihc (Ty.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp
        (hsc.change_alpha hctx.filterLe)
  case shrBorrow =>
      intros; intros
      rename_i he₀ he₁ hle _ ihs hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ihs (Ty.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
            hctx ha hb)
  case mutLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Ty.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case shrLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoanOld rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      intros; intros
      rename_i he₀ he₁ hmem hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumedOld rfl rfl (by decide) (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close)
          (by lcv_close) hctx ha h₁)
  case box =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx ha hb)
  case tuple =>
      intros; intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Ty.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Ty.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros; intros
      rename_i he₀ he₁ hforget hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Ty.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .botOld rfl rfl (ihforget hw (by lcv_close) hctx h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw))) nofun
  case mutBorrowDeadRight =>
      intros; intros
      rename_i he₀ he₁ hdead hforget hpc hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv h₁
      rw [hout₁]
      exact .mutBorrowDeadRightOld rfl rfl (by decide)
        (hctx.lftDead hdead)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
        (hpc.endLifetimesRec hD (Ty.WellFormedL.mutBorrow_iff.mp hwT).2.1 hb_p hb_c)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case shrBorrowDeadRight =>
      intros; intros
      rename_i he₀ he₁ hdead hforget hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrBorrow_inv h₁
      rw [hout₁]
      exact .shrBorrowDeadRightOld rfl rfl (by decide)
        (hctx.lftDead hdead)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case mutLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeftOld rfl rfl (by decide)
        (hctx.lftDead hdead) (ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case shrLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeftOld rfl rfl (by decide)
        (hctx.lftDead hdead) (ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case mutLoanRightForget =>
      intros; intros
      rename_i he₀ he₁ hinner hforget ih ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRightForgetOld rfl rfl (by decide)
        (ih hw (by wfr_close) (by lcv_close) (by lcv_close) (hctx.kill _) h₀ hb)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
  case mutLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRightOld rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case shrLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRightOld rfl rfl hin
  case adt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Ty.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Ty.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adtOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · have hwj := (Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (n := j) (by omega))
        have hwj' := (Ty.WellFormedL.adt_iff.mp hwT).2 _
          (List.getElem_mem (n := j) (by omega))
        exact SubtypeMode.casesOn_elimEnd (R := fun a => SubtypeMV D Δ Γ' a _ _ _)
          (Q := fun a => SubtypeMV D Δ _ a _ _ _) (ih j (by omega))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
  case cons =>
      intros; intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Ty.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Ty.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Ty.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ harity hex hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Ty.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Ty.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      have hwa := Ty.WellFormedL.adt_iff.mp
        ((SubtypeM.consAdtOld rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields (by simpa using harity) hex).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₁
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₁) hlen₁
          hend₁ hf
      refine .consAdtOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_) (by omega) hex
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ harity hex hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Ty.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Ty.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Ty.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₀
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₀) hlen₀
          hend₀ hf
      refine .adtStructOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_) (by omega) hex
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Ty.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
  case contravariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedL_iff hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx h₁ h₀)
  case invariant =>
      intros; intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
        (ih' ((hsub.wellFormedL_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx h₁
            h₀)
  case fSubtype =>
      intros; intros
      rename_i ht _ iht ihf hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      have hlT := (ht.closed_iff hD).mp hlS
      have hwT := (ht.wellFormedL_iff hD hlS).mp hw
      obtain ⟨m, hm⟩ := Ty.exists_endLifetimes hD Ξ _ (hwT.toWF hlT)
      exact .subtype (iht hw hwT hlS hlT hctx hend hm) (ihf hwT hlT hctx hm rfl)
  case fVar =>
      intros; intros
      rename_i hv hconstraint hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Ty.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint
  case fBox =>
      intros; intros
      rename_i hv hinner ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Ty.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih (Ty.WellFormedL.box_iff.mp hw) (by lcv_close) hctx ha rfl)
  case fTuple =>
      intros; intros
      rename_i hv hsubs ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Ty.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by lcv_close) hctx (ha i (by omega)) rfl)
  case fLit =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Ty.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fMutBorrow =>
      intros; intros
      rename_i hv hsub hcurrent ihsub ihcurrent hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Ty.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Ty.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl
        (ihsub hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close) (hctx.kill _) hc hp)
        ((ihcurrent hwb.2.2 (by lcv_close) hctx hc rfl).change_alpha
          (LftSet.Retarget.of_mem_or_dead hctx.filterLe))
  case fShrBorrow =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Ty.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Ty.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hctx houtInner
          rfl)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Ty.EndLifetimes.shrLoan_inv hend
      rw [hout]
      have hin := ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hctx houtInner rfl
      rw [Finset.image_insert] at hin
      refine .shrLoanOld rfl hin ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨LftCtx.endLft Ξ γ,
          Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case fAdt =>
      intros; intros
      rename_i hv hd hlenα hlenτ hlft hvars ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Ty.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC =>
          ih j (by omega) hC ((Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (by lcv_close) hctx
            (hends j (by omega)) rfl)
  case fCons =>
      intros; intros
      rename_i hv hd hlenτd hn hlenυd hfields ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Ty.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd) (fun k hk =>
        ih k (by omega) ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) (by
            lcv_close) hctx
          (hendυ k (by omega)) rfl)
  case fStruct =>
      intros; intros
      rename_i τf hv hd hlenα hlenτ hone hτf _ ih hex hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Ty.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Ty.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hends j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (hD.wellFormedCtors hd) hokf
          (AnnOk.of_ends hD hlena hlen
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hends)
          hlen hends hτf
      exact .structOld rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) (hτfwf k (by omega)) (fieldTypes_LC_of hD hd hlS hw hτf k (by omega)) hctx
          (hendf k (by omega)) rfl) hex
  case fBot =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Ty.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl
  case fnPtr =>
    intros; intros
    rename_i hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _
      hw₀ hw₁ hl₀ hl₁ Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    have hsrc := fun Α₀ => SubtypeM.fnPtrOld (Α := Α₀) (m := .regular) hγ hΓ' hr₀ hr₁ hlen hfr hC'
      hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret
    obtain ⟨C₀, τs₀, τ₀, rfl, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hr₀
    obtain ⟨C₁, τs₁, τ₁, rfl, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hr₁
    exact Subtype.fnPtr_endTransport hD hsrc hctx hw₀ hl₀ hw₁ hl₁ h₀ h₁
  case fFnPtr =>
    intros; intros
    rename_i hv hw hlS Ξ _ _ _ hctx hend heq
    subst heq; subst hv
    cases hend with
    | fnPtr he ho => subst ho; exact .fnPtr rfl
    | lit he | var he | tuple he | box he | bot he | adt he | cons he
    | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
    | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
    | resLoan he | resBorrow he | ifThenElse he | symbolic he | variants he => cases he
  case fnRefl =>
      intros; intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.relatedRecM hD .fnptr hw (by lcv_close) h₁).1.of_empty_alpha
  case fnLiteralValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case fnMutBorrow =>
      intros; intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Ty.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((SubtypeM.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff hD).mp hw
      have hsp : _ := ihp (Ty.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hb_p ha_p
      have hsc : _ := ihc (Ty.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp
        (hsc.change_alpha hctx.filterLe)
  case fnShrBorrow =>
      intros; intros
      rename_i he₀ he₁ hle _ ihs hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ihs (Ty.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
            hctx ha hb)
  case fnMutLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Ty.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case fnShrLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoanOld rfl rfl (hctx.lftLe hle) hin
  case fnResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case fnResBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.mutBorrow_iff.mp hw
      exact SubtypeM.trans
        (.mutBorrow rfl rfl (.refl)
          (hef₀.relatedRecM hD .fnptr hr.2.1 (by lcv_close) hef₁).2
          (hep₀.relatedRecM hD .fnptr hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case fnResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedL_iff hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case fnBox =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Ty.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx ha hb)
  case fnTuple =>
      intros; intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Ty.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Ty.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by
            omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx
          (ha i (by omega)) (hb i (by omega)))
  case fnBot =>
      intros; intros
      rename_i he₀ he₁ hforget hc hbot ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Ty.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .botOld rfl rfl (ihforget hw (by lcv_close) hctx h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw))) (fun hm => by
            obtain ⟨τ'', rfl⟩ := hbot hm
            obtain ⟨b', hb', -⟩ := Ty.EndLifetimes.bot_inv h₀
            exact ⟨b', hb'⟩)
  case fnMutLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRightOld rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case fnShrLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Ty.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRightOld rfl rfl hin
  case fnAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Ty.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Ty.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adtOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · have hwj := (Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (n := j) (by omega))
        have hwj' := (Ty.WellFormedL.adt_iff.mp hwT).2 _
          (List.getElem_mem (n := j) (by omega))
        exact SubtypeMode.casesOn_elimEnd (R := fun a => SubtypeMV D Δ Γ' a _ _ _)
          (Q := fun a => SubtypeMV D Δ _ a _ _ _) (ih j (by omega))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
  case fnCons =>
      intros; intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Ty.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Ty.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Ty.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case fnConsAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ harity hex hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Ty.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Ty.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      have hwa := Ty.WellFormedL.adt_iff.mp
        ((SubtypeM.consAdtOld rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields (by simpa using harity) hex).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₁
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₁) hlen₁
          hend₁ hf
      refine .consAdtOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_) (by omega) hex
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case fnAdtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ harity hex hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Ty.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Ty.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Ty.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Ty.ClosedIn, Tys.LC_iff] at hc
            exact Ty.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₀
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₀) hlen₀
          hend₀ hf
      refine .adtStructOld rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_) (by omega) hex
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Ty.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case fnFnPtr =>
    intros; intros
    rename_i hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _
      hw₀ hw₁ hl₀ hl₁ Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    have hsrc := fun Α₀ => SubtypeM.fnPtrOld (Α := Α₀) (m := .fnptr) hγ hΓ' hr₀ hr₁ hlen hfr hC'
      hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret
    obtain ⟨C₀, τs₀, τ₀, rfl, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hr₀
    obtain ⟨C₁, τs₁, τ₁, rfl, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hr₁
    exact SubtypeM.fnPtr_endTransportM hD hsrc hctx hw₀ hl₀ hw₁ hl₁ h₀ h₁
  case fnIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀
          hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case fnCovariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
  case fnContravariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedL_iff hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx h₁ h₀)
  case fnInvariant =>
      intros; intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
        (ih' ((hsub.wellFormedL_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx h₁
            h₀)

/-- **Transport along lifetime ending**, between closed values:
    `subtypeBlock_endTransportSanitized`, sanitizing being the identity on
    closed values. -/
private theorem subtypeBlock_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Ty}, SharedSubtype D Δ Γ v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Ty}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ τ'₀ → v₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}, SubtypeM D Δ Γ Α .fnptr v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        SubtypeM D Δ Γ' (Α.image (LftCtx.endLft Ξ)) .fnptr σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ : Ty}, EndCtx Γ Γ' Ξ → v.EndLifetimes D Ξ σ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ) := by
  obtain ⟨hS, hT, hM, hF⟩ := subtypeBlock_endTransportSanitized (Δ := Δ) hD
  refine ⟨fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_, fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl Ξ Γ' _ hctx h₀ => ?_⟩
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Ty.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Ty.sanitize_of_LC _ [] hl₁] at h₁
    exact hS h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Ty.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Ty.sanitize_of_LC _ [] hl₁] at h₁
    exact hT h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Ty.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Ty.sanitize_of_LC _ [] hl₁] at h₁
    exact hM h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · rw [← Ty.sanitize_of_LC _ [] hl] at h₀
    exact hF h hw hl hctx h₀ rfl


/-- `SharedSubtype.endLifetimes` under structural well-formedness and local
    closedness outside the layout annotations (local closure is not preserved
    by lifetime ending). -/
theorem SharedSubtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `SharedSubtype.endLifetimesRec` between endings of the sanitized endpoints
    (`subtypeBlock_endTransportSanitized`). -/
theorem SharedSubtype.endLifetimesSan {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.Closed := by lcv_close)
    (hl₁ : τ₁.Closed := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransportSanitized hD).1 h hw ((h.wellFormedL_iff hD hl₀).mp hw) hl₀
    hl₁ hctx h₀ h₁

/-- Transporting subtyping along lifetime ending (`subtypeBlock_endTransport`). -/
private theorem Subtype.endTransport {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ : Ty}
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Ty}, EndCtx Γ Γ' Ξ →
      τ₀.WellFormedL D Δ → τ₀.ClosedIn [] → τ₁.ClosedIn [] →
      τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
      Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  fun hctx hw hl₀ hl₁ h₀ h₁ => (subtypeBlock_endTransport hD).2.1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `Subtype.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Ty}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.ClosedIn [] := by lcv_close) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁


/-- The transport of subtyping across `Ty.EndLifetimes`, at an arbitrary
    enclosing shared-loan index.

    `Subtype.endTransport` lands at `Α.image (LftCtx.endLft Ξ)`; the premise
    `hΑ` says the ending map is the identity on `Α`, which is exactly the case
    when no lifetime of `Α` is being ended — the situation of the terminal phase
    of `Reorg-EndLifetimes`, where the values involved satisfy
    `Ty.NoLifetimeFor Ξ`. -/
theorem Subtype.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have hs := h.endTransport hD hctx hw.toL hw.closed hl₁ h₀ h₁
  have himg : Α.image (LftCtx.endLft Ξ) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => hΑ β hβ), Finset.image_id]
  rwa [himg] at hs

/-- `Subtype.endLifetimesCtx` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h hw
    h₀ h₁ hl₁

/-- The forgettable half of the transport (`subtypeBlock_endTransport`). -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Ty}
    (hforget : Forgettable D Δ Γ Α inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Ty}, EndCtx Γ Γ' Ξ → τ.WellFormedL D Δ → τ.ClosedIn [] →
      τ.EndLifetimes D Ξ τ' →
      Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  fun hctx hw hl hend => (subtypeBlock_endTransport hD).2.2.2 hforget hw hl hctx hend

/-- `Forgettable.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Forgettable.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Ty}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw hl hend

/-- The forgettability projection with the actual normalized ambient index. -/
theorem Forgettable.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Ty}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw.toL hw.closed hend

/-- The forgettable half of `Subtype.endLifetimesCtx_alpha`. -/
theorem Forgettable.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : Ty}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' Α inside τ' := by
  have hs := endForget hD h hctx hw.toL hw.closed hend
  have himg : Α.image (LftCtx.endLft Ξ) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => hΑ β hβ), Finset.image_id]
  rwa [himg] at hs

theorem Forgettable.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Ty}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' ∅ inside τ' :=
  Forgettable.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h
    hw hend

private theorem Forgettable.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Ty}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ Γ' ∅ inside τ' := by
  have h' : _ := endForget hD h hctx hw hl hend
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.kill Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.kill Alpha) τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ (Γ.kill Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₁

/-- `Subtype.endLifetimes` under structural well-formedness only. -/
theorem Subtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)

    (h₀ : τ₀.EndLifetimes D (Γ.kill Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.kill Alpha) τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ (Γ.kill Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtxRec hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₀ hl₁

private theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Ty} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.kill Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.kill Alpha) τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtype D Δ (Γ.kill Alpha) τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ (EndCtx.of_killSet Γ Alpha) h₀ h₁

private theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {inside : Bool} {τ τ' : Ty}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D (Γ.kill Alpha) τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ (Γ.kill Alpha) ∅ inside τ' := by
  have h' : _ := endForget hD h (EndCtx.of_killSet Γ Alpha) hw hl hend
  rwa [Finset.image_empty] at h'

private theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {τ τ' : Ty} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormedL D Δ)

    (hend : τ.EndLifetimes D (Γ.kill Alpha) τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ (Γ.kill Alpha) ∅ false τ' :=
  h.endLifetimes hD hw hend hl

/-- Polarity of a position, for comparing the two endings: at a positive
    position the regularly ended value is below the strongly ended one, at a
    negative position it is above it. -/
private inductive EndPol where
  | positive
  | negative

private def EndingSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndPol)
    (Γ : LftCtx) (regular strong : Ty) : Prop :=
  match polarity with
  | .positive => Subtype D Δ Γ ∅ regular strong
  | .negative => Subtype D Δ Γ ∅ strong regular

/-- The proof-side invariant of the comparison: at a negative position nothing
    may use a dead lifetime. Every polarity flip happens below a node that strong
    ending does not replace, hence that does not use a dead lifetime. -/
private def NegClean (D : DeclCtx) (Γ : LftCtx) (polarity : EndPol) (τ : Ty) : Prop :=
  polarity = .negative → ¬ τ.HasDeadBorrow D Γ

private theorem NegClean.mono {D : DeclCtx} {Γ : LftCtx} {polarity : EndPol} {τ σ : Ty}
    (h : NegClean D Γ polarity τ) (hl : σ.HasDeadBorrow D Γ → τ.HasDeadBorrow D Γ) :
    NegClean D Γ polarity σ :=
  fun hp hs => h hp (hl hs)

/-- The hypotheses on the compared type of `Ty.endLifetimes_strongEnd`: its
    well-formedness and a bound `N` on its size, for the recursion on the
    opened components of function pointers. Proof-only. -/
private def EndGood (D : DeclCtx) (Δ : TyVarCtx) (N : Nat) (τ : Ty) : Prop :=
  τ.WellFormed D Δ ∧ τ.nodes ≤ N

private theorem Tys.nodes_mem_le {τs : List Ty} {τ : Ty} (h : τ ∈ τs) :
    τ.nodes ≤ Tys.nodes τs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact Tys.nodes_getElem_le τs i hi

private theorem EndGood.box {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τ : Ty}
    (h : EndGood D Δ N (.box τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Ty.nodes] at hN
  exact ⟨Ty.WellFormed.box_iff.mp hw, by omega⟩

private theorem EndGood.ifThenElse {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {s : SymbolicId}
    {τ₀ τ₁ : Ty} (h : EndGood D Δ N (.ifThenElse s τ₀ τ₁)) :
    Compat D τ₀ τ₁ ∧ EndGood D Δ N τ₀ ∧ EndGood D Δ N τ₁ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Ty.WellFormed.ifThenElse_iff.mp hw
  simp only [Ty.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2, by omega⟩⟩

private theorem EndGood.tuple {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τs : List Ty}
    (h : EndGood D Δ N (.tuple τs)) : ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Ty.WellFormed.tuple_iff] at hw
  simp only [Ty.nodes] at hN
  exact fun τ hτ => ⟨hw τ hτ, by have := Tys.nodes_mem_le hτ; omega⟩

private theorem EndGood.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Ty} (h : EndGood D Δ N (.shrBorrow α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Ty.nodes] at hN
  exact ⟨(Ty.WellFormed.shrBorrow_iff.mp hw).1, by omega⟩

private theorem EndGood.mutLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Ty} (h : EndGood D Δ N (.mutLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Ty.nodes] at hN
  exact ⟨(Ty.WellFormed.mutLoan_iff.mp hw).1, by omega⟩

private theorem EndGood.shrLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Ty} (h : EndGood D Δ N (.shrLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Ty.nodes] at hN
  exact ⟨(Ty.WellFormed.shrLoan_iff.mp hw).1, by omega⟩

private theorem EndGood.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {p c : Ty} (h : EndGood D Δ N (.mutBorrow α p c)) :
    Compat D p c ∧ EndGood D Δ N p ∧ EndGood D Δ N c := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Ty.WellFormed.mutBorrow_iff.mp hw
  simp only [Ty.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2.1, by omega⟩⟩

private theorem EndGood.resBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Ty} (h : EndGood D Δ N (.resBorrow α p β f)) :
    Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N f := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Ty.WellFormed.resBorrow_iff.mp hw
  simp only [Ty.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2.1, by omega⟩⟩

private theorem EndGood.resLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Ty} (h : EndGood D Δ N (.resLoan α p c β f)) :
    Compat D p c ∧ Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N c ∧ EndGood D Δ N f := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Ty.WellFormed.resLoan_iff.mp hw
  simp only [Ty.nodes] at hN
  exact ⟨hw'.1, hw'.2.1, ⟨hw'.2.2.1, by omega⟩, ⟨hw'.2.2.2.1, by omega⟩,
    ⟨hw'.2.2.2.2.1, by omega⟩⟩

private theorem EndGood.adt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String}
    {αs : List (Option LftVar)} {τs : List Ty} (h : EndGood D Δ N (.adt T αs τs)) :
    (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = τs.length) ∧ ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  obtain ⟨hT, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
  simp only [Ty.nodes] at hN
  exact ⟨hT, fun τ hτ' => ⟨hargs τ hτ', by have := Tys.nodes_mem_le hτ'; omega⟩⟩

private theorem EndGood.cons {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String} {n : Nat}
    {τs υs : List Ty} (h : EndGood D Δ N (.cons T n τs υs)) :
    ∀ υ ∈ υs, EndGood D Δ N υ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := (Ty.WellFormed.cons_iff.mp hw).2.2
  simp only [Ty.nodes] at hN
  exact fun υ hυ => ⟨hw' υ hυ, by have := Tys.nodes_mem_le hυ; omega⟩

/-- The activated reserved borrow is as large as the reserved borrow. -/
private theorem EndGood.resBorrow_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Ty} (h : EndGood D Δ N (.resBorrow α p β f)) :
    EndGood D Δ N (.mutBorrow β f p) := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Ty.WellFormed.resBorrow_iff.mp hw
  simp only [Ty.nodes] at hN
  refine ⟨Ty.WellFormed.mutBorrow_iff.mpr ⟨hw'.1.symm, hw'.2.2.1, hw'.2.1, hw'.2.2.2.2⟩, ?_⟩
  simp only [Ty.nodes]
  omega

private theorem EndGood.resLoan_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Ty} (h : EndGood D Δ N (.resLoan α p c β f)) :
    EndGood D Δ N (.mutLoan β f) := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Ty.WellFormed.resLoan_iff.mp hw
  simp only [Ty.nodes] at hN
  refine ⟨Ty.WellFormed.mutLoan_iff.mpr ⟨hw'.2.2.2.2.1, hw'.2.2.2.2.2.2⟩, ?_⟩
  simp only [Ty.nodes]
  omega

/-! #### Inverting strong endability -/

private theorem Ty.StrongEndable.ifThenElse_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h : (Ty.ifThenElse s τ₀ τ₁).StrongEndable D Δ Γ) :
    τ₀.StrongEndable D Δ Γ ∧ τ₁.StrongEndable D Δ Γ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.box_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : Ty} (h : (Ty.box τ).StrongEndable D Δ Γ) :
    τ.StrongEndable D Δ Γ := by
  cases h with
  | box he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.tuple_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τs : List Ty} (h : (Ty.tuple τs).StrongEndable D Δ Γ) :
    ∀ i (hi : i < τs.length), τs[i].StrongEndable D Δ Γ := by
  cases h with
  | tuple he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.cons_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Ty}
    (h : (Ty.cons T n τs υs).StrongEndable D Δ Γ) :
    ∀ k (hk : k < υs.length), υs[k].StrongEndable D Δ Γ := by
  cases h with
  | cons he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.variants_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : (Ty.variants T τs V).StrongEndable D Δ Γ) :
    ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
      υs[k].StrongEndable D Δ Γ := by
  cases h with
  | variants he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Ty}
    (h : (Ty.mutLoan α τ).StrongEndable D Δ Γ) : τ.StrongEndable D Δ Γ := by
  cases h with
  | mutLoan he h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact h
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Ty}
    (h : (Ty.shrLoan α τ).StrongEndable D Δ Γ) : τ.StrongEndable D Δ Γ := by
  cases h with
  | shrLoan he h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact h
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.mutBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c : Ty}
    (h : (Ty.mutBorrow α τ_p τ_c).StrongEndable D Δ Γ) :
    ((Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c)) ∨
      (¬ (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ ∧
        τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ) := by
  cases h with
  | mutBorrowDead he hd hf =>
      injection he with hα hp hc
      rw [LftVar.monadLift_inj] at hα
      subst hα hp hc
      exact .inl ⟨hd, hf⟩
  | mutBorrowLive he hcl hp hc =>
      injection he with hα hp' hc'
      rw [LftVar.monadLift_inj] at hα
      subst hα hp' hc'
      exact .inr ⟨hcl, hp, hc⟩
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.shrBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Ty}
    (h : (Ty.shrBorrow α τ).StrongEndable D Δ Γ) :
    ((Ty.shrBorrow α τ).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.shrBorrow α τ)) ∨
      (¬ (Ty.shrBorrow α τ).HasDeadBorrow D Γ ∧ τ.StrongEndable D Δ Γ) := by
  cases h with
  | shrBorrowDead he hd hf =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact .inl ⟨hd, hf⟩
  | shrBorrowLive he hcl h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact .inr ⟨hcl, h⟩
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.adt_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    (h : (Ty.adt T (αs.map LftVar.ofOpt) τs).StrongEndable D Δ Γ) :
    ((Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs)) ∨
      (¬ (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ ∧
        ∀ j (hj : j < τs.length), τs[j].StrongEndable D Δ Γ) := by
  cases h with
  | adtDead he hd hf =>
      injection he with hT hα hτ
      rw [LftVar.map_ofOpt_inj] at hα
      subst hT hα hτ
      exact .inl ⟨hd, hf⟩
  | adt he hcl h =>
      injection he with hT hα hτ
      rw [LftVar.map_ofOpt_inj] at hα
      subst hT hα hτ
      exact .inr ⟨hcl, h⟩
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.resBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_f : Ty}
    (h : (Ty.resBorrow α τ_p β τ_f).StrongEndable D Δ Γ) :
    (LftDead Γ α ∧ (Ty.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ) ∨
      (¬ LftDead Γ α ∧ (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f)) ∨
      (¬ LftDead Γ α ∧ ¬ (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ ∧
        τ_p.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ) := by
  cases h with
  | resBorrowActivate he _ hd h =>
      injection he with hα hp hβ hf
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp hβ hf
      exact .inl ⟨hd, h⟩
  | resBorrowDead he _ hl hd hf =>
      injection he with hα hp hβ hf'
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp hβ hf'
      exact .inr (.inl ⟨hl, hd, hf⟩)
  | resBorrowLive he _ hl hcl hp hf =>
      injection he with hα hp' hβ hf'
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp' hβ hf'
      exact .inr (.inr ⟨hl, hcl, hp, hf⟩)
  | _ => cases ‹_ = _›

private theorem Ty.StrongEndable.resLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (h : (Ty.resLoan α τ_p τ_c β τ_f).StrongEndable D Δ Γ) :
    (LftDead Γ α ∧ Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
        (Ty.mutLoan β τ_f).StrongEndable D Δ Γ) ∨
      (LftLe Γ α β ∧ ¬ LftDead Γ α ∧ ¬ τ_p.HasDeadBorrow D Γ ∧ τ_p.StrongEndable D Δ Γ ∧
        τ_c.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ) := by
  cases h with
  | resLoanActivate he _ hd hfg h =>
      injection he with hα hp hc hβ hf
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp hc hβ hf
      exact .inl ⟨hd, hfg, h⟩
  | resLoanLive he hle hl hcl hp hc hf =>
      injection he with hα hp' hc' hβ hf'
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp' hc' hβ hf'
      exact .inr ⟨hle, hl, hcl, hp, hc, hf⟩
  | _ => cases ‹_ = _›

/-- A mutable borrow using a dead lifetime. -/
private theorem Ty.HasDeadBorrow.mutBorrow_inv {D : DeclCtx} {Γ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : Ty} (h : (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ) :
    LftDead Γ α ∨ τ_p.HasDeadBorrow D Γ ∨ τ_c.HasDeadBorrow D Γ := by
  cases h with
  | mutBorrowDead he hd =>
      injection he with hα
      rw [LftVar.monadLift_inj] at hα
      subst hα
      exact .inl hd
  | mutBorrowPromised he h => injection he with _ hp; subst hp; exact .inr (.inl h)
  | mutBorrowCurrent he h => injection he with _ _ hc; subst hc; exact .inr (.inr h)
  | _ => cases ‹_ = _›

/-! #### Strong ending of well-formed types -/

/-- Strong ending keeps a well-formed type in its compatibility class. -/
private theorem Ty.StrongEndLifetimes.compat_of_wf {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : τ.StrongEndLifetimes D Δ Γ τ') (hw : τ.WellFormed D Δ) : Compat D τ τ' := by
  induction h with
  | symbolic he he' => subst_vars; exact .refl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      rename_i τ₀ τ₁ τ'₀ τ'₁ s
      have hr := Ty.WellFormed.ifThenElse_iff.mp hw
      have hc₀ := ih₀ hr.2.1
      have hc₁ := ih₁ hr.2.2
      have htarget := Compat.ifThenElse (s := s) rfl (Compat.reflOld rfl)
        (hc₁.symm.trans (hr.1.symm.trans hc₀))
      exact .ifThenElse rfl (hc₀.trans htarget.symm)
        ((hr.1.symm.trans hc₀).trans htarget.symm)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      have hr := Ty.WellFormed.resLoan_iff.mp hw
      have hp := ihp hr.2.2.1
      have hc := ihc hr.2.2.2.1
      have hf := ihf hr.2.2.2.2.1
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        (hc.trans (.symm (.resLoan rfl
          (hp.symm.trans (hr.1.trans hc))
          (hc.symm.trans ((hr.1.symm.trans hr.2.1).trans hf)) (.refl))))
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      have hr := Ty.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hr.2.2.1) (ihp hr.2.1)).trans
        (.symm (.resBorrow rfl (.refl))))
  | resLoanActivate he hd hinner ih =>
      subst he
      have hr := Ty.WellFormed.resLoan_iff.mp hw
      have hc := ih (Ty.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩)
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        ((hr.1.symm.trans hr.2.1).trans (Compat.mutLoan_left hc))
  | resBorrowActivate he _ _ ih =>
      subst he
      have hr := Ty.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (Ty.WellFormed.mutBorrow_iff.mpr
        ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | lit he he' => subst he; subst he'; exact .refl
  | var he he' => subst he; subst he'; exact .refl
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Ty.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))
  | box he he' _ ih =>
      subst he; subst he'
      exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hw))
  | @adt _ _ _ T αs τs τs' he he' _ hlen _ ih =>
      subst he; subst he'
      exact .adt rfl rfl rfl hlen (fun j hj =>
        ih j hj ((Ty.WellFormed.adt_iff.mp hw).2.1 τs[j] (List.getElem_mem hj)))
  | adtDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | resBorrowDead he he' _ _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      have hfields := (Ty.WellFormed.cons_iff.mp hw).2.2
      exact (consEnd_wellFormedL_compat hD hlenτ hτ hlenυ
        (fun k hk => ⟨Compat.wellFormedL_iff hD (ihυ k hk (hfields _ (List.getElem_mem hk))),
          fun _ => ihυ k hk (hfields _ (List.getElem_mem hk))⟩) (hw.closed _)).2 hw.toL
  | @variants _ _ _ T τs τs' V V' he he' hlenτ hτ hV hnone hlenυ _ ih =>
      subst he; subst he'
      have hfields := (Ty.WellFormed.variants_inv hw).2
      exact (variantsEnd_wellFormedL_compat hD hlenτ hτ hV hnone hlenυ
        (fun n υs υs' h k hk hk' =>
          ⟨Compat.wellFormedL_iff hD (ih n υs υs' h k hk hk' (hfields n υs h.1 k hk))
              ((hfields n υs h.1 k hk).closed _),
            fun _ => ih n υs υs' h k hk hk' (hfields n υs h.1 k hk)⟩) (hw.closed _)).2 hw.toL
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      have hr := Ty.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (ihp hr.2.1) (ihc hr.2.2.1)
  | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrBorrow rfl rfl (ih (Ty.WellFormed.shrBorrow_iff.mp hw).1)
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl (ih (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl (ih (Ty.WellFormed.shrLoan_iff.mp hw).1)
  | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl ((ih (Ty.WellFormed.mutLoan_iff.mp hw).1).trans
        (Compat.mutLoan rfl (.refl)).symm)
  | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl ((ih (Ty.WellFormed.shrLoan_iff.mp hw).1).trans
        (Compat.shrLoan rfl (.refl)).symm)
  | bot he he' hc =>
      subst he; subst he'
      exact (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm
  | fnPtrDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @fnPtrLive Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he he' _ hfr hΓ' hlen hlen' _
      hτs' _ hτ'₀ hC hC' ihs ih =>
      subst he he' hΓ' hτ'₀ hC'
      obtain ⟨-, hwS, hwS₀⟩ := hw.fnPtr_at hD hfr.1
      have hcs : ∀ k (hk : k < τs.length),
          Compat D (τs[k].open (βs.map some)) (τs''[k]'(hlen ▸ hk)) :=
        fun k hk => ihs k hk (hwS _ (List.getElem_mem hk))
      have hc₀ := ih hwS₀
      refine .fnPtr (γs := βs) (γs' := βs) rfl rfl hfr.1 hfr.1 hlen' hC ?_ (fun k hk => ?_) ?_
      · rw [LftOptConstraint.openBody_closeBody]
        exact LftVarConstraint.closed_map_toVar _
      · rw [hτs' k hk, Ty.openBody_closeBody βs
          ((Compat.closed_iff hD (hcs k hk)).mp (hwS _ (List.getElem_mem hk)).closed)]
        exact hcs k hk
      · rw [Ty.openBody_closeBody βs ((Compat.closed_iff hD hc₀).mp hwS₀.closed)]
        exact hc₀

/-- Strong lifetime ending preserves well-formedness, closedness included. -/
private theorem Ty.StrongEndLifetimes.wf_fwd {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty} (h : τ.StrongEndLifetimes D Δ Γ τ')
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.compat_of_wf hD hw).wf_fwd hD hw

/-- A lifetime argument all of whose lifetimes are live is live. -/
private theorem LftLiveOptV.of_lift {Γ : LftCtx} {α : Option Lifetime}
    (h : LftLiveOptV Γ (α >>= fun a => pure (LftVar.free a))) : LftLiveOpt Γ α := by
  rw [LftVar.monadLift_eq_ofOpt] at h
  exact LftLiveOptV_ofOpt.mp h

/-- A type all of whose lifetimes are live has no dead borrow: every case of
    `has_dead_borrow` exhibits a dead lifetime, or a component that is not all live. -/
private theorem Ty.LiveLifetimes.not_hasDeadBorrow {D : DeclCtx} {Γ : LftCtx}
    {τ : Ty} (hall : τ.LiveLifetimes Γ) : ¬ τ.HasDeadBorrow D Γ := by
  intro h
  induction h with
  | tuple he hi _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_tuple.mp hall _ (List.getElem_mem hi))
  | adtLifetime he hi hd =>
      subst he
      exact (LftLiveOptV_ofOpt.mp ((Ty.LiveLifetimes_adt.mp hall).1 _
        (List.mem_map_of_mem (List.getElem_mem hi)))).not_dead hd
  | adtArg he hj _ ih =>
      subst he
      exact ih ((Ty.LiveLifetimes_adt.mp hall).2 _ (List.getElem_mem hj))
  | adtCall he _ hj _ hnl =>
      subst he
      exact hnl ((Ty.LiveLifetimes_adt.mp hall).2 _ (List.getElem_mem hj))
  | cons he hk _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_cons.mp hall _ (List.getElem_mem hk))
  | box he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_box.mp hall)
  | mutBorrowDead he hd =>
      subst he
      exact (LftLiveOptV.of_lift (Ty.LiveLifetimes_mutBorrow.mp hall).1).not_dead hd
  | mutBorrowPromised he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_mutBorrow.mp hall).2.1
  | mutBorrowCurrent he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_mutBorrow.mp hall).2.2
  | shrBorrowDead he hd =>
      subst he
      exact (LftLiveOptV.of_lift (Ty.LiveLifetimes_shrBorrow.mp hall).1).not_dead hd
  | shrBorrow he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_shrBorrow.mp hall).2
  | mutLoan he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_mutLoan.mp hall).2
  | shrLoan he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_shrLoan.mp hall).2
  | fnPtr he hnl =>
      subst he
      exact hnl hall
  | resBorrowDead he hd =>
      subst he
      exact (LftLiveOptV.of_lift (Ty.LiveLifetimes_resBorrow.mp hall).2.1).not_dead hd
  | resBorrowPromised he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_resBorrow.mp hall).2.2.1
  | resBorrowFuture he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_resBorrow.mp hall).2.2.2
  | resLoanDead he hd _ _ =>
      subst he
      exact (LftLiveOptV.of_lift (Ty.LiveLifetimes_resLoan.mp hall).1).not_dead hd
  | resLoanPromised he _ _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_resLoan.mp hall).2.2.1
  | resLoanCurrent he _ _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_resLoan.mp hall).2.2.2.1
  | resLoanFuture he _ _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_resLoan.mp hall).2.2.2.2
  | ifThenElseLeft he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_ifThenElse.mp hall).1
  | ifThenElseRight he _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_ifThenElse.mp hall).2
  | variants he hn hk _ ih =>
      subst he
      exact ih (Ty.LiveLifetimes_variants.mp hall _ (Variants.lookup_mem hn) _
        (List.getElem_mem hk))

/-- A function pointer without dead borrow is all live. -/
private theorem Ty.HasDeadBorrow.fnPtr_allLive {D : DeclCtx} {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : ¬ (Ty.fnPtr n C τs τ).HasDeadBorrow D Γ) :
    (Ty.fnPtr n C τs τ).LiveLifetimes Γ :=
  Classical.byContradiction fun hnl => h (.fnPtr rfl hnl)

/-- Strong lifetime ending of a type all of whose lifetimes are live is a (regular)
    lifetime ending: the rules that differ need a dead lifetime or a dead borrow. -/
private theorem Ty.StrongEndLifetimes.toEnd {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty} (h : τ.StrongEndLifetimes D Δ Γ τ')
    (hall : τ.LiveLifetimes Γ) : τ.EndLifetimes D Γ τ' := by
  induction h with
  | symbolic he he' => exact .symbolic he he'
  | ifThenElse he he' _ _ ih₀ ih₁ =>
      subst he
      have hr := Ty.LiveLifetimes_ifThenElse.mp hall
      exact .ifThenElse rfl he' (ih₀ hr.1) (ih₁ hr.2)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he he'
      obtain ⟨hα, hβ, hp, hc, hf⟩ := Ty.LiveLifetimes_resLoan.mp hall
      exact .resLoan rfl rfl
        (by unfold LftCtx.endLft; rw [ite_eq_right (LftLiveOptV.of_lift hα).not_dead])
        (by unfold LftCtx.endLft; rw [ite_eq_right (LftLiveOptV.of_lift hβ).not_dead])
        (ihp hp) (ihc hc) (ihf hf)
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he he'
      obtain ⟨hα, hβ, hp, hf⟩ := Ty.LiveLifetimes_resBorrow.mp hall
      exact .resBorrow rfl rfl
        (by unfold LftCtx.endLft; rw [ite_eq_right (LftLiveOptV.of_lift hα).not_dead])
        (by unfold LftCtx.endLft; rw [ite_eq_right (LftLiveOptV.of_lift hβ).not_dead])
        (ihp hp) (ihf hf)
  | resLoanActivate he hd _ _ =>
      subst he
      exact absurd hd (LftLiveOptV.of_lift (Ty.LiveLifetimes_resLoan.mp hall).1).not_dead
  | resBorrowActivate he hd _ _ =>
      subst he
      exact absurd hd (LftLiveOptV.of_lift (Ty.LiveLifetimes_resBorrow.mp hall).1).not_dead
  | resBorrowDead he _ _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | mutLoanDead he _ hd _ _ =>
      subst he
      exact absurd hd (LftLiveOptV.of_lift (Ty.LiveLifetimes_mutLoan.mp hall).1).not_dead
  | mutLoanLive he he' hl _ ih =>
      subst he he'
      exact .mutLoanLive rfl rfl hl (ih (Ty.LiveLifetimes_mutLoan.mp hall).2)
  | shrLoanDead he _ hd _ _ =>
      subst he
      exact absurd hd (LftLiveOptV.of_lift (Ty.LiveLifetimes_shrLoan.mp hall).1).not_dead
  | shrLoanLive he he' hl _ ih =>
      subst he he'
      exact .shrLoanLive rfl rfl hl (ih (Ty.LiveLifetimes_shrLoan.mp hall).2)
  | bot he he' hc => exact .bot he he' hc
  | lit he he' => exact .lit he he'
  | var he he' => exact .var he he'
  | adtDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | mutBorrowDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | shrBorrowDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | fnPtrDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Ty.LiveLifetimes_tuple.mp hall _ (List.getElem_mem _)))
  | box he he' _ ih =>
      subst he he'
      exact .box rfl rfl (ih (Ty.LiveLifetimes_box.mp hall))
  | @adt _ _ _ T αs τs τs' he he' hnd hlen _ ih =>
      subst he he'
      refine .adt rfl rfl rfl (fun i hi => ?_) hlen (fun j hj => ih j hj
        ((Ty.LiveLifetimes_adt.mp hall).2 _ (List.getElem_mem _)))
      unfold LftCtx.endLft
      rw [ite_eq_right (fun hdead => hnd (.adtLifetime rfl hi hdead))]
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hc hlenυ _ ihυ =>
      subst he he'
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk => ihυ k hk
        (Ty.LiveLifetimes_cons.mp hall _ (List.getElem_mem _)))
  | @variants _ _ _ T τs τs' V V' he he' hlenτ hc hV hnone hlenυ _ ih =>
      subst he he'
      exact .variants rfl rfl hlenτ hc hV hnone hlenυ (fun n υs υs' h k hk hk' =>
        ih n υs υs' h k hk hk'
          (Ty.LiveLifetimes_variants.mp hall _ (Variants.lookup_mem h.1) _ (List.getElem_mem _)))
  | mutBorrowLive he he' hnd _ _ ihp ihc =>
      subst he he'
      have hr := Ty.LiveLifetimes_mutBorrow.mp hall
      exact .mutBorrowLive rfl rfl
        (LftLiveOpt.of_not_dead fun hd => hnd (.mutBorrowDead rfl hd))
        (ihp hr.2.1) (ihc hr.2.2)
  | shrBorrowLive he he' hnd _ ih =>
      subst he he'
      exact .shrBorrowLive rfl rfl
        (LftLiveOpt.of_not_dead fun hd => hnd (.shrBorrowDead rfl hd))
        (ih (Ty.LiveLifetimes_shrBorrow.mp hall).2)
  | @fnPtrLive Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he he' hnd hfr hΓ' hlen hlen'
      hends hτs' hend hτ'₀ hC hC' ihs ih =>
      subst he he' hΓ'
      obtain ⟨-, hτs, hτ⟩ := hall.fnPtr_forall βs
      exact .fnPtrOld rfl rfl hfr rfl hlen hlen'
        (fun k hk => ihs k hk (hτs _ (List.getElem_mem hk)))
        hτs' (ih hτ) hτ'₀ hC hC'

/-- A forgettable type ends below any bottom compatible with it. -/
private theorem Ty.endLifetimes_below_bot {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ_e τ_b : Ty}
    (hforget : Forgettable D Δ Ξ ∅ false τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ_e) (hcompat : Compat D τ_b τ) :
    Subtype D Δ Ξ ∅ τ_e (.bot τ_b) :=
  SubtypeM.botOld rfl rfl
    (hforget.endLifetimesCtxRec hD (EndCtx.refl Ξ) hw.toL hend hw.closed)
    (hcompat.trans ((hend.wellFormedL_compat hD (Δ := Δ)).2 hw.toL)) nofun

/-- Subtyping in both directions gives variance-indexed subtyping at every variance. -/
private theorem SubtypeMV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Ty} (h₁ : SubtypeM D Δ Γ ∅ m τ τ')
    (h₂ : SubtypeM D Δ Γ ∅ m τ' τ) : SubtypeMV D Δ Γ m p τ τ' := by
  cases p with
  | covariant => exact .covariant h₁
  | contravariant => exact .contravariant h₂
  | invariant => exact .invariant h₁ h₂

private theorem EndingSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {polarity : EndPol}
    {Γ Γ' : LftCtx} {τ σ : Ty} (hle : Ctx.Le Γ Γ')
    (h : EndingSubtype D Δ polarity Γ τ σ) : EndingSubtype D Δ polarity Γ' τ σ := by
  cases polarity with
  | positive => exact Subtype.mono hle h
  | negative => exact Subtype.mono hle h

private theorem NegClean.of_clean {Γ : LftCtx} {polarity : EndPol} {τ : Ty}
    (h : ¬ τ.HasDeadBorrow D Γ) : NegClean D Γ polarity τ := fun _ => h

private theorem Ty.endLifetimes_strongEnd {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx} (N : Nat) :
    ∀ {Ξ : LftCtx} {τ τ_e τ_s : Ty},
    τ.EndLifetimes D Ξ τ_e → τ.StrongEndLifetimes D Δ Ξ τ_s → ∀ (polarity : EndPol),
    EndGood D Δ N τ → τ.StrongEndable D Δ Ξ → NegClean D Ξ polarity τ →
    EndingSubtype D Δ polarity Ξ τ_e τ_s := by
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
  intro Ξ τ τ_e τ_s hend hstrong polarity hvalueWf hendable hneg
  induction hstrong generalizing τ_e polarity with
  | symbolic he he' =>
      subst he; subst he'
      rw [hend.symbolic_inv]
      cases polarity with
      | positive => exact .refl
      | negative => exact .refl
  | ifThenElse he he' hs₀ hs₁ ih₀ ih₁ =>
      subst he; subst he'
      obtain ⟨e₀, e₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hw := EndGood.ifThenElse hvalueWf
      replace hendable := hendable.ifThenElse_inv
      have hn₀ := hneg.mono fun h => .ifThenElseLeft rfl h
      have hn₁ := hneg.mono fun h => .ifThenElseRight rfl h
      cases polarity with
      | positive =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .positive hw.2.1 hendable.1 hn₀) (ih₁ he₁ .positive hw.2.2 hendable.2 hn₁)
      | negative =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .negative hw.2.1 hendable.1 hn₀) (ih₁ he₁ .negative hw.2.2 hendable.2 hn₁)
  | @resLoanLive Γ τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f α β hτ hτs hlive hstrongp hstrongc hstrongf ihp
      ihc ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hw := EndGood.resLoan hvalueWf
      obtain ⟨hle, hnd, hcleanp, hsp, hsc, hsf⟩ : LftLe Γ α β ∧ ¬ LftDead Γ α ∧
          ¬ τ_p.HasDeadBorrow D Γ ∧ τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ ∧
          τ_f.StrongEndable D Δ Γ := by
        rcases hendable.resLoan_inv with ⟨hd, -⟩ | h
        · exact absurd hd hlive.not_dead
        · exact h
      have hβ : ¬ LftDead Γ β := fun hd => hnd (hd.leDead hle)
      have hnc := hneg.mono fun h => .resLoanCurrent rfl hnd h
      have hnf := hneg.mono fun h => .resLoanFuture rfl hnd h
      rw [ho, LftCtx.endLft, ite_eq_right hnd, LftCtx.endLft, ite_eq_right hβ]
      cases polarity with
      | positive =>
          exact .resLoan rfl rfl (.refl) (.refl)
            (ihp hp .negative hw.2.2.1 hsp (.of_clean hcleanp))
            (Subtype.of_empty_alpha (ihc hc .positive hw.2.2.2.1 hsc hnc))
            (ihf hf .positive hw.2.2.2.2 hsf hnf)
      | negative =>
          exact .resLoan rfl rfl (.refl) (.refl)
            (ihp hp .positive hw.2.2.1 hsp (.of_clean hcleanp))
            (Subtype.of_empty_alpha (ihc hc .negative hw.2.2.2.1 hsc hnc))
            (ihf hf .negative hw.2.2.2.2 hsf hnf)
  | @resBorrowLive Γ τ τ' τ_p τ'_p τ_f τ'_f α β hτ hτs hlive hclean hstrongp hstrongf ihp ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hw := EndGood.resBorrow hvalueWf
      obtain ⟨hsp, hsf⟩ : τ_p.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ := by
        rcases hendable.resBorrow_inv with ⟨hd, -⟩ | ⟨-, hd, -⟩ | ⟨-, -, h⟩
        · exact absurd hd hlive.not_dead
        · exact absurd hd hclean
        · exact h
      have hnd : ¬ LftDead Γ α := hlive.not_dead
      have hβ : ¬ LftDead Γ β := fun hd => hclean (.resBorrowDead rfl hd)
      have hnp : ¬ τ_p.HasDeadBorrow D Γ := fun h => hclean (.resBorrowPromised rfl h)
      have hnf : ¬ τ_f.HasDeadBorrow D Γ := fun h => hclean (.resBorrowFuture rfl h)
      rw [ho, LftCtx.endLft, ite_eq_right hnd, LftCtx.endLft, ite_eq_right hβ]
      cases polarity with
      | positive =>
          exact .resBorrow rfl rfl (.refl) (.refl)
            (Subtype.of_empty_alpha (ihp hp .positive hw.2.1 hsp (.of_clean hnp)))
            (ihf hf .negative hw.2.2 hsf (.of_clean hnf))
      | negative =>
          exact .resBorrow rfl rfl (.refl) (.refl)
            (Subtype.of_empty_alpha (ihp hp .negative hw.2.1 hsp (.of_clean hnp)))
            (ihf hf .positive hw.2.2 hsf (.of_clean hnf))
  | @resLoanActivate Γ τ τ' τ_p τ_c τ_f α β hτ hd hs ih =>
      subst hτ
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hd]
      rw [ho, hα]
      have hw := EndGood.resLoan hvalueWf
      obtain ⟨hfg, hmlEndable⟩ : Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
          (Ty.mutLoan β τ_f).StrongEndable D Δ Γ := by
        rcases hendable.resLoan_inv with ⟨-, hfg, h⟩ | ⟨-, hnd, -⟩
        · exact ⟨hfg, h⟩
        · exact absurd hd hnd
      have heml := Ty.EndLifetimes.mutLoan_normalize (α := β) hf
      have hwml : EndGood D Δ N (Ty.mutLoan β τ_f) := EndGood.resLoan_activate hvalueWf
      have hn : NegClean D _ polarity (Ty.mutLoan β τ_f) := hneg.mono fun h => by
        cases h with
        | mutLoan he h => injection he with _ he; subst he; exact .resLoanDead rfl hd h
        | _ => cases ‹_ = _›
      have hcf₀ : Compat D τ_c τ_f := hw.1.symm.trans hw.2.1
      have hpc := Compat.endLifetimesRec hD hw.1 hw.2.2.1.1.toL hp hc hw.2.2.1.1.closed
      have hcf := Compat.endLifetimesRec hD hcf₀ hw.2.2.2.1.1.toL hc hf hw.2.2.2.1.1.closed
      cases polarity with
      | positive =>
          have hemb := Ty.EndLifetimes.mutBorrow_normalize (α := α) hp hc
          rw [hα] at hemb
          have hwmb : (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ :=
            Ty.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1.1, hw.2.2.2.1.1,
              (Ty.WellFormed.resLoan_iff.mp hvalueWf.1).2.2.2.2.2.1⟩
          have hfg' := hfg.endLifetimesCtxRec hD (EndCtx.refl Γ) hwmb.toL hemb hwmb.closed
          exact SubtypeM.trans (.resLoanActivate rfl rfl (by decide) (.emptyDead rfl) hcf hfg')
            (ih heml .positive hwml hmlEndable hn)
      | negative =>
          exact SubtypeM.trans (ih heml .negative hwml hmlEndable hn)
            (.resLoanDeadRight rfl rfl (by decide) (.emptyDead rfl) hpc hcf)
  | @resBorrowActivate Γ τ τ' τ_p τ_f α β hτ hd hs ih =>
      subst hτ
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hd]
      rw [ho, hα]
      have hemb := Ty.EndLifetimes.mutBorrow_normalize (α := β) hf hp
      have hwmb : EndGood D Δ N (Ty.mutBorrow β τ_f τ_p) := EndGood.resBorrow_activate hvalueWf
      have hmbEndable : (Ty.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ := by
        rcases hendable.resBorrow_inv with ⟨-, h⟩ | ⟨hnd, -⟩ | ⟨hnd, -⟩
        · exact h
        · exact absurd hd hnd
        · exact absurd hd hnd
      have hn : NegClean D _ polarity (Ty.mutBorrow β τ_f τ_p) := hneg.mono fun h => by
        rcases h.mutBorrow_inv with h | h | h
        · exact .resBorrowDead rfl h
        · exact .resBorrowFuture rfl h
        · exact .resBorrowPromised rfl h
      cases polarity with
      | positive =>
          exact SubtypeM.trans (.resBorrowActivate rfl rfl (by decide) (.emptyDead rfl))
            (ih hemb .positive hwmb hmbEndable hn)
      | negative =>
          exact SubtypeM.trans (ih hemb .negative hwmb hmbEndable hn)
            (.resBorrowRight rfl rfl)
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SubtypeM.reflOld rfl
        · exact SubtypeM.reflOld rfl
      | _ => simp only [reduceCtorEq] at *
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SubtypeM.reflOld rfl
        · exact SubtypeM.reflOld rfl
      | _ => simp only [reduceCtorEq] at *
  | @tuple Γ τ τ' τs ss hτ hτs hlenStrong hstrongs ih =>
      subst hτ
      subst hτs
      have hn : ∀ i (hi : i < τs.length), NegClean D Γ polarity τs[i] :=
        fun i hi => hneg.mono fun h => .tuple rfl hi h
      replace hvalueWf := EndGood.tuple hvalueWf
      replace hendable := hendable.tuple_inv
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (hvalueWf _ (List.getElem_mem (by omega)))
                (hendable i (by omega)) (hn i (by omega)))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (hvalueWf _ (List.getElem_mem (by omega)))
                (hendable i (by omega)) (hn i (by omega)))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .box rfl h
      replace hvalueWf := EndGood.box hvalueWf
      replace hendable := hendable.box_inv
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive hvalueWf hendable hn)
        · exact .box rfl rfl (ih hended .negative hvalueWf hendable hn)
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.mutBorrow_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Ty.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | @mutBorrowLive Γ τ τ' τ_p τ_c τ'_p τ'_c α hτ hτs hclean hstrongp hstrongc ihp ihc =>
      subst hτ
      subst hτs
      replace hvalueWf := EndGood.mutBorrow hvalueWf
      obtain ⟨hsp, hsc⟩ : τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ := by
        rcases hendable.mutBorrow_inv with ⟨hd, -⟩ | ⟨-, h⟩
        · exact absurd hd hclean
        · exact h
      have hnα : ¬ LftDead Γ α := fun h => hclean (.mutBorrowDead rfl h)
      have hnp : ¬ τ_p.HasDeadBorrow D Γ := fun h => hclean (.mutBorrowPromised rfl h)
      have hnc : ¬ τ_c.HasDeadBorrow D Γ := fun h => hclean (.mutBorrowCurrent rfl h)
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ := Ty.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hnα]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl)
          (ihp hp .negative hvalueWf.2.1 hsp (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .positive hvalueWf.2.2 hsc (.of_clean hnc)))
      · exact .mutBorrow rfl rfl (LftLe.refl)
          (ihp hp .positive hvalueWf.2.1 hsp (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .negative hvalueWf.2.2 hsc (.of_clean hnc)))
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.shrBorrow_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Ty.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | @shrBorrowLive Γ τ τ' τ₀ τ'₀ α hτ hτs hclean hstrong ih =>
      subst hτ
      subst hτs
      have hwτ := hvalueWf.1
      replace hvalueWf := EndGood.shrBorrow hvalueWf
      have hse : τ₀.StrongEndable D Δ Γ := by
        rcases hendable.shrBorrow_inv with ⟨hd, -⟩ | ⟨-, h⟩
        · exact absurd hd hclean
        · exact h
      have hnα : ¬ LftDead Γ α := fun h => hclean (.shrBorrowDead rfl h)
      have hn : ¬ τ₀.HasDeadBorrow D Γ := fun h => hclean (.shrBorrow rfl h)
      obtain ⟨τ_ei, hout, hi⟩ := Ty.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hnα]
      rw [hα]
      have hwe : τ_ei.WellFormed D Δ := hi.wf_fwd hD hvalueWf.1
      have hws : τ'₀.WellFormed D Δ := hstrong.wf_fwd hD hvalueWf.1
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl)
          ((ih hi .positive hvalueWf hse (.of_clean hn)).toShared)
      · exact .shrBorrow rfl rfl (LftLe.refl)
          ((ih hi .negative hvalueWf hse (.of_clean hn)).toShared)
  | @mutLoanDead Γ τ τ' τ₀ τ'₀ α hτ hτs hdead hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .mutLoan rfl h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      replace hendable := hendable.mutLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Ty.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hdead]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeftOld rfl rfl (by decide) (LftDead.emptyDead rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoanRightOld rfl rfl
          (ih hi .negative hvalueWf hendable hn)
  | @mutLoanLive Γ τ τ' τ₀ τ'₀ α hτ hτs hlive hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .mutLoan rfl h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      replace hendable := hendable.mutLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Ty.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoan rfl rfl (LftLe.refl)
          (ih hi .negative hvalueWf hendable hn)
  | @shrLoanDead Γ τ τ' τ₀ τ'₀ α hτ hτs hdead hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .shrLoan rfl h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      replace hendable := hendable.shrLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Ty.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hdead]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeftOld rfl rfl (by decide) (LftDead.emptyDead rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoanRightOld rfl rfl
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | @shrLoanLive Γ τ τ' τ₀ τ'₀ α hτ hτs hlive hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .shrLoan rfl h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      replace hendable := hendable.shrLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Ty.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl)
          (Subtype.of_empty_alpha (ih hi .positive hvalueWf hendable hn))
      · exact .shrLoan rfl rfl (LftLe.refl)
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · exact SubtypeM.botOld rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hce.symm.trans hcs))) nofun
        · exact SubtypeM.botOld rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hcs.symm.trans hce))) nofun
      | _ => simp only [reduceCtorEq] at *
  | fnPtrDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          exact Ty.endLifetimes_below_bot hD (.fnPtr rfl) hvalueWf.1 hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | @fnPtrLive Γ Γ' τ₁ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he he' hnd hfr hΓ' hlen hlen'
      hends hτs' hend' hτ'₀ hC hC' _ _ =>
      -- `τ` has no dead borrow, so all its lifetimes are live and its strong ending is a
      -- regular ending: both endings are layout equivalent and well formed, hence subtypes
      -- of each other in any context.
      have hstrong : τ₁.StrongEndLifetimes D Δ Γ τ' :=
        .fnPtrLiveOld he he' hnd hfr hΓ' hlen hlen' hends hτs' hend' hτ'₀ hC hC'
      subst he
      have hw := hvalueWf.1
      have hend₂ := hstrong.toEnd (Ty.HasDeadBorrow.fnPtr_allLive hnd)
      have hle := hend.layoutEquivalentAux hD _ le_rfl hw.toL hw.closed hend₂
      obtain ⟨h₁, h₂⟩ := hle.subtype hD Δ Γ ∅ (hend.wf_fwd hD hw) (hend₂.wf_fwd hD hw)
      cases polarity with
      | positive => exact h₁
      | negative => exact h₂
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.adt_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Ty.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.resBorrow_inv with ⟨hd, -⟩ | ⟨-, -, hfg⟩ | ⟨-, hcl, -⟩
          · exact absurd hd hlive.not_dead
          · exact Ty.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | @adt Γ τ τ' T αs τs ss hτ hτs hclean hlenStrong hstrongs ih =>
      subst hτ
      subst hτs
      obtain ⟨⟨T_d, hd, hlenαd, hlenτd⟩, hargsWf⟩ := EndGood.adt hvalueWf
      have hendable' : ∀ j (hj : j < τs.length), τs[j].StrongEndable D Δ Γ := by
        rcases hendable.adt_inv with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hclean
        · exact h
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Ty.EndLifetimes.adt_inv (out := τ_e) hend
      have hαs : endLftArgs Γ αs = αs := by
        rw [endLftArgs]
        conv_rhs => rw [← List.map_id αs]
        refine List.map_congr_left (fun α hα => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
        have hnd : ¬ LftDead Γ αs[i] := fun h => hclean (.adtLifetime rfl hi h)
        simp [LftCtx.endLft, hnd]
      rw [hαs] at hout
      subst hout
      have hargWf : ∀ j (hj : j < τs.length), EndGood D Δ N τs[j] :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hn : ∀ (p : EndPol) j (hj : j < τs.length), NegClean D Γ p τs[j] :=
        fun _ j hj => .of_clean (fun h => hclean (.adtArg rfl hj h))
      -- A `Call` argument is compared at `fnptr`: it is all live (no dead borrow), so
      -- its strong ending is a regular ending, layout equivalent to `τe[j]`.
      have hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
          SubtypeM D Δ Γ ∅ .fnptr (τe[j]'(by omega)) (ss[j]'(by omega)) ∧
            SubtypeM D Δ Γ ∅ .fnptr (ss[j]'(by omega)) (τe[j]'(by omega)) := by
        intro j hj hcj
        have hwj := (hargWf j hj).1
        have hall : τs[j].LiveLifetimes Γ := Classical.byContradiction fun hnl =>
          hclean (.adtCall rfl hd hj hcj hnl)
        have hend₂ := (hstrongs j hj).toEnd hall
        have hle := (hends j hj).layoutEquivalentAux hD _ le_rfl hwj.toL hwj.closed hend₂
        have hwe := (hends j hj).wf_fwd hD hwj
        have hws := hend₂.wf_fwd hD hwj
        exact hle.subtypeRecCS hD .fnptr Δ Γ ∅ hwe.closed hws.closed hwe.toL hws.toL
      cases polarity with
      | positive =>
        refine .adtOld rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        by_cases hcj : T_d.varIsCall j = true
        · rw [TypeDecl.adtMode, ite_eq_left hcj]
          obtain ⟨h₁, h₂⟩ := hcall j hj₀ hcj
          exact SubtypeMV.of_both h₁ h₂
        rw [TypeDecl.adtMode, ite_eq_right hcj]
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hendable' j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
      | negative =>
        refine .adtOld rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        by_cases hcj : T_d.varIsCall j = true
        · rw [TypeDecl.adtMode, ite_eq_left hcj]
          obtain ⟨h₁, h₂⟩ := hcall j hj₀ hcj
          exact SubtypeMV.of_both h₂ h₁
        rw [TypeDecl.adtMode, ite_eq_right hcj]
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hendable' j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
  | @cons Γ τ τ' T n τs ss υs υss hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihυ =>
      subst hτ
      subst hτs
      have hn : ∀ k (hk : k < υs.length), NegClean D Γ polarity υs[k] := fun k hk =>
        hneg.mono fun h => .cons rfl hk h
      have hfieldsWf := EndGood.cons hvalueWf
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Ty.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      replace hendable := hendable.cons_inv
      cases polarity with
      | positive =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hendsτ j (by omega)).symm.trans (hstrongτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .positive
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable k (by omega)) (hn k (by omega)))
      | negative =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hstrongτ j (by omega)).symm.trans (hendsτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .negative
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable k (by omega)) (hn k (by omega)))
  | @variants Γ τ τ' T τs ss V VS hτ hτs hlenτS hstrongτ hVS hnoneS hlenυS _ ihυ =>
      subst hτ
      subst hτs
      obtain ⟨τe, Ve, hout, hlenτE, hτE, hVE, hnoneE, hlenυE, hendsυ⟩ :=
        Ty.EndLifetimes.variants_inv hend
      subst hout
      obtain ⟨hw, hN⟩ := hvalueWf
      have hfWf := (Ty.WellFormed.variants_inv hw).2
      obtain ⟨-, ⟨T_d, hd, hlenTV, hlenC, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
      simp only [Ty.nodes] at hN
      have hendable' := hendable.variants_inv
      have hn : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
          NegClean D Γ polarity υs[k] := fun n υs h k hk =>
        hneg.mono fun hb => .variants rfl h hk hb
      have hgood : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
          EndGood D Δ N υs[k] := fun n υs h k hk =>
        ⟨hfWf n υs h k hk, by
          have := Tys.nodes_getElem_le _ k hk
          have := Variants.nodes_le_of_mem (Variants.lookup_mem h)
          omega⟩
      have baseE : ∀ n υs', Variants.lookup Ve n = some υs' →
          ∃ υs, Variants.lookup V n = some υs := fun n υs' h =>
        Option.ne_none_iff_exists'.mp fun e => by simp [(hnoneE n).mp e] at h
      have baseS : ∀ n υs', Variants.lookup VS n = some υs' →
          ∃ υs, Variants.lookup V n = some υs := fun n υs' h =>
        Option.ne_none_iff_exists'.mp fun e => by simp [(hnoneS n).mp e] at h
      cases polarity with
      | positive =>
          refine .variants rfl rfl hd (by omega) (by omega)
            (fun j hj => (hτE j (by omega) (by omega)).symm.trans (hstrongτ j (by omega)))
            (by omega) (by omega)
            (fun n h e => h ((hnoneE n).mp ((hnoneS n).mpr e)))
            (fun n υe υs' h => ?_) (fun n υe υs' h k hk hk' => ?_) rfl
            (fun n υs' h => absurd ((hnoneS n).mp ((hnoneE n).mpr h.1)) (by simp [h.2]))
            (fun n υs' h => absurd ((hnoneS n).mp ((hnoneE n).mpr h.1)) (by simp [h.2]))
          · obtain ⟨υs, h₀⟩ := baseE n υe h.1
            exact (hlenυE n υs υe h₀ h.1).symm.trans (hlenυS n υs υs' ⟨h₀, h.2⟩)
          · obtain ⟨υs, h₀⟩ := baseE n υe h.1
            have hl := hlenυE n υs υe h₀ h.1
            have hk₀ : k < υs.length := by omega
            exact ihυ n υs υs' ⟨h₀, h.2⟩ k hk₀ hk' (hendsυ n υs υe h₀ h.1 k hk₀ hk) .positive
              (hgood n υs h₀ k hk₀) (hendable' n υs h₀ k hk₀) (hn n υs h₀ k hk₀)
      | negative =>
          refine .variants rfl rfl hd (by omega) (by omega)
            (fun j hj => (hstrongτ j (by omega)).symm.trans (hτE j (by omega) (by omega)))
            (by omega) (by omega)
            (fun n h e => h ((hnoneS n).mp ((hnoneE n).mpr e)))
            (fun n υs' υe h => ?_) (fun n υs' υe h k hk hk' => ?_) rfl
            (fun n υe h => absurd ((hnoneE n).mp ((hnoneS n).mpr h.1)) (by simp [h.2]))
            (fun n υe h => absurd ((hnoneE n).mp ((hnoneS n).mpr h.1)) (by simp [h.2]))
          · obtain ⟨υs, h₀⟩ := baseS n υs' h.1
            exact (hlenυS n υs υs' ⟨h₀, h.1⟩).symm.trans (hlenυE n υs υe h₀ h.2)
          · obtain ⟨υs, h₀⟩ := baseS n υs' h.1
            have hl := hlenυS n υs υs' ⟨h₀, h.1⟩
            have hk₀ : k < υs.length := by omega
            exact ihυ n υs υs' ⟨h₀, h.1⟩ k hk₀ hk (hendsυ n υs υe h₀ h.2 k hk₀ hk') .negative
              (hgood n υs h₀ k hk₀) (hendable' n υs h₀ k hk₀) (hn n υs h₀ k hk₀)

theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hΩwf : Ω.WellFormed D Δ)
    (hendable : Ω.StrongEndable D Δ (Γ.kill Alpha))
    (hend : Ω.EndLifetimes D (Γ.kill Alpha) Ω')
    (hstrong : Ω.StrongEndLifetimes D Δ (Γ.kill Alpha) Ω'') :
    Env.Subtype D Δ (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Ty.EndLifetimes D (Γ.kill Alpha) p.2 p'.2)
    bindings bindings' at hend
  replace hstrong := hstrong.forall₂
  replace hendable : bindings.Forall (fun p => p.2.StrongEndable D Δ (Γ.kill Alpha)) :=
    List.forall_iff_forall_mem.mpr fun p hp => hendable p.1 p.2 hp
  replace hΩwf := Env.WellFormed_iff_forall.mp hΩwf
  refine Env.Subtype.iff_forall₂.mpr ?_
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      BC.Subtype D Δ (Γ.endLifetimes Alpha) ∅ p.2 p'.2)
    bindings' bindings''
  induction hend generalizing bindings'' with
  | nil =>
      cases hstrong
      exact .nil
  | cons hhead htail ih =>
      cases hstrong with
      | cons hstrongHead hstrongTail =>
          simp only [List.forall_cons] at hΩwf hendable
          exact .cons
            ⟨hhead.1.symm.trans hstrongHead.1,
              Ty.endLifetimes_strongEnd hD _
                hhead.2 hstrongHead.2 .positive
                ⟨hΩwf.1, Nat.le_refl _⟩ hendable.1 (fun h => nomatch h)⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)


end BorrowCheck.BC

end
