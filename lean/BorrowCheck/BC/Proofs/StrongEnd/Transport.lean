/-
  BorrowCheck.BC.Proofs.StrongEnd.Transport — transporting subtyping,
  shared subtyping and forgettability along lifetime ending, and the
  comparison of regular with strong lifetime ending.

  **These theorems exist solely to support strong ending.** That is what
  licenses them to assume `Value.WellFormed`: since `End-Bottom` may replace a
  bottom's annotation by any compatible type, relating two endings of the same
  ADT needs the declaration to exist. Do not use `BC.Value.WellFormed` outside
  this development.
-/
module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC

private theorem Value.EndLifetimes.symbolic_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {l : Literal.Ty} {out : Value}
    (h : (Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {τ₀ τ₁ out : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | symbolic he | fnPtr he => cases he

attribute [local simp] LftLiveNonempty.not_dead

private theorem Value.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f out : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (LftCtx.endLft Ξ α) p c (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_free
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_f out : Value}
    (h : (Value.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (LftCtx.endLft Ξ α) p (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_free
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {p p' c c' : Value}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Value.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (LftCtx.endLft Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [LftCtx.endLft, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) hp hc

private theorem Value.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Ξ τ') :
    (Value.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (LftCtx.endLft Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [LftCtx.endLft, hd]) hd h
  · exact .mutLoanLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) h

private theorem Value.EndLifetimes.compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {τ τ₀ τ₁ : Value} (hw : τ.WellFormedL D Δ)
    (h₀ : τ.EndLifetimes D Ξ τ₀)
    (h₁ : τ.EndLifetimes D Ξ τ₁) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormedL_compat hD (Δ := Δ)).2 hw)

theorem Compat.endLifetimesRec (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormedL_compat hD (Δ := Δ)).2
      ((Compat.wellFormedL_iff hD h).mp hw)))

/-- The induction behind `Value.EndLifetimes.relatedRec`, on the number of
    nodes (the opened children of a function pointer are not subterms).

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal. Bottom and
    constructor layout annotations are related by compatibility, which the
    corresponding subtyping rules absorb. Both directions are proved simultaneously
    because the ADT rules compare type arguments at their declared variance.

    The source has to be well formed: `SharedSubtype-MutableBorrow` compares the
    two promise types with `Compat`, which the `Compat` rules only derive for a
    constructor application whose fields match its declaration. -/
private theorem Value.EndLifetimes.relatedAux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (N : Nat) :
    ∀ {Γ Ξ : LftCtx} {τ τ₀ : Value}, τ.EndLifetimes D Ξ τ₀ → τ.nodes ≤ N →
      τ.WellFormedL D Δ → τ.LCv [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  induction N with
  | zero =>
      intro Γ Ξ τ τ₀ _ hn
      cases τ with
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
          simp only [Value.nodes] at hn
          omega
  | succ N IH =>
    intro Γ Ξ τ τ₀ h₀
    induction h₀ with
    | symbolic he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        rw [h₁.symbolic_inv]
        exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
    | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
        subst_vars
        intro hn hw hl out hend
        obtain ⟨τ'₀, τ'₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
        subst ho
        have hr := Value.WellFormedL.ifThenElse_iff.mp hw
        obtain ⟨s₀, s₀', ss₀, ss₀'⟩ := ih₀ (by simp only [Value.nodes] at hn; omega) hr.2.1 (by lcv_close) he₀
        obtain ⟨s₁, s₁', ss₁, ss₁'⟩ := ih₁ (by simp only [Value.nodes] at hn; omega) hr.2.2 (by lcv_close) he₁
        exact ⟨.ifThenElse rfl rfl s₀ s₁, .ifThenElse rfl rfl s₀' s₁',
          .ifThenElse rfl rfl ss₀ ss₁, .ifThenElse rfl rfl ss₀' ss₁'⟩
    | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, c₁, f₁, ho, hp₁, hc₁, hf₁⟩ := h₁.resLoan_inv
        subst ho
        have hr := Value.WellFormedL.resLoan_iff.mp hw
        obtain ⟨sp₀, sp₁, _, _⟩ := ihp (by simp only [Value.nodes] at hn; omega) hr.2.2.1 (by lcv_close) hp₁
        obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc (by simp only [Value.nodes] at hn; omega) hr.2.2.2.1 (by lcv_close) hc₁
        obtain ⟨sf₀, sf₁, ssf₀, ssf₁⟩ := ihf (by simp only [Value.nodes] at hn; omega) hr.2.2.2.2 (by lcv_close) hf₁
        have hcp := Value.EndLifetimes.compat hD hr.2.2.1 hp hp₁
        exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) sp₁ sc₀.of_empty_alpha sf₀,
          .resLoan rfl rfl (.refl rfl) (.refl rfl) sp₀ sc₁.of_empty_alpha sf₁,
          .resLoan rfl rfl (.refl rfl) (.refl rfl) hcp ssc₀ ssf₀,
          .resLoan rfl rfl (.refl rfl) (.refl rfl) hcp.symm ssc₁ ssf₁⟩
    | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, f₁, ho, hp₁, hf₁⟩ := h₁.resBorrow_inv
        subst ho
        have hr := Value.WellFormedL.resBorrow_iff.mp hw
        obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp (by simp only [Value.nodes] at hn; omega) hr.2.1 (by lcv_close) hp₁
        obtain ⟨sf₀, sf₁, ssf₀, ssf₁⟩ := ihf (by simp only [Value.nodes] at hn; omega) hr.2.2 (by lcv_close) hf₁
        exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) sp₀.of_empty_alpha sf₁,
          .resBorrow rfl rfl (.refl rfl) (.refl rfl) sp₁.of_empty_alpha sf₀,
          .resBorrow rfl rfl (.refl rfl) (.refl rfl) ssp₀ ssf₁,
          .resBorrow rfl rfl (.refl rfl) (.refl rfl) ssp₁ ssf₀⟩
    | lit he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | lit hs ho =>
            injection hs with hs
            subst_vars
            exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
        | _ => simp only [reduceCtorEq] at *
    | var he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | var hs ho =>
            injection hs with hs
            subst_vars
            exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
        | _ => simp only [reduceCtorEq] at *
    | bot he₀ he₁ hc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | bot hs ho hc' =>
            injection hs with hs
            subst_vars
            have hcc := hc.symm.trans hc'
            have hs₀ : Compat D (Value.bot _) _ := Compat.bot rfl hcc
            have hs₁ : Compat D (Value.bot _) _ := Compat.bot rfl hcc.symm
            exact ⟨.bot rfl rfl (.bot rfl) hs₀.symm,
              .bot rfl rfl (.bot rfl) hs₁.symm,
              .bot rfl rfl hs₀, .bot rfl rfl hs₁⟩
        | _ => simp only [reduceCtorEq] at *
    | box he₀ he₁ _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | box hs ho hi =>
            injection hs with hs
            subst_vars
            obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
                (Value.WellFormedL.box_iff.mp hw)
                (by lcv_close) hi
            exact ⟨.box rfl rfl s₀, .box rfl rfl s₁,
              .box rfl rfl ss₀, .box rfl rfl ss₁⟩
        | _ => simp only [reduceCtorEq] at *
    | mutBorrowDead he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp (by simp only [Value.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁
        obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc (by simp only [Value.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁
        exact ⟨.mutBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) sp₁ sc₀.of_empty_alpha,
          .mutBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) sp₀ sc₁.of_empty_alpha,
          .mutBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) ssp₁ ssc₀,
          .mutBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) ssp₀ ssc₁⟩
    | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp (by simp only [Value.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁
        obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc (by simp only [Value.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁
        exact ⟨.mutBorrow rfl rfl (LftLe.refl rfl) sp₁ sc₀.of_empty_alpha,
          .mutBorrow rfl rfl (LftLe.refl rfl) sp₀ sc₁.of_empty_alpha,
          .mutBorrow rfl rfl (LftLe.refl rfl) ssp₁ ssc₀,
          .mutBorrow rfl rfl (LftLe.refl rfl) ssp₀ ssc₁⟩
    | shrBorrowDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        obtain ⟨_, _, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close) hb
        exact ⟨.shrBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) ss₀,
          .shrBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) ss₁,
          .shrBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) ss₀,
          .shrBorrow (α := none) (β := none) rfl rfl (LftLe.refl rfl) ss₁⟩
    | shrBorrowLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        obtain ⟨_, _, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close) hb
        exact ⟨.shrBorrow rfl rfl (LftLe.refl rfl) ss₀,
          .shrBorrow rfl rfl (LftLe.refl rfl) ss₁,
          .shrBorrow rfl rfl (LftLe.refl rfl) ss₀,
          .shrBorrow rfl rfl (LftLe.refl rfl) ss₁⟩
    | mutLoanDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hb
        exact ⟨.mutLoan (α := none) (β := none) rfl rfl (LftLe.refl rfl) s₀,
          .mutLoan (α := none) (β := none) rfl rfl (LftLe.refl rfl) s₁,
          .mutLoan (α := none) (β := none) rfl rfl (LftLe.refl rfl) ss₀,
          .mutLoan (α := none) (β := none) rfl rfl (LftLe.refl rfl) ss₁⟩
    | mutLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hb
        exact ⟨.mutLoan rfl rfl (LftLe.refl rfl) s₀,
          .mutLoan rfl rfl (LftLe.refl rfl) s₁,
          .mutLoan rfl rfl (LftLe.refl rfl) ss₀,
          .mutLoan rfl rfl (LftLe.refl rfl) ss₁⟩
    | shrLoanDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hb
        exact ⟨.shrLoan (α := none) (β := none) rfl rfl (LftLe.refl rfl) s₀.of_empty_alpha,
          .shrLoan (α := none) (β := none) rfl rfl (LftLe.refl rfl) s₁.of_empty_alpha,
          .shrLoan (α := none) (β := none) rfl rfl ss₀,
          .shrLoan (α := none) (β := none) rfl rfl ss₁⟩
    | shrLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hb
        exact ⟨.shrLoan rfl rfl (LftLe.refl rfl) s₀.of_empty_alpha,
          .shrLoan rfl rfl (LftLe.refl rfl) s₁.of_empty_alpha,
          .shrLoan rfl rfl ss₀, .shrLoan rfl rfl ss₁⟩
    | tuple he₀ he₁ hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | tuple hs ho hlen₁ hends₁ =>
            injection hs with hs
            subst_vars
            have key : ∀ i (hi : i < _), _ := fun i hi =>
              ih i hi (by have := Values.nodes_getElem_le _ i hi; simp only [Value.nodes] at hn; omega)
                (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)) (by lcv_close)
                (hends₁ i hi)
            exact ⟨.tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).1),
              .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.1),
              .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.1),
              .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.2)⟩
        | _ => simp only [reduceCtorEq] at *
    | adt he₀ he₁ hlen _ ih =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | cons he₀ he₁ hlenτ hcompat hlenυ _ ihυ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe, υe, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
          Value.EndLifetimes.cons_inv h₁
        subst ho
        have hwc := Value.WellFormedL.cons_iff.mp hw
        have keyυ : ∀ k (hk : k < _), _ := fun k hk =>
          ihυ k hk (by have := Values.nodes_getElem_le _ k hk; simp only [Value.nodes] at hn; omega)
          (hwc.2.2 _ (List.getElem_mem hk)) (by lcv_close) (hendsυ₁ k hk)
        exact ⟨.cons rfl rfl (by omega)
            (fun j hj => (hcompat j (by omega)).symm.trans (hendsτ₁ j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).1),
          .cons rfl rfl (by omega)
            (fun j hj => (hendsτ₁ j (by omega)).symm.trans (hcompat j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).2.1),
          .cons rfl rfl (by omega)
            (fun j hj => (hcompat j (by omega)).symm.trans (hendsτ₁ j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).2.2.1),
          .cons rfl rfl (by omega)
            (fun j hj => (hendsτ₁ j (by omega)).symm.trans (hcompat j (by omega)))
            (by omega) (fun k hk => (keyυ k (by omega)).2.2.2)⟩
    | @fnPtr τf τf' τ₀ τ'₀ n C τs τs' he₀ he₁ hlen hends hend _ _ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | @fnPtr _ _ _ τB _ _ _ τsB hs ho hlen₁ hends₁ hend₁ =>
          -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
          sorry
        | _ => simp only [reduceCtorEq] at *

/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.** See `Value.EndLifetimes.relatedAux`:
    the type must be closed outside its layout annotations, since
    `Value.WellFormedL` does not inspect function-pointer constraints
    (counterexample in `LLBCA/Proofs/Tests/RelatedRecFnPtr.lean`). -/
theorem Value.EndLifetimes.relatedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedL D Δ → τ.LCv [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ :=
  fun hw hl _ h₁ => Value.EndLifetimes.relatedAux hD τ.nodes h₀ (Nat.le_refl _) hw hl h₁


/-- Every value has *some* ending: `Value.EndLifetimes` is total. This is what
    lets `Subtype-Forgettable` pick an ending for the intermediate type it
    quantifies over. -/
private theorem Values.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ (τs : List Value), (∀ τ ∈ τs, ∃ τ', Value.EndLifetimes D Ξ τ τ') →
      ∃ τs' : List Value, ∃ _hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), Value.EndLifetimes D Ξ τs[i] τs'[i] := by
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

theorem Value.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ τ : Value, τ.LCv [] → ∃ τ', Value.EndLifetimes D Ξ τ τ' := by
  intro τ
  induction τ using Value.induct with
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.2.1
      obtain ⟨p, hp⟩ := ihp hl.2.1
      obtain ⟨c, hc⟩ := ihc hl.2.2.1
      obtain ⟨f, hf⟩ := ihf hl.2.2.2.2
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resLoan (LftCtx.endLft Ξ a) p c (LftCtx.endLft Ξ b) f,
        .resLoan rfl rfl rfl rfl hp hc hf⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.1
      obtain ⟨p, hp⟩ := ihp hl.2.1
      obtain ⟨f, hf⟩ := ihf hl.2.2.2
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resBorrow (LftCtx.endLft Ξ a) p (LftCtx.endLft Ξ b) f,
        .resBorrow rfl rfl rfl rfl hp hf⟩
  | lit l => intro _; exact ⟨.lit l, .lit rfl rfl⟩
  | symbolic s l => intro _; exact ⟨.symbolic s l, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨τ'₀, h₀⟩ := ih₀ hl.1
      obtain ⟨τ'₁, h₁⟩ := ih₁ hl.2
      exact ⟨.ifThenElse s τ'₀ τ'₁, .ifThenElse rfl rfl h₀ h₁⟩
  | var name => intro _; exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      intro hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      obtain ⟨τs', hlen, hends⟩ :=
        Values.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ (hl τ hτ))
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨p', hp⟩ := ihp hl.2.1
      obtain ⟨c', hc⟩ := ihc hl.2.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow a p' c', .mutBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) hp hc⟩
  | shrBorrow α τ₀ ih =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih hl.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow a τ', .shrBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | mutLoan α τ₀ ih =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih hl.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan a τ', .mutLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | shrLoan α τ₀ ih =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih hl.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan a τ', .shrLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | box τ₀ ih =>
      intro hl
      simp only [Value.LCv] at hl
      obtain ⟨τ', h⟩ := ih hl
      exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      intro hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      rw [← LftVar.map_ofOpt_toFree?_of_closed hl.1]
      obtain ⟨τs', hlen, hends⟩ :=
        Values.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ (hl.2 τ hτ))
      exact ⟨.adt T (((αs.map LftVar.toFree?).map (LftCtx.endLft Ξ)).map LftVar.ofOpt) τs',
        .adt rfl rfl (by simp) (fun i hi => by simp) hlen hends⟩
  | cons T n τs υs ihτ ihυ =>
      intro hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      obtain ⟨υs', hlenυ, hendsυ⟩ :=
        Values.exists_endLifetimes Ξ υs (fun υ hυ => ihυ υ hυ (hl υ hυ))
      exact ⟨.cons T n τs υs',
        .cons rfl rfl rfl (fun _ _ => .refl rfl) hlenυ hendsυ⟩
  | bot τ₀ _ => intro _; exact ⟨.bot τ₀, .bot rfl rfl (.refl rfl)⟩
  | fnPtr n C τs τ₀ ihs ih =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry

/-! ### Closedness of compatible types and of endings -/

/-- Opening the binder of a function-pointer body at `n` free lifetimes
    characterizes its closedness under the binder. -/
private theorem Value.closedIn_iff_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) (X : Value) :
    X.ClosedIn [n] ↔ (X.openBody (γs.map some)).Closed :=
  ⟨fun h => Value.LC_openBody (by simpa using hγ) h,
    fun h => Value.closedIn_of_openLft (by simpa using hγ) X [] h⟩

/-- The constraints of a function pointer whose opening is closed are closed under
    its binder. -/
private theorem LftVarConstraint.closedIn_of_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C)) :
    ∀ c ∈ C, LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer := by
  intro c hc
  have hc' := h _ (List.mem_map_of_mem (f := fun γ : LftVarConstraint =>
    (⟨γ.shorter.bind (LftVar.openLft 0 (γs.map some)),
      γ.longer.bind (LftVar.openLft 0 (γs.map some))⟩ : LftVarConstraint)) hc)
  exact ⟨LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.1,
    LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.2⟩

/-- **Compatible types are closed together**: compatibility only relates free
    lifetimes. -/
theorem Compat.closed_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.Closed ↔ τ'.Closed := by
  induction h with
  | refl he => subst he; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | literalValue hv₀ hv₁ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Literal.Val.toType]
  | mutBorrow hv₀ hv₁ _ _ ih₁ ih₂ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih₁ ih₂ ⊢
      exact and_congr ih₁ ih₂
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact and_comm.trans ih
  | resLoan hv₀ _ _ _ ihpc ihcf ihcτ =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihpc ihcf ihcτ ⊢
      constructor
      · rintro ⟨_, hc, _⟩
        exact ihcτ.mp hc
      · intro hτ
        have hc := ihcτ.mpr hτ
        exact ⟨ihpc.mpr hc, hc, ihcf.mp hc⟩
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | adt hv₀ hv₁ _ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | @consAdt v₀ v₁ T T_d n αs' τs τs' υs τf hv₀ hv₁ hd _ hlenτ _ hn hf hlenυ _ ihτ ihυ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (ihτ i (by omega)).mp (hτs i (by omega))
      · intro hτs'
        have hτs : ∀ i (hi : i < τs.length), τs[i].ClosedIn [] := fun i hi =>
          (ihτ i hi).mpr (hτs' i (by omega))
        refine ⟨hτs, fun k hk => (ihυ k hk).mpr ?_⟩
        have hk' : k < (T_d.ctor n).fields.length := by
          have hkf : k < τf.length := by omega
          subst hf
          simpa [TypeDecl.fieldTypes] using hkf
        subst hf
        simp only [TypeDecl.fieldTypes, List.getElem_map]
        exact Value.LC_substDecl _ [] _ _
          ((hD.wellFormedCtors hd) _ (TypeDecl.ctor_mem hn) k hk').closed
          (fun α hα => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
            exact LftVar.LC_ofOpt [] a)
          (Values.LC_iff.mpr (List.forall_mem_iff_forall_getElem.mpr hτs'))
  | fnPtr hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀ hv₁
      have hCn := LftVarConstraint.closedIn_of_openBody hγ hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ' hC'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨fun i hi => hCn' _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ' _).mpr (ih.mp ((Value.closedIn_iff_openBody hγ _).mp hτ))⟩
        have := (ihs k (by omega)).mp ((Value.closedIn_iff_openBody hγ _).mp (hτs k (by omega)))
        exact (Value.closedIn_iff_openBody hγ' _).mpr this
      · rintro ⟨_, hτs', hτ'⟩
        refine ⟨fun i hi => hCn _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mpr ((Value.closedIn_iff_openBody hγ' _).mp hτ'))⟩
        have := (ihs k hk).mpr ((Value.closedIn_iff_openBody hγ' _).mp (hτs' k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
  | symbolic hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, true_iff] at ih ⊢
      exact ih
  | ifThenElse hv₀ _ _ ih₀ ih₁ =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn] at ih₀ ih₁ ⊢
      constructor
      · rintro ⟨h₀, _⟩
        exact ih₀.mp h₀
      · intro h
        exact ⟨ih₀.mpr h, ih₁.mpr h⟩

/-- **Shared subtyping relates closed types to closed types.** Its rules only relate
    free lifetimes, and layout annotations are related by compatibility. -/
theorem SharedSubtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') : τ.Closed ↔ τ'.Closed := by
  induction h using SharedSubtype.recShared
    (motive_2 := fun _ _ τ τ' _ => τ.Closed ↔ τ'.Closed) with
  | refl he => subst he; exact Iff.rfl
  | transRule _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Literal.Val.toType]
  | symbolicElim hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn]
  | symbolicSubtype hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn]
  | ifThenElse hs ht _ _ ih₀ ih₁ =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn] at ih₀ ih₁ ⊢
      exact and_congr ih₀ ih₁
  | mutBorrow hs ht _ _ _ ihp ihc =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ⊢
      exact and_congr ihp.symm ihc
  | shrBorrow hs ht _ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | mutLoan hs ht _ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoan hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hs ht _ _ _ _ ihp ihf =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihf ⊢
      exact and_congr ihp ihf.symm
  | resBorrowActivate hs ht _ =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and]
      exact and_comm
  | resBorrowRight hs ht =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and]
      exact and_comm
  | resLoan hs ht _ _ hp _ _ ihc ihf =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihc ihf ⊢
      exact and_congr (Compat.closed_iff hD hp) (and_congr ihc ihf)
  | resLoanActivate hs ht _ hpc hcf =>
      subst hs ht
      have hpc' := Compat.closed_iff hD hpc
      have hcf' := Compat.closed_iff hD hcf
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at hpc' hcf' ⊢
      constructor
      · rintro ⟨_, _, hf⟩
        exact hf
      · intro hf
        exact ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩
  | resLoanDeadRight hs ht _ hpc hcf =>
      subst hs ht
      have hpc' := Compat.closed_iff hD hpc
      have hcf' := Compat.closed_iff hD hcf
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at hpc' hcf' ⊢
      constructor
      · intro hf
        exact ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩
      · rintro ⟨_, _, hf⟩
        exact hf
  | box hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | tuple hs ht hlen _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | bot hs ht hc =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn]
      exact Compat.closed_iff hD hc
  | mutLoanDeadLeft hs ht _ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoanLeft hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | mutLoanRight hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoanRight hs ht _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | adt hs ht _ _ _ hlenτ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | cons hs ht hlenτ hτ hlenυ _ ih =>
      subst hs ht
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · rintro ⟨hτs, hυs⟩
        exact ⟨fun i hi => (Compat.closed_iff hD (hτ i (by omega))).mp (hτs i (by omega)),
          fun k hk => (ih k (by omega)).mp (hυs k (by omega))⟩
      · rintro ⟨hτs, hυs⟩
        exact ⟨fun i hi => (Compat.closed_iff hD (hτ i hi)).mpr (hτs i (by omega)),
          fun k hk => (ih k hk).mpr (hυs k (by omega))⟩
  | consAdt hs ht hd _ hlenτ hτ hn hf hlenυ _ ih =>
      subst hs ht hf
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (Compat.closed_iff hD (hτ i (by omega))).mp (hτs i (by omega))
      · intro hτs'
        refine ⟨fun i hi => (Compat.closed_iff hD (hτ i hi)).mpr (hτs' i (by omega)),
          fun k hk => (ih k hk).mpr ?_⟩
        exact TypeDecl.fieldTypes_closed hD hd
          (List.forall_mem_iff_forall_getElem.mpr hτs') _ (List.getElem_mem (by omega))
  | adtStruct hs ht hd _ hone hlenτ hτ hf hlenυ _ ih =>
      subst hs ht hf
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem] at ih ⊢
      constructor
      · intro hτs
        refine ⟨fun i hi => (Compat.closed_iff hD (hτ i (by omega))).mp (hτs i (by omega)),
          fun k hk => (ih k (by omega)).mp ?_⟩
        exact TypeDecl.fieldTypes_closed hD hd
          (List.forall_mem_iff_forall_getElem.mpr hτs) _ (List.getElem_mem (by omega))
      · rintro ⟨hτs', _⟩ i hi
        exact (Compat.closed_iff hD (hτ i hi)).mpr (hτs' i (by omega))
  | fnPtr hs ht hlen hfr hC' _ hC _ _ _ ihs ih =>
      subst hs ht
      have hγ := hfr.1
      have hCn := LftVarConstraint.closedIn_of_openBody hγ hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ hC'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨fun i hi => hCn' _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mp ((Value.closedIn_iff_openBody hγ _).mp hτ))⟩
        have := (ihs k (by omega)).mpr ((Value.closedIn_iff_openBody hγ _).mp (hτs k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
      · rintro ⟨_, hτs', hτ'⟩
        refine ⟨fun i hi => hCn _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mpr ((Value.closedIn_iff_openBody hγ _).mp hτ'))⟩
        have := (ihs k hk).mp ((Value.closedIn_iff_openBody hγ _).mp (hτs' k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
  | covariant _ ih => exact ih
  | contravariant _ ih => exact ih.symm
  | invariant _ _ ih _ => exact ih

/-- **Ending lifetimes keeps a type closed.** The lifetimes it produces are free,
    and `End-Bottom`/`End-Cons` only replace layout annotations by compatible
    types. -/
theorem Value.EndLifetimes.closed {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') : τ.Closed → τ'.Closed := by
  induction h with
  | lit hτ hτ' => subst hτ hτ'; exact id
  | var hτ hτ' => subst hτ hτ'; exact id
  | symbolic hτ hτ' => subst hτ hτ'; exact id
  | tuple hτ hτ' hlen _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      intro hc i hi
      exact ih i (by omega) (hc i (by omega))
  | adt hτ hτ' _ _ hlen _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      intro hc i hi
      exact ih i (by omega) (hc i (by omega))
  | cons hτ hτ' hlenτ hcompat hlenυ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      rintro ⟨hτs, hυs⟩
      exact ⟨fun j hj => (Compat.closed_iff hD (hcompat j (by omega))).mp (hτs j (by omega)),
        fun k hk => ih k (by omega) (hυs k (by omega))⟩
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ⊢
      exact fun hc => ⟨trivial, ihp hc.1, ihc hc.2⟩
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ⊢
      exact fun hc => ⟨ihp hc.1, ihc hc.2⟩
  | shrBorrowDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact fun hc => ⟨trivial, ih hc⟩
  | shrBorrowLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | mutLoanDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact fun hc => ⟨trivial, ih hc⟩
  | mutLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoanDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact fun hc => ⟨trivial, ih hc⟩
  | shrLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst hτ hτ' hα hβ
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihf ⊢
      exact fun hc => ⟨ihp hc.1, ihf hc.2⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst hτ hτ' hα hβ
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihp ihc ihf ⊢
      exact fun hc => ⟨ihp hc.1, ihc hc.2.1, ihf hc.2.2⟩
  | box hτ hτ' _ ih =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | bot hτ hτ' hc =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn]
      exact (Compat.closed_iff hD hc).mp
  | @fnPtr _ _ _ _ _ _ _ n C C' τs τs' τs'' βs hτ hτ' hfr _ hlen hlen' _ hcl _ hcl' _ hC' ihs ih =>
      subst hτ hτ' hcl' hC'
      have hβ : βs.length = n := hfr.1
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      rintro ⟨_, hτs, hτ₀⟩
      have hclose : ∀ X : Value, X.Closed → (X.closeBody βs).ClosedIn [n] := fun X hX => by
        have := Value.closedIn_closeLft βs X [] hX
        rw [hβ] at this
        exact this
      refine ⟨?_, fun k hk => ?_, hclose _ (ih (Value.LC_openBody (by simpa using hβ) hτ₀))⟩
      · have hgen : ∀ (L : List LftOptConstraint), ∀ c ∈ LftOptConstraint.closeBody βs L,
            LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer := by
          intro L
          have := LftVarConstraint.closedIn_closeLft (A := []) βs
            (C := L.map LftOptConstraint.toVar) (fun c hc => by
              obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
              exact ⟨LftVar.LC_ofOpt [] _, LftVar.LC_ofOpt [] _⟩)
          rw [hβ] at this
          exact this
        exact fun i hi => hgen _ _ (List.getElem_mem hi)
      · rw [hcl k (by omega)]
        exact hclose _ (ihs k (by omega)
          (Value.LC_openBody (by simpa using hβ) (hτs k (by omega))))
  | ifThenElse hτ hτ' _ _ ih₀ ih₁ =>
      subst hτ hτ'
      simp only [Value.Closed, Value.ClosedIn] at ih₀ ih₁ ⊢
      exact fun hc => ⟨ih₀ hc.1, ih₁ hc.2⟩

/-! ### Endings of sanitized values -/


/-- **An ending of a value is an ending of its sanitization**, when the value
    is locally closed outside its layout annotations: sanitizing then only
    changes layout annotations, which `End-Bottom` and `End-Cons` compare by
    compatibility. -/
theorem Value.EndLifetimes.sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {v σ : Value} (h : v.EndLifetimes D Ξ σ) :
    ∀ {A : List Nat}, v.LCv A → v.WellFormedL D Δ →
      (v.sanitize A).EndLifetimes D Ξ σ := by
  induction h with
  | lit hv ho => intro A _ _; subst hv; subst ho; simp only [Value.sanitize]; exact .lit rfl rfl
  | var hv ho => intro A _ _; subst hv; subst ho; simp only [Value.sanitize]; exact .var rfl rfl
  | symbolic hv ho =>
      intro A _ _; subst hv; subst ho; simp only [Value.sanitize]
      exact .symbolic rfl rfl
  | tuple hv ho hlen _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv, Values.LCv_iff] at hl
      simp only [Value.WellFormedL.tuple_iff] at hw
      simp only [Value.sanitize]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi (hl _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi))
  | adt hv ho hlen _ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons hv ho hlenτ hcomp hlenυ _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv, Values.LCv_iff] at hl
      have hwc := Value.WellFormedL.cons_iff.mp hw
      simp only [Value.sanitize]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        (fun k hk => ?_)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact (Value.compat_sanitize hD (hwc.1 _ (List.getElem_mem hj)) A).symm.trans
          (hcomp j hj)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk (hl _ (List.getElem_mem hk)) (hwc.2.2 _ (List.getElem_mem hk))
  | mutBorrowDead hv ho hd _ _ ihp ihc =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutBorrowDead rfl rfl hd (ihp hl.2.1 hw.2.1) (ihc hl.2.2 hw.2.2)
  | mutBorrowLive hv ho hd _ _ ihp ihc =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutBorrowLive rfl rfl hd (ihp hl.2.1 hw.2.1) (ihc hl.2.2 hw.2.2)
  | shrBorrowDead hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrBorrowDead rfl rfl hd (ih hl.2 (Value.WellFormedL.shrBorrow_iff.mp hw))
  | shrBorrowLive hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrBorrowLive rfl rfl hd (ih hl.2 (Value.WellFormedL.shrBorrow_iff.mp hw))
  | mutLoanDead hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutLoanDead rfl rfl hd (ih hl.2 (Value.WellFormedL.mutLoan_iff.mp hw))
  | mutLoanLive hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .mutLoanLive rfl rfl hd (ih hl.2 (Value.WellFormedL.mutLoan_iff.mp hw))
  | shrLoanDead hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrLoanDead rfl rfl hd (ih hl.2 (Value.WellFormedL.shrLoan_iff.mp hw))
  | shrLoanLive hv ho hd _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1]
      exact .shrLoanLive rfl rfl hd (ih hl.2 (Value.WellFormedL.shrLoan_iff.mp hw))
  | resBorrow hv ho hα hβ _ _ ihp ihf =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1, LftVar.sanitize_of_LC hl.2.2.1]
      exact .resBorrow rfl rfl hα hβ (ihp hl.2.1 hw.2.1) (ihf hl.2.2.2 hw.2.2)
  | resLoan hv ho hα hβ _ _ _ ihp ihc ihf =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.sanitize, LftVar.sanitize_of_LC hl.1, LftVar.sanitize_of_LC hl.2.2.2.1]
      exact .resLoan rfl rfl hα hβ (ihp hl.2.1 hw.2.2.1) (ihc hl.2.2.1 hw.2.2.2.1)
        (ihf hl.2.2.2.2 hw.2.2.2.2)
  | box hv ho _ ih =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.sanitize]
      exact .box rfl rfl (ih hl (Value.WellFormedL.box_iff.mp hw))
  | bot hv ho hc =>
      intro A _ hw
      subst hv; subst ho
      simp only [Value.sanitize]
      exact .bot rfl rfl
        ((Value.compat_sanitize hD (Value.WellFormedL.bot_iff.mp hw) A).symm.trans hc)
  | @fnPtr _ _ _ _ n C τs τs' hv ho hlen _ _ ihs ih =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry
  | ifThenElse hv ho _ _ ih₀ ih₁ =>
      intro A hl hw
      subst hv; subst ho
      simp only [Value.LCv] at hl
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.sanitize]
      exact .ifThenElse rfl rfl (ih₀ hl.1 hw.2.1) (ih₁ hl.2 hw.2.2)

/-! ### Transporting subtyping along lifetime ending

The theorems in this section exist solely to support the strong-ending
development below (`Value.endLifetimes_strongEnd` and
`Env.regularEndingBelowStrongEnding`); they have no other consumers.

`End-Bottom` may replace a bottom's annotation by any compatible type, so two
endings of the same type need not be equal and these transport theorems can no
longer rely on determinism. They need the source to be well formed: the
`Compat` premises of the borrow rules are only derivable for a constructor
application whose fields match its declaration. **Do not use
`BC.Value.WellFormed` outside the strong-ending development.**

    Proven together with `Subtype.endTransport`, as `SharedSubtype` and `Subtype`
    are defined in the same mutual block. -/
/-- The instantiated field types of a well-formed, locally closed ADT are
    locally closed. -/
private theorem fieldTypes_LC_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs τf : List Value} (hd : D.HasTypeDecl T T_d)
    (hl : (Value.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hf : T_d.fieldTypes n αs τs = τf) :
    ∀ k (hk : k < τf.length), τf[k].ClosedIn [] := by
  subst hf
  intro k hk
  exact (TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hl) k hk).closed

set_option hygiene false in
/-- The well-formedness of the target-side component of a premise, read from
    the well-formedness `hwT` of the target. -/
local macro "wfr_close" : tactic => `(tactic| first
  | assumption
  | (simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
      Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
      Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
      Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
      Value.WellFormedL.bot_iff, Value.WellFormedL.fnPtr_iff,
      Value.WellFormedL.ifThenElse_iff] at hwT ⊢
     first | assumption | simp_all))

/-- **Transport along lifetime ending, between sanitized endpoints.** The
    induction runs on derivations between well-formed, locally closed values
    (`subtypeBlock_closedRec`): the closedness of the compared values is what
    relates two endings of the same value (`Value.EndLifetimes.relatedRec`).
    `Subtype-Trans` picks an ending of the intermediate value
    (`Value.exists_endLifetimes`), which is closed. -/
private theorem subtypeBlock_endTransportSanitized {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ τ'₀ → (w.sanitize []).EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ))
          inside σ₁) := by
  refine subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ τ'₀ → τ₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁)
      (fun Γ p τ τ' => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
      (fun Γ p τ τ' => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α inside τ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ₁)
      (fun _ _ _ _ hcv _ h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _ (Value.ClosedIn.toLCv hcv)
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      (fun _ _ _ _ hcv _ h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _ (Value.ClosedIn.toLCv hcv)
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse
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
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx (.lit rfl rfl)
          (.lit rfl rfl))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case sResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hpc hc hf ihc ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
        (ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁)
        (ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₁ hef₀)
  case sResLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close) hef₁).2.2.1)
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).2.2.1)
  case sResLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).2.2.1)
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).2.2.1)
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
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp ((hp.wellFormedL_iff hD).mpr hwb.2.1) (by wfr_close) (by lcv_close) (by lcv_close) hctx hb_p ha_p)
        (ih hwb.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha_c hb_c)
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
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
          exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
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
              ih i (by grind) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (by wfr_close) (by lcv_close) (by lcv_close) hctx
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sBot =>
      intros; intros; rename_i he₀ he₁ hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .bot rfl rfl
          (Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case sShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha h₁
  case sMutLoanRight =>
      intros; intros; rename_i v₀ v₁ α τ τ' he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SharedSubtype.mutLoanRight
      · rfl
      · rfl
      · by_cases hm : LftDead Ξ α
        · have hkill := hctx.kill α
          simp [LftCtx.endLft, hm] at hkill
          simpa [LftCtx.endLft, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill h₀ hb
        · have hkill := hctx.kill α
          simp [LftCtx.endLft, hm] at hkill
          simpa [LftCtx.endLft, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill h₀ hb
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case sAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case sConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      -- The declared field types are instantiated at the *current* arguments,
      -- and `TypeDecl.fieldTypes_endLifetimes` says instantiation commutes
      -- with ending. No bottom-freedom condition is needed: `End-Bottom` may
      -- replace a bottom annotation by any compatible type, and
      -- instantiation preserves the layout.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((SharedSubtype.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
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
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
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
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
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
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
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
        (ih' ((hs.wellFormedL_iff hD).mp hwv) (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₁ hs₀)
  case sFnPtr =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry
  case literalValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx (.lit rfl rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀ hb₀)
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
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) hctx ha₀ rfl) (ih₁ hr.2.2 (by lcv_close) hctx ha₁ rfl)
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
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
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hguard ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hfg := ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) hctx
        (Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀) rfl
      rw [Finset.image_empty] at hfg
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close) hef₁).1.of_empty_alpha)
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).1.of_empty_alpha)
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).1.of_empty_alpha)
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case fResLoan =>
      intros; intros; rename_i hv _ _ ihc ihf hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := hend.resLoan_inv
      rw [ho]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) hctx
          (Value.EndLifetimes.mutBorrow_normalize hp hc) rfl)
        (ihf (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) hctx
          (Value.EndLifetimes.mutLoan_normalize hf) rfl)
  case fResBorrow =>
      intros; intros; rename_i hv _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := hend.resBorrow_inv
      rw [ho]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close) hctx
          (Value.EndLifetimes.mutBorrow_normalize hf hp) rfl)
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
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((Subtype.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff hD).mp hw
      have hsp : _ := ihp (Value.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hb_p ha_p
      have hsc : _ := ihc (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp (hsc.change_alpha hctx.filterLe)
  case shrBorrow =>
      intros; intros
      rename_i he₀ he₁ hle _ ihs hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ihs (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case mutLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case shrLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      intros; intros
      rename_i he₀ he₁ hmem hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close)
          (by lcv_close) hctx ha h₁)
  case box =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx ha hb)
  case tuple =>
      intros; intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros; intros
      rename_i he₀ he₁ hforget hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hw (by lcv_close) hctx h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw)))
  case mutLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case shrLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case mutLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner hforget ih ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih hw (by wfr_close) (by lcv_close) (by lcv_close) (hctx.kill _) h₀ hb)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
  case mutLoanSame =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case shrLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      intros; intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((Subtype.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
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
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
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
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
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
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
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
        (ih' ((hsub.wellFormedL_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx h₁ h₀)
  case fVar =>
      intros; intros
      rename_i hv hconstraint hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint
  case fBox =>
      intros; intros
      rename_i hv hinner ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hctx ha rfl)
  case fTuple =>
      intros; intros
      rename_i hv hsubs ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by lcv_close) hctx (ha i (by omega)) rfl)
  case fLit =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fMutBorrow =>
      intros; intros
      rename_i hv hsub hcurrent ihsub ihcurrent hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl
        (ihsub hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close) (hctx.kill _) hc hp)
        (ihcurrent hwb.2.2 (by lcv_close) hctx hc rfl)
  case fShrBorrow =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hctx houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      refine .shrLoan rfl
        (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hctx houtInner rfl) ?_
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
        Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC =>
          ih j (by omega) hC ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega))) (by lcv_close) hctx
            (hends j (by omega)) rfl)
  case fCons =>
      intros; intros
      rename_i hv hd hlenτd hn hlenυd hfields ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd) (fun k hk =>
        ih k (by omega) ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) (by lcv_close) hctx
          (hendυ k (by omega)) rfl)
  case fStruct =>
      intros; intros
      rename_i τf hv hd hlenα hlenτ hone hτf _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormedL.adt_iff.mp hw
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
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hends j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen hends hτf
      exact .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) (hτfwf k (by omega)) (fieldTypes_LC_of hD hd hlS hw hτf k (by omega)) hctx
          (hendf k (by omega)) rfl)
  case fBot =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl
  case fnPtr =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry

  case fFnPtr =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry

/-- **Transport along lifetime ending**, between values locally closed outside
    their layout annotations: `subtypeBlock_endTransportSanitized`, whose
    sanitized endpoints have the original endings (`Value.EndLifetimes.sanitize`). -/
private theorem subtypeBlock_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.LCv [] → v₁.LCv [] →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ τ'₀ → v₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.LCv [] → v₁.LCv [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.LCv [] →
      ∀ {Ξ Γ' : LftCtx} {σ : Value}, EndCtx Γ Γ' Ξ → v.EndLifetimes D Ξ σ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ) := by
  obtain ⟨hS, hT, hF⟩ := subtypeBlock_endTransportSanitized (Δ := Δ) hD
  refine ⟨fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_, fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl Ξ Γ' _ hctx h₀ => ?_⟩
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    exact hS h hw hw₁ hctx (h₀.sanitize hD hl₀ hw) (h₁.sanitize hD hl₁ hw₁)
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    exact hT h hw hw₁ hctx (h₀.sanitize hD hl₀ hw) (h₁.sanitize hD hl₁ hw₁)
  · exact hF h hw hctx (h₀.sanitize hD hl hw) rfl


/-- `SharedSubtype.endLifetimes` under structural well-formedness and local
    closedness outside the layout annotations (local closure is not preserved
    by lifetime ending). -/
theorem SharedSubtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `SharedSubtype.endLifetimesRec` between endings of the sanitized endpoints:
    no closedness is needed (`subtypeBlock_endTransportSanitized`). -/
theorem SharedSubtype.endLifetimesSan {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransportSanitized hD).1 h hw ((h.wellFormedL_iff hD).mp hw) hctx h₀ h₁

/-- Transporting subtyping along lifetime ending (`subtypeBlock_endTransport`). -/
private theorem Subtype.endTransport {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
      τ₀.WellFormedL D Δ → τ₀.LCv [] → τ₁.LCv [] →
      τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
      Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  fun hctx hw hl₀ hl₁ h₀ h₁ => (subtypeBlock_endTransport hD).2.1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `Subtype.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.LCv [] := by lcv_close) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁


/-- The transport of subtyping across `Value.EndLifetimes`, at an arbitrary
    enclosing shared-loan index.

    `Subtype.endTransport` lands at `Α.image (LftCtx.endLft Ξ)`; the premise
    `hΑ` says the ending map is the identity on `Α`, which is exactly the case
    when no lifetime of `Α` is being ended — the situation of the terminal phase
    of `Reorg-EndLifetimes`, where the values involved satisfy
    `Value.noLifetimeFor Ξ`. -/
theorem Subtype.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have hs := h.endTransport hD hctx hw.toL (Value.ClosedIn.toLCv hw.closed) hl₁ h₀ h₁
  have himg : Α.image (LftCtx.endLft Ξ) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => hΑ β hβ), Finset.image_id]
  rwa [himg] at hs

/-- `Subtype.endLifetimesCtx` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h hw
    h₀ h₁ hl₁

/-- The forgettable half of the transport (`subtypeBlock_endTransport`). -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value}
    (hforget : Forgettable D Δ Γ Α inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Ξ → τ.WellFormedL D Δ → τ.LCv [] →
      τ.EndLifetimes D Ξ τ' →
      Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  fun hctx hw hl hend => (subtypeBlock_endTransport hD).2.2 hforget hw hl hctx hend

/-- `Forgettable.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Forgettable.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw hl hend

/-- The forgettability projection with the actual normalized ambient index. -/
theorem Forgettable.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw.toL (Value.ClosedIn.toLCv hw.closed) hend

/-- The forgettable half of `Subtype.endLifetimesCtx_alpha`. -/
theorem Forgettable.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' Α inside τ' := by
  have hs := endForget hD h hctx hw.toL (Value.ClosedIn.toLCv hw.closed) hend
  have himg : Α.image (LftCtx.endLft Ξ) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => hΑ β hβ), Finset.image_id]
  rwa [himg] at hs

theorem Forgettable.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' ∅ inside τ' :=
  Forgettable.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h
    hw hend

private theorem Forgettable.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ Γ' ∅ inside τ' := by
  have h' : _ := endForget hD h hctx hw hl hend
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₁

/-- `Subtype.endLifetimes` under structural well-formedness only. -/
theorem Subtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtxRec hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₀ hl₁

private theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.LCv [] := by lcv_close)
    (hl₁ : τ₁.LCv [] := by lcv_close) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ (EndCtx.of_killSet Γ Alpha) h₀ h₁

private theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ inside τ' := by
  have h' : _ := endForget hD h (EndCtx.of_killSet Γ Alpha) hw hl hend
  rwa [Finset.image_empty] at h'

private theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.LCv [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ false τ' :=
  h.endLifetimes hD hw hend hl

/-- Polarity of a position, for comparing the two endings: at a positive
    position the regularly ended value is below the strongly ended one, at a
    negative position it is above it. -/
private inductive EndPol where
  | positive
  | negative

private def EndingSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndPol)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => Subtype D Δ Γ ∅ regular strong
  | .negative => Subtype D Δ Γ ∅ strong regular

/-- The proof-side invariant of the comparison: at a negative position nothing
    may use a dead lifetime. Every polarity flip happens below a node that strong
    ending does not replace, hence that does not use a dead lifetime. -/
private def NegClean (Γ : LftCtx) (polarity : EndPol) (τ : Value) : Prop :=
  polarity = .negative → ¬ τ.HasDeadBorrow Γ

private theorem NegClean.mono {Γ : LftCtx} {polarity : EndPol} {τ σ : Value}
    (h : NegClean Γ polarity τ) (hl : σ.HasDeadBorrow Γ → τ.HasDeadBorrow Γ) :
    NegClean Γ polarity σ :=
  fun hp hs => h hp (hl hs)

/-- The hypotheses on the compared type of `Value.endLifetimes_strongEnd`: the
    recursive well-formedness, closedness, and a bound `N` on its size, for the
    recursion on the opened components of function pointers. Proof-only. -/
private def EndGood (D : DeclCtx) (Δ : TyVarCtx) (N : Nat) (τ : Value) : Prop :=
  τ.WellFormedL D Δ ∧ τ.ClosedIn [] ∧ τ.nodes ≤ N

private theorem EndGood.box {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τ : Value}
    (h : EndGood D Δ N (.box τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hlc, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormedL.box_iff.mp hw, hlc, by omega⟩

private theorem EndGood.ifThenElse {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : EndGood D Δ N (.ifThenElse s τ₀ τ₁)) :
    Compat D τ₀ τ₁ ∧ EndGood D Δ N τ₀ ∧ EndGood D Δ N τ₁ := by
  obtain ⟨hw, hlc, hN⟩ := h
  have hw' := Value.WellFormedL.ifThenElse_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, hlc.1, by omega⟩, ⟨hw'.2.2, hlc.2, by omega⟩⟩

private theorem Value.StrongEndable.ifThenElse_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).StrongEndable D Δ Γ) :
    τ₀.StrongEndable D Δ Γ ∧ τ₁.StrongEndable D Δ Γ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.box_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : Value} (h : (Value.box τ).StrongEndable D Δ Γ) :
    τ.StrongEndable D Δ Γ := by
  cases h with
  | box he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Value.endLifetimes_strongEnd {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx} (N : Nat) :
    ∀ {Ξ : LftCtx} {τ τ_e τ_s : Value},
    τ.EndLifetimes D Ξ τ_e → τ.StrongEndLifetimes D Ξ τ_s → ∀ (polarity : EndPol),
    EndGood D Δ N τ → τ.StrongEndable D Δ Ξ → NegClean Ξ polarity τ →
    EndingSubtype D Δ polarity Ξ τ_e τ_s := by
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
  intro Ξ τ τ_e τ_s hend hstrong polarity hvalueWf hendable hneg
  induction hstrong generalizing τ_e polarity with
  | symbolic he he' =>
      subst he; subst he'
      rw [hend.symbolic_inv]
      cases polarity with
      | positive => exact .refl rfl
      | negative => exact .refl rfl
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
  | resLoanLive hτ hτs hlive hstrongp hstrongc hstrongf ihp ihc ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrowLive hτ hτs hlive hclean hstrongp hstrongf ihp ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoanActivate hτ hd hs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrowActivate hτ hd hs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | tuple hτ hτs hlenStrong hstrongs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | negative => exact (hneg rfl hdead).elim
  | mutBorrowLive hτ hτs hclean hstrongp hstrongc ihp ihc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | negative => exact (hneg rfl hdead).elim
  | shrBorrowLive hτ hτs hclean hstrong ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutLoanDead hτ hτs hdead hstrong ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutLoanLive hτ hτs hlive hstrong ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoanDead hτ hτs hdead hstrong ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoanLive hτ hτs hlive hstrong ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · exact Subtype.bot rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hce.symm.trans hcs)))
        · exact Subtype.bot rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hcs.symm.trans hce)))
      | _ => simp only [reduceCtorEq] at *
  | fnPtrDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | negative => exact (hneg rfl hdead).elim
  | @fnPtrLive τ τ' τ₀ τ'₀ n C τs τs' hτ hτ' hclean hlen hstrongs hstrong₀ _ _ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt hτ hτs hclean hlenStrong hstrongs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihυ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hΩwf : Ω.WellFormed D Δ)
    (hendable : Ω.StrongEndable D Δ (Γ.killSet Alpha))
    (hend : Ω.EndLifetimes D (Γ.killSet Alpha) Ω')
    (hstrong : Ω.StrongEndLifetimes D (Γ.killSet Alpha) Ω'') :
    EnvSubtype D Δ (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.EndLifetimes D (Γ.killSet Alpha) p.2 p'.2)
    bindings bindings' at hend
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.StrongEndLifetimes D (Γ.killSet Alpha) p.2 p'.2)
    bindings bindings'' at hstrong
  change bindings.Forall
    (fun p => p.2.StrongEndable D Δ (Γ.killSet Alpha)) at hendable
  change bindings.Forall
    (fun p => p.2.WellFormed D Δ) at hΩwf
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Subtype D Δ (Γ.endLifetimes Alpha) ∅ p.2 p'.2)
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
              Value.endLifetimes_strongEnd hD _
                hhead.2 hstrongHead.2 .positive
                ⟨hΩwf.1.toL, hΩwf.1.closed, Nat.le_refl _⟩ hendable.1 (fun h => nomatch h)⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)


end BorrowCheck.BC

end
