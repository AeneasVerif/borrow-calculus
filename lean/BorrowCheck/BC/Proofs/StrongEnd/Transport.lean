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
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.WFReopen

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
    (h₁ : τ.EndLifetimes D Ξ τ₁) (hc : τ.Closed := by lcv_close) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormedL_compat hD (Δ := Δ)).2 hw)

theorem Compat.endLifetimesRec (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) (hc : τ₀.Closed := by lcv_close) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormedL_compat hD (Δ := Δ)).2
      ((Compat.wellFormedL_iff hD h).mp hw)))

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
      τ.WellFormedL D Δ → τ.ClosedIn [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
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
    | adt he₀ he₁ hlenα hαs hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe, ho, hlen₁, hends₁⟩ := Value.EndLifetimes.adt_inv h₁
        subst ho
        rw [← endLftArgs_of_pointwise hlenα hαs]
        obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
        have key : ∀ j (hj : j < _), _ := fun j hj =>
          ih j hj (by have := Values.nodes_getElem_le _ j hj; simp only [Value.nodes] at hn; omega)
          (hargs _ (List.getElem_mem hj)) (by lcv_close) (hends₁ j hj)
        exact ⟨.adt rfl rfl hd rfl (fun i _ => LftComp.refl_self)
            (by omega) (fun j hj => SubtypeV.of_both (key j (by omega)).1 (key j (by omega)).2.1),
          .adt rfl rfl hd rfl (fun i _ => LftComp.refl_self)
            (by omega) (fun j hj =>
              SubtypeV.of_both (key j (by omega)).2.1 (key j (by omega)).1),
          .adt rfl rfl hd rfl (fun i _ => LftComp.refl_self)
            (by omega)
            (fun j hj =>
              SharedSubtypeV.of_both (key j (by omega)).2.2.1 (key j (by omega)).2.2.2),
          .adt rfl rfl hd rfl (fun i _ => LftComp.refl_self)
            (by omega)
            (fun j hj =>
              SharedSubtypeV.of_both (key j (by omega)).2.2.2
                (key j (by omega)).2.2.1)⟩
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
    | @fnPtr Ξ' Γ'' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs₀ he₀ he₁ hfr₀ hΓ'' hlen hlen' hends
        hτs' hend hτ'₀ hC hC' _ _ =>
        intro hn hw hl τ₁ h₁
        have h₀ : τ.EndLifetimes D Ξ' τ' :=
          .fnPtr he₀ he₁ hfr₀ hΓ'' hlen hlen' hends hτs' hend hτ'₀ hC hC'
        subst he₀
        have hwf : (Value.fnPtr n C τs τ₀).WellFormed D Δ :=
          Value.WellFormed.iff_closed_L.mpr ⟨hl, hw⟩
        simp only [Value.nodes] at hn
        obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ Ξ'.lifetimes ∪
          (Value.fnPtr n C τs τ₀).allLifetimes ∪ τ'.allLifetimes ∪ τ₁.allLifetimes) n
        obtain ⟨es, e₀, hlenE, hendsE, hendE₀, -, hτ'eq⟩ := h₀.fnPtr_at (βs := βs)
          (hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx])))
        obtain ⟨ss, s₀, hlenS, hendsS, hendS₀, -, hτ₁eq⟩ := h₁.fnPtr_at (βs := βs)
          (hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx])))
        obtain ⟨-, hwS, hwS₀⟩ := hwf.fnPtr_at hD hfr.1
        have hnodes : ∀ c : Value, (c.openBody (βs.map some)).nodes = c.nodes := fun c => by
          simp only [Value.openBody, Value.nodes_openLft]
        set E := endConstraints (Ξ'.addLives βs) (LftVarConstraint.openFree (βs.map some) C)
          with hE
        have key : ∀ k (hk : k < τs.length),
            Subtype D Δ (Γ.extend βs E) ∅ (es[k]'(hlenE ▸ hk)) (ss[k]'(hlenS ▸ hk)) ∧
            Subtype D Δ (Γ.extend βs E) ∅ (ss[k]'(hlenS ▸ hk)) (es[k]'(hlenE ▸ hk)) ∧
            SharedSubtype D Δ (Γ.extend βs E) (es[k]'(hlenE ▸ hk)) (ss[k]'(hlenS ▸ hk)) ∧
            SharedSubtype D Δ (Γ.extend βs E) (ss[k]'(hlenS ▸ hk)) (es[k]'(hlenE ▸ hk)) :=
          fun k hk => IH (hendsE k hk)
            (by rw [hnodes]; have := Values.nodes_getElem_le τs k hk; omega)
            (hwS _ (List.getElem_mem hk)).toL (hwS _ (List.getElem_mem hk)).closed (hendsS k hk)
        have key₀ := IH (Γ := Γ.extend βs E) hendE₀ (by rw [hnodes]; omega) hwS₀.toL hwS₀.closed
          hendS₀
        have hce : ∀ k (hk : k < τs.length), (es[k]'(hlenE ▸ hk)).Closed := fun k hk =>
          (hendsE k hk).closed hD (hwS _ (List.getElem_mem hk)).closed
        have hcs : ∀ k (hk : k < τs.length), (ss[k]'(hlenS ▸ hk)).Closed := fun k hk =>
          (hendsS k hk).closed hD (hwS _ (List.getElem_mem hk)).closed
        have hce₀ : e₀.Closed := hendE₀.closed hD hwS₀.closed
        have hcs₀ : s₀.Closed := hendS₀.closed hD hwS₀.closed
        have hCE : LftVarConstraint.Closed
            (LftVarConstraint.openBody (βs.map some) (LftOptConstraint.closeBody βs E)) := by
          rw [LftOptConstraint.openBody_closeBody]
          exact LftVarConstraint.closed_map_toVar E
        have hsat : (Γ.extend βs E).SatisfiesList E := LftCtx.extend_satisfiesList_self Γ βs E
        have hfr₁ : Fresh n βs (Γ.lifetimes ∪ τ'.allLifetimes ∪ τ₁.allLifetimes) :=
          hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx]))
        have hfr₂ : Fresh n βs (Γ.lifetimes ∪ τ₁.allLifetimes ∪ τ'.allLifetimes) :=
          hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx]))
        have hopen : ∀ (xs : List Value) (hx : ∀ k (hk : k < xs.length), xs[k].Closed) k
            (hk : k < (xs.map (Value.closeBody βs)).length),
            (xs.map (Value.closeBody βs))[k].openBody (βs.map some) = xs[k]'(by simpa using hk) :=
          fun xs hx k hk => by
            simp only [List.getElem_map]
            exact Value.openBody_closeBody βs (hx k (by simpa using hk))
        have hlE : τs.length = es.length := hlenE
        have hlS : τs.length = ss.length := hlenS
        subst hτ'eq hτ₁eq
        refine ⟨.fnPtr rfl rfl (by simp; omega) hfr₁ hCE
            (by rw [LftOptConstraint.openFree_closeBody]) hCE
            (by rw [LftOptConstraint.openFree_closeBody]; exact hsat) (fun k hk => ?_) ?_,
          .fnPtr rfl rfl (by simp; omega) hfr₂ hCE
            (by rw [LftOptConstraint.openFree_closeBody]) hCE
            (by rw [LftOptConstraint.openFree_closeBody]; exact hsat) (fun k hk => ?_) ?_,
          .fnPtr rfl rfl (by simp; omega) hfr₁ hCE
            (by rw [LftOptConstraint.openFree_closeBody]) hCE
            (by rw [LftOptConstraint.openFree_closeBody]; exact hsat) (fun k hk => ?_) ?_,
          .fnPtr rfl rfl (by simp; omega) hfr₂ hCE
            (by rw [LftOptConstraint.openFree_closeBody]) hCE
            (by rw [LftOptConstraint.openFree_closeBody]; exact hsat) (fun k hk => ?_) ?_⟩
        · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
          rw [hopen ss (fun k hk => hcs k (by omega)), hopen es (fun k hk => hce k (by omega))]
          exact (key k hk').2.1
        · rw [Value.openBody_closeBody βs hce₀, Value.openBody_closeBody βs hcs₀]
          exact key₀.1
        · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
          rw [hopen ss (fun k hk => hcs k (by omega)), hopen es (fun k hk => hce k (by omega))]
          exact (key k hk').1
        · rw [Value.openBody_closeBody βs hce₀, Value.openBody_closeBody βs hcs₀]
          exact key₀.2.1
        · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
          rw [hopen ss (fun k hk => hcs k (by omega)), hopen es (fun k hk => hce k (by omega))]
          exact (key k hk').2.2.2
        · rw [Value.openBody_closeBody βs hce₀, Value.openBody_closeBody βs hcs₀]
          exact key₀.2.2.1
        · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
          rw [hopen ss (fun k hk => hcs k (by omega)), hopen es (fun k hk => hce k (by omega))]
          exact (key k hk').2.2.1
        · rw [Value.openBody_closeBody βs hce₀, Value.openBody_closeBody βs hcs₀]
          exact key₀.2.2.2

/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.** See `Value.EndLifetimes.relatedAux`:
    the type must be closed outside its layout annotations, since
    `Value.WellFormedL` does not inspect function-pointer constraints
    (counterexample in `LLBCA/Proofs/Tests/RelatedRecFnPtr.lean`). -/
theorem Value.EndLifetimes.relatedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedL D Δ → τ.ClosedIn [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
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
  revert Ξ
  induction τ using Value.induct_open with
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.2.1
      obtain ⟨p, hp⟩ := ihp Ξ hl.2.1
      obtain ⟨c, hc⟩ := ihc Ξ hl.2.2.1
      obtain ⟨f, hf⟩ := ihf Ξ hl.2.2.2.2
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resLoan (LftCtx.endLft Ξ a) p c (LftCtx.endLft Ξ b) f,
        .resLoan rfl rfl rfl rfl hp hc hf⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.1
      obtain ⟨p, hp⟩ := ihp Ξ hl.2.1
      obtain ⟨f, hf⟩ := ihf Ξ hl.2.2.2
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resBorrow (LftCtx.endLft Ξ a) p (LftCtx.endLft Ξ b) f,
        .resBorrow rfl rfl rfl rfl hp hf⟩
  | lit l => intro Ξ _; exact ⟨.lit l, .lit rfl rfl⟩
  | symbolic s l => intro Ξ _; exact ⟨.symbolic s l, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨τ'₀, h₀⟩ := ih₀ Ξ hl.1
      obtain ⟨τ'₁, h₁⟩ := ih₁ Ξ hl.2
      exact ⟨.ifThenElse s τ'₀ τ'₁, .ifThenElse rfl rfl h₀ h₁⟩
  | var name => intro Ξ _; exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      intro Ξ hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      obtain ⟨τs', hlen, hends⟩ :=
        Values.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ Ξ (hl τ hτ))
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨p', hp⟩ := ihp Ξ hl.2.1
      obtain ⟨c', hc⟩ := ihc Ξ hl.2.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow a p' c', .mutBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) hp hc⟩
  | shrBorrow α τ₀ ih =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow a τ', .shrBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | mutLoan α τ₀ ih =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan a τ', .mutLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | shrLoan α τ₀ ih =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan a τ', .shrLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | box τ₀ ih =>
      intro Ξ hl
      simp only [Value.LCv] at hl
      obtain ⟨τ', h⟩ := ih Ξ hl
      exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      intro Ξ hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      rw [← LftVar.map_ofOpt_toFree?_of_closed hl.1]
      obtain ⟨τs', hlen, hends⟩ :=
        Values.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ Ξ (hl.2 τ hτ))
      exact ⟨.adt T (((αs.map LftVar.toFree?).map (LftCtx.endLft Ξ)).map LftVar.ofOpt) τs',
        .adt rfl rfl (by simp) (fun i hi => by simp) hlen hends⟩
  | cons T n τs υs ihτ ihυ =>
      intro Ξ hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      obtain ⟨υs', hlenυ, hendsυ⟩ :=
        Values.exists_endLifetimes Ξ υs (fun υ hυ => ihυ υ hυ Ξ (hl υ hυ))
      exact ⟨.cons T n τs υs',
        .cons rfl rfl rfl (fun _ _ => .refl rfl) hlenυ hendsυ⟩
  | bot τ₀ _ => intro Ξ _; exact ⟨.bot τ₀, .bot rfl rfl (.refl rfl)⟩
  | fnPtr n C τs τ₀ _ _ hopen =>
      intro Ξ hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes) n
      have hβ : (βs.map some).length = n := by simp [hfr.1]
      obtain ⟨hopens, hopen₀⟩ := hopen 0 (βs.map some)
      obtain ⟨τs'', hlen, hends⟩ := Values.exists_endLifetimes (D := D) (Ξ.addLives βs)
        (τs.map (·.openBody (βs.map some))) (fun τ hτ => by
          obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hτ
          exact hopens τ' hτ' _ (Value.LCv_openBody hβ (hl.2.1 τ' hτ')))
      obtain ⟨τ''₀, hend₀⟩ := hopen₀ (Ξ.addLives βs) (Value.LCv_openBody hβ hl.2.2)
      simp only [List.length_map] at hlen
      exact ⟨_, .fnPtr rfl rfl hfr rfl hlen (τs' := τs''.map (Value.closeBody βs)) (by simp [hlen])
        (fun k hk => by
          have := hends k (by simpa using hk)
          rwa [List.getElem_map] at this)
        (fun k hk => by simp only [List.getElem_map]) hend₀ rfl
        (LftVarConstraint.closed_openBody_of_closedIn hfr.1 hl.1) rfl⟩

/-! ### Closedness of endings

Compatible and shared-subtyping-related types are closed together
(`Compat.closed_iff`, `SharedSubtype.closed_iff`, in `BC/Proofs/CompatClosed.lean`). -/

/-- Ending lifetimes preserves well-formedness, closedness included. -/
theorem Value.EndLifetimes.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.EndLifetimes D Γ τ') (hD : D.WellFormed) (hw : τ.WellFormed D Δ) :
    τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.mpr
    ⟨h.closed hD hw.closed, (h.wellFormedL_compat hD).1.mp hw.toL⟩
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
    · simp [LftCtx.endLft, LftDead.empty] at heq
    · by_cases hd : LftDead Ξ (some x)
      · simp [LftCtx.endLft, hd] at heq
      · simp only [LftCtx.endLft, if_neg hd, Option.some.injEq] at heq
        subst heq
        exact hηΞ x hη (by simpa [LftLive] using hd)
  have hagree : ∀ (a : Option Lifetime), (∀ η ∈ ηs, a ≠ some η) →
      (Ξ.addLives ηs).endLft a = Ξ.endLft a := by
    intro a ha
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.empty]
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
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ τ'₀ → (w.sanitize []).EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ))
          inside σ₁) := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

/-- **Transport along lifetime ending**, between closed values:
    `subtypeBlock_endTransportSanitized`, sanitizing being the identity on
    closed values. -/
private theorem subtypeBlock_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ τ'₀ → v₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ : Value}, EndCtx Γ Γ' Ξ → v.EndLifetimes D Ξ σ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ) := by
  obtain ⟨hS, hT, hF⟩ := subtypeBlock_endTransportSanitized (Δ := Δ) hD
  refine ⟨fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_, fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl Ξ Γ' _ hctx h₀ => ?_⟩
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Value.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Value.sanitize_of_LC _ [] hl₁] at h₁
    exact hS h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Value.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Value.sanitize_of_LC _ [] hl₁] at h₁
    exact hT h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · rw [← Value.sanitize_of_LC _ [] hl] at h₀
    exact hF h hw hl hctx h₀ rfl


/-- `SharedSubtype.endLifetimes` under structural well-formedness and local
    closedness outside the layout annotations (local closure is not preserved
    by lifetime ending). -/
theorem SharedSubtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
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
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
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
    {Ξ : LftCtx} {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
      τ₀.WellFormedL D Δ → τ₀.ClosedIn [] → τ₁.ClosedIn [] →
      τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
      Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  fun hctx hw hl₀ hl₁ h₀ h₁ => (subtypeBlock_endTransport hD).2.1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `Subtype.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.ClosedIn [] := by lcv_close) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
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
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h hw
    h₀ h₁ hl₁

/-- The forgettable half of the transport (`subtypeBlock_endTransport`). -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value}
    (hforget : Forgettable D Δ Γ Α inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Ξ → τ.WellFormedL D Δ → τ.ClosedIn [] →
      τ.EndLifetimes D Ξ τ' →
      Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  fun hctx hw hl hend => (subtypeBlock_endTransport hD).2.2 hforget hw hl hctx hend

/-- `Forgettable.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Forgettable.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw hl hend

/-- The forgettability projection with the actual normalized ambient index. -/
theorem Forgettable.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw.toL hw.closed hend

/-- The forgettable half of `Subtype.endLifetimesCtx_alpha`. -/
theorem Forgettable.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : Value}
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
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ Γ' ∅ inside τ' := by
  have h' : _ := endForget hD h hctx hw hl hend
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₁

/-- `Subtype.endLifetimes` under structural well-formedness only. -/
theorem Subtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtxRec hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₀ hl₁

private theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ (EndCtx.of_killSet Γ Alpha) h₀ h₁

private theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ inside τ' := by
  have h' : _ := endForget hD h (EndCtx.of_killSet Γ Alpha) hw hl hend
  rwa [Finset.image_empty] at h'

private theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.ClosedIn [] := by lcv_close) :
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

/-- The hypotheses on the compared type of `Value.endLifetimes_strongEnd`: its
    well-formedness and a bound `N` on its size, for the recursion on the
    opened components of function pointers. Proof-only. -/
private def EndGood (D : DeclCtx) (Δ : TyVarCtx) (N : Nat) (τ : Value) : Prop :=
  τ.WellFormed D Δ ∧ τ.nodes ≤ N

private theorem Values.nodes_mem_le {τs : List Value} {τ : Value} (h : τ ∈ τs) :
    τ.nodes ≤ Values.nodes τs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact Values.nodes_getElem_le τs i hi

private theorem EndGood.box {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τ : Value}
    (h : EndGood D Δ N (.box τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormed.box_iff.mp hw, by omega⟩

private theorem EndGood.ifThenElse {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : EndGood D Δ N (.ifThenElse s τ₀ τ₁)) :
    Compat D τ₀ τ₁ ∧ EndGood D Δ N τ₀ ∧ EndGood D Δ N τ₁ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.ifThenElse_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2, by omega⟩⟩

private theorem EndGood.tuple {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τs : List Value}
    (h : EndGood D Δ N (.tuple τs)) : ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.WellFormed.tuple_iff] at hw
  simp only [Value.nodes] at hN
  exact fun τ hτ => ⟨hw τ hτ, by have := Values.nodes_mem_le hτ; omega⟩

private theorem EndGood.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.shrBorrow α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨(Value.WellFormed.shrBorrow_iff.mp hw).1, by omega⟩

private theorem EndGood.mutLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.mutLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨(Value.WellFormed.mutLoan_iff.mp hw).1, by omega⟩

private theorem EndGood.shrLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.shrLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨(Value.WellFormed.shrLoan_iff.mp hw).1, by omega⟩

private theorem EndGood.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {p c : Value} (h : EndGood D Δ N (.mutBorrow α p c)) :
    Compat D p c ∧ EndGood D Δ N p ∧ EndGood D Δ N c := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.mutBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2.1, by omega⟩⟩

private theorem EndGood.resBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Value} (h : EndGood D Δ N (.resBorrow α p β f)) :
    Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N f := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2.1, by omega⟩⟩

private theorem EndGood.resLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Value} (h : EndGood D Δ N (.resLoan α p c β f)) :
    Compat D p c ∧ Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N c ∧ EndGood D Δ N f := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resLoan_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, hw'.2.1, ⟨hw'.2.2.1, by omega⟩, ⟨hw'.2.2.2.1, by omega⟩,
    ⟨hw'.2.2.2.2.1, by omega⟩⟩

private theorem EndGood.adt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} (h : EndGood D Δ N (.adt T αs τs)) :
    (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = τs.length) ∧ ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.adt_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, fun τ hτ => ⟨hw'.2.1 τ hτ, by have := Values.nodes_mem_le hτ; omega⟩⟩

private theorem EndGood.cons {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String} {n : Nat}
    {τs υs : List Value} (h : EndGood D Δ N (.cons T n τs υs)) :
    ∀ υ ∈ υs, EndGood D Δ N υ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := (Value.WellFormed.cons_iff.mp hw).2.2
  simp only [Value.nodes] at hN
  exact fun υ hυ => ⟨hw' υ hυ, by have := Values.nodes_mem_le hυ; omega⟩

/-- The activated reserved borrow is as large as the reserved borrow. -/
private theorem EndGood.resBorrow_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Value} (h : EndGood D Δ N (.resBorrow α p β f)) :
    EndGood D Δ N (.mutBorrow β f p) := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  refine ⟨Value.WellFormed.mutBorrow_iff.mpr ⟨hw'.1.symm, hw'.2.2.1, hw'.2.1, hw'.2.2.2.2⟩, ?_⟩
  simp only [Value.nodes]
  omega

private theorem EndGood.resLoan_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Value} (h : EndGood D Δ N (.resLoan α p c β f)) :
    EndGood D Δ N (.mutLoan β f) := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resLoan_iff.mp hw
  simp only [Value.nodes] at hN
  refine ⟨Value.WellFormed.mutLoan_iff.mpr ⟨hw'.2.2.2.2.1, hw'.2.2.2.2.2.2⟩, ?_⟩
  simp only [Value.nodes]
  omega

/-! #### Inverting strong endability -/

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

private theorem Value.StrongEndable.tuple_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τs : List Value} (h : (Value.tuple τs).StrongEndable D Δ Γ) :
    ∀ i (hi : i < τs.length), τs[i].StrongEndable D Δ Γ := by
  cases h with
  | tuple he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.cons_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value}
    (h : (Value.cons T n τs υs).StrongEndable D Δ Γ) :
    ∀ k (hk : k < υs.length), υs[k].StrongEndable D Δ Γ := by
  cases h with
  | cons he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Value}
    (h : (Value.mutLoan α τ).StrongEndable D Δ Γ) : τ.StrongEndable D Δ Γ := by
  cases h with
  | mutLoan he h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Value}
    (h : (Value.shrLoan α τ).StrongEndable D Δ Γ) : τ.StrongEndable D Δ Γ := by
  cases h with
  | shrLoan he h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.mutBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c : Value}
    (h : (Value.mutBorrow α τ_p τ_c).StrongEndable D Δ Γ) :
    ((Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ ∧
        Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c)) ∨
      (¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ ∧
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

private theorem Value.StrongEndable.shrBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Value}
    (h : (Value.shrBorrow α τ).StrongEndable D Δ Γ) :
    ((Value.shrBorrow α τ).HasDeadBorrow Γ ∧
        Forgettable D Δ Γ ∅ false (.shrBorrow α τ)) ∨
      (¬ (Value.shrBorrow α τ).HasDeadBorrow Γ ∧ τ.StrongEndable D Δ Γ) := by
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

private theorem Value.StrongEndable.adt_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (h : (Value.adt T (αs.map LftVar.ofOpt) τs).StrongEndable D Δ Γ) :
    ((Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow Γ ∧
        Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs)) ∨
      (¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow Γ ∧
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

private theorem Value.StrongEndable.resBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_f : Value}
    (h : (Value.resBorrow α τ_p β τ_f).StrongEndable D Δ Γ) :
    (LftDead Γ α ∧ (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ) ∨
      (¬ LftDead Γ α ∧ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ ∧
        Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f)) ∨
      (¬ LftDead Γ α ∧ ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ ∧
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

private theorem Value.StrongEndable.resLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).StrongEndable D Δ Γ) :
    (LftDead Γ α ∧ Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
        (Value.mutLoan β τ_f).StrongEndable D Δ Γ) ∨
      (LftLe Γ α β ∧ ¬ LftDead Γ α ∧ ¬ τ_p.HasDeadBorrow Γ ∧ τ_p.StrongEndable D Δ Γ ∧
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
private theorem Value.HasDeadBorrow.mutBorrow_inv {Γ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : Value} (h : (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ) :
    LftDead Γ α ∨ τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ := by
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
private theorem Value.StrongEndLifetimes.compat_of_wf {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Γ τ') (hw : τ.WellFormed D Δ) : Compat D τ τ' := by
  induction h with
  | symbolic he he' => subst_vars; exact .refl rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      rename_i τ₀ τ₁ τ'₀ τ'₁ s
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      have hc₀ := ih₀ hr.2.1
      have hc₁ := ih₁ hr.2.2
      have htarget := Compat.ifThenElse (s := s) rfl (Compat.refl rfl)
        (hc₁.symm.trans (hr.1.symm.trans hc₀))
      exact .ifThenElse rfl (hc₀.trans htarget.symm)
        ((hr.1.symm.trans hc₀).trans htarget.symm)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hp := ihp hr.2.2.1
      have hc := ihc hr.2.2.2.1
      have hf := ihf hr.2.2.2.2.1
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        (hc.trans (.symm (.resLoan rfl
          (hp.symm.trans (hr.1.trans hc))
          (hc.symm.trans ((hr.1.symm.trans hr.2.1).trans hf)) (.refl rfl))))
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hr.2.2.1) (ihp hr.2.1)).trans
        (.symm (.resBorrow rfl (.refl rfl))))
  | resLoanActivate he hd hinner ih =>
      subst he
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hc := ih (Value.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩)
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        ((hr.1.symm.trans hr.2.1).trans (Compat.mutLoan_left hc))
  | resBorrowActivate he _ _ ih =>
      subst he
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (Value.WellFormed.mutBorrow_iff.mpr
        ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | lit he he' => subst he; subst he'; exact .refl rfl
  | var he he' => subst he; subst he'; exact .refl rfl
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))
  | box he he' _ ih =>
      subst he; subst he'
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw))
  | @adt _ _ _ T αs τs τs' he he' _ hlen _ ih =>
      subst he; subst he'
      exact .adt rfl rfl rfl hlen (fun j hj =>
        ih j hj ((Value.WellFormed.adt_iff.mp hw).2.1 τs[j] (List.getElem_mem hj)))
  | adtDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | resBorrowDead he he' _ _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      have hfields := (Value.WellFormed.cons_iff.mp hw).2.2
      exact (consEnd_wellFormedL_compat hD hlenτ hτ hlenυ
        (fun k hk => ⟨Compat.wellFormedL_iff hD (ihυ k hk (hfields _ (List.getElem_mem hk))),
          fun _ => ihυ k hk (hfields _ (List.getElem_mem hk))⟩) (hw.closed _)).2 hw.toL
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (ihp hr.2.1) (ihc hr.2.2.1)
  | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrBorrow rfl rfl (ih (Value.WellFormed.shrBorrow_iff.mp hw).1)
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1)
  | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl ((ih (Value.WellFormed.mutLoan_iff.mp hw).1).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl ((ih (Value.WellFormed.shrLoan_iff.mp hw).1).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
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
          Compat D (τs[k].openBody (βs.map some)) (τs''[k]'(hlen ▸ hk)) :=
        fun k hk => ihs k hk (hwS _ (List.getElem_mem hk))
      have hc₀ := ih hwS₀
      refine .fnPtr (γs := βs) (γs' := βs) rfl rfl hfr.1 hfr.1 hlen' hC ?_ (fun k hk => ?_) ?_
      · rw [LftOptConstraint.openBody_closeBody]
        exact LftVarConstraint.closed_map_toVar _
      · rw [hτs' k hk, Value.openBody_closeBody βs
          ((Compat.closed_iff hD (hcs k hk)).mp (hwS _ (List.getElem_mem hk)).closed)]
        exact hcs k hk
      · rw [Value.openBody_closeBody βs ((Compat.closed_iff hD hc₀).mp hwS₀.closed)]
        exact hc₀

/-- Strong lifetime ending preserves well-formedness, closedness included. -/
private theorem Value.StrongEndLifetimes.wf_fwd {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value} (h : τ.StrongEndLifetimes D Γ τ')
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.compat_of_wf hD hw).wf_fwd hD hw

/-- A forgettable type ends below any bottom compatible with it. -/
private theorem Value.endLifetimes_below_bot {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ_e τ_b : Value}
    (hforget : Forgettable D Δ Ξ ∅ false τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ_e) (hcompat : Compat D τ_b τ) :
    Subtype D Δ Ξ ∅ τ_e (.bot τ_b) :=
  Subtype.bot rfl rfl
    (hforget.endLifetimesCtxRec hD (EndCtx.refl Ξ) hw.toL hend hw.closed)
    (hcompat.trans ((hend.wellFormedL_compat hD (Δ := Δ)).2 hw.toL))

private theorem EndingSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {polarity : EndPol}
    {Γ Γ' : LftCtx} {τ σ : Value} (hle : Ctx.Le Γ Γ')
    (h : EndingSubtype D Δ polarity Γ τ σ) : EndingSubtype D Δ polarity Γ' τ σ := by
  cases polarity with
  | positive => exact Subtype.mono hle h
  | negative => exact Subtype.mono hle h

private theorem NegClean.of_clean {Γ : LftCtx} {polarity : EndPol} {τ : Value}
    (h : ¬ τ.HasDeadBorrow Γ) : NegClean Γ polarity τ := fun _ => h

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
  | @resLoanLive Γ τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f α β hτ hτs hlive hstrongp hstrongc hstrongf
      ihp ihc ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hw := EndGood.resLoan hvalueWf
      obtain ⟨hle, hnd, hcleanp, hsp, hsc, hsf⟩ : LftLe Γ α β ∧ ¬ LftDead Γ α ∧
          ¬ τ_p.HasDeadBorrow Γ ∧ τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ ∧
          τ_f.StrongEndable D Δ Γ := by
        rcases hendable.resLoan_inv with ⟨hd, -⟩ | h
        · exact absurd hd hlive.not_dead
        · exact h
      have hβ : ¬ LftDead Γ β := fun hd => hnd (hd.leDead hle)
      have hnc := hneg.mono fun h => .resLoanCurrent rfl hnd h
      have hnf := hneg.mono fun h => .resLoanFuture rfl hnd h
      rw [ho, LftCtx.endLft, if_neg hnd, LftCtx.endLft, if_neg hβ]
      cases polarity with
      | positive =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .negative hw.2.2.1 hsp (.of_clean hcleanp))
            (Subtype.of_empty_alpha (ihc hc .positive hw.2.2.2.1 hsc hnc))
            (ihf hf .positive hw.2.2.2.2 hsf hnf)
      | negative =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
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
      have hnp : ¬ τ_p.HasDeadBorrow Γ := fun h => hclean (.resBorrowPromised rfl h)
      have hnf : ¬ τ_f.HasDeadBorrow Γ := fun h => hclean (.resBorrowFuture rfl h)
      rw [ho, LftCtx.endLft, if_neg hnd, LftCtx.endLft, if_neg hβ]
      cases polarity with
      | positive =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .positive hw.2.1 hsp (.of_clean hnp)))
            (ihf hf .negative hw.2.2 hsf (.of_clean hnf))
      | negative =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .negative hw.2.1 hsp (.of_clean hnp)))
            (ihf hf .positive hw.2.2 hsf (.of_clean hnf))
  | @resLoanActivate Γ τ τ' τ_p τ_c τ_f α β hτ hd hs ih =>
      subst hτ
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hd]
      rw [ho, hα]
      have hw := EndGood.resLoan hvalueWf
      obtain ⟨hfg, hmlEndable⟩ : Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
          (Value.mutLoan β τ_f).StrongEndable D Δ Γ := by
        rcases hendable.resLoan_inv with ⟨-, hfg, h⟩ | ⟨-, hnd, -⟩
        · exact ⟨hfg, h⟩
        · exact absurd hd hnd
      have heml := Value.EndLifetimes.mutLoan_normalize (α := β) hf
      have hwml : EndGood D Δ N (Value.mutLoan β τ_f) := EndGood.resLoan_activate hvalueWf
      have hn : NegClean _ polarity (Value.mutLoan β τ_f) := hneg.mono fun h => by
        cases h with
        | mutLoan he h => injection he with _ he; subst he; exact .resLoanDead rfl hd h
        | _ => cases ‹_ = _›
      have hcf₀ : Compat D τ_c τ_f := hw.1.symm.trans hw.2.1
      have hpc := Compat.endLifetimesRec hD hw.1 hw.2.2.1.1.toL hp hc hw.2.2.1.1.closed
      have hcf := Compat.endLifetimesRec hD hcf₀ hw.2.2.2.1.1.toL hc hf hw.2.2.2.1.1.closed
      cases polarity with
      | positive =>
          have hemb := Value.EndLifetimes.mutBorrow_normalize (α := α) hp hc
          rw [hα] at hemb
          have hwmb : (Value.mutBorrow α τ_p τ_c).WellFormed D Δ :=
            Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1.1, hw.2.2.2.1.1,
              (Value.WellFormed.resLoan_iff.mp hvalueWf.1).2.2.2.2.2.1⟩
          have hfg' := hfg.endLifetimesCtxRec hD (EndCtx.refl Γ) hwmb.toL hemb
            hwmb.closed
          exact .transRule (.resLoanActivate rfl rfl .empty hcf hfg')
            (ih heml .positive hwml hmlEndable hn)
      | negative =>
          exact .transRule (ih heml .negative hwml hmlEndable hn)
            (.resLoanDeadRight rfl rfl .empty hpc hcf)
  | @resBorrowActivate Γ τ τ' τ_p τ_f α β hτ hd hs ih =>
      subst hτ
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hd]
      rw [ho, hα]
      have hemb := Value.EndLifetimes.mutBorrow_normalize (α := β) hf hp
      have hwmb : EndGood D Δ N (Value.mutBorrow β τ_f τ_p) := EndGood.resBorrow_activate hvalueWf
      have hmbEndable : (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ := by
        rcases hendable.resBorrow_inv with ⟨-, h⟩ | ⟨hnd, -⟩ | ⟨hnd, -⟩
        · exact h
        · exact absurd hd hnd
        · exact absurd hd hnd
      have hn : NegClean _ polarity (Value.mutBorrow β τ_f τ_p) := hneg.mono fun h => by
        rcases h.mutBorrow_inv with h | h | h
        · exact .resBorrowDead rfl h
        · exact .resBorrowFuture rfl h
        · exact .resBorrowPromised rfl h
      cases polarity with
      | positive =>
          exact .transRule (.resBorrowActivate rfl rfl .empty)
            (ih hemb .positive hwmb hmbEndable hn)
      | negative =>
          exact .transRule (ih hemb .negative hwmb hmbEndable hn)
            (.resBorrowRight rfl rfl)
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
  | @tuple Γ τ τ' τs ss hτ hτs hlenStrong hstrongs ih =>
      subst hτ
      subst hτs
      have hn : ∀ i (hi : i < τs.length), NegClean Γ polarity τs[i] :=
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
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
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
      have hnp : ¬ τ_p.HasDeadBorrow Γ := fun h => hclean (.mutBorrowPromised rfl h)
      have hnc : ¬ τ_c.HasDeadBorrow Γ := fun h => hclean (.mutBorrowCurrent rfl h)
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ := Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hnα]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hsp (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .positive hvalueWf.2.2 hsc (.of_clean hnc)))
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hsp (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .negative hvalueWf.2.2 hsc (.of_clean hnc)))
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.shrBorrow_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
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
      have hn : ¬ τ₀.HasDeadBorrow Γ := fun h => hclean (.shrBorrow rfl h)
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hnα]
      rw [hα]
      have hwe : τ_ei.WellFormed D Δ := hi.wf_fwd hD hvalueWf.1
      have hws : τ'₀.WellFormed D Δ := hstrong.wf_fwd hD hvalueWf.1
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          ((ih hi .positive hvalueWf hse (.of_clean hn)).toShared hD hwe)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          ((ih hi .negative hvalueWf hse (.of_clean hn)).toShared hD hws)
  | @mutLoanDead Γ τ τ' τ₀ τ'₀ α hτ hτs hdead hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .mutLoan rfl h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      replace hendable := hendable.mutLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hdead]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hendable hn)
  | @mutLoanLive Γ τ τ' τ₀ τ'₀ α hτ hτs hlive hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .mutLoan rfl h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      replace hendable := hendable.mutLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable hn)
  | @shrLoanDead Γ τ τ' τ₀ τ'₀ α hτ hτs hdead hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .shrLoan rfl h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      replace hendable := hendable.shrLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hdead]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoanRight rfl rfl
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | @shrLoanLive Γ τ τ' τ₀ τ'₀ α hτ hτs hlive hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .shrLoan rfl h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      replace hendable := hendable.shrLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (Subtype.of_empty_alpha (ih hi .positive hvalueWf hendable hn))
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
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
          exact Value.endLifetimes_below_bot hD (.fnPtr rfl) hvalueWf.1 hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | @fnPtrLive Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs₂ hτ hτ' hclean hfr₂ hΓ' hlen hlen'
      hstrongs hτs' hstrong₀ hτ'₀ hC hC' _ _ =>
      have hs : τ.StrongEndLifetimes D Γ τ' :=
        .fnPtrLive hτ hτ' hclean hfr₂ hΓ' hlen hlen' hstrongs hτs' hstrong₀ hτ'₀ hC hC'
      subst hτ hτ'
      obtain ⟨hwf, hN⟩ := hvalueWf
      simp only [Value.nodes] at hN
      /- A common fresh choice of opening lifetimes for the ending, the strong
         ending, the strong endability and the well-formedness. -/
      obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪
        τ_e.allLifetimes ∪ (Value.fnPtr n C' τs' τ'₀).allLifetimes) n
      have hfrv : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes) :=
        hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
      have hfre : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪
          τ_e.allLifetimes) :=
        hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
      have hfrs : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪
          (Value.fnPtr n C' τs' τ'₀).allLifetimes) :=
        hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
      obtain ⟨es, e₀, hlenE, hendsE, hendE₀, hCcl, hτe⟩ := hend.fnPtr_at hfre
      obtain ⟨ss, s₀, hlenS, hstrS, hstrS₀, -, hτs⟩ := hs.fnPtr_at hclean hfrs
      obtain ⟨hseS, hseS₀⟩ := hendable.fnPtr_at hclean hfrv
      obtain ⟨-, hwS, hwS₀⟩ := hwf.fnPtr_at hD hfr.1
      have hcl : ∀ k (hk : k < τs.length),
          ¬ (τs[k].openBody (βs.map some)).HasDeadBorrow (Γ.addLives βs) :=
        fun k hk h => hclean (.fnPtrInput rfl hfrv hk h)
      have hcl₀ : ¬ (τ₀.openBody (βs.map some)).HasDeadBorrow (Γ.addLives βs) :=
        fun h => hclean (.fnPtrOutput rfl hfrv h)
      have hnodes : ∀ c : Value, (c.openBody (βs.map some)).nodes = c.nodes := fun c => by
        simp only [Value.openBody, Value.nodes_openLft]
      set E := endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)
        with hE
      have hle := Ctx.Le.addLives_extend Γ βs E
      -- the components, compared by the induction on the size
      have harg : ∀ (pol : EndPol) k (hk : k < τs.length),
          EndingSubtype D Δ pol (Γ.extend βs E) (es[k]'(hlenE ▸ hk)) (ss[k]'(hlenS ▸ hk)) :=
        fun pol k hk => EndingSubtype.mono hle (IHN τs[k].nodes
          (by have := Values.nodes_getElem_le τs k hk; omega) (hendsE k hk) (hstrS k hk) pol
          ⟨hwS _ (List.getElem_mem hk), (hnodes _).le⟩ (hseS k hk) (.of_clean (hcl k hk)))
      have hret : ∀ (pol : EndPol), EndingSubtype D Δ pol (Γ.extend βs E) e₀ s₀ :=
        fun pol => EndingSubtype.mono hle (IHN τ₀.nodes (by omega) hendE₀ hstrS₀ pol
          ⟨hwS₀, (hnodes _).le⟩ hseS₀ (.of_clean hcl₀))
      -- closing back the compared components
      have hwe : ∀ k (hk : k < τs.length), (es[k]'(hlenE ▸ hk)).Closed := fun k hk =>
        ((hendsE k hk).wf_fwd hD (hwS _ (List.getElem_mem hk))).closed
      have hws : ∀ k (hk : k < τs.length), (ss[k]'(hlenS ▸ hk)).Closed := fun k hk =>
        ((hstrS k hk).wf_fwd hD (hwS _ (List.getElem_mem hk))).closed
      have hwe₀ : e₀.Closed := (hendE₀.wf_fwd hD hwS₀).closed
      have hws₀ : s₀.Closed := (hstrS₀.wf_fwd hD hwS₀).closed
      subst hτe
      rw [hτs] at hfr ⊢
      have hCE : LftVarConstraint.Closed
          (LftVarConstraint.openBody (βs.map some) (LftOptConstraint.closeBody βs E)) := by
        rw [LftOptConstraint.openBody_closeBody]
        exact LftVarConstraint.closed_map_toVar E
      have hsat : (Γ.extend βs E).SatisfiesList E := LftCtx.extend_satisfiesList_self Γ βs E
      cases polarity with
      | positive =>
          refine .fnPtr rfl rfl (by simp; omega)
            (hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)) hCE
            (by rw [LftOptConstraint.openFree_closeBody]) hCE
            (by rw [LftOptConstraint.openFree_closeBody]; exact hsat) (fun k hk => ?_) ?_
          · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
            simp only [List.getElem_map]
            rw [Value.openBody_closeBody βs (hws k hk'), Value.openBody_closeBody βs (hwe k hk')]
            exact harg .negative k hk'
          · rw [Value.openBody_closeBody βs hwe₀, Value.openBody_closeBody βs hws₀]
            exact hret .positive
      | negative =>
          refine .fnPtr rfl rfl (by simp; omega)
            (hfr.mono (fun x hx => by
              simp only [Finset.mem_union] at hx ⊢
              rcases hx with (h | h) | h
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inr h
              · exact Or.inl (Or.inr h))) hCE
            (by rw [LftOptConstraint.openFree_closeBody]) hCE
            (by rw [LftOptConstraint.openFree_closeBody]; exact hsat) (fun k hk => ?_) ?_
          · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
            simp only [List.getElem_map]
            rw [Value.openBody_closeBody βs (hws k hk'), Value.openBody_closeBody βs (hwe k hk')]
            exact harg .positive k hk'
          · rw [Value.openBody_closeBody βs hwe₀, Value.openBody_closeBody βs hws₀]
            exact hret .negative
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.adt_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.resBorrow_inv with ⟨hd, -⟩ | ⟨-, -, hfg⟩ | ⟨-, hcl, -⟩
          · exact absurd hd hlive.not_dead
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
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
        Value.EndLifetimes.adt_inv (out := τ_e) hend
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
      have hn : ∀ (p : EndPol) j (hj : j < τs.length), NegClean Γ p τs[j] :=
        fun _ j hj => .of_clean (fun h => hclean (.adtArg rfl hj h))
      cases polarity with
      | positive =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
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
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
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
      have hn : ∀ k (hk : k < υs.length), NegClean Γ polarity υs[k] := fun k hk =>
        hneg.mono fun h => .cons rfl hk h
      have hfieldsWf := EndGood.cons hvalueWf
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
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
                ⟨hΩwf.1, Nat.le_refl _⟩ hendable.1 (fun h => nomatch h)⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)


end BorrowCheck.BC

end
