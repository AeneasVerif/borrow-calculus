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
  | resLoan he | resBorrow he | ifThenElse he => cases he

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
  | resLoan he | resBorrow he | symbolic he => cases he

attribute [local simp] LftLiveNonempty.not_dead

private theorem Value.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f out : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (endLifetime Ξ α) p c (endLifetime Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_f out : Value}
    (h : (Value.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (endLifetime Ξ α) p (endLifetime Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_vars
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {p p' c c' : Value}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Value.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (endLifetime Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [endLifetime, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [endLifetime, hd]) (LftLiveNonempty.of_not_dead hd) hp hc

private theorem Value.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Ξ τ') :
    (Value.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (endLifetime Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [endLifetime, hd]) hd h
  · exact .mutLoanLive rfl (by simp [endLifetime, hd]) (LftLiveNonempty.of_not_dead hd) h

private theorem Value.EndLifetimes.compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {τ τ₀ τ₁ : Value} (hw : τ.WellFormed D Δ)
    (h₀ : τ.EndLifetimes D Ξ τ₀)
    (h₁ : τ.EndLifetimes D Ξ τ₁) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormed_compat hD (Δ := Δ)).2 hw)

private theorem tupleComponents_size_lt {as bs : List Value}
    {n i : Nat}
    (hsize : sizeOf (Value.tuple as) + sizeOf (Value.tuple bs) < n + 1)
    (hia : i < as.length) (hib : i < bs.length) :
    sizeOf as[i] + sizeOf bs[i] < n := by
  have ha := Value.getElem_size_lt as i hia
  have hb := Value.getElem_size_lt bs i hib
  omega

private theorem tupleComponent_size_lt {as : List Value}
    {n i : Nat}
    (hsize : sizeOf (Value.tuple as) < n + 1)
    (hi : i < as.length) :
    sizeOf as[i] < n := by
  have ha := Value.getElem_size_lt as i hi
  omega

/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.**

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal. Bottom and
    constructor layout annotations are related by compatibility, which the
    corresponding subtyping rules absorb. Both directions are proved simultaneously
    because the ADT rules compare type arguments at their declared variance.

    The source has to be well formed: `SharedSubtype-MutableBorrow` compares the
    two promise types with `Compat`, which the `Compat` rules only derive for a
    constructor application whose fields match its declaration. -/
theorem Value.EndLifetimes.related {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormed D Δ → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  induction h₀ with
  | symbolic he₀ he₁ =>
      subst_vars
      intro hw τ₁ h₁
      rw [h₁.symbolic_inv]
      exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst_vars
      intro hw out hend
      obtain ⟨τ'₀, τ'₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
      subst ho
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨s₀, s₀', ss₀, ss₀'⟩ := ih₀ hr.2.1 he₀
      obtain ⟨s₁, s₁', ss₁, ss₁'⟩ := ih₁ hr.2.2 he₁
      exact ⟨.ifThenElse rfl rfl s₀ s₁, .ifThenElse rfl rfl s₀' s₁',
        .ifThenElse rfl rfl ss₀ ss₁, .ifThenElse rfl rfl ss₀' ss₁'⟩
  | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨p₁, c₁, f₁, ho, hp₁, hc₁, hf₁⟩ := h₁.resLoan_inv
      subst ho
      have hr := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨sp₀, sp₁, _, _⟩ := ihp hr.2.2.1 hp₁
      obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc hr.2.2.2.1 hc₁
      obtain ⟨sf₀, sf₁, ssf₀, ssf₁⟩ := ihf hr.2.2.2.2 hf₁
      have hcp := Value.EndLifetimes.compat hD hr.2.2.1 hp hp₁
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) sp₁ sc₀.of_empty_alpha sf₀,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) sp₀ sc₁.of_empty_alpha sf₁,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) hcp ssc₀ ssf₀,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) hcp.symm ssc₁ ssf₁⟩
  | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨p₁, f₁, ho, hp₁, hf₁⟩ := h₁.resBorrow_inv
      subst ho
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp hr.2.1 hp₁
      obtain ⟨sf₀, sf₁, ssf₀, ssf₁⟩ := ihf hr.2.2 hf₁
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) sp₀.of_empty_alpha sf₁,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) sp₁.of_empty_alpha sf₀,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) ssp₀ ssf₁,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) ssp₁ ssf₀⟩
  | lit he₀ he₁ =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | lit hs ho =>
          injection hs with hs
          subst_vars
          exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
      | _ => simp only [reduceCtorEq] at *
  | var he₀ he₁ =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | var hs ho =>
          injection hs with hs
          subst_vars
          exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
      | _ => simp only [reduceCtorEq] at *
  | bot he₀ he₁ hc =>
      subst_vars
      intro hw τ₁ h₁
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
      intro hw τ₁ h₁
      cases h₁ with
      | box hs ho hi =>
          injection hs with hs
          subst_vars
          obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (Value.WellFormed.box_iff.mp hw) hi
          exact ⟨.box rfl rfl s₀, .box rfl rfl s₁,
            .box rfl rfl ss₀, .box rfl rfl ss₁⟩
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead he₀ he₁ hm hep _ ihp ihc
  | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
      subst_vars
      intro hw τ₁ h₁
      have hwb := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
      subst ho
      obtain ⟨sp₀, sp₁, ssp₀, ssp₁⟩ := ihp hwb.2.1 hp₁
      obtain ⟨sc₀, sc₁, ssc₀, ssc₁⟩ := ihc hwb.2.2 hc₁
      exact ⟨.mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₁ sc₀.of_empty_alpha,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) sp₀ sc₁.of_empty_alpha,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ssp₁ ssc₀,
        .mutBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ssp₀ ssc₁⟩
  | shrBorrowDead he₀ he₁ hm _ ih
  | shrBorrowLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
      subst ho
      obtain ⟨_, _, ss₀, ss₁⟩ := ih (Value.WellFormed.shrBorrow_iff.mp hw) hb
      exact ⟨.shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .shrBorrow rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
  | mutLoanDead he₀ he₁ hm _ ih
  | mutLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
      subst ho
      obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (Value.WellFormed.mutLoan_iff.mp hw) hb
      exact ⟨.mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₀,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) s₁,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₀,
        .mutLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm])) ss₁⟩
  | shrLoanDead he₀ he₁ hm _ ih
  | shrLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
      subst ho
      obtain ⟨s₀, s₁, ss₀, ss₁⟩ := ih (Value.WellFormed.shrLoan_iff.mp hw) hb
      exact ⟨.shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm]))
          s₀.of_empty_alpha,
        .shrLoan rfl rfl (LftLe.refl (by simp [endLifetime, hm]))
          s₁.of_empty_alpha,
        .shrLoan rfl rfl ss₀, .shrLoan rfl rfl ss₁⟩
  | tuple he₀ he₁ hlen _ ih =>
      subst_vars
      intro hw τ₁ h₁
      cases h₁ with
      | tuple hs ho hlen₁ hends₁ =>
          injection hs with hs
          subst_vars
          have key : ∀ i (hi : i < _), _ := fun i hi =>
            ih i hi (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi))
              (hends₁ i hi)
          exact ⟨.tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.1),
            .tuple rfl rfl (by omega) (fun i hi => (key i (by omega)).2.2.2)⟩
      | _ => simp only [reduceCtorEq] at *
  | adt he₀ he₁ hlen _ ih =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨τe, ho, hlen₁, hends₁⟩ := Value.EndLifetimes.adt_inv h₁
      subst ho
      obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
      have key : ∀ j (hj : j < _), _ := fun j hj =>
        ih j hj (hargs _ (List.getElem_mem hj)) (hends₁ j hj)
      exact ⟨.adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj => SubtypeV.of_both (key j (by omega)).1 (key j (by omega)).2.1),
        .adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SubtypeV.of_both (key j (by omega)).2.1 (key j (by omega)).1),
        .adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SharedSubtypeV.of_both (key j (by omega)).2.2.1 (key j (by omega)).2.2.2),
        .adt rfl rfl hd (by omega) (fun i _ => LftComp.refl_self)
          (by omega) (fun j hj =>
            SharedSubtypeV.of_both (key j (by omega)).2.2.2
              (key j (by omega)).2.2.1)⟩
  | cons he₀ he₁ hlenτ hcompat hlenυ _ ihυ =>
      subst_vars
      intro hw τ₁ h₁
      obtain ⟨τe, υe, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst ho
      have hwc := Value.WellFormed.cons_iff.mp hw
      have keyυ : ∀ k (hk : k < _), _ := fun k hk =>
        ihυ k hk (hwc.2.2 _ (List.getElem_mem hk)) (hendsυ₁ k hk)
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

private theorem Value.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ τ : Value, ∃ τ', Value.EndLifetimes D Ξ τ τ' := by
  intro τ
  induction τ using Value.induct with
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      obtain ⟨p, hp⟩ := ihp
      obtain ⟨c, hc⟩ := ihc
      obtain ⟨f, hf⟩ := ihf
      exact ⟨.resLoan (endLifetime Ξ α) p c (endLifetime Ξ β) f,
        .resLoan rfl rfl rfl rfl hp hc hf⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      obtain ⟨p, hp⟩ := ihp
      obtain ⟨f, hf⟩ := ihf
      exact ⟨.resBorrow (endLifetime Ξ α) p (endLifetime Ξ β) f,
        .resBorrow rfl rfl rfl rfl hp hf⟩
  | lit l => exact ⟨.lit l, .lit rfl rfl⟩
  | symbolic s l => exact ⟨.symbolic s l, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      obtain ⟨τ'₀, h₀⟩ := ih₀
      obtain ⟨τ'₁, h₁⟩ := ih₁
      exact ⟨.ifThenElse s τ'₀ τ'₁, .ifThenElse rfl rfl h₀ h₁⟩
  | var name => exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Ξ τs ihs
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      obtain ⟨p', hp⟩ := ihp
      obtain ⟨c', hc⟩ := ihc
      by_cases hm : LftDead Ξ α
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow α p' c', .mutBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) hp hc⟩
  | shrBorrow α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftDead Ξ α
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow α τ', .shrBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | mutLoan α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftDead Ξ α
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan α τ', .mutLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | shrLoan α τ₀ ih =>
      obtain ⟨τ', h⟩ := ih
      by_cases hm : LftDead Ξ α
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan α τ', .shrLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | box τ₀ ih => obtain ⟨τ', h⟩ := ih; exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := Values.exists_endLifetimes Ξ τs ihs
      exact ⟨.adt T (endLftArgs Ξ αs) τs', .adt rfl rfl hlen hends⟩
  | cons T n τs υs ihτ ihυ =>
      obtain ⟨υs', hlenυ, hendsυ⟩ := Values.exists_endLifetimes Ξ υs ihυ
      exact ⟨.cons T n τs υs',
        .cons rfl rfl rfl (fun _ _ => .refl rfl) hlenυ hendsυ⟩
  | bot τ₀ _ => exact ⟨.bot τ₀, .bot rfl rfl (.refl rfl)⟩

/-! ### Transporting subtyping along lifetime ending

The theorems in this section exist solely to support the strong-ending
development below (`Value.endLifetimes_strongEnd` and
`Env.regularEndingBelowStrongEnding`); they have no other consumers.

`End-Bottom` may replace a bottom's annotation by any compatible type, so two
endings of the same type need not be equal and these transport theorems can no
longer rely on determinism. They need the source to be well formed: the
`Compat` premises of the borrow rules are only derivable for a constructor
application whose fields match its declaration. **Do not use
`BC.Value.WellFormed` outside the strong-ending development.** -/

theorem SharedSubtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ := by
  induction h using SharedSubtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ → τ.WellFormed D Δ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
    generalizing Γ' τ'₀ τ'₁ with
  | literalValue he₀ he₁ =>
      subst he₀; subst he₁
      have ho₀ := h₀.lit_inv
      have ho₁ := h₁.lit_inv
      rw [ho₀, ho₁]
      exact .literalValue rfl rfl
  | symbolicElim he₀ he₁ =>
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  | symbolicSubtype he₀ he₁ hs ih =>
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl
        (ih hctx (by simp) (.lit rfl rfl) (.lit rfl rfl))
  | ifThenElse he₀ he₁ hs₀ hs₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hctx hr.2.1 ha₀ hb₀) (ih₁ hctx hr.2.2 ha₁ hb₁)
  | resLoan he₀ he₁ hα hβ hpc hc hf ihc ihf =>
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimes hD hr.2.2.1 hep₀ hep₁)
        (ihc hctx hr.2.2.2.1 hec₀ hec₁) (ihf hctx hr.2.2.2.2 hef₀ hef₁)
  | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hctx hr.2.1 hep₀ hep₁)
        (ihf hctx ((hf.wellFormed_iff hD).mpr hr.2.2) hef₁ hef₀)
  | resLoanActivate he₀ he₁ hd hpc hcf =>
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resLoan_iff.mp hw
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimes hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimes hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl rfl) (hef₀.related hD hr.2.2.2.2 hef₁).2.2.1)
  | resBorrowActivate he₀ he₁ hd =>
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.related hD hr.2.2 hef₁).2.2.2
          (hep₀.related hD hr.2.1 hep₁).2.2.1)
  | resLoanDeadRight he₀ he₁ hd hpc hcf =>
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormed.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormed_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormed_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.related hD hwf hef₁).2.2.1)
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimes hD hwp hep₁ hec₁) (hcf.endLifetimes hD hwc hec₁ hef₁))
  | resBorrowDeadRight he₀ he₁ hd =>
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.related hD hr.2.1 hef₁).2.2.2
          (hep₀.related hD hr.2.2 hep₁).2.2.1)
        (.resBorrowDeadRight rfl rfl (hctx.lftDead hd))
  | refl heq =>
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (h₀.related hD hw h₁).2.2.1
  | transRule hleft hright ihleft ihright =>
      obtain ⟨mid, hmid⟩ := Value.exists_endLifetimes Ξ _
      exact .transRule (ihleft hctx hw h₀ hmid)
        (ihright hctx ((hleft.wellFormed_iff hD).mp hw) hmid h₁)
  | mutBorrow he₀ he₁ hle hp hinner ihp ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp hctx ((hp.wellFormed_iff hD).mpr hwb.2.1) hb_p ha_p)
        (ih hctx hwb.2.2 ha_c hb_c)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih hctx (Value.WellFormed.shrBorrow_iff.mp hw) ha hb)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha hb)
  | shrLoan he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha hb)
  | box he₀ he₁ hinner ih =>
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
          exact .box rfl rfl (ih hctx (Value.WellFormed.box_iff.mp hw) ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | tuple he₀ he₁ hlen hsubs ih =>
      rename_i τs τs'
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
              ih i (by grind) hctx
                (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | bot he₀ he₁ hc =>
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .bot rfl rfl
          (Compat.trans ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha h₁
  | mutLoanRight he₀ he₁ hinner ih =>
      rename_i v₀ v₁ α τ τ'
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
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill hw h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill hw h₀ hb
  | shrLoanRight he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hctx hw h₀ hb)
  | adt he₀ he₁ hd hlenα hlfts hlenτ hargs ih =>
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
      · exact ih j (by omega) hctx
          ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          (hend₀ j (by omega)) (hend₁ j (by omega))
  | cons he₀ he₁ hlenτ hcompat hlenυ hfields ihυ =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormed.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  | consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ =>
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
      have hwc := Value.WellFormed.cons_iff.mp hw
      have hwa := Value.WellFormed.adt_iff.mp
        ((SharedSubtype.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormed_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormed_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendf k (by omega))
  | adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormed.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormed hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormed_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) hctx (hτfwf k (by omega))
          (hendf k (by omega)) (hendυ₁ k (by omega))
  | covariant _ ih =>
      rename_i hctx' hwv hs₀ hs₁
      exact .covariant (ih hctx' hwv hs₀ hs₁)
  | contravariant hs ih =>
      rename_i hctx' hwv hs₀ hs₁
      exact .contravariant (ih hctx' ((hs.wellFormed_iff hD).mpr hwv) hs₁ hs₀)
  | invariant hs _ ih ih' =>
      rename_i hctx' hwv hs₀ hs₁
      exact .invariant (ih hctx' hwv hs₀ hs₁)
        (ih' hctx' ((hs.wellFormed_iff hD).mp hwv) hs₁ hs₀)
/-- Transporting subtyping along lifetime ending.

    This is a *structural* mutual induction on the derivation: `Subtype`,
    `SubtypeV` and `Forgettable` are declared in one `mutual` block, so
    `Subtype.rec` supplies an induction hypothesis for each premise.

    It cannot be run on a size measure. The field premise of
    `Subtype-Cons-Adt` and `Subtype-Adt-Struct` compares a field value against
    an *instantiated declared* field type `𝒟[T].fieldTypes n ᾱ'? τ̄'`, whose
    size is unrelated to the sizes of the two values being compared, so no
    measure on those values decreases.

    Two Lean-specific notes on the shape below.

    * The forgettable motive carries a redundant `σ₀ = σ₁` premise so that all
      three motives end in the same number of binders. `induction … using`
      introduces a fixed number of binders per alternative, and with a shorter
      third motive it fails to introduce the `Forgettable-MutableBorrow`
      alternative at all.
    * The alternatives are written as `case` blocks rather than
      `induction … with | …` because the three inductives share constructor
      names (`box`, `tuple`, `mutBorrow`, …) and `with` rejects duplicate
      alternative names. Each block starts with `intros`/`rename_i` since the
      number of binders `induction` introduces varies by alternative. -/
private theorem Subtype.endTransport {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
      τ₀.WellFormed D Δ →
      τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
      Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁ := by
  refine Subtype.rec (t := h)
    (motive_1 := fun Γ Α τ₀ τ₁ _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.WellFormed D Δ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁)
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.WellFormed D Δ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
    (motive_3 := fun Γ Α inside τ _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.WellFormed D Δ →
        τ.EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside σ₁)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight
    ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?var ?box_1 ?tuple_1 ?lit ?mutBorrow_1 ?shrBorrow_1 ?mutLoan_1 ?shrLoan_1
    ?resBorrow_1 ?resLoan_1 ?adt_1 ?cons_1
    ?struct_1 ?bot_1
    ?symbolic ?ifThenElse_1
  case literalValue =>
      intros; rename_i he₀ he₁ Γ' σ₀ σ₁ hctx hw h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; rename_i he₀ he₁ Γ' σ₀ σ₁ hctx hw h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Γ' σ₀ σ₁ hctx hw h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl
        (ih hctx (by simp) (.lit rfl rfl) (.lit rfl rfl))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Γ' σ₀ σ₁ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hctx hr.2.1 ha₀ hb₀) (ih₁ hctx hr.2.2 ha₁ hb₁)
  case symbolic =>
      intros; rename_i he Γ' σ₀ σ₁ hctx hw hend heq
      subst he; subst heq
      rw [hend.symbolic_inv]
      exact .symbolic rfl
  case ifThenElse_1 =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ Γ' σ₀ σ₁ hctx hw hend heq
      subst he; subst heq
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hctx hr.2.1 ha₀ rfl) (ih₁ hctx hr.2.2 ha₁ rfl)
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf _ _ _ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hsp := ihp hctx ((hp.wellFormed_iff hD).mpr hr.2.2.1) hep₁ hep₀
      have hsc := ihc hctx hr.2.2.2.1 hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hctx hr.2.2.2.2 hef₀ hef₁)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf _ _ _ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      have hsp := ihp hctx hr.2.1 hep₀ hep₁
      have hsf := ihf hctx ((hf.wellFormed_iff hD).mpr hr.2.2) hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hguard ih _ _ _ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hfg := ih hctx
        (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
        (Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀) rfl
      rw [Finset.image_empty] at hfg
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hcf.endLifetimes hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl rfl) (hef₀.related hD hr.2.2.2.2 hef₁).1.of_empty_alpha)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _ _ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.related hD hr.2.2 hef₁).2.1 (hep₀.related hD hr.2.1 hep₁).1.of_empty_alpha)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ _ _ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormed.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormed_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormed_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.related hD hwf hef₁).1.of_empty_alpha)
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimes hD hwp hep₁ hec₁) (hcf.endLifetimes hD hwc hec₁ hef₁))
  case resBorrowDeadRight =>
      intros; rename_i he₀ he₁ hd _ _ _ hctx hw h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.related hD hr.2.1 hef₁).2.1 (hep₀.related hD hr.2.2 hep₁).1.of_empty_alpha)
        (.resBorrowDeadRight rfl rfl (hctx.lftDead hd))
  case resLoan_1 =>
      intros; rename_i hv _ _ ihc ihf _ _ _ hctx hw hend heq
      subst heq; subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := hend.resLoan_inv
      rw [ho]
      have hr := Value.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc hctx (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
          (Value.EndLifetimes.mutBorrow_normalize hp hc) rfl)
        (ihf hctx (Value.WellFormed.mutLoan_iff.mpr hr.2.2.2.2)
          (Value.EndLifetimes.mutLoan_normalize hf) rfl)
  case resBorrow_1 =>
      intros; rename_i hv _ ih _ _ _ hctx hw hend heq
      subst heq; subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := hend.resBorrow_inv
      rw [ho]
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih hctx (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩)
          (Value.EndLifetimes.mutBorrow_normalize hf hp) rfl)
  case transRule =>
      /- The middle value of a `Subtype-Trans` step needs an ending of its own:
         `Value.EndLifetimes` is total, so one can simply be picked. -/
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ _ _ _ hctx hw h₀ h₂
      obtain ⟨σ₁, h₁⟩ := Value.exists_endLifetimes (D := D) Ξ _
      exact .transRule (ih₀ hctx hw h₀ h₁)
        (ih₁ hctx ((hs₀.wellFormed_iff hD).mp hw) h₁ h₂)
  case refl =>
      intros
      rename_i he₀ _ _ _ _ hw h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.related hD hw h₁).1.of_empty_alpha
  case mutBorrow =>
      intros
      rename_i he₀ he₁ hle hp hc ihp ihc _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((Subtype.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormed_iff hD).mp hw
      have hsp : _ := ihp hctx (Value.WellFormed.mutBorrow_iff.mp hw').2.1 hb_p ha_p
      have hsc : _ := ihc hctx (Value.WellFormed.mutBorrow_iff.mp hw).2.2 ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp (hsc.change_alpha hctx.filterLe)
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hle hshared _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (hshared.endLifetimes hD hctx (Value.WellFormed.shrBorrow_iff.mp hw) ha hb)
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha hb)
  case shrLoan =>
      intros
      rename_i he₀ he₁ hle hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      intros
      rename_i he₀ he₁ hmem hle hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha h₁)
  case box =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih hctx (Value.WellFormed.box_iff.mp hw) ha hb)
  case tuple =>
      intros
      rename_i he₀ he₁ hlen hsubs ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) hctx
          (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros
      rename_i he₀ he₁ hforget hc ihforget _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hctx hw h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw)))
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) ha h₁)
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) ha h₁)
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ hinner hforget ih ihforget _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih (hctx.kill _) hw h₀ hb) (ihforget hctx hw h₀ rfl)
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hctx hw h₀ hb)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ hinner ih _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hctx hw h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih _ _ _ hctx hw h₀ h₁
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
      · exact ih j (by omega) hctx
          ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ _ _ _ hctx hw h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormed.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ _ _ _ hctx hw h₀ h₁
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
      have hwc := Value.WellFormed.cons_iff.mp hw
      have hwa := Value.WellFormed.adt_iff.mp
        ((Subtype.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormed_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormed_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) hctx (hwc.2.2 _ (List.getElem_mem (by omega)))
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ _ _ _ hctx hw h₀ h₁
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
      have hwa := Value.WellFormed.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormed hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormed_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) hctx (hτfwf k (by omega))
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      intros
      rename_i hsub ih _ _ _ hctx hw h₀ h₁
      exact .covariant (ih hctx hw h₀ h₁)
  case contravariant =>
      intros
      rename_i hsub ih _ _ _ hctx hw h₀ h₁
      exact .contravariant (ih hctx ((hsub.wellFormed_iff hD).mpr hw) h₁ h₀)
  case invariant =>
      intros
      rename_i hsub hsub' ih ih' _ _ _ hctx hw h₀ h₁
      exact .invariant (ih hctx hw h₀ h₁)
        (ih' hctx ((hsub.wellFormed_iff hD).mp hw) h₁ h₀)
  case var =>
      intros
      rename_i hv hconstraint _ _ _ hctx hw hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint
  case box_1 =>
      intros
      rename_i hv hinner ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih hctx (Value.WellFormed.box_iff.mp hw) ha rfl)
  case tuple_1 =>
      intros
      rename_i hv hsubs ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) hctx
          (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega))) (ha i (by omega)) rfl)
  case lit =>
      intros
      rename_i hv _ _ _ hctx hw hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case mutBorrow_1 =>
      intros
      rename_i hv hsub hcurrent ihsub ihcurrent _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl
        (ihsub (hctx.kill _) hwb.2.2 hc hp) (ihcurrent hctx hwb.2.2 hc rfl)
  case shrBorrow_1 =>
      intros
      rename_i hv _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case mutLoan_1 =>
      intros
      rename_i hv hinner hallow ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) houtInner rfl)
        (hallow.imp_right hctx.lftDead)
  case shrLoan_1 =>
      intros
      rename_i hv hinner hallow ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      refine .shrLoan rfl
        (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) houtInner rfl) ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨endLifetime Ξ γ,
          Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case adt_1 =>
      intros
      rename_i hv hd hlenα hlenτ hlft hvars ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC =>
          ih j (by omega) hC hctx
            ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (hends j (by omega)) rfl)
  case cons_1 =>
      intros
      rename_i hv hd hlenτd hn hlenυd hfields ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd) (fun k hk =>
        ih k (by omega) hctx
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
          (hendυ k (by omega)) rfl)
  case struct_1 =>
      intros
      rename_i τf hv hd hlenα hlenτ hone hτf _ ih _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormed.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormed hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen hends hτf
      exact .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) hctx (hτfwf k (by omega)) (hendf k (by omega)) rfl)
  case bot_1 =>
      intros
      rename_i hv _ _ _ hctx hw hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl

/-- Ordinary ending transports the actual enclosing-loan index by its
    lifetime map. This exposes the already proved joint transport to clients
    whose target context is a semantic lifetime morphism. -/
theorem Subtype.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁) :
    Subtype D Δ Γ' (Α.image (endLifetime Ξ)) σ₀ σ₁ :=
  h.endTransport hD hctx hw h₀ h₁

/-- The transport of subtyping across `Value.EndLifetimes`, at an arbitrary
    enclosing shared-loan index.

    `Subtype.endTransport` lands at `Α.image (endLifetime Ξ)`; the premise
    `hΑ` says the ending map is the identity on `Α`, which is exactly the case
    when no lifetime of `Α` is being ended — the situation of the terminal phase
    of `Reorg-EndLifetimes`, where the values involved satisfy
    `Value.noLifetimeFor Ξ`. -/
theorem Subtype.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, endLifetime Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw h₀ h₁
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h hw
    h₀ h₁

/-- The forgettable half of the transport. `Subtype.endTransport` above already
    proves it as its third motive, but the recursor only exposes the conclusion
    of the first one, so it is re-derived here.

    The recursion is on the *derivation* rather than on `sizeOf τ`, because
    `Forgettable-Struct`'s premise is about `field_types`, which a recursive
    declaration can make strictly larger than the value it came from. The
    `subtype` premises of `Forgettable-MutableBorrow` and
    `-MutableBorrow-Endable` are discharged by `Subtype.endTransport`, so the
    two `Subtype` motives stay trivial. -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value}
    (hforget : Forgettable D Δ Γ Α inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Ξ → τ.WellFormed D Δ →
      τ.EndLifetimes D Ξ τ' →
      Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside τ' := by
  refine Forgettable.rec (t := hforget)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside τ _ =>
      ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Ξ → τ.WellFormed D Δ →
        τ.EndLifetimes D Ξ τ' →
        Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
    ?fSymbolic ?fIfThenElse
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic =>
      intros; rename_i he Γ' out hctx hw hend
      subst he
      rw [hend.symbolic_inv]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; rename_i he h₀ h₁ ih₀ ih₁ Γ' out hctx hw hend
      subst he
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hctx hr.2.1 ha₀) (ih₁ hctx hr.2.2 ha₁)
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf _ _ hctx hw hend
      subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := hend.resLoan_inv
      rw [ho]
      have hr := Value.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc hctx (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
          (Value.EndLifetimes.mutBorrow_normalize hp hc))
        (ihf hctx (Value.WellFormed.mutLoan_iff.mpr hr.2.2.2.2)
          (Value.EndLifetimes.mutLoan_normalize hf))
  case fResBorrow =>
      intros; rename_i hv _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := hend.resBorrow_inv
      rw [ho]
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih hctx (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩)
          (Value.EndLifetimes.mutBorrow_normalize hf hp))
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanActivate | resBorrowActivate
    | resLoanDeadRight | resBorrowDeadRight
    | shrLoanSubsumed | box
    | tuple | bot
    | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fVar =>
      intros; rename_i hv hconstraint _ _ _ hw hend
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint
  case fBox =>
      intros; rename_i hv _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨out, hout, hinner⟩ := Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih hctx (Value.WellFormed.box_iff.mp hw) hinner)
  case fTuple =>
      intros; rename_i hv _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨outs, hout, hlen, houts⟩ := Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl (fun i hi =>
        ih i (by omega) hctx (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (houts i (by omega)))
  case fLit =>
      intros; rename_i hv _ _ _ hw hend
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fMutBorrow =>
      intros; rename_i hv hsub _ _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hs : _ :=
        Subtype.endTransport hD hsub (hctx.kill _)
          (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hc hp
      have hf : _ := ih hctx (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hc
      rw [Finset.image_empty] at hs hf
      exact .mutBorrow rfl hs hf
  case fShrBorrow =>
      intros; rename_i hv _ _ _ hw hend
      subst hv
      obtain ⟨out, hout, hinner⟩ := Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ _ hctx hw hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih hctx (Value.WellFormed.mutLoan_iff.mp hw) houtInner)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ _ hctx hw hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      refine .shrLoan rfl (ih hctx (Value.WellFormed.shrLoan_iff.mp hw) houtInner) ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨endLifetime Ξ γ,
          Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC => by
          have hfj : _ := ih j (by omega) hC hctx
            ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (hends j (by omega))
          rwa [Finset.image_empty] at hfj)
  case fCons =>
      intros; rename_i hv hd hlenτd hn hlenυd _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd)
        (fun k hk => ih k (by omega) hctx
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
          (hendυ k (by omega)))
  case fStruct =>
      intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih _ _ hctx hw hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormed.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormed hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormed_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm)⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (hD.wellFormedCtors hd) hokf hlen hends hτf
      exact .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl
        (fun k hk => ih k (by omega) hctx (hτfwf k (by omega))
          (hendf k (by omega)))
  case fBot =>
      intros; rename_i hv _ _ _ hw hend
      subst hv
      obtain ⟨out, hout, hcompat⟩ := Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl

/-- The forgettability projection with the actual normalized ambient index. -/
theorem Forgettable.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' (Α.image (endLifetime Ξ)) inside τ' :=
  endForget hD h hctx hw hend

/-- The forgettable half of `Subtype.endLifetimesCtx_alpha`. -/
theorem Forgettable.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, endLifetime Ξ β = β)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' Α inside τ' := by
  have h' : _ := endForget hD h hctx hw hend
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

theorem Forgettable.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' ∅ inside τ' :=
  Forgettable.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h
    hw hend

theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁

private theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimes hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁

private theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') :
    Forgettable D Δ (Γ.killSet Alpha) ∅ inside τ' :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw hend

private theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') :
    Forgettable D Δ (Γ.killSet Alpha) ∅ false τ' :=
  h.endLifetimes hD hw hend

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

private def EndingSharedSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndPol)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => SharedSubtype D Δ Γ regular strong
  | .negative => SharedSubtype D Δ Γ strong regular

/-- The proof-side invariant of the comparison: at a negative position nothing
    may use a dead lifetime. Every polarity flip happens below a node that strong
    ending does not replace, hence that does not use a dead lifetime. -/
private def NegClean (Γ : LftCtx) (polarity : EndPol) (τ : Value) : Prop :=
  polarity = .negative → ¬ τ.HasDeadBorrow Γ

private theorem NegClean.mono {Γ : LftCtx} {polarity : EndPol} {τ σ : Value}
    (h : NegClean Γ polarity τ) (hl : σ.HasDeadBorrow Γ → τ.HasDeadBorrow Γ) :
    NegClean Γ polarity σ :=
  fun hp hs => h hp (hl hs)

private theorem NegClean.of_clean {Γ : LftCtx} {polarity : EndPol} {σ : Value}
    (h : ¬ σ.HasDeadBorrow Γ) : NegClean Γ polarity σ :=
  fun _ => h

private theorem Value.hasDeadBorrow_mutBorrow {Γ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ ↔
      LftDead Γ α ∨ τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_shrBorrow {Γ : LftCtx} {α : Option Lifetime}
    {τ : Value} :
    (Value.shrBorrow α τ).HasDeadBorrow Γ ↔ LftDead Γ α ∨ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_mutLoan {Γ : LftCtx} {α : Option Lifetime}
    {τ : Value} : (Value.mutLoan α τ).HasDeadBorrow Γ ↔ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_shrLoan {Γ : LftCtx} {α : Option Lifetime}
    {τ : Value} : (Value.shrLoan α τ).HasDeadBorrow Γ ↔ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_box {Γ : LftCtx} {τ : Value} :
    (Value.box τ).HasDeadBorrow Γ ↔ τ.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_ifThenElse {Γ : LftCtx} {s : SymbolId}
    {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).HasDeadBorrow Γ ↔
      τ₀.HasDeadBorrow Γ ∨ τ₁.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_tuple {Γ : LftCtx} {τs : List Value} :
    (Value.tuple τs).HasDeadBorrow Γ ↔
      ∃ i, ∃ _ : i < τs.length, τs[i].HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_cons {Γ : LftCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).HasDeadBorrow Γ ↔
      ∃ k, ∃ _ : k < υs.length, υs[k].HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_adt {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} :
    (Value.adt T αs τs).HasDeadBorrow Γ ↔
      (∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]) ∨
        ∃ j, ∃ _ : j < τs.length, τs[j].HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_resBorrow {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ ↔
      LftDead Γ β ∨ τ_p.HasDeadBorrow Γ ∨ τ_f.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow]

private theorem Value.hasDeadBorrow_resLoan_live {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Value} (hα : ¬ LftDead Γ α) :
    (Value.resLoan α τ_p τ_c β τ_f).HasDeadBorrow Γ ↔
      τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ ∨ τ_f.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow, if_neg hα]

private theorem Value.hasDeadBorrow_resLoan_dead {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Value} (hα : LftDead Γ α) :
    (Value.resLoan α τ_p τ_c β τ_f).HasDeadBorrow Γ ↔ τ_f.HasDeadBorrow Γ := by
  simp only [Value.HasDeadBorrow, if_pos hα]

/-- The lifetime arguments of an ADT that uses no dead lifetime survive the
    regular ending. -/
private theorem endLftArgs_of_noDead {Γ : LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ i (hi : i < αs.length), ¬ LftDead Γ αs[i]) : endLftArgs Γ αs = αs := by
  unfold endLftArgs
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map]
  rw [if_neg (h i h₂)]

private theorem endLftArgs_of_clean {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : ¬ (Value.adt T αs τs).HasDeadBorrow Γ) : endLftArgs Γ αs = αs :=
  endLftArgs_of_noDead fun i hi hd =>
    h (Value.hasDeadBorrow_adt.mpr (.inl ⟨i, hi, hd⟩))

private theorem adtArg_clean {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : ¬ (Value.adt T αs τs).HasDeadBorrow Γ) (j : Nat) (hj : j < τs.length) :
    ¬ τs[j].HasDeadBorrow Γ :=
  fun hd => h (Value.hasDeadBorrow_adt.mpr (.inr ⟨j, hj, hd⟩))

/-- Source WF supplies the current/future layout agreement needed by activation. -/
private theorem Value.StrongEndLifetimes.shape {Δ : TyVarCtx} (hD : D.WellFormed)
    {Ξ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Ξ τ') (hw : τ.WellFormed D Δ) :
    τ'.shape = τ.shape :=
  ((h.wellFormed_compat hD hw).2 hw).toShape.symm

private theorem Value.endLifetimes_strongEnd_shared {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx}
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes D Ξ τ_e)
    (hstrong : τ.StrongEndLifetimes D Ξ τ_s)
    (polarity : EndPol)
    (hvalueWf : τ.WellFormed D Δ)
    (hendable : τ.StrongEndable D Δ Ξ)
    (hneg : NegClean Ξ polarity τ) :
    EndingSharedSubtype D Δ polarity Ξ τ_e τ_s := by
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
      have hw := Value.WellFormed.ifThenElse_iff.mp hvalueWf
      simp only [Value.StrongEndable] at hendable
      have hn₀ := hneg.mono fun h => Value.hasDeadBorrow_ifThenElse.mpr (.inl h)
      have hn₁ := hneg.mono fun h => Value.hasDeadBorrow_ifThenElse.mpr (.inr h)
      cases polarity with
      | positive =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .positive hw.2.1 hendable.1 hn₀) (ih₁ he₁ .positive hw.2.2 hendable.2 hn₁)
      | negative =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .negative hw.2.1 hendable.1 hn₀) (ih₁ he₁ .negative hw.2.2 hendable.2 hn₁)
  | resLoanLive hτ hτs hlive hstrongp hstrongc hstrongf ihp ihc ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hw := Value.WellFormed.resLoan_iff.mp hvalueWf
      simp only [Value.StrongEndable, if_neg hlive.not_dead] at hendable
      have hβ := LftLiveNonempty.of_not_dead
        (fun hd => hlive.not_dead (hd.leDead hendable.1))
      have hnc := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_live hlive.not_dead).mpr (.inr (.inl h))
      have hnf := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_live hlive.not_dead).mpr (.inr (.inr h))
      rw [ho, endLifetime_eq_self hlive.valid, endLifetime_eq_self hβ.valid]
      have hpc := ((hp.wellFormed_compat hD).2 hw.2.2.1).symm.trans
        ((hstrongp.wellFormed_compat hD hw.2.2.1).2 hw.2.2.1)
      cases polarity with
      | positive =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) hpc
            (ihc hc .positive hw.2.2.2.1 hendable.2.2.2.1 hnc)
            (ihf hf .positive hw.2.2.2.2 hendable.2.2.2.2 hnf)
      | negative =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) hpc.symm
            (ihc hc .negative hw.2.2.2.1 hendable.2.2.2.1 hnc)
            (ihf hf .negative hw.2.2.2.2 hendable.2.2.2.2 hnf)
  | resBorrowLive hτ hτs hlive hclean hstrongp hstrongf ihp ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hw := Value.WellFormed.resBorrow_iff.mp hvalueWf
      simp only [Value.StrongEndable, if_neg hlive.not_dead, if_neg hclean] at hendable
      have hβ := LftLiveNonempty.of_not_dead
        (fun hd => hlive.not_dead (hd.leDead hendable.1))
      have hnp : ¬ _ := fun h => hclean (Value.hasDeadBorrow_resBorrow.mpr (.inr (.inl h)))
      have hnf : ¬ _ := fun h => hclean (Value.hasDeadBorrow_resBorrow.mpr (.inr (.inr h)))
      rw [ho, endLifetime_eq_self hlive.valid, endLifetime_eq_self hβ.valid]
      cases polarity with
      | positive =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .positive hw.2.1 hendable.2.1 (.of_clean hnp))
            (ihf hf .negative hw.2.2 hendable.2.2 (.of_clean hnf))
      | negative =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .negative hw.2.1 hendable.2.1 (.of_clean hnp))
            (ihf hf .positive hw.2.2 hendable.2.2 (.of_clean hnf))
  | resLoanActivate hτ hd hs ih =>
      rename_i τ_p τ_c τ_f α β
      subst hτ
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hα : endLifetime Ξ α = none := by simp [endLifetime, hd]
      rw [ho, hα]
      have hw := Value.WellFormed.resLoan_iff.mp hvalueWf
      have heml := Value.EndLifetimes.mutLoan_normalize (α := β) hf
      have hwml : (Value.mutLoan β τ_f).WellFormed D Δ :=
        Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2
      simp only [Value.StrongEndable, if_pos hd] at hendable
      have hn : NegClean _ polarity (Value.mutLoan β τ_f) := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_dead hd).mpr (Value.hasDeadBorrow_mutLoan.mp h)
      have hmlEndable : (Value.mutLoan β τ_f).StrongEndable D Δ Ξ := by
        simpa only [Value.StrongEndable] using hendable.2.2
      have hpc := hw.1.endLifetimes hD hw.2.2.1 hp hc
      have hcf := (hw.1.symm.trans hw.2.1).endLifetimes hD hw.2.2.2.1 hc hf
      cases polarity with
      | positive =>
          exact .transRule (.resLoanActivate rfl rfl .empty hpc hcf)
            (ih heml .positive hwml hmlEndable hn)
      | negative =>
          exact .transRule (ih heml .negative hwml hmlEndable hn)
            (.resLoanDeadRight rfl rfl .empty hpc hcf)
  | resBorrowActivate hτ hd hs ih =>
      rename_i τ_p τ_f α β
      subst hτ
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hα : endLifetime Ξ α = none := by simp [endLifetime, hd]
      rw [ho, hα]
      have hw := Value.WellFormed.resBorrow_iff.mp hvalueWf
      have hemb := Value.EndLifetimes.mutBorrow_normalize (α := β) hf hp
      have hwmb : (Value.mutBorrow β τ_f τ_p).WellFormed D Δ :=
        Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
      simp only [Value.StrongEndable, if_pos hd] at hendable
      have hmbEndable : (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Ξ := by
        simpa only [Value.StrongEndable] using hendable.2
      have hn : NegClean _ polarity (Value.mutBorrow β τ_f τ_p) := hneg.mono fun h => by
        rcases Value.hasDeadBorrow_mutBorrow.mp h with h | h | h
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inl h)
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inr (.inr h))
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inr (.inl h))
      cases polarity with
      | positive =>
          exact .transRule (.resBorrowActivate rfl rfl .empty)
            (ih hemb .positive hwmb hmbEndable hn)
      | negative =>
          exact .transRule (ih hemb .negative hwmb hmbEndable hn)
            (.resBorrowDeadRight rfl rfl .empty)
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      have hn : ∀ i (hi : i < τs.length), NegClean Ξ polarity τs[i] := fun i hi =>
        hneg.mono fun h => Value.hasDeadBorrow_tuple.mpr ⟨i, hi, h⟩
      simp only [Value.WellFormed.tuple_iff, Value.StrongEndable] at hvalueWf hendable
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (hvalueWf _ (List.getElem_mem (by grind)))
                (hendable _ (List.getElem_mem (by omega))) (hn i (by omega)))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (hvalueWf _ (List.getElem_mem (by grind)))
                (hendable _ (List.getElem_mem (by omega))) (hn i (by omega)))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_box.mpr h
      simp only [Value.WellFormed.box_iff, Value.StrongEndable] at hvalueWf hendable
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
      have hcompat' := hcompat.trans ((hend.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity with
      | positive => exact .bot rfl rfl hcompat'.symm
      | negative => exact (hneg rfl hdead).elim
  | mutBorrowLive hτ hτs hclean hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutBorrow_iff] at hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      have hnα : ¬ LftDead Ξ α := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inl h))
      have hnp : ¬ _ := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inr (.inl h)))
      have hnc : ¬ _ := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inr (.inr h)))
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hnα]
      rw [hα]
      cases polarity with
      | positive =>
          exact .mutBorrow rfl rfl (LftLe.refl rfl)
            (ihp hp .negative hvalueWf.2.1 hendable.1 (.of_clean hnp))
            (ihc hc .positive hvalueWf.2.2 hendable.2 (.of_clean hnc))
      | negative =>
          exact .mutBorrow rfl rfl (LftLe.refl rfl)
            (ihp hp .positive hvalueWf.2.1 hendable.1 (.of_clean hnp))
            (ihc hc .negative hvalueWf.2.2 hendable.2 (.of_clean hnc))
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      have hcompat' := hcompat.trans ((hend.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity with
      | positive => exact .bot rfl rfl hcompat'.symm
      | negative => exact (hneg rfl hdead).elim
  | shrBorrowLive hτ hτs hclean hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrBorrow_iff] at hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      have hnα : ¬ LftDead Ξ α := fun h => hclean (Value.hasDeadBorrow_shrBorrow.mpr (.inl h))
      have hn : ¬ _ := fun h => hclean (Value.hasDeadBorrow_shrBorrow.mpr (.inr h))
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hnα]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable (.of_clean hn))
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable (.of_clean hn))
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_mutLoan.mpr h
      simp only [Value.WellFormed.mutLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = none := by
        simp [endLifetime, hdead]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoanRight rfl rfl
          (by simpa [EndingSharedSubtype, LftCtx.kill] using
            ih hi .negative hvalueWf hendable hn)
  | mutLoanLive hτ hτs hlive hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_mutLoan.mpr h
      simp only [Value.WellFormed.mutLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable hn)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_shrLoan.mpr h
      simp only [Value.WellFormed.shrLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = none := by
        simp [endLifetime, hdead]
      rw [hα]
      cases polarity
      · exact .shrLoanLeft rfl rfl (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoanRight rfl rfl (ih hi .negative hvalueWf hendable hn)
  | shrLoanLive hτ hτs hlive hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_shrLoan.mpr h
      simp only [Value.WellFormed.shrLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Ξ α = α := by
        simp [endLifetime, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoan rfl rfl (ih hi .negative hvalueWf hendable hn)
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · exact SharedSubtype.bot rfl rfl
            (Compat.bot rfl (hce.symm.trans hcs))
        · exact SharedSubtype.bot rfl rfl
            (Compat.bot rfl (hcs.symm.trans hce))
      | _ => simp only [reduceCtorEq] at *
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      have hcompat' := hcompat.trans ((hend.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity with
      | positive => exact .bot rfl rfl hcompat'.symm
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
      subst hτ
      subst hτs
      have hcompat' := hcompat.trans ((hend.wellFormed_compat hD (Δ := Δ)).2 hvalueWf)
      cases polarity with
      | positive => exact .bot rfl rfl hcompat'.symm
      | negative => exact (hneg rfl hdead).elim
  | adt hτ hτs hclean hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.adt_iff] at hvalueWf
      obtain ⟨⟨T_d, hd, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      rw [endLftArgs_of_clean hclean] at hout
      subst hout
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hn : ∀ (p : EndPol) j (hj : j < τs.length), NegClean Ξ p τs[j] :=
        fun _ j hj => .of_clean (adtArg_clean hclean j hj)
      cases polarity with
      | positive =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hendable j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
      | negative =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hendable j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihυ =>
      rename_i T n τs ss υs υss
      subst hτ
      subst hτs
      have hn : ∀ k (hk : k < υs.length), NegClean Ξ polarity υs[k] := fun k hk =>
        hneg.mono fun h => Value.hasDeadBorrow_cons.mpr ⟨k, hk, h⟩
      have hfieldsWf := (Value.WellFormed.cons_iff.mp hvalueWf).2.2
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      simp only [Value.StrongEndable] at hendable
      cases polarity with
      | positive =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hendsτ j (by omega)).symm.trans (hstrongτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .positive
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn k (by omega)))
      | negative =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hstrongτ j (by omega)).symm.trans (hendsτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .negative
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn k (by omega)))

/-- A replaced node: the regularly ended value is forgettable, hence below the
    bottom produced by strong ending. -/
private theorem Value.endLifetimes_below_bot {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {τ τ_e τ_b : Value}
    (hforget : Forgettable D Δ (Γ.killSet Alpha) ∅ false τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ_e) (hcompat : Compat D τ_b τ) :
    Subtype D Δ (Γ.endLifetimes Alpha) ∅ τ_e (.bot τ_b) :=
  Subtype.bot rfl rfl (hforget.endLifetimesCtx hD (EndCtx.refl (Γ.killSet Alpha)) hw hend)
    (hcompat.trans ((hend.wellFormed_compat hD (Δ := Δ)).2 hw))

private theorem Value.endLifetimes_strongEnd {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ_e)
    (hstrong : τ.StrongEndLifetimes D (Γ.killSet Alpha) τ_s)
    (polarity : EndPol)
    (hvalueWf : τ.WellFormed D Δ)
    (hendable : τ.StrongEndable D Δ (Γ.killSet Alpha))
    (hneg : NegClean (Γ.killSet Alpha) polarity τ) :
    EndingSubtype D Δ polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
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
      have hw := Value.WellFormed.ifThenElse_iff.mp hvalueWf
      simp only [Value.StrongEndable] at hendable
      have hn₀ := hneg.mono fun h => Value.hasDeadBorrow_ifThenElse.mpr (.inl h)
      have hn₁ := hneg.mono fun h => Value.hasDeadBorrow_ifThenElse.mpr (.inr h)
      cases polarity with
      | positive =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .positive hw.2.1 hendable.1 hn₀) (ih₁ he₁ .positive hw.2.2 hendable.2 hn₁)
      | negative =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .negative hw.2.1 hendable.1 hn₀) (ih₁ he₁ .negative hw.2.2 hendable.2 hn₁)
  | resLoanLive hτ hτs hlive hstrongp hstrongc hstrongf ihp ihc ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hw := Value.WellFormed.resLoan_iff.mp hvalueWf
      simp only [Value.StrongEndable, if_neg hlive.not_dead] at hendable
      have hβ := LftLiveNonempty.of_not_dead
        (fun hd => hlive.not_dead (hd.leDead hendable.1))
      have hnc := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_live hlive.not_dead).mpr (.inr (.inl h))
      have hnf := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_live hlive.not_dead).mpr (.inr (.inr h))
      rw [ho, endLifetime_eq_self hlive.valid, endLifetime_eq_self hβ.valid]
      cases polarity with
      | positive =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .negative hw.2.2.1 hendable.2.2.1 (.of_clean hendable.2.1))
            (Subtype.of_empty_alpha (ihc hc .positive hw.2.2.2.1 hendable.2.2.2.1 hnc))
            (ihf hf .positive hw.2.2.2.2 hendable.2.2.2.2 hnf)
      | negative =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .positive hw.2.2.1 hendable.2.2.1 (.of_clean hendable.2.1))
            (Subtype.of_empty_alpha (ihc hc .negative hw.2.2.2.1 hendable.2.2.2.1 hnc))
            (ihf hf .negative hw.2.2.2.2 hendable.2.2.2.2 hnf)
  | resBorrowLive hτ hτs hlive hclean hstrongp hstrongf ihp ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hw := Value.WellFormed.resBorrow_iff.mp hvalueWf
      simp only [Value.StrongEndable, if_neg hlive.not_dead, if_neg hclean] at hendable
      have hβ := LftLiveNonempty.of_not_dead
        (fun hd => hlive.not_dead (hd.leDead hendable.1))
      have hnp : ¬ _ := fun h => hclean (Value.hasDeadBorrow_resBorrow.mpr (.inr (.inl h)))
      have hnf : ¬ _ := fun h => hclean (Value.hasDeadBorrow_resBorrow.mpr (.inr (.inr h)))
      rw [ho, endLifetime_eq_self hlive.valid, endLifetime_eq_self hβ.valid]
      cases polarity with
      | positive =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .positive hw.2.1 hendable.2.1 (.of_clean hnp)))
            (ihf hf .negative hw.2.2 hendable.2.2 (.of_clean hnf))
      | negative =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .negative hw.2.1 hendable.2.1 (.of_clean hnp)))
            (ihf hf .positive hw.2.2 hendable.2.2 (.of_clean hnf))
  | resLoanActivate hτ hd hs ih =>
      rename_i τ_p τ_c τ_f α β
      subst hτ
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hα : endLifetime (Γ.killSet Alpha) α = none := by simp [endLifetime, hd]
      rw [ho, hα]
      have hw := Value.WellFormed.resLoan_iff.mp hvalueWf
      simp only [Value.StrongEndable, if_pos hd] at hendable
      have heml := Value.EndLifetimes.mutLoan_normalize (α := β) hf
      have hwml : (Value.mutLoan β τ_f).WellFormed D Δ :=
        Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2
      have hn : NegClean _ polarity (Value.mutLoan β τ_f) := hneg.mono fun h =>
        (Value.hasDeadBorrow_resLoan_dead hd).mpr (Value.hasDeadBorrow_mutLoan.mp h)
      have hmlEndable : (Value.mutLoan β τ_f).StrongEndable D Δ (Γ.killSet Alpha) := by
        simpa only [Value.StrongEndable] using hendable.2.2
      have hpc := hw.1.endLifetimes hD hw.2.2.1 hp hc
      have hcf := (hw.1.symm.trans hw.2.1).endLifetimes hD hw.2.2.2.1 hc hf
      cases polarity with
      | positive =>
          have hemb : Value.EndLifetimes D (Γ.killSet Alpha)
              (.mutBorrow α τ_p τ_c) (.mutBorrow none ep ec) := by
            simpa only [hα] using Value.EndLifetimes.mutBorrow_normalize (α := α) hp hc
          have hfg := hendable.2.1.endLifetimesCtx hD (EndCtx.refl (Γ.killSet Alpha))
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩) hemb
          exact .transRule (.resLoanActivate rfl rfl .empty hcf hfg)
            (ih heml .positive hwml hmlEndable hn)
      | negative =>
          exact .transRule (ih heml .negative hwml hmlEndable hn)
            (.resLoanDeadRight rfl rfl .empty hpc hcf)
  | resBorrowActivate hτ hd hs ih =>
      rename_i τ_p τ_f α β
      subst hτ
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hα : endLifetime (Γ.killSet Alpha) α = none := by simp [endLifetime, hd]
      rw [ho, hα]
      have hw := Value.WellFormed.resBorrow_iff.mp hvalueWf
      have hemb := Value.EndLifetimes.mutBorrow_normalize (α := β) hf hp
      have hwmb : (Value.mutBorrow β τ_f τ_p).WellFormed D Δ :=
        Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
      simp only [Value.StrongEndable, if_pos hd] at hendable
      have hmbEndable : (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ (Γ.killSet Alpha) := by
        simpa only [Value.StrongEndable] using hendable.2
      have hn : NegClean _ polarity (Value.mutBorrow β τ_f τ_p) := hneg.mono fun h => by
        rcases Value.hasDeadBorrow_mutBorrow.mp h with h | h | h
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inl h)
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inr (.inr h))
        · exact Value.hasDeadBorrow_resBorrow.mpr (.inr (.inl h))
      cases polarity with
      | positive =>
          exact .transRule (.resBorrowActivate rfl rfl .empty)
            (ih hemb .positive hwmb hmbEndable hn)
      | negative =>
          exact .transRule (ih hemb .negative hwmb hmbEndable hn)
            (.resBorrowDeadRight rfl rfl .empty)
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
      rename_i τs ss
      subst hτ
      subst hτs
      have hn : ∀ i (hi : i < τs.length), NegClean (Γ.killSet Alpha) polarity τs[i] :=
        fun i hi => hneg.mono fun h => Value.hasDeadBorrow_tuple.mpr ⟨i, hi, h⟩
      simp only [Value.WellFormed.tuple_iff, Value.StrongEndable] at hvalueWf hendable
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hendable _ (List.getElem_mem (by omega))) (hn i (by omega)))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hendable _ (List.getElem_mem (by omega))) (hn i (by omega)))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_box.mpr h
      simp only [Value.WellFormed.box_iff, Value.StrongEndable] at hvalueWf hendable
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
      simp only [Value.StrongEndable, if_pos hdead] at hendable
      cases polarity with
      | positive => exact Value.endLifetimes_below_bot hD hendable hvalueWf hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | mutBorrowLive hτ hτs hclean hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.mutBorrow_iff] at hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      have hnα : ¬ LftDead (Γ.killSet Alpha) α := fun h =>
        hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inl h))
      have hnp : ¬ _ := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inr (.inl h)))
      have hnc : ¬ _ := fun h => hclean (Value.hasDeadBorrow_mutBorrow.mpr (.inr (.inr h)))
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime (Γ.killSet Alpha) α = α := by
        simp [endLifetime, hnα]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hendable.1 (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .positive hvalueWf.2.2 hendable.2 (.of_clean hnc)))
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hendable.1 (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .negative hvalueWf.2.2 hendable.2 (.of_clean hnc)))
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_pos hdead] at hendable
      cases polarity with
      | positive => exact Value.endLifetimes_below_bot hD hendable hvalueWf hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | shrBorrowLive hτ hτs hclean hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed.shrBorrow_iff] at hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      have hnα : ¬ LftDead (Γ.killSet Alpha) α := fun h =>
        hclean (Value.hasDeadBorrow_shrBorrow.mpr (.inl h))
      have hn : ¬ _ := fun h => hclean (Value.hasDeadBorrow_shrBorrow.mpr (.inr h))
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime (Γ.killSet Alpha) α = α := by
        simp [endLifetime, hnα]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hD hi hstrong .positive hvalueWf
            hendable (.of_clean hn))
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hD hi hstrong .negative hvalueWf
            hendable (.of_clean hn))
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_mutLoan.mpr h
      simp only [Value.WellFormed.mutLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime (Γ.killSet Alpha) α = none := by
        simp [endLifetime, hdead]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hendable hn)
  | mutLoanLive hτ hτs hlive hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_mutLoan.mpr h
      simp only [Value.WellFormed.mutLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime (Γ.killSet Alpha) α = α := by
        simp [endLifetime, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable hn)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_shrLoan.mpr h
      simp only [Value.WellFormed.shrLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime (Γ.killSet Alpha) α = none := by
        simp [endLifetime, hdead]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoanRight rfl rfl
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | shrLoanLive hτ hτs hlive hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => Value.hasDeadBorrow_shrLoan.mpr h
      simp only [Value.WellFormed.shrLoan_iff, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime (Γ.killSet Alpha) α = α := by
        simp [endLifetime, hlive.not_dead]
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
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_pos hdead] at hendable
      cases polarity with
      | positive => exact Value.endLifetimes_below_bot hD hendable hvalueWf hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
      subst hτ
      subst hτs
      simp only [Value.StrongEndable, if_neg hlive.not_dead, if_pos hdead] at hendable
      cases polarity with
      | positive => exact Value.endLifetimes_below_bot hD hendable.2 hvalueWf hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | adt hτ hτs hclean hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed.adt_iff] at hvalueWf
      obtain ⟨⟨T_d, hd, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf
      simp only [Value.StrongEndable, if_neg hclean] at hendable
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      rw [endLftArgs_of_clean hclean] at hout
      subst hout
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hn : ∀ (p : EndPol) j (hj : j < τs.length), NegClean (Γ.killSet Alpha) p τs[j] :=
        fun _ j hj => .of_clean (adtArg_clean hclean j hj)
      cases polarity with
      | positive =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hendable j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
      | negative =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hendable j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable j hj₀) (hn _ j hj₀))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihυ =>
      rename_i T n τs ss υs υss
      subst hτ
      subst hτs
      have hn : ∀ k (hk : k < υs.length), NegClean (Γ.killSet Alpha) polarity υs[k] := fun k hk =>
        hneg.mono fun h => Value.hasDeadBorrow_cons.mpr ⟨k, hk, h⟩
      have hfieldsWf := (Value.WellFormed.cons_iff.mp hvalueWf).2.2
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      simp only [Value.StrongEndable] at hendable
      cases polarity with
      | positive =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hendsτ j (by omega)).symm.trans (hstrongτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .positive
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn k (by omega)))
      | negative =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hstrongτ j (by omega)).symm.trans (hendsτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .negative
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable _ (List.getElem_mem (by omega))) (hn k (by omega)))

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
              Value.endLifetimes_strongEnd hD
                hhead.2 hstrongHead.2 .positive
                hΩwf.1 hendable.1 (fun h => nomatch h)⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)


end BorrowCheck.BC

end
