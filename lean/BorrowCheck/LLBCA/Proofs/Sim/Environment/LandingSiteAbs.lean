module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSite
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.LLBCA.Proofs.Typing.InvisibleBorrows
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx

/-!
# ABS′: the proof (F6″ WP-5)

`reports/bc3-design-f6b.md` §9.1 D4, as corrected in `reports/bc3-w2-r45.md`, with the Dead-Right
site of `reports/bc3-inv-g1p.md` option (e). The statement is `Value.landedOrSite`; its
conclusion `Value.LandedOrSite` and the descent kit are in `LandingSite.lean`.

The proof is a lexicographic induction on `(P.length, sizeOf τ)`. At each node the last rule of
the trans-free derivation `f.toBC ≤ τ` is read through `ABS.Step`, a copy of `BC.SubtypeTF`'s
rules indexed by their source and target, so that a case analysis at a given source keeps only
the rules that apply to it:
- the right rules (Subtype-MutableLoan-Right, -RightForget, Subtype-SharedLoan-Right,
  Subtype-ReservedLoan-Right, Subtype-ReservedBorrow-Right, Subtype-Bot) keep `f` and `P` and
  shrink `τ`, or stop at a site (RightForget at a live lifetime, the Dead-Right case at a live
  reservation);
- the rules of `f`'s own node pass to the child on `P`, along the matching walk step, or stop at
  a site (the activation at a live reservation);
- at the subject (`P = []`) the derivation cannot keep the subject's loan lifetime: `a` only
  outlives lifetimes the walked type avoids (`hup`), so a ⊥ or a site must absorb it.

Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace ABS

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- Proof-only: the last rule of a trans-free derivation (`BC.SubtypeTF`), indexed by its source
    and its target. Only the premises ABS′ uses are kept. -/
inductive Step (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → BC.Ty → BC.Ty → Prop where
  | refl {Α : BC.LftSet} {v : BC.Ty} : Step D Δ Γ Α v v
  | lit {Α : BC.LftSet} {l : BC.Literal.Val} {v₁ : BC.Ty} :
      Step D Δ Γ Α (.lit (.val l)) v₁
  | symbolic {Α : BC.LftSet} {s : SymbolicId} {τ : BC.Literal.Ty} {v₁ : BC.Ty} :
      Step D Δ Γ Α (.symbolic s τ) v₁
  | ifThenElse {Α : BC.LftSet} {s : SymbolicId} {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} :
      BC.SubtypeTF D Δ Γ Α τ₀ τ'₀ → BC.SubtypeTF D Δ Γ Α τ₁ τ'₁ →
      Step D Δ Γ Α (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)
  | mutBorrow {Α : BC.LftSet} {α' β' : Option BC.LftVar} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : BC.Ty} :
      α' = BC.LftVar.ofOpt α → BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c τ'_c →
      Step D Δ Γ Α (.mutBorrow α' τ_p τ_c) (.mutBorrow β' τ'_p τ'_c)
  | shrBorrow {Α : BC.LftSet} {α : Option BC.LftVar} {τ v₁ : BC.Ty} :
      Step D Δ Γ Α (.shrBorrow α τ) v₁
  | mutLoan {Α : BC.LftSet} {α' β' : Option BC.LftVar} {α β : Option Lifetime}
      {τ τ' : BC.Ty} :
      α' = BC.LftVar.ofOpt α → β' = BC.LftVar.ofOpt β → BC.LftLe Γ α β →
      BC.SubtypeTF D Δ Γ Α τ τ' → Step D Δ Γ Α (.mutLoan α' τ) (.mutLoan β' τ')
  | shrLoan {Α : BC.LftSet} {α' β' : Option BC.LftVar} {β : Option Lifetime}
      {τ τ' : BC.Ty} :
      β' = BC.LftVar.ofOpt β → BC.SubtypeTF D Δ Γ (insert β Α) τ τ' →
      Step D Δ Γ Α (.shrLoan α' τ) (.shrLoan β' τ')
  | resLoan {Α : BC.LftSet} {α₁ β₁ α₂ β₂ : Option BC.LftVar} {α β β' : Option Lifetime}
      {τ_p τ_c τ_f τ'_p τ'_c τ'_f : BC.Ty} :
      α₁ = BC.LftVar.ofOpt α → β₁ = BC.LftVar.ofOpt β → β₂ = BC.LftVar.ofOpt β' →
      BC.LftLe Γ β β' → BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c τ'_c →
      Step D Δ Γ Α (.resLoan α₁ τ_p τ_c β₁ τ_f) (.resLoan α₂ τ'_p τ'_c β₂ τ'_f)
  | resBorrow {Α : BC.LftSet} {α β : Option BC.LftVar} {τ_p τ_f v₁ : BC.Ty} :
      Step D Δ Γ Α (.resBorrow α τ_p β τ_f) v₁
  | resLoanLeft {Α : BC.LftSet} {α₁ β₁ : Option BC.LftVar} {α β : Option Lifetime}
      {τ_p τ_c τ_f e v₁ : BC.Ty} :
      α₁ = BC.LftVar.ofOpt α → β₁ = BC.LftVar.ofOpt β →
      BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c e →
      BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      BC.SubtypeTF D Δ Γ Α (.mutLoan (BC.LftVar.ofOpt β) τ_f) v₁ →
      Step D Δ Γ Α (.resLoan α₁ τ_p τ_c β₁ τ_f) v₁
  | resLoanRight {Α : BC.LftSet} {v : BC.Ty} {α₁ β₁ : Option BC.LftVar}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} :
      α₁ = BC.LftVar.ofOpt α → β₁ = BC.LftVar.ofOpt β →
      BC.LftDead Γ α → BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f →
      BC.SubtypeTF D Δ Γ Α v (.mutLoan (BC.LftVar.ofOpt β) τ_f) →
      BC.Ty.WellFormed D Δ τ_p → BC.Ty.WellFormed D Δ τ_c →
      Step D Δ Γ Α v (.resLoan α₁ τ_p τ_c β₁ τ_f)
  | resBorrowRight {Α : BC.LftSet} {v : BC.Ty} {α₁ β₁ : Option BC.LftVar}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty} :
      α₁ = BC.LftVar.ofOpt α → β₁ = BC.LftVar.ofOpt β →
      BC.SubtypeTF D Δ Γ Α v (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p) →
      BC.Ty.WellFormed D Δ τ_f →
      Step D Δ Γ Α v (.resBorrow α₁ τ_p β₁ τ_f)
  /-- Subtype-SharedLoan-Subsumed and Subtype-SharedLoan-Dead-Left. -/
  | shrLoanLeft {Α : BC.LftSet} {α : Option BC.LftVar} {τ τ' : BC.Ty} :
      BC.SubtypeTF D Δ Γ Α τ τ' → Step D Δ Γ Α (.shrLoan α τ) τ'
  | box {Α : BC.LftSet} {τ τ' : BC.Ty} :
      BC.SubtypeTF D Δ Γ Α τ τ' → Step D Δ Γ Α (.box τ) (.box τ')
  | tuple {Α : BC.LftSet} {τs τs' : List BC.Ty} (hlen : τs.length = τs'.length) :
      (∀ i (hi : i < τs.length), BC.SubtypeTF D Δ Γ Α τs[i] (τs'[i]'(hlen ▸ hi))) →
      Step D Δ Γ Α (.tuple τs) (.tuple τs')
  | bot {Α : BC.LftSet} {v τ_b : BC.Ty} : Step D Δ Γ Α v (.bot τ_b)
  | mutBorrowDeadRight {Α : BC.LftSet} {v : BC.Ty} {α : Option Lifetime} {τ_p τ_c : BC.Ty} :
      BC.LftDead Γ α → Step D Δ Γ Α v (.mutBorrow (BC.LftVar.ofOpt α) τ_p τ_c)
  | shrBorrowDeadRight {Α : BC.LftSet} {v : BC.Ty} {α : Option Lifetime} {τ : BC.Ty} :
      BC.LftDead Γ α → Step D Δ Γ Α v (.shrBorrow (BC.LftVar.ofOpt α) τ)
  | mutLoanDeadLeft {Α : BC.LftSet} {α' : Option BC.LftVar} {α : Option Lifetime}
      {τ τ' : BC.Ty} :
      α' = BC.LftVar.ofOpt α → BC.LftDead Γ α → BC.SubtypeTF D Δ Γ Α τ τ' →
      Step D Δ Γ Α (.mutLoan α' τ) τ'
  | mutLoanRightForget {Α : BC.LftSet} {v : BC.Ty} {α' : Option BC.LftVar}
      {α : Option Lifetime} {τ' : BC.Ty} :
      α' = BC.LftVar.ofOpt α → BC.SubtypeTF D Δ (Γ.killOpt α) Α v τ' →
      BC.Forgettable D Δ Γ Α true v → Step D Δ Γ Α v (.mutLoan α' τ')
  | mutLoanRight {Α : BC.LftSet} {v : BC.Ty} {α : Option BC.LftVar} {τ' : BC.Ty} :
      BC.SubtypeTF D Δ Γ Α v τ' → Step D Δ Γ Α v (.mutLoan α τ')
  | shrLoanRight {Α : BC.LftSet} {v : BC.Ty} {α' : Option BC.LftVar} {α : Option Lifetime}
      {τ' : BC.Ty} :
      α' = BC.LftVar.ofOpt α → BC.SubtypeTF D Δ Γ (insert α Α) v τ' →
      Step D Δ Γ Α v (.shrLoan α' τ')
  | adt {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {αv αv' : List (Option BC.LftVar)}
      {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Ty} :
      αv = αs.map BC.LftVar.ofOpt → αv' = αs'.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        BC.LftComp Γ (T_d.lftVariance i) αs[i] (αs'[i]'(hlenα ▸ hi))) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        BC.SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) →
      (∀ j (hj : j < τs.length), T_d.varIsCall j = true →
        BC.SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) →
      (∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ τs'[j]) →
      Step D Δ Γ Α (.adt T αv τs) (.adt T αv' τs')
  | cons {Α : BC.LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List BC.Ty}
      (hlenυ : υs.length = υs'.length) :
      (∀ k (hk : k < υs.length), BC.SubtypeTF D Δ Γ Α υs[k] (υs'[k]'(hlenυ ▸ hk))) →
      Step D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs')
  | consAdt {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {αv' : List (Option BC.LftVar)} {αs' : List (Option Lifetime)}
      {τs τs' υs τf : List BC.Ty} :
      αv' = αs'.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d → T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), BC.SubtypeTF D Δ Γ Α υs[k] (τf[k]'(hlenυ ▸ hk))) →
      Step D Δ Γ Α (.cons T n τs υs) (.adt T αv' τs')
  | adtStruct {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {αv : List (Option BC.LftVar)}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List BC.Ty} :
      αv = αs.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] → T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), BC.SubtypeTF D Δ Γ Α τf[k] (υs[k]'(hlenυ ▸ hk))) →
      Step D Δ Γ Α (.adt T αv τs) (.cons T 0 τs' υs)
  | adtStructAdt {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
      {αv αv' : List (Option BC.LftVar)} {αs αs' : List (Option Lifetime)}
      {τs τs' : List BC.Ty} :
      αv = αs.map BC.LftVar.ofOpt → αv' = αs'.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 → T_d.ctorExists 0 = [] →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        BC.SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk))) →
      Step D Δ Γ Α (.adt T αv τs) (.adt T αv' τs')
  | fnPtr {Α : BC.LftSet} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty}
      {τ v₁ : BC.Ty} : Step D Δ Γ Α (.fnPtr n C τs τ) v₁
  | consVariants {Α : BC.LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List BC.Ty}
      {V' : List (Option (List BC.Ty))} :
      BC.Variants.lookup V' n = some υs' → (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), BC.SubtypeTF D Δ Γ Α υs[k] (υs'[k]'(hlenυ ▸ hk))) →
      Step D Δ Γ Α (.cons T n τs υs) (.variants T τs' V')
  | adtVariants {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {αv : List (Option BC.LftVar)}
      {αs : List (Option Lifetime)} {τs τs' υs' : List BC.Ty} {V' : List (Option (List BC.Ty))} :
      αv = αs.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] → BC.Variants.lookup V' 0 = some υs' →
      (hlen : (T_d.fieldTypes 0 αs τs).length = υs'.length) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        BC.SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k] (υs'[k]'(hlen ▸ hk))) →
      Step D Δ Γ Α (.adt T αv τs) (.variants T τs' V')
  /-- Subtype-Variants: the fields of the variants present on both sides. -/
  | variants {Α : BC.LftSet} {T : String} {τs τs' : List BC.Ty}
      {V V' : List (Option (List BC.Ty))} :
      (∀ n, BC.Variants.lookup V n ≠ none → BC.Variants.lookup V' n ≠ none) →
      (∀ n υs υs', BC.Variants.lookup V n = some υs ∧ BC.Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', BC.Variants.lookup V n = some υs ∧ BC.Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), BC.SubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      Step D Δ Γ Α (.variants T τs V) (.variants T τs' V')
  /-- Subtype-Variants-Adt: the fields of each variant at its declared field types. -/
  | variantsAdt {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {τs τs' : List BC.Ty}
      {αs' : List (Option Lifetime)} {V : List (Option (List BC.Ty))} :
      D.HasTypeDecl T T_d →
      (∀ n υs, BC.Variants.lookup V n = some υs →
        υs.length = (T_d.fieldTypes n αs' τs').length) →
      (∀ n υs, BC.Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs').length),
          BC.SubtypeTF D Δ Γ Α υs[k] (T_d.fieldTypes n αs' τs')[k]) →
      Step D Δ Γ Α (.variants T τs V) (.adt T (αs'.map BC.LftVar.ofOpt) τs')
  /-- Subtype-Variants-Struct: a structure's set of variants below its constructor application. -/
  | variantsStruct {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {τs τs' υs' : List BC.Ty}
      {V : List (Option (List BC.Ty))} :
      D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      (∀ ws, BC.Variants.lookup V 0 = some ws → ws.length = υs'.length) →
      (∀ ws, BC.Variants.lookup V 0 = some ws →
        ∀ k (hk : k < ws.length) (hk' : k < υs'.length), BC.SubtypeTF D Δ Γ Α ws[k] υs'[k]) →
      Step D Δ Γ Α (.variants T τs V) (.cons T 0 τs' υs')
  /-- Subtype-Variants-Cons: a set of variants with at most the variant `n`. -/
  | variantsCons {Α : BC.LftSet} {T : String} {n : Nat} {τs τs' υs' : List BC.Ty}
      {V : List (Option (List BC.Ty))} :
      (∀ i, i ≠ n → BC.Variants.lookup V i = none) →
      (∀ ws, BC.Variants.lookup V n = some ws → ws.length = υs'.length) →
      (∀ ws, BC.Variants.lookup V n = some ws →
        ∀ k (hk : k < ws.length) (hk' : k < υs'.length), BC.SubtypeTF D Δ Γ Α ws[k] υs'[k]) →
      Step D Δ Γ Α (.variants T τs V) (.cons T n τs' υs')

/-- Every trans-free derivation ends with one of the rules of `ABS.Step`. -/
theorem Step.of_tf {Γ : BC.LftCtx} {Α : BC.LftSet} {v τ : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α v τ) : Step D Δ Γ Α v τ := by
  cases h with
  | refl h0 => subst h0; exact .refl
  | literalValue h0 => subst h0; exact .lit
  | symbolicElim h0 => subst h0; exact .symbolic
  | symbolicSubtype h0 => subst h0; exact .symbolic
  | ifThenElse h0 h1 i₀ i₁ => subst h0 h1; exact .ifThenElse i₀ i₁
  | symbolicLeft h0 => subst h0; exact .symbolic
  | mutBorrow h0 h1 _ _ hc _ => subst h0 h1; exact .mutBorrow (by simp) hc
  | shrBorrow h0 => subst h0; exact .shrBorrow
  | mutLoan h0 h1 hle hs => subst h0 h1; exact .mutLoan (by simp) (by simp) hle hs
  | shrLoan h0 h1 _ hs => subst h0 h1; exact .shrLoan (by simp) hs
  | resLoan h0 h1 _ hle _ hc _ _ =>
      subst h0 h1; exact .resLoan (by simp) (by simp) (by simp) hle hc
  | resBorrow h0 => subst h0; exact .resBorrow
  | @resLoanLeft _ _ _ _ α β _ _ _ _ h0 _ _ hs _ hfg hr _ =>
      subst h0; exact .resLoanLeft (α := α) (β := β) (by simp) (by simp) hs hfg (by simpa using hr)
  | resBorrowLeft h0 => subst h0; exact .resBorrow
  | @resLoanRight _ _ _ _ α β _ _ _ h0 hd c₁ c₂ hs w₁ w₂ =>
      subst h0
      exact .resLoanRight (α := α) (β := β) (by simp) (by simp) hd c₁ c₂ (by simpa using hs) w₁ w₂
  | @resBorrowRight _ _ _ _ α β _ _ h0 hs hw =>
      subst h0; exact .resBorrowRight (α := α) (β := β) (by simp) (by simp) (by simpa using hs) hw
  | shrLoanSubsumed h0 h1 _ _ hs => subst h0 h1; exact .shrLoanLeft hs
  | box h0 h1 hs => subst h0 h1; exact .box hs
  | tuple h0 h1 hlen hs => subst h0 h1; exact .tuple hlen hs
  | bot h0 h1 => subst h0 h1; exact .bot
  | mutBorrowDeadRight h1 hd _ _ _ =>
      subst h1; simpa only [BC.LftVar.monadLift_eq_ofOpt] using Step.mutBorrowDeadRight hd
  | shrBorrowDeadRight h1 hd _ _ =>
      subst h1; simpa only [BC.LftVar.monadLift_eq_ofOpt] using Step.shrBorrowDeadRight hd
  | mutLoanDeadLeft h0 h1 hd hs => subst h0 h1; exact .mutLoanDeadLeft (by simp) hd hs
  | shrLoanDeadLeft h0 h1 _ hs => subst h0 h1; exact .shrLoanLeft hs
  | mutLoanRightForget h0 h1 hs hf => subst h0 h1; exact .mutLoanRightForget (by simp) hs hf
  | mutLoanRight h0 h1 hs => subst h0 h1; exact .mutLoanRight hs
  | shrLoanRight h0 h1 hs => subst h0 h1; exact .shrLoanRight (by simp) hs
  | adt h0 h1 hd hlenα hα hlenτ hτ hcall hw' _ =>
      subst h0 h1; exact .adt rfl rfl hd hlenα hα hlenτ hτ hcall hw'
  | cons h0 h1 _ _ hlenυ hυ _ => subst h0 h1; exact .cons hlenυ hυ
  | consAdt _ h0 h1 hd _ _ _ _ _ _ hτf hlenυ hυ =>
      subst h0 h1; exact .consAdt rfl hd hτf hlenυ hυ
  | adtStruct _ h0 h1 hd _ hone hex _ _ hτf hlenυ hυ _ _ =>
      subst h0 h1; exact .adtStruct rfl hd hone hex hτf hlenυ hυ
  | adtStructAdt _ h0 h1 hd hone hex _ _ _ _ _ hf _ =>
      subst h0 h1; exact .adtStructAdt rfl rfl hd hone hex hf
  | fnPtr h0 => subst h0; exact .fnPtr
  | consVariants h0 h1 _ hυ hlenυ hs => subst h0 h1; exact .consVariants hυ hlenυ hs
  | adtVariants h0 h1 _ hT hone hex hυ hlen hs =>
      subst h0 h1; exact .adtVariants rfl hT hone hex hυ hlen hs
  | variants h0 h1 _ hpres hlen hs => subst h0 h1; exact .variants hpres hlen hs
  | variantsAdt h0 h1 _ hT _ hlen hs => subst h0 h1; exact .variantsAdt hT hlen hs
  | variantsStruct h0 h1 _ hT hone _ hlen hs => subst h0 h1; exact .variantsStruct hT hone hlen hs
  | variantsCons h0 h1 _ hnone hlen hs => subst h0 h1; exact .variantsCons hnone hlen hs

/-- A node read at a dead borrow type through a Dead-Right step
    (`Subtype-MutableBorrow-Dead-Right`, `Subtype-SharedBorrow-Dead-Right`) is a dead-borrow site
    at itself (`Value.LandedOrSite`'s fifth disjunct, `Value.LandedOrSite.of_deadBorrow`). -/
theorem _root_.BorrowCheck.LLBCA.Value.LandedOrSite.of_deadRight {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γh : BC.LftCtx} {f : Value} {τ : BC.Ty} {P : PathElems}
    (hτ : Value.DeadBorrowTy Γh τ) :
    Value.LandedOrSite D Δ Γh f τ P :=
  .of_deadBorrow hτ

/-! ### Lifetimes -/

/-- A live `a` only outlives live lifetimes: `a ≤ β` makes `β` some live `z` with `a ≤ z`. -/
theorem up_of_le {Γ : BC.LftCtx} {a : Lifetime} (hl : BC.LftLive Γ a) {β : Option Lifetime}
    (h : BC.LftLe Γ (some a) β) : ∃ z, β = some z ∧ BC.LftLe Γ (some a) (some z) := by
  obtain ⟨z, hz, hle, -⟩ := BC.LftLe.of_closed_live (H := fun x => BC.LftLe Γ (some a) (some x))
    (fun c hc hs => .trans hs (.assum hc)) h a rfl (.reflOld rfl) hl
  exact ⟨z, hz, hle⟩

/-- The lifetime `β` of a layer of the walked type is not above `a`. -/
theorem not_up {Γ : BC.LftCtx} {a : Lifetime} (hl : BC.LftLive Γ a) {L : Finset Lifetime}
    (hup : ∀ x ∈ L, ¬ BC.LftLe Γ (some a) (some x)) {β : Option Lifetime}
    (hβ : BC.LftVar.freeLifetimes (BC.LftVar.ofOpt β) ⊆ L) (h : BC.LftLe Γ (some a) β) :
    False := by
  obtain ⟨z, rfl, hz⟩ := up_of_le hl h
  exact hup z (hβ (by simp [BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?])) hz

/-- A dead `α` is not above the live `a`. -/
theorem not_dead_up {Γ : BC.LftCtx} {a : Lifetime} (hl : BC.LftLive Γ a) {α : Option Lifetime}
    (hd : BC.LftDead Γ α) (h : BC.LftLe Γ (some a) α) : False := by
  have := BC.LftDead.leDead hd h
  cases this with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn hl

theorem mem_foldl_lifetimes_of_acc {x : Lifetime} {τs : List BC.Ty} {acc : Finset Lifetime}
    (h : x ∈ acc) : x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => exact h
  | cons σ τs ih => exact ih (Finset.mem_union_left _ h)

theorem mem_foldl_lifetimes_of_mem {x : Lifetime} {τs : List BC.Ty} {τ : BC.Ty}
    (hτ : τ ∈ τs) (hx : x ∈ τ.lifetimes) {acc : Finset Lifetime} :
    x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => simp at hτ
  | cons σ τs ih =>
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact mem_foldl_lifetimes_of_acc (acc := acc ∪ τ.lifetimes) (Finset.mem_union_right _ hx)
      · exact ih hτ

theorem mem_tuple_lifetimes {x : Lifetime} {τs : List BC.Ty} {i : Nat} {τ : BC.Ty}
    (hτ : τs[i]? = some τ) (hx : x ∈ τ.lifetimes) : x ∈ (BC.Ty.tuple τs).lifetimes := by
  simp only [BC.Ty.lifetimes]
  exact mem_foldl_lifetimes_of_mem (List.mem_of_getElem? hτ) hx

theorem mem_cons_lifetimes {x : Lifetime} {T : String} {n : Nat} {τs υs : List BC.Ty}
    {k : Nat} {υ : BC.Ty} (hυ : υs[k]? = some υ) (hx : x ∈ υ.lifetimes) :
    x ∈ (BC.Ty.cons T n τs υs).lifetimes := by
  simp only [BC.Ty.lifetimes]
  exact mem_foldl_lifetimes_of_mem (List.mem_of_getElem? hυ) hx

theorem mem_variants_lifetimes {x : Lifetime} {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {n : Nat} {υs : List BC.Ty} {k : Nat} {υ : BC.Ty}
    (hn : BC.Variants.lookup V n = some υs) (hυ : υs[k]? = some υ) (hx : x ∈ υ.lifetimes) :
    x ∈ (BC.Ty.variants T τs V).lifetimes :=
  BC.Ty.mem_lifetimes_variants.mpr
    ⟨υs, BC.Variants.lookup_mem hn, υ, List.mem_of_getElem? hυ, hx⟩

/-- Without existential arguments, the field types are the four-argument ones. -/
theorem fieldTypesExists_nil_eq (T_d : BC.TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) : T_d.fieldTypesExists n αs τs [] = T_d.fieldTypes n αs τs :=
  BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0

/-- Without existential arguments, the field types are the four-argument ones. -/
theorem fieldTypesExists_nil_getElem? (T_d : BC.TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (k : Nat) :
    (T_d.fieldTypesExists n αs τs [])[k]? = (T_d.fieldTypes n αs τs)[k]? := by
  rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
    BC.TypeDecl.fieldTypesExists_replicate_none]

/-- The lifetimes of an instantiated field type come from the header or the existentials. -/
theorem mem_fieldTypes_lifetimes {x : Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {k : Nat}
    {τ : BC.Ty} (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) (hx : x ∈ τ.lifetimes) :
    x ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∨ some x ∈ γs := by
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] at hx
  rcases BC.Ty.mem_substDecl_lifetimes _ hx with hlft | ⟨v, hv, hvmem⟩
  · obtain ⟨o, ho, hoeq⟩ := List.mem_map.mp hlft
    have hox : o = some x := by
      cases o with
      | none => simp [BC.LftVar.ofOpt] at hoeq
      | some b => simpa [BC.LftVar.ofOpt] using hoeq
    subst hox
    rcases List.mem_append.mp ho with ho | ho
    · left
      simp only [BC.Ty.lifetimes]
      refine Finset.mem_union_left _ ?_
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨BC.LftVar.ofOpt (some x),
        List.mem_map_of_mem (BC.TypeDecl.mem_of_mem_mapIdx_getD ho),
        by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩
    · exact .inr ho
  · left
    simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_right _ (mem_foldl_lifetimes_of_mem hv hvmem)

end ABS

/-! ### The hypotheses of ABS′ -/

namespace ABS

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: the hypotheses of ABS′ for the subject `a` at `P` of `f`, typed `τ` at the index
    `Α` (`reports/bc3-design-f6b.md` §9.1 D4, `hshort` in its closure form):
    - `ty`: the trans-free typing of `f`;
    - `wf`: `f` is well formed, at some index;
    - `up`: no lifetime of `τ` is above `a`;
    - `anch`: every fold of `f` is unanchored (`AnchorsHidden`);
    - `hid`: no hidden lifetime of an unanchored fold of `f` is above `a` but `a` itself;
    - the folded spine, the subject, and the exclusions of R-ARL and Z0. -/
structure Hyp (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (a : Lifetime) (Α : BC.LftSet)
    (f : Value) (τ : BC.Ty) (P : PathElems) : Prop where
  ty : BC.SubtypeTF D Δ.toBC Γ Α f.toBC τ
  wf : ∃ (Αw : BC.LftSet) (ad : Bool), f.WellFormed D Δ Γ Αw ad
  up : ∀ x ∈ τ.lifetimes, ¬ BC.LftLe Γ (some a) (some x)
  anch : f.AnchorsHidden
  hid : ∀ (Q : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (φ : Bool),
    Read f Q (.adt T n false hd τs vs ηs none φ) → ∀ η ∈ ηs, BC.LftLe Γ (some a) (some η) → η = a
  spine : f.FoldedSpineAlong P
  hard : f.HardLoanAt P a
  narl : ¬ f.InArlArbContent P
  nz : ¬ f.InsideFoldedHidingAlong P a

/-- Proof-only: ABS′ at `(P, τ)`. -/
def Goal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (a : Lifetime) (P : PathElems)
    (τ : BC.Ty) : Prop :=
  ∀ (f : Value) (Α : BC.LftSet), Hyp D Δ Γ a Α f τ P → Value.LandedOrSite D Δ Γ f τ P

variable {Γ : BC.LftCtx} {a : Lifetime}

/-- The same node, at another type (the right rules). -/
theorem Hyp.retype {Α Α' : BC.LftSet} {f : Value} {τ τ' : BC.Ty} {P : PathElems}
    (h : Hyp D Δ Γ a Α f τ P) (ty : BC.SubtypeTF D Δ.toBC Γ Α' f.toBC τ')
    (hsub : ∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) : Hyp D Δ Γ a Α' f τ' P :=
  ⟨ty, h.wf, fun x hx => h.up x (hsub x hx), h.anch, h.hid, h.spine, h.hard, h.narl, h.nz⟩

theorem read_child {f w N : Value} {e : PathElem} {P : PathElems} (hc : f.childAt e = some w)
    (h : Read f (e :: P) N) : Read w P N := by
  obtain ⟨c, hc', hr⟩ := Read.cons_iff.mp h
  rw [hc] at hc'
  cases hc'
  exact hr

/-- A child on the path, at the type and index its derivation gives. -/
theorem Hyp.child {Α Α' : BC.LftSet} {f w : Value} {e : PathElem} {τ τ' : BC.Ty}
    {P : PathElems} (h : Hyp D Δ Γ a Α f τ (e :: P)) (hc : f.childAt e = some w)
    (ty : BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ')
    (wf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad)
    (up : ∀ x ∈ τ'.lifetimes, ¬ BC.LftLe Γ (some a) (some x)) (anch : w.AnchorsHidden)
    (spine : w.FoldedSpineAlong P) : Hyp D Δ Γ a Α' w τ' P := by
  have hrd : ∀ {Q : PathElems} {N : Value}, Read w Q N → Read f (e :: Q) N := fun hr =>
    Read.cons_iff.mpr ⟨w, hc, hr⟩
  refine ⟨ty, wf, up, anch, fun Q T n hd τs vs ηs φ hr => h.hid (e :: Q) T n hd τs vs ηs φ
    (hrd hr), spine, ?_, ?_, ?_⟩
  · rcases h.hard with hL | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩
    · unfold Value.LoanAt at hL
      rcases hL with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩
      · exact .inl (.inl ⟨vis, ℓ, α, τ_f, τs, read_child hc hr⟩)
      · exact .inl (.inr ⟨α, v, τ_f, τs, read_child hc hr⟩)
    · exact .inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, read_child hc hr, ha⟩
  · rintro ⟨Q₀, R, u, hP, hr, hu⟩
    exact h.narl ⟨e :: Q₀, R, u, by simp [hP], hrd hr, hu⟩
  · rintro ⟨Q, e', S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    exact h.nz ⟨e :: Q, e', S, T, n, αs, τs, υs, ηs, ζ, φ, by simp [hP], hrd hr, hη⟩

/-- A node read at the root. -/
theorem read_nil {f : Value} : Read f [] f := .base rfl rfl

/-! ### The right rules -/

/-- Subtype-MutableLoan-Right. -/
theorem mutLoanRight {Α : BC.LftSet} {f : Value} {α : Option BC.LftVar} {τ' src : BC.Ty}
    {P : PathElems} (ih : Goal D Δ Γ a P τ') (h : Hyp D Δ Γ a Α f (.mutLoan α τ') P)
    (hsrc : f.toBC = src) (hs : BC.SubtypeTF D Δ.toBC Γ Α src τ') :
    Value.LandedOrSite D Δ Γ f (.mutLoan α τ') P :=
  (ih f Α (h.retype (hsrc ▸ hs) fun x hx => by simp [BC.Ty.lifetimes, hx])).tyMutLoan

/-- Subtype-SharedLoan-Right. -/
theorem shrLoanRight {Α : BC.LftSet} {f : Value} {α' : Option BC.LftVar} {α : Option Lifetime}
    {τ' src : BC.Ty} {P : PathElems} (ih : Goal D Δ Γ a P τ')
    (h : Hyp D Δ Γ a Α f (.shrLoan α' τ') P) (hsrc : f.toBC = src)
    (hs : BC.SubtypeTF D Δ.toBC Γ (insert α Α) src τ') :
    Value.LandedOrSite D Δ Γ f (.shrLoan α' τ') P :=
  (ih f _ (h.retype (hsrc ▸ hs) fun x hx => by simp [BC.Ty.lifetimes, hx])).tyShrLoan

/-- Subtype-MutableLoan-RightForget: at a live lifetime the node itself is a site (2a); at an empty
    or dead one the rule is Subtype-MutableLoan-Right (`kill = Γ`). -/
theorem rightForget {Α : BC.LftSet} {f : Value} {α : Option Lifetime} {τ' src : BC.Ty}
    {P : PathElems} (ih : Goal D Δ Γ a P τ')
    (h : Hyp D Δ Γ a Α f (.mutLoan (BC.LftVar.ofOpt α) τ') P) (hsrc : f.toBC = src)
    (hs : BC.SubtypeTF D Δ.toBC (Γ.killOpt α) Α src τ')
    (hfg : BC.Forgettable D Δ.toBC Γ Α true src) :
    Value.LandedOrSite D Δ Γ f (.mutLoan (BC.LftVar.ofOpt α) τ') P := by
  subst hsrc
  by_cases hα : ∃ ρ, α = some ρ ∧ BC.LftLive Γ ρ
  · obtain ⟨ρ, rfl, hρ⟩ := hα
    exact .inr (.inl ⟨[], P, f, ρ, τ', _, Α, rfl, .nil, read_nil, hρ, hs.toSubtype, hfg,
      .refl rfl⟩)
  · have hd : BC.LftDead Γ α := by
      cases α with
      | none => exact (.emptyDead rfl)
      | some ρ => exact .dead rfl fun hρ => hα ⟨ρ, rfl, hρ⟩
    rw [BC.LftCtx.kill_eq_of_dead hd] at hs
    exact mutLoanRight ih h rfl hs

/-- Subtype-ReservedBorrow-Right. -/
theorem resBorrowRight {Α : BC.LftSet} {f : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {P : PathElems} (ih : Goal D Δ Γ a P (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p))
    (h : Hyp D Δ Γ a Α f (.resBorrow (BC.LftVar.ofOpt α) τ_p (BC.LftVar.ofOpt β) τ_f) P)
    {src : BC.Ty} (hsrc : f.toBC = src)
    (hs : BC.SubtypeTF D Δ.toBC Γ Α src (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p))
    (hw : BC.Ty.WellFormed D Δ.toBC τ_f) :
    Value.LandedOrSite D Δ Γ f (.resBorrow (BC.LftVar.ofOpt α) τ_p (BC.LftVar.ofOpt β) τ_f)
      P := by
  subst hsrc
  have h' := ih f Α (h.retype hs fun x hx => by
    simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
    tauto)
  have := Value.LandedOrSite.resBorrowRight (α := α) (β := β) hw (by simpa using h')
  simpa using this

/-- Subtype-ReservedLoan-Right when the inner derivation ends with Subtype-MutableLoan-Right: the
    walk takes the future type, or, at a node holding a live reservation (fix T), the node is the
    Dead-Right site (2c). -/
theorem resLoanRight_right {Α : BC.LftSet} {f : Value} {α β : Option Lifetime}
    {τ_p τ_c X : BC.Ty} {P : PathElems} (ih : Goal D Δ Γ a P X)
    (h : Hyp D Δ Γ a Α f (.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) X) P)
    (hdead : BC.LftDead Γ α) (hc₁ : BC.Compat D τ_p τ_c) (hc₂ : BC.Compat D τ_c X)
    (hwp : BC.Ty.WellFormed D Δ.toBC τ_p) (hwc : BC.Ty.WellFormed D Δ.toBC τ_c)
    {src : BC.Ty} (hsrc : f.toBC = src) (hs : BC.SubtypeTF D Δ.toBC Γ Α src X) :
    Value.LandedOrSite D Δ Γ f (.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) X)
      P := by
  subst hsrc
  by_cases hhl : f.HoldsLiveRes
  · exact .inr (.inr (.inr (.inl ⟨[], P, f, _, α, τ_p, τ_c, β, X, Α, rfl, .nil, read_nil, hhl,
      hdead, hc₁, hc₂, hwp, hwc, (BC.SubtypeTF.mutLoanRight (α := β) rfl (by simp) hs).toSubtype,
      .refl rfl⟩)))
  · exact (ih f Α (h.retype hs fun x hx => by simp [BC.Ty.lifetimes, hx])).tyResLoan hhl

/-- Subtype-ReservedLoan-Right when the inner derivation ends with
    Subtype-MutableLoan-RightForget: a site (2a) re-checked through the rule, or
    `resLoanRight_right`. -/
theorem resLoanRight_forget {Α : BC.LftSet} {f : Value} {α β : Option Lifetime}
    {τ_p τ_c X : BC.Ty} {P : PathElems} (ih : Goal D Δ Γ a P X)
    (h : Hyp D Δ Γ a Α f (.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) X) P)
    (hdead : BC.LftDead Γ α) (hc₁ : BC.Compat D τ_p τ_c)
    (hc₂ : BC.Compat D τ_c X) (hwp : BC.Ty.WellFormed D Δ.toBC τ_p)
    (hwc : BC.Ty.WellFormed D Δ.toBC τ_c)
    {src : BC.Ty} (hsrc : f.toBC = src) (hs : BC.SubtypeTF D Δ.toBC (Γ.killOpt β) Α src X)
    (hfg : BC.Forgettable D Δ.toBC Γ Α true src) :
    Value.LandedOrSite D Δ Γ f (.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) X)
      P := by
  subst hsrc
  by_cases hβ : ∃ ρ, β = some ρ ∧ BC.LftLive Γ ρ
  · obtain ⟨ρ, rfl, hρ⟩ := hβ
    exact .inr (.inl ⟨[], P, f, ρ, X, _, Α, rfl, .nil, read_nil, hρ, hs.toSubtype, hfg,
      .resLoanRight (α := α) (β := some ρ) (by simp) hdead hc₁ hc₂ (.refl (by simp)) hwp hwc⟩)
  · have hd : BC.LftDead Γ β := by
      cases β with
      | none => exact (.emptyDead rfl)
      | some ρ => exact .dead rfl fun hρ => hβ ⟨ρ, rfl, hρ⟩
    rw [BC.LftCtx.kill_eq_of_dead hd] at hs
    exact resLoanRight_right ih h hdead hc₁ hc₂ hwp hwc rfl hs

end ABS

/-! ### Sizes and BC images -/

namespace ABS

theorem sz_mutLoan (α : Option BC.LftVar) (τ : BC.Ty) :
    sizeOf τ < sizeOf (BC.Ty.mutLoan α τ) := by
  simp only [BC.Ty.mutLoan.sizeOf_spec]
  omega

theorem sz_shrLoan (α : Option BC.LftVar) (τ : BC.Ty) :
    sizeOf τ < sizeOf (BC.Ty.shrLoan α τ) := by
  simp only [BC.Ty.shrLoan.sizeOf_spec]
  omega

theorem sz_resLoan (α β : Option BC.LftVar) (τ_p τ_c X : BC.Ty) :
    sizeOf X < sizeOf (BC.Ty.resLoan α τ_p τ_c β X) := by
  simp only [BC.Ty.resLoan.sizeOf_spec]
  omega

theorem sz_resLoan_mutLoan (α β : Option BC.LftVar) (τ_p τ_c X : BC.Ty) :
    sizeOf (BC.Ty.mutLoan β X) < sizeOf (BC.Ty.resLoan α τ_p τ_c β X) := by
  have : 0 < sizeOf α := by
    cases α with
    | none => simp
    | some x => simp; omega
  simp only [BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec]
  omega

theorem sz_resBorrow (α β : Option BC.LftVar) (τ_p τ_f : BC.Ty) :
    sizeOf (BC.Ty.mutBorrow β τ_f τ_p) < sizeOf (BC.Ty.resBorrow α τ_p β τ_f) := by
  have : 0 < sizeOf α := by
    cases α with
    | none => simp
    | some x => simp; omega
  simp only [BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec]
  omega

theorem toBC_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty}
    {w : Value} :
    (Value.mutBorrow ℓ α₀ α τp0 τp w).toBC = .mutBorrow (BC.LftVar.ofOpt α) τp w.toBC := by
  simp [Value.toBC]

theorem toBC_mutLoan {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Ty} {τs : List BC.Ty} :
    (Value.mutLoan true ℓ α₀ α τ τs).toBC =
      .mutLoan (BC.LftVar.ofOpt (some α)) (latestFuture τ τs) := by
  simp [Value.toBC]

theorem toBC_adtF {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).toBC =
      .adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC, BC.Ty.adt.injEq, true_and, and_true]
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap]

theorem toBC_fml {α : Option Lifetime} {w : Value} :
    (Value.fakeMutLoan α w).toBC = .mutLoan (BC.LftVar.ofOpt α) w.toBC := by
  simp [Value.toBC]

theorem toBC_sl {ℓ : LoanId} {α : Option Lifetime} {w : Value} :
    (Value.shrLoan true ℓ α w).toBC = .shrLoan (BC.LftVar.ofOpt α) w.toBC := by
  simp [Value.toBC]

end ABS

/-! ### The nodes on the path -/

namespace ABS

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}

theorem toBC_rl {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty} :
    (Value.resLoan true ℓ α₀ α τp w vis β₀ β τf τs).toBC =
      .resLoan (BC.LftVar.ofOpt α) τp w.toBC (BC.LftVar.ofOpt β) (latestFuture τf τs) := by
  simp [Value.toBC]

/-- Subtype-ReservedLoan-Right pushed below a node: the inner derivation of a child, wrapped. -/
theorem wrapRL {Α : BC.LftSet} {v : BC.Ty} {α β : Option Lifetime} {τ_p τ_c X : BC.Ty}
    (hd : BC.LftDead Γ α) (c₁ : BC.Compat D τ_p τ_c) (c₂ : BC.Compat D τ_c X)
    (w₁ : BC.Ty.WellFormed D Δ.toBC τ_p) (w₂ : BC.Ty.WellFormed D Δ.toBC τ_c)
    (hi : BC.SubtypeTF D Δ.toBC Γ Α v (.mutLoan (BC.LftVar.ofOpt β) X)) :
    BC.SubtypeTF D Δ.toBC Γ Α v
      (.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) X) :=
  .resLoanRight (α := α) (β := β) (by simp) hd c₁ c₂ (by simpa using hi) w₁ w₂

/-- Subtype-MutableLoan-Right at an `ofOpt` lifetime. -/
theorem mlRight {Α : BC.LftSet} {v X : BC.Ty} {β : Option Lifetime}
    (h : BC.SubtypeTF D Δ.toBC Γ Α v X) :
    BC.SubtypeTF D Δ.toBC Γ Α v (.mutLoan (BC.LftVar.ofOpt β) X) :=
  .mutLoanRight (α := β) rfl (by simp) h

theorem free_sub_mutLoan {β : Option BC.LftVar} {τ : BC.Ty} :
    BC.LftVar.freeLifetimes β ⊆ (BC.Ty.mutLoan β τ).lifetimes := by
  intro x hx
  simp [BC.Ty.lifetimes, hx]

theorem free_sub_resLoan {α β : Option BC.LftVar} {τ_p τ_c X : BC.Ty} :
    BC.LftVar.freeLifetimes β ⊆ (BC.Ty.resLoan α τ_p τ_c β X).lifetimes := by
  intro x hx
  simp [BC.Ty.lifetimes, hx]

/-- A box on the path. -/
theorem box_case {Α : BC.LftSet} {w : Value} {τ : BC.Ty} {P : PathElems}
    (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.deref :: P) τ')
    (h : Hyp D Δ Γ a Α (.box w) τ (.deref :: P)) :
    Value.LandedOrSite D Δ Γ (.box w) τ (.deref :: P) := by
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child rfl hs h.wf (fun x hx => h.up x (hsub x hx)) h.anch
      h.spine)
  have hsrc : (Value.box w).toBC = .box w.toBC := by simp [Value.toBC]
  have hs : Step D Δ.toBC Γ Α (.box w.toBC) τ := Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl => exact (ch (Α' := Α) (.refl rfl) fun x hx => by simpa [BC.Ty.lifetimes] using hx).box
  | box hs' => exact (ch hs' fun x hx => by simpa [BC.Ty.lifetimes] using hx).box
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

end ABS

namespace ABS

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}

/-- A mutable borrow on the path. -/
theorem mutBorrow_case {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τp0 τp : BC.Ty} {w : Value} {τ : BC.Ty} {P : PathElems}
    (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.deref :: P) τ')
    (h : Hyp D Δ Γ a Α (.mutBorrow ℓ α₀ α τp0 τp w) τ (.deref :: P)) :
    Value.LandedOrSite D Δ Γ (.mutBorrow ℓ α₀ α τp0 τp w) τ (.deref :: P) := by
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hw⟩ := h.wf
    exact ⟨_, ad, hw.2.2.2.1⟩
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child rfl hs hwf (fun x hx => h.up x (hsub x hx)) h.anch h.spine)
  have hsrc := toBC_mutBorrow (ℓ := ℓ) (α₀ := α₀) (α := α) (τp0 := τp0) (τp := τp) (w := w)
  have hs : Step D Δ.toBC Γ Α (.mutBorrow (BC.LftVar.ofOpt α) τp w.toBC) τ :=
    Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      exact (ch (Α' := Α) (.refl rfl) fun x hx => by simp [BC.Ty.lifetimes, hx]).mutBorrow
  | mutBorrow _ hs' => exact (ch hs' fun x hx => by simp [BC.Ty.lifetimes, hx]).mutBorrow
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- A tuple field on the path. -/
theorem tuple_case {Α : BC.LftSet} {ws : List Value} {i : Nat} {τ : BC.Ty} {P : PathElems}
    (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.field i :: P) τ')
    (h : Hyp D Δ Γ a Α (.tuple ws) τ (.field i :: P)) :
    Value.LandedOrSite D Δ Γ (.tuple ws) τ (.field i :: P) := by
  obtain ⟨w, hw, hsp⟩ := h.spine
  obtain ⟨hi, hwi⟩ := List.getElem?_eq_some_iff.mp hw
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hwf⟩ := h.wf
    exact ⟨Αw, ad, hwi ▸ Values.WellFormed.get hwf i hi⟩
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child hw hs hwf (fun x hx => h.up x (hsub x hx))
      (hwi ▸ Values.AnchorsHidden.get h.anch i hi) hsp)
  have hsrc : (Value.tuple ws).toBC = .tuple (ws.map Value.toBC) := by simp [Value.toBC]
  have hτw : (ws.map Value.toBC)[i]? = some w.toBC := by simp [hw]
  have hs : Step D Δ.toBC Γ Α (.tuple (ws.map Value.toBC)) τ := Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl => exact .tuple hw hτw (ch (Α' := Α) (.refl rfl) fun x hx => mem_tuple_lifetimes hτw hx)
  | @tuple _ τs' hlen hs' =>
      have hi' : i < (ws.map Value.toBC).length := by simpa using hi
      have hd := hs' i hi'
      simp only [List.getElem_map, hwi] at hd
      have hτ' : τs'[i]? = some (τs'[i]'(hlen ▸ hi')) := List.getElem?_eq_getElem _
      exact .tuple hw hτ' (ch hd fun x hx => mem_tuple_lifetimes hτ' hx)
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- A conditional on the path, in the branch it holds. -/
theorem ite_case {Α : BC.LftSet} {s : SymbolicId} {b : Bool} {w : Value} {τi0 τ' : BC.Ty}
    {τ : BC.Ty} {P : PathElems} (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ σ, sizeOf σ < sizeOf τ → Goal D Δ Γ a (.ifThenElse :: P) σ)
    (h : Hyp D Δ Γ a Α (.ifThenElse s b w τi0 τ') τ (.ifThenElse :: P)) :
    Value.LandedOrSite D Δ Γ (.ifThenElse s b w τi0 τ') τ (.ifThenElse :: P) := by
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hw⟩ := h.wf
    exact ⟨_, ad, hw.1⟩
  have ch : ∀ {Α' : BC.LftSet} {σ : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC σ →
      (∀ x ∈ σ.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w σ P :=
    fun hs hsub => ihc _ w _ (h.child rfl hs hwf (fun x hx => h.up x (hsub x hx)) h.anch h.spine)
  cases b with
  | true =>
      have hsrc : (Value.ifThenElse s true w τi0 τ').toBC = .ifThenElse s w.toBC τ' := by
        simp [Value.toBC]
      have hs : Step D Δ.toBC Γ Α (.ifThenElse s w.toBC τ') τ := Step.of_tf (hsrc ▸ h.ty)
      cases hs with
      | refl =>
          exact .ite (ch (Α' := Α) (.refl rfl) fun x hx => by
            simp only [if_true] at hx
            simp [BC.Ty.lifetimes, hx])
      | ifThenElse i₀ _ =>
          exact .ite (ch i₀ fun x hx => by
            simp only [if_true] at hx
            simp [BC.Ty.lifetimes, hx])
      | bot => exact .of_bot
      | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
      | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
      | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
      | mutLoanRightForget hα hs' hfg =>
          subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
      | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
      | resBorrowRight hα hβ hs' hw =>
          subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
      | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
          subst hα hβ
          generalize hb : BC.LftVar.ofOpt _ = b at hi
          cases Step.of_tf hi with
          | mutLoanRight hi' =>
              subst hb
              exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
          | mutLoanRightForget hβ' hi' hfg =>
              subst hb
              cases BC.LftVar.ofOpt_inj.mp hβ'
              exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc
                hi' hfg
  | false =>
      have hsrc : (Value.ifThenElse s false w τi0 τ').toBC = .ifThenElse s τ' w.toBC := by
        simp [Value.toBC]
      have hs : Step D Δ.toBC Γ Α (.ifThenElse s τ' w.toBC) τ := Step.of_tf (hsrc ▸ h.ty)
      cases hs with
      | refl =>
          exact .ite (ch (Α' := Α) (.refl rfl) fun x hx => by
            simp only [Bool.false_eq_true, if_false] at hx
            simp [BC.Ty.lifetimes, hx])
      | ifThenElse _ i₁ =>
          exact .ite (ch i₁ fun x hx => by
            simp only [Bool.false_eq_true, if_false] at hx
            simp [BC.Ty.lifetimes, hx])
      | bot => exact .of_bot
      | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
      | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
      | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
      | mutLoanRightForget hα hs' hfg =>
          subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
      | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
      | resBorrowRight hα hβ hs' hw =>
          subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
      | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
          subst hα hβ
          generalize hb : BC.LftVar.ofOpt _ = b at hi
          cases Step.of_tf hi with
          | mutLoanRight hi' =>
              subst hb
              exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
          | mutLoanRightForget hβ' hi' hfg =>
              subst hb
              cases BC.LftVar.ofOpt_inj.mp hβ'
              exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc
                hi' hfg

/-- A fake mutable loan on the path (Subtype-MutableLoan-Right's trace). -/
theorem fml_case {Α : BC.LftSet} {α : Option Lifetime} {w : Value} {τ : BC.Ty}
    {P : PathElems} (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.loan :: P) τ')
    (h : Hyp D Δ Γ a Α (.fakeMutLoan α w) τ (.loan :: P)) :
    Value.LandedOrSite D Δ Γ (.fakeMutLoan α w) τ (.loan :: P) := by
  have hnl : ¬ (Value.fakeMutLoan α w).IsLiveRes := id
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child rfl hs h.wf (fun x hx => h.up x (hsub x hx)) h.anch
      h.spine)
  have hsrc := toBC_fml (α := α) (w := w)
  have hs : Step D Δ.toBC Γ Α (.mutLoan (BC.LftVar.ofOpt α) w.toBC) τ := Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      exact ((ch (Α' := Α) (.refl rfl) fun x hx => by
        simp [BC.Ty.lifetimes, hx]).vLoan rfl hnl).tyMutLoan
  | mutLoan _ _ _ hs' =>
      exact ((ch hs' fun x hx => by simp [BC.Ty.lifetimes, hx]).vLoan rfl hnl).tyMutLoan
  | mutLoanDeadLeft _ _ hs' => exact (ch hs' fun x hx => hx).vLoan rfl hnl
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | refl =>
          exact (ch (Α' := Α) (wrapRL hd c₁ c₂ w₁ w₂ (mlRight (.refl rfl)))
            fun x hx => hx).vLoan rfl hnl
      | mutLoan _ _ _ hi' =>
          exact (ch (wrapRL hd c₁ c₂ w₁ w₂ (mlRight hi')) fun x hx => hx).vLoan
            rfl hnl
      | mutLoanDeadLeft _ _ hi' =>
          subst hb
          exact (ch (wrapRL hd c₁ c₂ w₁ w₂ hi') fun x hx => hx).vLoan rfl hnl
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- A visible shared loan on the path. -/
theorem sl_case {Α : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {w : Value} {τ : BC.Ty}
    {P : PathElems} (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.loan :: P) τ')
    (h : Hyp D Δ Γ a Α (.shrLoan true ℓ α w) τ (.loan :: P)) :
    Value.LandedOrSite D Δ Γ (.shrLoan true ℓ α w) τ (.loan :: P) := by
  have hnl : ¬ (Value.shrLoan true ℓ α w).IsLiveRes := id
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hw⟩ := h.wf
    exact ⟨_, ad, hw.2⟩
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child rfl hs hwf (fun x hx => h.up x (hsub x hx)) h.anch h.spine)
  have hsrc := toBC_sl (ℓ := ℓ) (α := α) (w := w)
  have hs : Step D Δ.toBC Γ Α (.shrLoan (BC.LftVar.ofOpt α) w.toBC) τ := Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      exact ((ch (Α' := Α) (.refl rfl) fun x hx => by
        simp [BC.Ty.lifetimes, hx]).vLoan rfl hnl).tyShrLoan
  | shrLoan _ hs' =>
      exact ((ch hs' fun x hx => by simp [BC.Ty.lifetimes, hx]).vLoan rfl hnl).tyShrLoan
  | shrLoanLeft hs' => exact (ch hs' fun x hx => hx).vLoan rfl hnl
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | shrLoanLeft hi' =>
          subst hb
          exact (ch (wrapRL hd c₁ c₂ w₁ w₂ hi') fun x hx => hx).vLoan rfl hnl
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- A hidden shared loan on the path: BC does not see it. -/
theorem slHidden_case {Α : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    {τ : BC.Ty} {P : PathElems} (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (h : Hyp D Δ Γ a Α (.shrLoan false ℓ α w) τ (.loan :: P)) :
    Value.LandedOrSite D Δ Γ (.shrLoan false ℓ α w) τ (.loan :: P) := by
  have hsrc : (Value.shrLoan false ℓ α w).toBC = w.toBC := by simp [Value.toBC]
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hw⟩ := h.wf
    exact ⟨_, ad, hw.2⟩
  exact (ihc _ w _ (h.child rfl (hsrc ▸ h.ty) hwf h.up h.anch h.spine)).vLoan rfl id

end ABS

namespace ABS

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}

theorem toBC_vml {α₀ α : Lifetime} {v : Value} {τ : BC.Ty} {τs : List BC.Ty} :
    (Value.virtualMutLoan α₀ α v τ τs).toBC =
      .mutLoan (BC.LftVar.ofOpt (some α)) (latestFuture τ τs) := by
  simp [Value.toBC]

/-- **The subject is a mutable loan** (`ML`, `VML`) of current lifetime `α` above `a`: the
    derivation cannot keep the loan layer (its lifetime, or a longer one, would be named by `τ`,
    against `up`; Dead-Left would kill `a`), so a ⊥, a right rule or a site absorbs it. -/
theorem leaf_mutLoan (hl : BC.LftLive Γ a) {Α : BC.LftSet} {f : Value} {α : Lifetime}
    {Y τ : BC.Ty} (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a [] τ')
    (h : Hyp D Δ Γ a Α f τ []) (hsrc : f.toBC = .mutLoan (BC.LftVar.ofOpt (some α)) Y)
    (hle : BC.LftLe Γ (some a) (some α)) :
    Value.LandedOrSite D Δ Γ f τ [] := by
  have hs : Step D Δ.toBC Γ Α (.mutLoan (BC.LftVar.ofOpt (some α)) Y) τ :=
    Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl => exact (not_up hl h.up free_sub_mutLoan hle).elim
  | mutLoan hα hβ hle' _ =>
      cases BC.LftVar.ofOpt_inj.mp hα
      subst hβ
      exact (not_up hl h.up free_sub_mutLoan (.trans hle hle')).elim
  | mutLoanDeadLeft hα hd _ =>
      cases BC.LftVar.ofOpt_inj.mp hα
      exact (not_dead_up hl hd hle).elim
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | refl =>
          rw [BC.LftVar.ofOpt_inj] at hb
          subst hb
          exact (not_up hl h.up free_sub_resLoan hle).elim
      | mutLoan hα' hβ' hle' _ =>
          subst hα'
          cases BC.LftVar.ofOpt_inj.mp hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact (not_up hl h.up free_sub_resLoan (.trans hle hle')).elim
      | mutLoanDeadLeft hα' hd' _ =>
          subst hα'
          cases BC.LftVar.ofOpt_inj.mp hb
          exact (not_dead_up hl hd' hle).elim
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- **A live reservation** `RL(true)` at `P`: the subject itself (`P = []`, its future lifetime `β`
    above `a`), or a node whose content is on the path (`P = loan :: P'`). The activation is a site
    (2b); Subtype-ReservedLoan-Right at it is the Dead-Right case
    (`Value.LandedOrSite.liveRes_resLoanRight`). -/
theorem rl_case (hl : BC.LftLive Γ a) {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τp : BC.Ty} {w : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty} {τ : BC.Ty} {P : PathElems}
    (ihc : ∀ P', P = .loan :: P' → ∀ τ', Goal D Δ Γ a P' τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a P τ')
    (h : Hyp D Δ Γ a Α (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) τ P)
    (hP : P = [] ∨ ∃ P', P = .loan :: P') (hβ : P = [] → BC.LftLe Γ (some a) β) :
    Value.LandedOrSite D Δ Γ (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) τ P := by
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hw⟩ := h.wf
    exact ⟨_, ad, hw.2.2.2.1⟩
  have ch : ∀ P', P = .loan :: P' → ∀ {Α' : BC.LftSet} {τ' : BC.Ty},
      BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' → (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) →
      Value.LandedOrSite D Δ Γ w τ' P' := by
    intro P' hP' Α' τ' hs hsub
    subst hP'
    exact ihc _ rfl _ w _ (h.child rfl hs hwf (fun x hx => h.up x (hsub x hx)) h.anch h.spine)
  have hsrc := toBC_rl (ℓ := ℓ) (α₀ := α₀) (α := α) (τp := τp) (w := w) (vis := vis) (β₀ := β₀)
    (β := β) (τf := τf) (τs := τs)
  have hs : Step D Δ.toBC Γ Α
      (.resLoan (BC.LftVar.ofOpt α) τp w.toBC (BC.LftVar.ofOpt β) (latestFuture τf τs)) τ :=
    Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      rcases hP with rfl | ⟨P', rfl⟩
      · exact (not_up hl h.up free_sub_resLoan (hβ rfl)).elim
      · exact (ch P' rfl (Α' := Α) (.refl rfl) fun x hx => by
          simp [BC.Ty.lifetimes, hx]).resLoanCur
  | resLoan _ hβ₁ hβ₂ hle hs' =>
      cases BC.LftVar.ofOpt_inj.mp hβ₁
      subst hβ₂
      rcases hP with rfl | ⟨P', rfl⟩
      · exact (not_up hl h.up free_sub_resLoan (.trans (hβ rfl) hle)).elim
      · exact (ch P' rfl hs' fun x hx => by simp [BC.Ty.lifetimes, hx]).resLoanCur
  | resLoanLeft hα₁ hβ₁ hsub hfg hrest =>
      cases BC.LftVar.ofOpt_inj.mp hα₁
      cases BC.LftVar.ofOpt_inj.mp hβ₁
      exact .inr (.inr (.inl ⟨[], P, ℓ, α₀, α, τp, w, vis, β₀, β, τf, τs, _, _, Α, rfl, .nil,
        read_nil, hsub, hfg, by simpa using hrest⟩))
  | resLoanRight hα hβ' hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ'
      exact .liveRes_resLoanRight hd c₁ c₂ w₁ w₂ (hsrc ▸ hi)
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ' hs' hw =>
      subst hα hβ'; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw

end ABS

namespace ABS

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}

/-- Into a field of an ADT value at a set of variants (the field types of its constructor). -/
theorem landedOrSite_variants {T : String} {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {υs : List BC.Ty} {k : Nat} {w : Value} {υ : BC.Ty} {P : PathElems}
    (hn : BC.Variants.lookup V n = some υs) (hw : vs[k]? = some w) (hυ : υs[k]? = some υ)
    (h : Value.LandedOrSite D Δ Γ w υ P) :
    Value.LandedOrSite D Δ Γ (.adt T n c hd τs' vs ηs ζ φ) (.variants T τs V) (.field k :: P) :=
  h.descend (by simpa [Value.childAt] using hw) fun _ _ hs => .variants rfl hn hw hυ hs

/-- A field of a constructed ADT value (BC sees a constructor application) on the path. -/
theorem cons_case {Α : BC.LftSet} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} {τ : BC.Ty} {P : PathElems} (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.field k :: P) τ')
    (h : Hyp D Δ Γ a Α (.adt T n true hd τs vs ηs ζ φ) τ (.field k :: P)) :
    Value.LandedOrSite D Δ Γ (.adt T n true hd τs vs ηs ζ φ) τ (.field k :: P) := by
  obtain ⟨w, hw, hsp⟩ := h.spine
  obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hw
  have hwf : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad := by
    obtain ⟨Αw, ad, hwf⟩ := h.wf
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwf
    exact ⟨Αw, ad, hwk ▸ Values.WellFormed.get hvs k hk⟩
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child hw hs hwf (fun x hx => h.up x (hsub x hx))
      (hwk ▸ Values.AnchorsHidden.get h.anch.2 k hk) hsp)
  have hsrc : (Value.adt T n true hd τs vs ηs ζ φ).toBC = .cons T n τs (vs.map Value.toBC) := by
    simp [Value.toBC]
  have hυw : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hw]
  have hk' : k < (vs.map Value.toBC).length := by simpa using hk
  have hs : Step D Δ.toBC Γ Α (.cons T n τs (vs.map Value.toBC)) τ := Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      exact .cons hw hυw (ch (Α' := Α) (.refl rfl) fun x hx => mem_cons_lifetimes hυw hx)
  | @cons _ _ _ τs' _ υs' hlenυ hs' =>
      have hd := hs' k hk'
      simp only [List.getElem_map, hwk] at hd
      have hυ' : υs'[k]? = some (υs'[k]'(hlenυ ▸ hk')) := List.getElem?_eq_getElem _
      exact .cons hw hυ' (ch hd fun x hx => mem_cons_lifetimes hυ' hx)
  | @consAdt _ T_d _ αv' αs' _ τs' _ τf hαv hT hτf hlenυ hs' =>
      subst hαv hτf
      have hd := hs' k hk'
      simp only [List.getElem_map, hwk] at hd
      have hτk : (T_d.fieldTypesExists n αs' τs' [])[k]? =
          some ((T_d.fieldTypes n αs' τs')[k]'(hlenυ ▸ hk')) :=
        (fieldTypesExists_nil_getElem? T_d n αs' τs' k).trans (List.getElem?_eq_getElem _)
      exact .adt hT hw hτk (ch hd fun x hx =>
        (mem_fieldTypes_lifetimes (T := T) hτk hx).resolve_right (by simp))
  | consVariants hυ hlenυ hs' =>
      have hd := hs' k hk'
      simp only [List.getElem_map, hwk] at hd
      have hυ' := List.getElem?_eq_getElem (hlenυ ▸ hk')
      exact landedOrSite_variants hυ hw hυ' (ch hd fun x hx => mem_variants_lifetimes hυ hυ' hx)
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- **A field of a folded ADT value** on the path. The field is typed by its stored header
    (well-formedness, at the fold's anchor `ζ = none`), and the walk reads it at the header the
    derivation assigns: the stored field type is below the assigned one (Subtype-Adt by the
    declared variances, `BC.TypeDecl.fieldTypes_subtype`; Subtype-Adt-Struct and its folded
    round trip field by field). The assigned field type names no lifetime above `a`: its header
    is part of `τ`, and the fold's hidden lifetimes are not above `a` (`hid`, and `a` itself is
    excluded by Z0). -/
theorem folded_case (hD : D.WellFormed) {Α : BC.LftSet} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ : BC.Ty} {P : PathElems}
    (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.field k :: P) τ')
    (h : Hyp D Δ Γ a Α (.adt T n false hd τs vs ηs ζ φ) τ (.field k :: P)) :
    Value.LandedOrSite D Δ Γ (.adt T n false hd τs vs ηs ζ φ) τ (.field k :: P) := by
  obtain ⟨w, hw, hsp⟩ := h.spine
  obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hw
  obtain ⟨hζ, hanch⟩ := h.anch
  subst hζ
  obtain ⟨Αw, ad, hwf⟩ := h.wf
  obtain ⟨T_d, hT, hcons, -, hτs, hn, -, hc2, hlen, -, hty, hvs, hτwf⟩ := hwf
  rcases hd with _ | ⟨αs, θ⟩
  · exact absurd (hcons.mpr rfl) (by simp)
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hcont : BC.Subtype D Δ.toBC Γ Αw w.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    have := hty trivial k hk hk'
    rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at this
    simpa [HasType, hwk] using this
  have hwfw : w.WellFormed D Δ Γ Αw ad := hwk ▸ Values.WellFormed.get hvs k hk
  have hbw : BC.Ty.WellFormed D Δ.toBC w.toBC := (hwfw.weak hD).toBCWF
  have hanw : w.AnchorsHidden := hwk ▸ Values.AnchorsHidden.get hanch k hk
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.Subtype D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, ¬ BC.LftLe Γ (some a) (some x)) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hup => ihc _ w _ (h.child hw (BC.Subtype.toTransFree hD hbw hs) ⟨Αw, ad, hwfw⟩ hup
      hanw hsp)
  have hηup : ∀ x, some x ∈ ηs.map some → ¬ BC.LftLe Γ (some a) (some x) := by
    intro x hx hle
    simp only [List.mem_map, Option.some.injEq, exists_eq_right] at hx
    have hya := h.hid [] T n (some (αs, θ)) τs vs ηs φ read_nil x hx hle
    subst hya
    exact h.nz ⟨[], .field k, P, T, n, some (αs, θ), τs, vs, ηs, none, φ, rfl, read_nil, hx⟩
  have hsrc := toBC_adtF (T := T) (n := n) (αs := αs) (θ := θ) (τs := τs) (vs := vs) (ηs := ηs)
    (ζ := none) (φ := φ)
  have hs : Step D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs) τ := Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      have hτk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? =
          some (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := List.getElem?_eq_getElem hk'
      exact .adt hT hw hτk (ch hcont fun x hx hle =>
        (mem_fieldTypes_lifetimes (T := T) hτk hx).elim (fun hm => h.up x hm hle)
          (fun hm => hηup x hm hle))
  | @adt _ T_d₁ _ _ αs₁ αs' _ τs' hαv hαv' hT₁ hlenα hα hlenτ hτ hcall hw' =>
      subst hαv'
      have hαs : αs = αs₁ :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs
      cases hT.unique hT₁
      have hwτ' : ∀ v ∈ τs', BC.Ty.WellFormed D Δ.toBC v := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        exact hw' j hj
      have hshape : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
        refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
        simp only [List.getElem_map]
        exact (hτ j (by simpa using hj)).toSubtypeV.toShape
      have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
        ⟨hD, hτs.symm, hlenτ ▸ hτs.symm, fun v hv => (hτwf v hv).toL, fun v hv => (hwτ' v hv).toL,
          hshape, fun v hv => (hτwf v hv).closed, fun v hv => (hwτ' v hv).closed⟩
      have hfs := BC.TypeDecl.fieldTypesExists_subtype (Α := Αw) (γs := ηs.map some) (n := n)
        (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT) (hD.wfCall hT) hok
        hlenα hα hlenτ (fun j hj => by
          unfold BC.TypeDecl.adtMode
          split
          · exact hcall j hj ‹_›
          · exact (hτ j hj).toSubtypeV) hτwf hwτ'
      have hk'' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length := by
        simpa [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl] using hk'
      have hτk : (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]? =
          some (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] := List.getElem?_eq_getElem hk''
      exact .adt hT hw hτk (ch (hcont.trans (hfs k hk')) fun x hx hle =>
        (mem_fieldTypes_lifetimes (T := T) hτk hx).elim (fun hm => h.up x hm hle)
          (fun hm => hηup x hm hle))
  | @adtStruct _ T_d₁ _ αs₁ _ τs' υs τf hαv hT₁ hone hex hτf hlenυ hs' =>
      have hαs : αs = αs₁ :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hτf
      cases hT.unique hT₁
      obtain rfl : n = 0 := by omega
      have hη : ηs = [] := by
        have := (hc2 rfl).1
        rw [hex] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      subst hη
      simp only [List.map_nil, fieldTypesExists_nil_eq] at hcont hk'
      have hυk : υs[k]? = some (υs[k]'(hlenυ ▸ hk')) := List.getElem?_eq_getElem _
      exact .cons hw hυk (ch ((hcont.mono_alpha Finset.subset_union_right).trans
        ((hs' k hk').toSubtype.mono_alpha Finset.subset_union_left)) fun x hx hle =>
          h.up x (mem_cons_lifetimes hυk hx) hle)
  | @adtStructAdt _ T_d₁ _ _ αs₁ αs' _ τs' hαv hαv' hT₁ hone hex hf =>
      subst hαv'
      have hαs : αs = αs₁ :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs
      cases hT.unique hT₁
      obtain rfl : n = 0 := by omega
      have hη : ηs = [] := by
        have := (hc2 rfl).1
        rw [hex] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      subst hη
      simp only [List.map_nil, fieldTypesExists_nil_eq] at hcont hk'
      have hk'' : k < (T_d.fieldTypes 0 αs' τs').length := by
        simpa [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl] using hk'
      have hτk : (T_d.fieldTypesExists 0 αs' τs' [])[k]? = some (T_d.fieldTypes 0 αs' τs')[k] :=
        (fieldTypesExists_nil_getElem? T_d 0 αs' τs' k).trans (List.getElem?_eq_getElem hk'')
      exact .adt hT hw hτk (ch ((hcont.mono_alpha Finset.subset_union_right).trans
        ((hf k hk').toSubtype.mono_alpha Finset.subset_union_left)) fun x hx hle =>
          (mem_fieldTypes_lifetimes (T := T) hτk hx).elim (fun hm => h.up x hm hle)
            (fun hm => by simp at hm))
  | adtVariants hαv hT₁ hone hex hυ hlenυ hs' =>
      have hαs := List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs
      cases hT.unique hT₁
      obtain rfl : n = 0 := by omega
      have hη : ηs = [] := by
        have := (hc2 rfl).1
        rw [hex] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      subst hη
      simp only [List.map_nil, fieldTypesExists_nil_eq] at hcont hk'
      have hυk := List.getElem?_eq_getElem (hlenυ ▸ hk')
      exact landedOrSite_variants hυ hw hυk (ch ((hcont.mono_alpha Finset.subset_union_right).trans
        ((hs' k hk').toSubtype.mono_alpha Finset.subset_union_left)) fun x hx hle =>
          h.up x (mem_variants_lifetimes hυ hυk hx) hle)
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

/-- Into a field of a set-of-variants value, at the type of the field of its variant in a
    structural type. -/
theorem landedOrSite_vField {T : String} {n : Nat} {τs₀ : List BC.Ty} {vs : List Value}
    {V₀ : List (Option (List BC.Ty))} {τ : BC.Ty} {k : Nat} {w : Value} {υ : BC.Ty}
    {P : PathElems} (hw : vs[k]? = some w) (hυ : Value.VFieldTy D T n k τ υ)
    (h : Value.LandedOrSite D Δ Γ w υ P) :
    Value.LandedOrSite D Δ Γ (.variants T n τs₀ vs V₀) τ (.field k :: P) :=
  h.descend (by simpa [Value.childAt] using hw) fun _ _ hs => .vField rfl hw hυ hs

/-- A field of a set of variants (an LLBCα `Value.variants`) on the path. The structural rules
    (Subtype-Variants, -Variants-Adt, -Variants-Struct, -Variants-Cons) read the field at the type
    of the field of the actual variant `n` (present on the right: it is present on the left);
    the right rules shrink the type, and ⊥ and the Dead-Right types stop the walk. -/
theorem variants_case {Α : BC.LftSet} {T : String} {n : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {k : Nat} {τ : BC.Ty} {P : PathElems}
    (ihc : ∀ τ', Goal D Δ Γ a P τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a (.field k :: P) τ')
    (h : Hyp D Δ Γ a Α (.variants T n τs vs V) τ (.field k :: P)) :
    Value.LandedOrSite D Δ Γ (.variants T n τs vs V) τ (.field k :: P) := by
  obtain ⟨w, hw, hsp⟩ := h.spine
  obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hw
  obtain ⟨Αw, ad, hwf⟩ := h.wf
  obtain ⟨-, ⟨T_d, hT, hnT, hVwf, -⟩, hvs⟩ := hwf
  have hnV : n < V.length := by
    obtain ⟨-, ⟨T_d', hT', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
    cases hT.unique hT'
    rw [List.length_set] at hlenV
    omega
  have hwfw : ∃ (Αw : BC.LftSet) (ad : Bool), w.WellFormed D Δ Γ Αw ad :=
    ⟨Αw, ad, hwk ▸ Values.WellFormed.get hvs k hk⟩
  have ch : ∀ {Α' : BC.LftSet} {τ' : BC.Ty}, BC.SubtypeTF D Δ.toBC Γ Α' w.toBC τ' →
      (∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) → Value.LandedOrSite D Δ Γ w τ' P :=
    fun hs hsub => ihc _ w _ (h.child hw hs hwfw (fun x hx => h.up x (hsub x hx))
      (hwk ▸ Values.AnchorsHidden.get h.anch k hk) hsp)
  have hsrc : (Value.variants T n τs vs V).toBC =
      .variants T τs (V.set n (some (vs.map Value.toBC))) := by
    simp [Value.toBC]
  have hυw : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hw]
  have hk' : k < (vs.map Value.toBC).length := by simpa using hk
  have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
      some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
  have hs : Step D Δ.toBC Γ Α (.variants T τs (V.set n (some (vs.map Value.toBC)))) τ :=
    Step.of_tf (hsrc ▸ h.ty)
  cases hs with
  | refl =>
      exact landedOrSite_vField hw (.variants hlk hυw)
        (ch (Α' := Α) (.refl rfl) fun x hx => mem_variants_lifetimes hlk hυw hx)
  | variants hpres hlen hsub =>
      obtain ⟨υs', hυs'⟩ := Option.ne_none_iff_exists'.mp (hpres n (by simp [hlk]))
      have hk'' : k < υs'.length := hlen n _ _ ⟨hlk, hυs'⟩ ▸ hk'
      have hd := hsub n _ _ ⟨hlk, hυs'⟩ k hk' hk''
      simp only [List.getElem_map, hwk] at hd
      have hυ' := List.getElem?_eq_getElem hk''
      exact landedOrSite_vField hw (.variants hυs' hυ')
        (ch hd fun x hx => mem_variants_lifetimes hυs' hυ' hx)
  | @variantsAdt _ T_d₁ _ τs' αs' _ hT₁ hlen hsub =>
      have hk'' : k < (T_d₁.fieldTypes n αs' τs').length := hlen n _ hlk ▸ hk'
      have hd := hsub n _ hlk k hk' hk''
      simp only [List.getElem_map, hwk] at hd
      have hτk := List.getElem?_eq_getElem hk''
      exact landedOrSite_vField hw (.adt hT₁ hτk) (ch hd fun x hx =>
        (mem_fieldTypes_lifetimes (T := T)
          ((fieldTypesExists_nil_getElem? _ _ _ _ k).trans hτk) hx).resolve_right (by simp))
  | variantsStruct hT₁ hone hlen hsub =>
      cases hT.unique hT₁
      obtain rfl : n = 0 := by omega
      have hk'' := hlen _ hlk ▸ hk'
      have hd := hsub _ hlk k hk' hk''
      simp only [List.getElem_map, hwk] at hd
      have hυ' := List.getElem?_eq_getElem hk''
      exact landedOrSite_vField hw (.cons hυ') (ch hd fun x hx => mem_cons_lifetimes hυ' hx)
  | @variantsCons _ m _ _ _ _ hnone hlen hsub =>
      obtain rfl : n = m := Classical.byContradiction fun hne => by
        rw [hnone n hne] at hlk
        cases hlk
      have hk'' := hlen _ hlk ▸ hk'
      have hd := hsub _ hlk k hk' hk''
      simp only [List.getElem_map, hwk] at hd
      have hυ' := List.getElem?_eq_getElem hk''
      exact landedOrSite_vField hw (.cons hυ') (ch hd fun x hx => mem_cons_lifetimes hυ' hx)
  | bot => exact .of_bot
  | mutBorrowDeadRight hd => exact .of_deadRight (.inl ⟨_, _, _, hd, rfl⟩)
  | shrBorrowDeadRight hd => exact .of_deadRight (.inr ⟨_, _, hd, rfl⟩)
  | mutLoanRight hs' => exact mutLoanRight (ihτ _ (sz_mutLoan _ _)) h hsrc hs'
  | mutLoanRightForget hα hs' hfg =>
      subst hα; exact rightForget (ihτ _ (sz_mutLoan _ _)) h hsrc hs' hfg
  | shrLoanRight hα hs' => subst hα; exact shrLoanRight (ihτ _ (sz_shrLoan _ _)) h hsrc hs'
  | resBorrowRight hα hβ hs' hw =>
      subst hα hβ; exact resBorrowRight (ihτ _ (sz_resBorrow _ _ _ _)) h hsrc hs' hw
  | resLoanRight hα hβ hd c₁ c₂ hi w₁ w₂ =>
      subst hα hβ
      generalize hb : BC.LftVar.ofOpt _ = b at hi
      cases Step.of_tf hi with
      | mutLoanRight hi' =>
          subst hb
          exact resLoanRight_right (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
      | mutLoanRightForget hβ' hi' hfg =>
          subst hb
          cases BC.LftVar.ofOpt_inj.mp hβ'
          exact resLoanRight_forget (ihτ _ (sz_resLoan _ _ _ _ _)) h hd c₁ c₂ w₁ w₂ hsrc hi'
            hfg

end ABS

namespace ABS

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}

/-- **One step of ABS′**: the subject (`P = []`, a mutable loan or a live reservation) or the node
    on the path (`P = e :: P'`, which the folded spine restricts to the kinds above), given ABS′ on
    shorter paths and, on the same path, at smaller types. -/
theorem step (hD : D.WellFormed) (hl : BC.LftLive Γ a) {P : PathElems} {τ : BC.Ty}
    (ihP : ∀ P', P'.length < P.length → ∀ τ', Goal D Δ Γ a P' τ')
    (ihτ : ∀ τ', sizeOf τ' < sizeOf τ → Goal D Δ Γ a P τ') : Goal D Δ Γ a P τ := by
  intro f Α h
  cases P with
  | nil =>
      rcases h.hard with hL | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩
      · unfold Value.LoanAt at hL
        rcases hL with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩
        · cases Read.det read_nil hr
          obtain ⟨Αw, ad, hw⟩ := h.wf
          cases vis with
          | false => exact (not_dead_up hl (hw.2.1 rfl) hw.1).elim
          | true => exact leaf_mutLoan hl ihτ h toBC_mutLoan hw.1
        · cases Read.det read_nil hr
          obtain ⟨Αw, ad, hw⟩ := h.wf
          exact leaf_mutLoan hl ihτ h toBC_vml hw.2.1
      · cases Read.det read_nil hr
        obtain ⟨Αw, ad, hw⟩ := h.wf
        refine rl_case hl (fun P' hP => by cases hP) ihτ h (.inl rfl) fun _ => ?_
        rcases ha with rfl | rfl
        · exact .trans hw.2.2.1 hw.2.1
        · exact hw.2.1
  | cons e P' =>
      have ihc : ∀ τ', Goal D Δ Γ a P' τ' := ihP P' (by simp)
      cases f with
      | tuple ws =>
          cases e with
          | field i => exact tuple_case ihc ihτ h
          | _ => exact h.spine.elim
      | mutBorrow ℓ α₀ α τp0 τp w =>
          cases e with
          | deref => exact mutBorrow_case ihc ihτ h
          | _ => exact h.spine.elim
      | fakeMutLoan α w =>
          cases e with
          | loan => exact fml_case ihc ihτ h
          | _ => exact h.spine.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              cases vis with
              | true => exact sl_case ihc ihτ h
              | false => exact slHidden_case ihc h
          | _ => exact h.spine.elim
      | resLoan res ℓ α₀ α τp w vis β₀ β τf τs =>
          cases res with
          | false => exact absurd h.spine (by simp [Value.FoldedSpineAlong])
          | true =>
              cases e with
              | loan =>
                  exact rl_case hl (fun P'' hP => by cases hP; exact ihc) ihτ h (.inr ⟨P', rfl⟩)
                    (fun hP => by cases hP)
              | _ => exact h.spine.elim
      | activatedResLoan α τp τc β τf w =>
          cases e with
          | loan =>
              exact (h.narl ⟨[], P', _, rfl, read_nil, .inr ⟨α, τp, τc, β, τf, w, rfl⟩⟩).elim
          | _ => exact h.spine.elim
      | activatedResBorrow α τp β τf w =>
          cases e with
          | loan => exact (h.narl ⟨[], P', _, rfl, read_nil, .inl ⟨α, τp, β, τf, w, rfl⟩⟩).elim
          | _ => exact h.spine.elim
      | box w =>
          cases e with
          | deref => exact box_case ihc ihτ h
          | _ => exact h.spine.elim
      | adt T n c hd τs vs ηs ζ φ =>
          cases e with
          | field k =>
              cases c with
              | true => exact cons_case ihc ihτ h
              | false => exact folded_case hD ihc ihτ h
          | _ => exact h.spine.elim
      | variants T n τs vs V =>
          cases e with
          | field k => exact variants_case ihc ihτ h
          | _ => exact h.spine.elim
      | ifThenElse s b w τi0 τ' =>
          cases e with
          | ifThenElse => exact ite_case ihc ihτ h
          | _ => exact h.spine.elim
      | _ => exact absurd h.spine (by simp [Value.FoldedSpineAlong])

/-- ABS′ at every path and type, by induction on `(P.length, sizeOf τ)`. -/
theorem goal_all (hD : D.WellFormed) (hl : BC.LftLive Γ a) :
    ∀ (n : Nat) (P : PathElems), P.length = n → ∀ τ, Goal D Δ Γ a P τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
      intro P hP τ
      induction hm : sizeOf τ using Nat.strong_induction_on generalizing τ with
      | _ m ihm =>
          exact step hD hl (fun P' hlt τ' => ihn _ (hP ▸ hlt) P' rfl τ')
            (fun τ' hlt => ihm _ (hm ▸ hlt) τ' rfl)

end ABS

/-- **ABS′** (`reports/bc3-design-f6b.md` §9.1 D4, corrected in `reports/bc3-w2-r45.md`; the
    Dead-Right site of `reports/bc3-inv-g1p.md` option (e)). A hard loan of the subject `a` (a
    mutable loan, or a live reservation of initial or initial future lifetime `a`) at `P`, on a
    folded spine of `f`, outside ARL/ARB contents and folds hiding `a`, where `f` is typed `τ` by a
    trans-free derivation, is landed (a ⊥ reached by the landing walk) or lies below a realization
    site (RightForget, activation, Dead-Right), when:
    - `a` is live and no lifetime of `τ` is above it (`hup`, the closure form of `hshort`:
      `Value.landedOrSite_closed`);
    - every fold of `f` is unanchored (`hanch`), and no hidden lifetime of an unanchored fold of `f`
      is above `a` but `a` itself (`hhid`; a theorem of `hidden_wf`, `Env.HiddenWf.hhid`).

    The walk reads a folded field at the header the derivation assigns, whose field type names no
    lifetime above `a`. -/
theorem Value.landedOrSite {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γh : BC.LftCtx} {ΑK : BC.LftSet} {f : Value} {τ : BC.Ty} {P : PathElems} {a : Lifetime}
    (hty : BC.SubtypeTF D Δ.toBC Γh ΑK f.toBC τ) {Αw : BC.LftSet} {ad : Bool}
    (hwf : f.WellFormed D Δ Γh Αw ad) (hlive : BC.LftLive Γh a)
    (hup : ∀ x ∈ τ.lifetimes, ¬ BC.LftLe Γh (some a) (some x)) (hanch : f.AnchorsHidden)
    (hhid : ∀ (Q : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool),
      Read f Q (.adt T n false hd τs vs ηs none φ) → ∀ η ∈ ηs,
        BC.LftLe Γh (some a) (some η) → η = a)
    (hsp : f.FoldedSpineAlong P) (hL : f.HardLoanAt P a) (harl : ¬ f.InArlArbContent P)
    (hz : ¬ f.InsideFoldedHidingAlong P a) :
    Value.LandedOrSite D Δ Γh f τ P :=
  ABS.goal_all hD hlive _ P rfl τ f ΑK
    ⟨hty, ⟨Αw, ad, hwf⟩, hup, hanch, hhid, hsp, hL, harl, hz⟩

/-- **ABS′ with `hshort` in the design's constraint form** (`bc3-atk-f6b.md` C2): the lifetimes
    above `a` stay in a constraint-closed set `H` (e.g. the hidden lifetimes, E1), which `τ` meets
    at most at `a`, and `a ∉ τ`. -/
theorem Value.landedOrSite_closed {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γh : BC.LftCtx} {ΑK : BC.LftSet} {f : Value} {τ : BC.Ty} {P : PathElems} {a : Lifetime}
    (hty : BC.SubtypeTF D Δ.toBC Γh ΑK f.toBC τ) {Αw : BC.LftSet} {ad : Bool}
    (hwf : f.WellFormed D Δ Γh Αw ad) (hlive : BC.LftLive Γh a) {H : Lifetime → Prop}
    (hcl : ∀ c ∈ Γh.constraints, H c.shorter → H c.longer) (haH : H a)
    (hτH : ∀ x ∈ τ.lifetimes, H x → x = a) (ha : a ∉ τ.lifetimes) (hanch : f.AnchorsHidden)
    (hhid : ∀ (Q : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool),
      Read f Q (.adt T n false hd τs vs ηs none φ) → ∀ η ∈ ηs,
        BC.LftLe Γh (some a) (some η) → η = a)
    (hsp : f.FoldedSpineAlong P) (hL : f.HardLoanAt P a) (harl : ¬ f.InArlArbContent P)
    (hz : ¬ f.InsideFoldedHidingAlong P a) :
    Value.LandedOrSite D Δ Γh f τ P :=
  Value.landedOrSite hD hty hwf hlive
    (fun x hx hle => ha (hshort_of_closed hcl haH hlive hτH x hx hle ▸ hx)) hanch hhid hsp hL
    harl hz

/-! ### `hhid` from `hidden_wf` (`reports/bc3-inv-hhid.md`, kernel-checked `InvHH`) -/

/-- From a live `α`, `α ≤ η` is reflexive or ends in a constraint whose longer end is `η`. -/
theorem BC.LftLe.eq_or_constraint_longer {K : BC.LftCtx} {a b : Option Lifetime}
    (h : BC.LftLe K a b) : ∀ α η, a = some α → b = some η → BC.LftLive K α →
      α = η ∨ ∃ c ∈ K.constraints, c.longer = η := by
  induction h with
  | refl heq =>
      intro α η ha hb _
      subst heq
      rw [ha] at hb
      exact .inl (Option.some.inj hb)
  | assum hc =>
      intro α η ha hb _
      cases ha
      cases hb
      exact .inr ⟨_, hc, rfl⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro α η ha hb hl
      obtain ⟨β, hβ, hlβ⟩ := h₁.live_right α ha hl
      rcases ih₂ β η hβ hb hlβ with rfl | hc
      · exact ih₁ α β ha hβ hl
      · exact .inr hc
  | deadLe hd =>
      intro α η ha _ hl
      subst ha
      cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact (hn hl).elim

/-- **`hhid` of ABS′ holds in every `hidden_wf` state** (G4, `reports/bc3-inv-hhid.md`): a hidden
    lifetime of an unanchored fold is the longer end of no constraint of `Γ^Ω` (the constraints of
    `Γ` avoid hidden lifetimes; an anchor pair belongs to the unique, anchored, fold hiding it), so
    a live `a` is below it only if it is `a`. -/
theorem Env.HiddenWf.hhid {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {f : Value}
    (hf : ∀ g ∈ f.folds, g ∈ Ω.folds) {a : Lifetime} (hlive : BC.LftLive (Env.hctx Γ Ω) a) :
    ∀ (Q : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (φ : Bool),
      Read f Q (.adt T n false hd τs vs ηs none φ) → ∀ η ∈ ηs,
      BC.LftLe (Env.hctx Γ Ω) (some a) (some η) → η = a := by
  intro Q T n hd τs vs ηs φ hr η hη hle
  have hF : (ηs, (none : Option Lifetime)) ∈ Ω.folds :=
    hf _ (Read.folds_subset hr _ (by simp [Value.folds]))
  have hηh : η ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hF, hη⟩
  rcases BC.LftLe.eq_or_constraint_longer hle a η rfl rfl hlive with h | ⟨c, hc, hcl⟩
  · exact h.symm
  · exfalso
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨-, -, hll, -⟩
    · have hΓ : η ∈ Γ.lifetimes := by
        subst hcl
        exact Finset.mem_union_left _ (Γ.liveValid c hc).2
      have h0 := hhw.2.1
      have : η ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hηh, hΓ⟩
      rw [h0] at this
      simp at this
    · obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp ha
      subst hcl
      have he := Env.fold_unique hhw.1 hF hf' hη hη'
      simp at he
    · have hΓ : η ∈ Γ.lifetimes := by
        subst hcl
        exact Finset.mem_union_left _ hll
      have h0 := hhw.2.1
      have : η ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hηh, hΓ⟩
      rw [h0] at this
      simp at this

end BorrowCheck.LLBCA

end
