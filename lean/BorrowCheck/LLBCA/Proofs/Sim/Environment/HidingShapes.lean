module

public import BorrowCheck.BC.Proofs.SubtypingRec
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.MergeCompat

@[expose] public section

namespace BorrowCheck.LLBCA.HidingShapes

open BorrowCheck.BC

/-! # Hiding shapes of BC types and their stability under BC subtyping (round m61D)

Decision lemma for the LL-DR″ proposal (`reports/bc3-atk-lldr2.md`, item 6; report
`reports/bc3-wD-m61.md`). Purely about BC types: no LLBCα value occurs here.

`HidAt_m61D D Γ τ π`: the value-free walk of the type `τ` along the type path `π` reaches a
*hiding shape* at a prefix of `π`. The walk mirrors the landing walk `Value.StructAtD` (`lt = true`)
read on types only:
* the value-level steps that keep the type (`vLoan`, `vIte`) are transparent and do not appear in
  type paths;
* a type-level mutable-loan layer `mutLoan α τ` and the future of a reserved-loan type are passed
  **in the walk context `Γ.killOpt α`** (the type below a loan of `α` is the type after the end of
  `α`: Subtype-MutableLoan-RightForget compares it in `kill α`); shared-loan layers keep the
  context;
* `.res β` enters the content of a live reservation whose value-level future lifetime is `β`; the
  adt step reads the field types at the variant `n` and the existential instantiation `γs` carried
  by the path (the value's).

The shapes (the base constructors):
* `bot`: a type `⊥`;
* `deadMut`: a mutable-borrow type with a dead lifetime;
* `deadShr`: a shared-borrow type with a dead lifetime;
* `deadRes`: a reserved-borrow type with a dead future lifetime;
* at a live reservation of future lifetime `β`: `resGone` (any type, `β` dead in the walk
  context), `resAct` (a mutable-loan type of a lifetime `≥ β`), `resDead` (a reserved-loan type of
  dead reservation lifetime and future lifetime `≥ β`).

Results (all fully proved; premises: well-formed declarations and a well-formed source type; the
m61 hypothesis `AdtFieldsMono_m61D` is discharged in round m67D, see `adtFieldsMono_of_wf_m67D`):
* (C2) `hidAt_subtype_m61D`: a regular-mode (hence `fnptr`-mode) subtype step keeps a hiding shape
  at a prefix of every path, in every walk context weakening the derivation's context.
* (C1, subtyping part) `reflects_subtype_m61D`: a loan lifetime reflected along a path stays
  reflected or the path passes a hiding shape.

The walk context matters: with deadness read in the ambient context (LL-DR″ as stated) the set is
not closed, since Subtype-MutableLoan-RightForget compares below a new `mutLoan α` layer in
`kill α` and turns `&∅ mut (P | C)` into `&α mut (P | C)` with `α` live (crate RF,
`Tests/WD61RFScratch.lean`). -/

/-- A step of a type path. -/
inductive HStep_m61D where
  /-- Through a box, or into the current type of a (reserved) mutable borrow. -/
  | deref
  /-- Field `k` of a tuple, of the variant `n` of a constructor, or of a folded ADT at the variant
      `n` with existential lifetimes `γs`. -/
  | field (n : Nat) (γs : List (Option Lifetime)) (k : Nat)
  /-- Branch `b` of a conditional. -/
  | branch (b : Bool)
  /-- Into the content of a live reservation whose future lifetime is `β`. -/
  | res (β : Option Lifetime)

/-- The value-free walk of a BC type along a type path reaches a hiding shape at a prefix of the
    path, in the walk context `Γ`. -/
inductive HidAt_m61D (D : DeclCtx) : LftCtx → Ty → List HStep_m61D → Prop
  | bot {Γ : LftCtx} {A : Ty} {π : List HStep_m61D} : HidAt_m61D D Γ (.bot A) π
  | deadMut {Γ : LftCtx} {α : Option LftVar} {a : Option Lifetime} {τp τc : Ty}
      {π : List HStep_m61D} :
      α = LftVar.ofOpt a → LftDead Γ a → HidAt_m61D D Γ (.mutBorrow α τp τc) π
  | deadShr {Γ : LftCtx} {α : Option LftVar} {a : Option Lifetime} {τ : Ty}
      {π : List HStep_m61D} :
      α = LftVar.ofOpt a → LftDead Γ a → HidAt_m61D D Γ (.shrBorrow α τ) π
  | deadRes {Γ : LftCtx} {α β : Option LftVar} {b : Option Lifetime} {τc τf : Ty}
      {π : List HStep_m61D} :
      β = LftVar.ofOpt b → LftDead Γ b → HidAt_m61D D Γ (.resBorrow α τc β τf) π
  | resGone {Γ : LftCtx} {τ : Ty} {β : Option Lifetime} {π : List HStep_m61D} :
      LftDead Γ β → HidAt_m61D D Γ τ (.res β :: π)
  | resAct {Γ : LftCtx} {γ : Option LftVar} {c β : Option Lifetime} {τf : Ty}
      {π : List HStep_m61D} :
      γ = LftVar.ofOpt c → LftLe Γ β c → HidAt_m61D D Γ (.mutLoan γ τf) (.res β :: π)
  | resDead {Γ : LftCtx} {α γ : Option LftVar} {a c β : Option Lifetime} {τp τc τf : Ty}
      {π : List HStep_m61D} :
      α = LftVar.ofOpt a → LftDead Γ a → γ = LftVar.ofOpt c → LftLe Γ β c →
      HidAt_m61D D Γ (.resLoan α τp τc γ τf) (.res β :: π)
  | resCur {Γ : LftCtx} {α γ : Option LftVar} {c β : Option Lifetime} {τp τc τf : Ty}
      {π : List HStep_m61D} :
      γ = LftVar.ofOpt c → LftLe Γ β c → HidAt_m61D D Γ τc π →
      HidAt_m61D D Γ (.resLoan α τp τc γ τf) (.res β :: π)
  | box {Γ : LftCtx} {τ : Ty} {π : List HStep_m61D} :
      HidAt_m61D D Γ τ π → HidAt_m61D D Γ (.box τ) (.deref :: π)
  | mutBorrow {Γ : LftCtx} {α : Option LftVar} {τp τc : Ty} {π : List HStep_m61D} :
      HidAt_m61D D Γ τc π → HidAt_m61D D Γ (.mutBorrow α τp τc) (.deref :: π)
  | resBorrow {Γ : LftCtx} {α β : Option LftVar} {τc τf : Ty} {π : List HStep_m61D} :
      HidAt_m61D D Γ τc π → HidAt_m61D D Γ (.resBorrow α τc β τf) (.deref :: π)
  | tuple {Γ : LftCtx} {τs : List Ty} {n : Nat} {γs : List (Option Lifetime)} {k : Nat}
      {τ : Ty} {π : List HStep_m61D} :
      τs[k]? = some τ → HidAt_m61D D Γ τ π →
      HidAt_m61D D Γ (.tuple τs) (.field n γs k :: π)
  | cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Ty} {γs : List (Option Lifetime)}
      {k : Nat} {υ : Ty} {π : List HStep_m61D} :
      υs[k]? = some υ → HidAt_m61D D Γ υ π →
      HidAt_m61D D Γ (.cons T n τs υs) (.field n γs k :: π)
  /-- Field `k` of the variant `n` of a set of variants. -/
  | variants {Γ : LftCtx} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {γs : List (Option Lifetime)} {k : Nat} {υs : List Ty} {υ : Ty} {π : List HStep_m61D} :
      Variants.lookup V n = some υs → υs[k]? = some υ → HidAt_m61D D Γ υ π →
      HidAt_m61D D Γ (.variants T τs V) (.field n γs k :: π)
  | adt {Γ : LftCtx} {T : String} {T_d : TypeDecl} {αvs : List (Option LftVar)}
      {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat} {γs : List (Option Lifetime)}
      {k : Nat} {τ : Ty} {π : List HStep_m61D} :
      αvs = αs.map LftVar.ofOpt → D.HasTypeDecl T T_d →
      (T_d.fieldTypesExists n αs τs γs)[k]? = some τ → HidAt_m61D D Γ τ π →
      HidAt_m61D D Γ (.adt T αvs τs) (.field n γs k :: π)
  | ite {Γ : LftCtx} {s : SymbolicId} {b : Bool} {τ₀ τ₁ : Ty} {π : List HStep_m61D} :
      HidAt_m61D D Γ (if b then τ₀ else τ₁) π →
      HidAt_m61D D Γ (.ifThenElse s τ₀ τ₁) (.branch b :: π)
  | mutLoanL {Γ : LftCtx} {α : Option LftVar} {a : Option Lifetime} {τ : Ty}
      {π : List HStep_m61D} :
      α = LftVar.ofOpt a → HidAt_m61D D (Γ.killOpt a) τ π → HidAt_m61D D Γ (.mutLoan α τ) π
  | shrLoanL {Γ : LftCtx} {α : Option LftVar} {τ : Ty} {π : List HStep_m61D} :
      HidAt_m61D D Γ τ π → HidAt_m61D D Γ (.shrLoan α τ) π
  | resLoanF {Γ : LftCtx} {α β : Option LftVar} {b : Option Lifetime} {τp τc τf : Ty}
      {π : List HStep_m61D} :
      β = LftVar.ofOpt b → HidAt_m61D D (Γ.killOpt b) τf π →
      HidAt_m61D D Γ (.resLoan α τp τc β τf) π

/-- The walk is monotone in its context: a weakening (`Ctx.Le`: constraints kept, dead stays
    dead) keeps every hiding shape. -/
theorem HidAt_m61D.mono {D : DeclCtx} {Γ Γ' : LftCtx} {τ : Ty} {π : List HStep_m61D}
    (h : HidAt_m61D D Γ τ π) (hΓ : Ctx.Le Γ Γ') : HidAt_m61D D Γ' τ π := by
  induction h generalizing Γ' with
  | bot => exact .bot
  | deadMut he hd => exact .deadMut he (hΓ.lftDead hd)
  | deadShr he hd => exact .deadShr he (hΓ.lftDead hd)
  | deadRes he hd => exact .deadRes he (hΓ.lftDead hd)
  | resGone hd => exact .resGone (hΓ.lftDead hd)
  | resAct he hle => exact .resAct he (hΓ.lftLe hle)
  | resDead he hd he' hle => exact .resDead he (hΓ.lftDead hd) he' (hΓ.lftLe hle)
  | resCur he hle _ ih => exact .resCur he (hΓ.lftLe hle) (ih hΓ)
  | box _ ih => exact .box (ih hΓ)
  | mutBorrow _ ih => exact .mutBorrow (ih hΓ)
  | resBorrow _ ih => exact .resBorrow (ih hΓ)
  | tuple hk _ ih => exact .tuple hk (ih hΓ)
  | cons hk _ ih => exact .cons hk (ih hΓ)
  | variants hn hk _ ih => exact .variants hn hk (ih hΓ)
  | adt he hT hk _ ih => exact .adt he hT hk (ih hΓ)
  | ite _ ih => exact .ite (ih hΓ)
  | mutLoanL he _ ih => exact .mutLoanL he (ih (hΓ.kill _))
  | shrLoanL _ ih => exact .shrLoanL (ih hΓ)
  | resLoanF he _ ih => exact .resLoanF he (ih (hΓ.kill _))

/-- The lifetime of a rule's type, read back. -/
theorem ofOpt_eq_m61D {a b : Option Lifetime}
    (h : (a >>= fun x => pure (LftVar.free x)) = LftVar.ofOpt b) : a = b := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
  exact h

/-- A function-pointer type is not a hiding shape, except at a live reservation whose future
    lifetime is dead (`resGone`), which holds at any type. -/
theorem HidAt_m61D.of_replaceDead {D : DeclCtx} {Γ Γw : LftCtx} {γ : Lifetime} {τ τ'' : Ty}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo : Ty} {π : List HStep_m61D}
    (hrd : Ty.replaceDead Γ γ τ = .fnPtr n C τs τo) (h : HidAt_m61D D Γw τ π) :
    HidAt_m61D D Γw τ'' π := by
  cases h with
  | resGone hd => exact .resGone hd
  | bot => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | deadMut => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | deadShr => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | deadRes => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resAct => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resDead => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resCur => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | box => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | mutBorrow => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resBorrow => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | tuple => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | cons => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | variants => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | adt => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | ite => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | mutLoanL => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | shrLoanL => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resLoanF => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd

/-! ## Subtype-Adt on fields, at well-formed instances (round m67D)

The m61 hypothesis `AdtFieldsMono_m61D` (field monotonicity of Subtype-Adt for all arguments) is
discharged: the inductions below carry the well-formedness of the source type (at a
Subtype-Trans middle by `SubtypeM.wf_fwd`), and at a Subtype-Adt step the target instance is well
formed by `SubtypeM.wf_fwd` on the step itself; then `TypeDecl.fieldTypesExists_subtype` applies
(`adtFieldsMono_wf_m65D`, `adtFieldsMono_of_wf_m67D`). -/

/-- **Subtype-Adt on fields at well-formed instances** (round m65D): the conclusion of the former
    hypothesis `AdtFieldsMono_m61D` from `D.WellFormed`, a well-formed source instance and
    well-formed target arguments. This is `TypeDecl.fieldTypesExists_subtype` with its premises
    taken from `D.WellFormed` and the well-formedness of the two instances. -/
theorem adtFieldsMono_wf_m65D {D : DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Ty} {n : Nat} {γs : List (Option Lifetime)} {k : Nat} {τ : Ty}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hwf' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ)
    (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    ∃ τ', (T_d.fieldTypesExists n αs' τs' γs)[k]? = some τ' ∧ BC.Subtype D Δ Γ ∅ τ τ' := by
  obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hwf
  cases hd.unique hdw
  have hargs' : ∀ v ∈ τs', v.WellFormed D Δ := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact hwf' j hj
  have hok₀ : SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
      fun v hv => (hargs' v hv).toL,
      List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
        simp only [List.getElem_map]
        exact (hτ j (by simpa using hj)).toShape,
      fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hsub := TypeDecl.fieldTypesExists_subtype (Α := ∅) (n := n) (γs := γs)
    (hD.consistent hd) (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hok₀
    hlenα hα hlenτ hτ hargs hargs' k hk'
  exact ⟨_, List.getElem?_eq_getElem _, hsub⟩

/-- **Subtype-Adt on fields from a well-formed source instance** (round m67D): the target
    arguments are well formed by `SubtypeM.wf_fwd` on the Subtype-Adt step itself. -/
theorem adtFieldsMono_of_wf_m67D {D : DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Ty} {n : Nat} {γs : List (Option Lifetime)} {k : Nat} {τ : Ty}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    ∃ τ', (T_d.fieldTypesExists n αs' τs' γs)[k]? = some τ' ∧ BC.Subtype D Δ Γ ∅ τ τ' := by
  have hw' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormed D Δ :=
    SubtypeM.wf_fwd (SubtypeM.adt (Α := ∅) (m := .regular) rfl rfl hd hlenα hlenτ hα hτ) hD hwf
  obtain ⟨-, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hw'
  exact adtFieldsMono_wf_m65D hD hd hwf (fun j hj => hargs' _ (List.getElem_mem hj)) hlenα
    hlenτ hα hτ hk

/-- The instantiated field types of a well-formed ADT instance are well formed. -/
theorem fieldTypesExists_wf_m67D {D : DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat}
    {γs : List (Option Lifetime)} {k : Nat} {τ : Ty} (hd : D.HasTypeDecl T T_d)
    (hwf : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) : τ.WellFormed D Δ := by
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact TypeDecl.fieldTypesExists_wellFormed hD hd hwf k hk'

/-- The statement of (C2) at a fixed type path. -/
def Stable_m61D (D : DeclCtx) (Δ : BC.TyVarCtx) (π : List HStep_m61D) : Prop :=
  ∀ (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty), BC.Subtype D Δ Γ Α τ τ' → τ.WellFormed D Δ →
    ∀ (Γw : LftCtx), Ctx.Le Γ Γw → HidAt_m61D D Γw τ π → HidAt_m61D D Γw τ' π

/-- A one-constructor declaration has no field at another variant. -/
theorem fieldTypesExists_getElem?_of_one_m61D {T_d : TypeDecl} (h1 : T_d.constructors.length = 1)
    {n : Nat} {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)} {k : Nat}
    {τ : Ty} (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) : n = 0 := by
  by_contra hn
  have hc : T_d.ctor n = ⟨none, [], []⟩ := by
    simp only [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Option.getD_none]
  have hnil : T_d.fieldTypesExists n αs τs γs = [] := by
    simp [TypeDecl.fieldTypesExists, hc, Constructor.types]
  rw [hnil] at hk
  cases hk

/-- (C2) at the paths no longer than `L`, given it at the strictly shorter paths: induction on the
    regular-mode derivation. -/
theorem stable_step_m61D {D : DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed) (L : Nat)
    (hOH : ∀ π : List HStep_m61D, π.length < L → Stable_m61D D Δ π)
    {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : BC.Subtype D Δ Γ Α τ τ') :
    ∀ {Γw : LftCtx}, Ctx.Le Γ Γw → ∀ {π : List HStep_m61D}, π.length ≤ L →
      HidAt_m61D D Γw τ π → τ.WellFormed D Δ → HidAt_m61D D Γw τ' π := by
  refine BC.Subtype.recSub
    (motive_1 := fun Γ _ τ τ' _ =>
      ∀ {Γw : LftCtx}, Ctx.Le Γ Γw → ∀ {π : List HStep_m61D}, π.length ≤ L →
        HidAt_m61D D Γw τ π → τ.WellFormed D Δ → HidAt_m61D D Γw τ' π)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h
  case refl =>
      intros
      rename_i he _ _ _ _ hh _
      subst he
      exact hh
  case transRule =>
      intros
      rename_i h₀ _ ih₀ ih₁ _ hw _ hlen hh hwT
      exact ih₁ hw hlen (ih₀ hw hlen hh hwT) (SubtypeM.wf_fwd h₀ hD hwT)
  case literalValue =>
      intros
      rename_i he₀ _ _ _ _ _ hh _
      subst he₀
      cases hh with
      | resGone hd => exact .resGone hd
  case mutBorrow =>
      intros
      rename_i he₀ he₁ hge _ _ _ ihc _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | deadMut he hd =>
          cases ofOpt_eq_m61D he
          exact .deadMut (LftVar.monadLift_eq_ofOpt _) (LftDead.leDead hd (hw.lftLe hge))
      | resGone hd => exact .resGone hd
      | mutBorrow hk =>
          exact .mutBorrow (ihc hw (Nat.le_of_succ_le hlen) hk
            (Ty.WellFormed.mutBorrow_iff.mp hwT).2.2.1)
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hge _ _ hw _ _ hh _
      subst he₀
      subst he₁
      cases hh with
      | deadShr he hd =>
          cases ofOpt_eq_m61D he
          exact .deadShr (LftVar.monadLift_eq_ofOpt _) (LftDead.leDead hd (hw.lftLe hge))
      | resGone hd => exact .resGone hd
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle _ ih Γw hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | mutLoanL he hk =>
          cases ofOpt_eq_m61D he
          exact .mutLoanL (LftVar.monadLift_eq_ofOpt _)
            (ih (hw.trans (Ctx.Le.kill_self Γw _)) hlen (hk.mono (Ctx.Le.kill_le (hw.lftLe hle)))
              (Ty.WellFormed.mutLoan_iff.mp hwT).1)
      | resAct he hle' =>
          cases ofOpt_eq_m61D he
          exact .resAct (LftVar.monadLift_eq_ofOpt _) (LftLe.trans hle' (hw.lftLe hle))
      | resGone hd => exact .resGone hd
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | shrLoanL hk => exact .shrLoanL (ih hw hlen hk (Ty.WellFormed.shrLoan_iff.mp hwT).1)
      | resGone hd => exact .resGone hd
  case resBorrow =>
      intros
      rename_i he₀ he₁ _ hββ' _ _ ihp _ _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | deadRes he hd =>
          cases ofOpt_eq_m61D he
          exact .deadRes (LftVar.monadLift_eq_ofOpt _)
            (LftDead.leDead hd (hw.lftLe hββ'))
      | resBorrow hk =>
          exact .resBorrow (ihp hw (Nat.le_of_succ_le hlen) hk
            (Ty.WellFormed.resBorrow_iff.mp hwT).2.1)
      | resGone hd => exact .resGone hd
  case resBorrowActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ hh _
      subst he₀
      subst he₁
      cases hh with
      | deadRes he hd =>
          cases ofOpt_eq_m61D he
          exact .deadMut (LftVar.monadLift_eq_ofOpt _) hd
      | resBorrow hk => exact .mutBorrow hk
      | resGone hd => exact .resGone hd
  case resBorrowRight =>
      intros
      rename_i he₀ he₁ _ _ _ _ hh _
      subst he₀
      subst he₁
      cases hh with
      | deadMut he hd =>
          cases ofOpt_eq_m61D he
          exact .deadRes (LftVar.monadLift_eq_ofOpt _) hd
      | mutBorrow hk => exact .resBorrow hk
      | resGone hd => exact .resGone hd
  case resLoan =>
      intros
      rename_i he₀ he₁ hαα' hββ' _ _ _ _ ihc ihf Γw hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | resLoanF he hk =>
          cases ofOpt_eq_m61D he
          exact .resLoanF (LftVar.monadLift_eq_ofOpt _)
            (ihf (hw.trans (Ctx.Le.kill_self Γw _)) hlen
              (hk.mono (Ctx.Le.kill_le (hw.lftLe hββ')))
              (Ty.WellFormed.resLoan_iff.mp hwT).2.2.2.2.1)
      | resDead he hd he' hle =>
          cases ofOpt_eq_m61D he
          cases ofOpt_eq_m61D he'
          exact .resDead (LftVar.monadLift_eq_ofOpt _)
            (LftDead.leDead hd (hw.lftLe hαα')) (LftVar.monadLift_eq_ofOpt _)
            (LftLe.trans hle (hw.lftLe hββ'))
      | resCur he hle hk =>
          cases ofOpt_eq_m61D he
          exact .resCur (LftVar.monadLift_eq_ofOpt _) (LftLe.trans hle (hw.lftLe hββ'))
            (ihc hw (Nat.le_of_succ_le hlen) hk (Ty.WellFormed.resLoan_iff.mp hwT).2.2.2.1)
      | resGone hd => exact .resGone hd
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ _ hh _
      subst he₀
      subst he₁
      cases hh with
      | resLoanF he hk =>
          cases ofOpt_eq_m61D he
          exact .mutLoanL (LftVar.monadLift_eq_ofOpt _) hk
      | resDead _ _ he' hle =>
          cases ofOpt_eq_m61D he'
          exact .resAct (LftVar.monadLift_eq_ofOpt _) hle
      | resCur he hle _ =>
          cases ofOpt_eq_m61D he
          exact .resAct (LftVar.monadLift_eq_ofOpt _) hle
      | resGone hd => exact .resGone hd
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ hd _ _ _ hw _ _ hh _
      subst he₀
      subst he₁
      cases hh with
      | mutLoanL he hk =>
          cases ofOpt_eq_m61D he
          exact .resLoanF (LftVar.monadLift_eq_ofOpt _) hk
      | resAct he hle =>
          cases ofOpt_eq_m61D he
          exact .resDead (LftVar.monadLift_eq_ofOpt _) (hw.lftDead hd)
            (LftVar.monadLift_eq_ofOpt _) hle
      | resGone hd' => exact .resGone hd'
  case shrLoanSubsumed =>
      intros
      rename_i he₀ he₁ _ _ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | shrLoanL hk => exact ih hw hlen hk (Ty.WellFormed.shrLoan_iff.mp hwT).1
      | resGone hd => exact .resGone hd
  case box =>
      intros
      rename_i he₀ he₁ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | box hk => exact .box (ih hw (Nat.le_of_succ_le hlen) hk (Ty.WellFormed.box_iff.mp hwT))
      | resGone hd => exact .resGone hd
  case tuple =>
      intros
      rename_i he₀ he₁ hlenτ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | tuple hk hrest =>
          obtain ⟨hi, hτ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hτ
          exact .tuple (List.getElem?_eq_getElem (hlenτ ▸ hi))
            (ih _ hi hw (Nat.le_of_succ_le hlen) hrest
              (Ty.WellFormed.tuple_iff.mp hwT _ (List.getElem_mem hi)))
      | resGone hd => exact .resGone hd
  case bot =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _
      subst he₁
      exact .bot
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hd _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | mutLoanL he hk =>
          cases ofOpt_eq_m61D he
          rw [LftCtx.kill_eq_of_dead (hw.lftDead hd)] at hk
          exact ih hw hlen hk (Ty.WellFormed.mutLoan_iff.mp hwT).1
      | resAct he hle =>
          cases ofOpt_eq_m61D he
          exact .resGone (LftDead.leDead (hw.lftDead hd) hle)
      | resGone hd' => exact .resGone hd'
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | shrLoanL hk => exact ih hw hlen hk (Ty.WellFormed.shrLoan_iff.mp hwT).1
      | resGone hd => exact .resGone hd
  case mutLoanRightForget =>
      intros
      rename_i he₀ he₁ _ _ ih _ Γw hw _ hlen hh hwT
      subst he₀
      subst he₁
      exact .mutLoanL (LftVar.monadLift_eq_ofOpt _)
        (ih (hw.kill _) hlen (hh.mono (Ctx.Le.kill_self Γw _)) hwT)
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ ih Γw hw _ hlen hh hwT
      subst he₀
      subst he₁
      exact .mutLoanL (LftVar.monadLift_eq_ofOpt _)
        (ih (hw.trans (Ctx.Le.kill_self Γw _)) hlen (hh.mono (Ctx.Le.kill_self Γw _)) hwT)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      exact .shrLoanL (ih hw hlen hh hwT)
  case mutBorrowDeadRight =>
      intros
      rename_i he₁ hd _ _ _ _ _ hw _ _ _ _
      subst he₁
      exact .deadMut (LftVar.monadLift_eq_ofOpt _) (hw.lftDead hd)
  case shrBorrowDeadRight =>
      intros
      rename_i he₁ hd _ _ _ _ hw _ _ _ _
      subst he₁
      exact .deadShr (LftVar.monadLift_eq_ofOpt _) (hw.lftDead hd)
  case adt =>
      intros
      rename_i he₀ he₁ hT hlenα hα hlenτ hτ _ _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | adt he hT' hk hrest =>
          rw [LftVar.map_ofOpt_inj] at he
          subst he
          cases hT.unique hT'
          obtain ⟨τk', hk', hsub⟩ := adtFieldsMono_of_wf_m67D hD hT hwT hlenα hlenτ hα hτ hk
          exact .adt rfl hT hk' (hOH _ (Nat.lt_of_succ_le hlen) _ _ _ _ hsub
            (fieldTypesExists_wf_m67D hD hT hwT hk) _ hw hrest)
      | resGone hd => exact .resGone hd
  case cons =>
      intros
      rename_i he₀ he₁ _ _ hlenυ _ ih _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | cons hk hrest =>
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          exact .cons (List.getElem?_eq_getElem (hlenυ ▸ hi))
            (ih _ hi hw (Nat.le_of_succ_le hlen) hrest
              ((Ty.WellFormed.cons_iff.mp hwT).2.2 _ (List.getElem_mem hi)))
      | resGone hd => exact .resGone hd
  case consAdt =>
      intros
      rename_i he₀ he₁ hT _ _ _ _ hf hlenυ _ ih _ hex _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | cons hk hrest =>
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          refine .adt rfl hT ?_ (ih _ hi hw (Nat.le_of_succ_le hlen) hrest
            ((Ty.WellFormed.cons_iff.mp hwT).2.2 _ (List.getElem_mem hi)))
          rw [TypeDecl.fieldTypes_of_ctorExists_nil hex, hf]
          exact List.getElem?_eq_getElem (hlenυ ▸ hi)
      | resGone hd => exact .resGone hd
  case adtStruct =>
      intros
      rename_i he₀ he₁ hT _ h1 _ _ hf hlenυ _ ih _ hex _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | adt he hT' hk hrest =>
          rw [LftVar.map_ofOpt_inj] at he
          subst he
          cases hT.unique hT'
          cases fieldTypesExists_getElem?_of_one_m61D h1 hk
          have hwk := fieldTypesExists_wf_m67D hD hT hwT hk
          rw [TypeDecl.fieldTypes_of_ctorExists_nil hex, hf] at hk
          obtain ⟨hi, hτ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hτ
          exact .cons (List.getElem?_eq_getElem (hlenυ ▸ hi))
            (ih _ hi hw (Nat.le_of_succ_le hlen) hrest hwk)
      | resGone hd => exact .resGone hd
  case fnPtr =>
      intros
      rename_i hh _
      exact HidAt_m61D.of_replaceDead (by assumption) hh
  case symbolicElim =>
      intros
      rename_i he₀ _ _ _ _ _ hh _
      subst he₀
      cases hh with
      | resGone hd => exact .resGone hd
  case symbolicSubtype =>
      intros
      rename_i he₀ _ _ _ _ _ _ _ hh _
      subst he₀
      cases hh with
      | resGone hd => exact .resGone hd
  case ifThenElse =>
      intros
      rename_i he₀ he₁ _ _ ih₀ ih₁ _ hw _ hlen hh hwT
      subst he₀
      subst he₁
      cases hh with
      | @ite _ _ b _ _ _ hk =>
          cases b with
          | true =>
              exact .ite (ih₀ hw (Nat.le_of_succ_le hlen) hk
                (Ty.WellFormed.ifThenElse_iff.mp hwT).2.1)
          | false =>
              exact .ite (ih₁ hw (Nat.le_of_succ_le hlen) hk
                (Ty.WellFormed.ifThenElse_iff.mp hwT).2.2)
      | resGone hd => exact .resGone hd
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case variants =>
      intros
      rename_i T T_d τs τs' V V' σ hv₀ hv₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen'
        _ ih _ hw _ hlen hh hwT
      subst hv₀ hv₁
      cases hh with
      | variants hn hk hrest =>
          obtain ⟨μs', hn'⟩ := Option.ne_none_iff_exists'.mp
            (hnone _ (by rw [hn]; exact Option.some_ne_none _))
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          have hl := hlenυ _ _ _ ⟨hn, hn'⟩
          exact .variants hn' (List.getElem?_eq_getElem (hl ▸ hi))
            (ih _ _ _ ⟨hn, hn'⟩ _ hi (hl ▸ hi) hw (Nat.le_of_succ_le hlen) hrest
              ((Ty.WellFormed.variants_inv hwT).2 _ _ hn _ hi))
      | resGone hd => exact .resGone hd
  case variantsCons =>
      intros
      rename_i T T_d n τs τs' υs υs' V hv₀ hv₁ hd hV hlenτ hargs hn hnone hlenυ _ ih
        _ hw _ hlen hh hwT
      subst hv₀ hv₁
      cases hh with
      | @variants _ _ _ _ m _ _ _ _ _ hm hk hrest =>
          have hmn : m = n := by
            by_contra hne
            rw [hnone m hne] at hm
            cases hm
          subst hmn
          rw [hn] at hm
          cases hm
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          exact .cons (List.getElem?_eq_getElem (hlenυ ▸ hi))
            (ih _ hi hw (Nat.le_of_succ_le hlen) hrest
              ((Ty.WellFormed.variants_inv hwT).2 _ _ hn _ hi))
      | resGone hd => exact .resGone hd
  case variantsAdt =>
      intros
      rename_i T T_d αs' τs τs' V σ hv₀ hv₁ hd hα hlenτ harity hargs hV hex hσ hlenf _ ih
        _ hw _ hlen hh hwT
      subst hv₀ hv₁ hσ
      cases hh with
      | @variants _ _ _ _ m _ k μs _ _ hm hk hrest =>
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          have hl := hlenf m μs hm
          refine .adt rfl hd ?_ (ih m μs hm k hi (hl ▸ hi) hw (Nat.le_of_succ_le hlen) hrest
            ((Ty.WellFormed.variants_inv hwT).2 _ _ hm _ hi))
          rw [TypeDecl.fieldTypes_of_ctorExists_nil (hex m μs hm),
            List.getElem?_eq_getElem (by rw [TypeDecl.length_fieldTypes]; omega),
            TypeDecl.getElem_fieldTypes _ (hl ▸ hi)]
      | resGone hd => exact .resGone hd
  case consVariants =>
      intros
      rename_i T T_d n τs υs V hv₀ hv₁ hd hV hn hnone _ _ _ _ hh _
      subst hv₀ hv₁
      cases hh with
      | cons hk hrest => exact .variants hn hk hrest
      | resGone hd => exact .resGone hd
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case fVariants => intros; trivial

/-- **(C2), proved.** A regular-mode (hence also `fnptr`-mode, `SubtypeM.fnptr_toRegular`) BC
    subtype step keeps every hiding shape: if the walk of `τ` along `π` reaches a hiding shape at a
    prefix of `π`, so does the walk of `τ'`, in any walk context that weakens the derivation's
    context. Premises: well-formed declarations and a well-formed source type (round m67D; the
    m61 hypothesis `AdtFieldsMono_m61D` is discharged by them). -/
theorem hidAt_subtype_m61D {D : DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (π : List HStep_m61D) : Stable_m61D D Δ π := by
  suffices hall : ∀ L : Nat, ∀ π : List HStep_m61D, π.length ≤ L → Stable_m61D D Δ π from
    hall π.length π (Nat.le_refl _)
  intro L
  induction L with
  | zero =>
      intro π hπ Γ Α τ τ' h hwT Γw hw hh
      exact stable_step_m61D hD 0 (fun π' hlt => absurd hlt (Nat.not_lt_zero _)) h hw hπ hh hwT
  | succ L ih =>
      intro π hπ Γ Α τ τ' h hwT Γw hw hh
      exact stable_step_m61D hD (L + 1) (fun π' hlt => ih π' (Nat.lt_succ_iff.mp hlt)) h hw hπ
        hh hwT

/-! ## (C1), subtyping part: a reflected loan stays reflected or becomes hidden

`WalkTo_m61D D Γ τ π Γe τe`: the structural part of the walk (no shape), from `τ` in context `Γ`
along the whole of `π`, ending at `τe` in context `Γe` (type-level loan layers may be passed at
any point, each killing its lifetime). `Sees_m61D D Γ τ π γ`: some such walk ends in a context in
which `γ` is dead, i.e. the walk passed a type-level loan layer of a lifetime `≥ γ` (`γ` itself
or a lifetime above it occurs on the path, as a structural typing puts it). -/

/-- The structural walk of a type along a whole type path. -/
inductive WalkTo_m61D (D : DeclCtx) : LftCtx → Ty → List HStep_m61D → LftCtx → Ty → Prop
  | nil {Γ : LftCtx} {τ : Ty} : WalkTo_m61D D Γ τ [] Γ τ
  | resCur {Γ Γe : LftCtx} {α γ : Option LftVar} {c β : Option Lifetime} {τp τc τf τe : Ty}
      {π : List HStep_m61D} :
      γ = LftVar.ofOpt c → LftLe Γ β c → WalkTo_m61D D Γ τc π Γe τe →
      WalkTo_m61D D Γ (.resLoan α τp τc γ τf) (.res β :: π) Γe τe
  | box {Γ Γe : LftCtx} {τ τe : Ty} {π : List HStep_m61D} :
      WalkTo_m61D D Γ τ π Γe τe → WalkTo_m61D D Γ (.box τ) (.deref :: π) Γe τe
  | mutBorrow {Γ Γe : LftCtx} {α : Option LftVar} {τp τc τe : Ty} {π : List HStep_m61D} :
      WalkTo_m61D D Γ τc π Γe τe → WalkTo_m61D D Γ (.mutBorrow α τp τc) (.deref :: π) Γe τe
  | resBorrow {Γ Γe : LftCtx} {α β : Option LftVar} {τc τf τe : Ty} {π : List HStep_m61D} :
      WalkTo_m61D D Γ τc π Γe τe → WalkTo_m61D D Γ (.resBorrow α τc β τf) (.deref :: π) Γe τe
  | tuple {Γ Γe : LftCtx} {τs : List Ty} {n : Nat} {γs : List (Option Lifetime)} {k : Nat}
      {τ τe : Ty} {π : List HStep_m61D} :
      τs[k]? = some τ → WalkTo_m61D D Γ τ π Γe τe →
      WalkTo_m61D D Γ (.tuple τs) (.field n γs k :: π) Γe τe
  | cons {Γ Γe : LftCtx} {T : String} {n : Nat} {τs υs : List Ty} {γs : List (Option Lifetime)}
      {k : Nat} {υ τe : Ty} {π : List HStep_m61D} :
      υs[k]? = some υ → WalkTo_m61D D Γ υ π Γe τe →
      WalkTo_m61D D Γ (.cons T n τs υs) (.field n γs k :: π) Γe τe
  /-- Field `k` of the variant `n` of a set of variants. -/
  | variants {Γ Γe : LftCtx} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {γs : List (Option Lifetime)} {k : Nat} {υs : List Ty} {υ τe : Ty} {π : List HStep_m61D} :
      Variants.lookup V n = some υs → υs[k]? = some υ → WalkTo_m61D D Γ υ π Γe τe →
      WalkTo_m61D D Γ (.variants T τs V) (.field n γs k :: π) Γe τe
  | adt {Γ Γe : LftCtx} {T : String} {T_d : TypeDecl} {αvs : List (Option LftVar)}
      {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat} {γs : List (Option Lifetime)}
      {k : Nat} {τ τe : Ty} {π : List HStep_m61D} :
      αvs = αs.map LftVar.ofOpt → D.HasTypeDecl T T_d →
      (T_d.fieldTypesExists n αs τs γs)[k]? = some τ → WalkTo_m61D D Γ τ π Γe τe →
      WalkTo_m61D D Γ (.adt T αvs τs) (.field n γs k :: π) Γe τe
  | ite {Γ Γe : LftCtx} {s : SymbolicId} {b : Bool} {τ₀ τ₁ τe : Ty} {π : List HStep_m61D} :
      WalkTo_m61D D Γ (if b then τ₀ else τ₁) π Γe τe →
      WalkTo_m61D D Γ (.ifThenElse s τ₀ τ₁) (.branch b :: π) Γe τe
  | mutLoanL {Γ Γe : LftCtx} {α : Option LftVar} {a : Option Lifetime} {τ τe : Ty}
      {π : List HStep_m61D} :
      α = LftVar.ofOpt a → WalkTo_m61D D (Γ.killOpt a) τ π Γe τe →
      WalkTo_m61D D Γ (.mutLoan α τ) π Γe τe
  | shrLoanL {Γ Γe : LftCtx} {α : Option LftVar} {τ τe : Ty} {π : List HStep_m61D} :
      WalkTo_m61D D Γ τ π Γe τe → WalkTo_m61D D Γ (.shrLoan α τ) π Γe τe
  | resLoanF {Γ Γe : LftCtx} {α β : Option LftVar} {b : Option Lifetime} {τp τc τf τe : Ty}
      {π : List HStep_m61D} :
      β = LftVar.ofOpt b → WalkTo_m61D D (Γ.killOpt b) τf π Γe τe →
      WalkTo_m61D D Γ (.resLoan α τp τc β τf) π Γe τe

/-- The loan lifetime `γ` is reflected along `π`: a structural walk of the whole path ends in a
    context in which `γ` is dead. -/
def Sees_m61D (D : DeclCtx) (Γ : LftCtx) (τ : Ty) (π : List HStep_m61D) (γ : Option Lifetime) :
    Prop :=
  ∃ Γe τe, WalkTo_m61D D Γ τ π Γe τe ∧ LftDead Γe γ

/-- The structural walk is monotone in its context. -/
theorem WalkTo_m61D.mono {D : DeclCtx} {Γ Γ' Γe : LftCtx} {τ τe : Ty} {π : List HStep_m61D}
    (h : WalkTo_m61D D Γ τ π Γe τe) (hΓ : Ctx.Le Γ Γ') :
    ∃ Γe', WalkTo_m61D D Γ' τ π Γe' τe ∧ Ctx.Le Γe Γe' := by
  induction h generalizing Γ' with
  | nil => exact ⟨Γ', .nil, hΓ⟩
  | resCur he hle _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .resCur he (hΓ.lftLe hle) hw, hle'⟩
  | box _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .box hw, hle'⟩
  | mutBorrow _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .mutBorrow hw, hle'⟩
  | resBorrow _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .resBorrow hw, hle'⟩
  | tuple hk _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .tuple hk hw, hle'⟩
  | cons hk _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .cons hk hw, hle'⟩
  | variants hn hk _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .variants hn hk hw, hle'⟩
  | adt he hT hk _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .adt he hT hk hw, hle'⟩
  | ite _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .ite hw, hle'⟩
  | mutLoanL he _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih (hΓ.kill _)
      exact ⟨Γe', .mutLoanL he hw, hle'⟩
  | shrLoanL _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih hΓ
      exact ⟨Γe', .shrLoanL hw, hle'⟩
  | resLoanF he _ ih =>
      obtain ⟨Γe', hw, hle'⟩ := ih (hΓ.kill _)
      exact ⟨Γe', .resLoanF he hw, hle'⟩

/-- Reflection is monotone in the context. -/
theorem Sees_m61D.mono {D : DeclCtx} {Γ Γ' : LftCtx} {τ : Ty} {π : List HStep_m61D}
    {γ : Option Lifetime} (h : Sees_m61D D Γ τ π γ) (hΓ : Ctx.Le Γ Γ') : Sees_m61D D Γ' τ π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  obtain ⟨Γe', hw', hle⟩ := hw.mono hΓ
  exact ⟨Γe', τe, hw', hle.lftDead hd⟩

/-- A function-pointer type is walked only by the empty path. -/
theorem WalkTo_m61D.of_replaceDead {D : DeclCtx} {Γ Γw Γe : LftCtx} {γ : Lifetime}
    {τ τe τ'' : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo : Ty}
    {π : List HStep_m61D} {g : Option Lifetime}
    (hrd : Ty.replaceDead Γ γ τ = .fnPtr n C τs τo) (h : WalkTo_m61D D Γw τ π Γe τe)
    (hd : LftDead Γe g) : Sees_m61D D Γw τ'' π g := by
  cases h with
  | nil => exact ⟨Γw, τ'', .nil, hd⟩
  | resCur => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | box => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | mutBorrow => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resBorrow => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | tuple => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | cons => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | variants => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | adt => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | ite => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | mutLoanL => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | shrLoanL => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd
  | resLoanF => simp [Ty.replaceDead, Ty.mapOptLifetimes] at hrd

/-- The statement of (C1, subtyping part) at a fixed type path. -/
def Reflects_m61D (D : DeclCtx) (Δ : BC.TyVarCtx) (π : List HStep_m61D) : Prop :=
  ∀ (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty), BC.Subtype D Δ Γ Α τ τ' → τ.WellFormed D Δ →
    ∀ (Γw : LftCtx) (γ : Option Lifetime), Ctx.Le Γ Γw → Sees_m61D D Γw τ π γ →
      Sees_m61D D Γw τ' π γ ∨ HidAt_m61D D Γw τ' π

/-- Wrapping a walk outcome in a structural step. -/
theorem seesOr_map_m61D {D : DeclCtx} {Γw : LftCtx} {τ τ'' : Ty} {π π'' : List HStep_m61D}
    {γ : Option Lifetime}
    (hS : ∀ {Γe τe}, WalkTo_m61D D Γw τ π Γe τe → WalkTo_m61D D Γw τ'' π'' Γe τe)
    (hH : HidAt_m61D D Γw τ π → HidAt_m61D D Γw τ'' π'')
    (h : Sees_m61D D Γw τ π γ ∨ HidAt_m61D D Γw τ π) :
    Sees_m61D D Γw τ'' π'' γ ∨ HidAt_m61D D Γw τ'' π'' := by
  rcases h with ⟨Γe, τe, hw, hd⟩ | hh
  · exact .inl ⟨Γe, τe, hS hw, hd⟩
  · exact .inr (hH hh)

/-- Wrapping a walk outcome in a type-level loan layer (the walk below in the killed context). -/
theorem seesOr_layer_m61D {D : DeclCtx} {Γw Γk : LftCtx} {τ τ'' : Ty} {π : List HStep_m61D}
    {γ : Option Lifetime}
    (hS : ∀ {Γe τe}, WalkTo_m61D D Γk τ π Γe τe → WalkTo_m61D D Γw τ'' π Γe τe)
    (hH : HidAt_m61D D Γk τ π → HidAt_m61D D Γw τ'' π)
    (h : Sees_m61D D Γk τ π γ ∨ HidAt_m61D D Γk τ π) :
    Sees_m61D D Γw τ'' π γ ∨ HidAt_m61D D Γw τ'' π := by
  rcases h with ⟨Γe, τe, hw, hd⟩ | hh
  · exact .inl ⟨Γe, τe, hS hw, hd⟩
  · exact .inr (hH hh)

/-- (C1, subtyping part) at the paths no longer than `L`, given it at the strictly shorter
    paths. -/
theorem reflects_step_m61D {D : DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (L : Nat) (hOH : ∀ π : List HStep_m61D, π.length < L → Reflects_m61D D Δ π)
    {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : BC.Subtype D Δ Γ Α τ τ') :
    ∀ {Γw : LftCtx} {γ : Option Lifetime}, Ctx.Le Γ Γw → ∀ {π : List HStep_m61D}, π.length ≤ L →
      Sees_m61D D Γw τ π γ → τ.WellFormed D Δ →
        Sees_m61D D Γw τ' π γ ∨ HidAt_m61D D Γw τ' π := by
  refine BC.Subtype.recSub
    (motive_1 := fun Γ _ τ τ' _ =>
      ∀ {Γw : LftCtx} {γ : Option Lifetime}, Ctx.Le Γ Γw → ∀ {π : List HStep_m61D},
        π.length ≤ L → Sees_m61D D Γw τ π γ → τ.WellFormed D Δ →
          Sees_m61D D Γw τ' π γ ∨ HidAt_m61D D Γw τ' π)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h
  case refl =>
      intros
      rename_i he _ _ _ _ _ hs _
      subst he
      exact .inl hs
  case transRule =>
      intros
      rename_i h₀ h₁ ih₀ ih₁ _ _ hw _ hlen hs hwT
      have hw₁ := SubtypeM.wf_fwd h₀ hD hwT
      rcases ih₀ hw hlen hs hwT with hs' | hh
      · exact ih₁ hw hlen hs' hw₁
      · exact .inr (hidAt_subtype_m61D hD _ _ _ _ _ h₁ hw₁ _ hw hh)
  case literalValue =>
      intros
      rename_i he₀ _ Γw _ _ _ _ hs _
      subst he₀
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
  case mutBorrow =>
      intros
      rename_i he₀ he₁ _ _ _ _ ihc Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | mutBorrow hk =>
          exact seesOr_map_m61D (fun hx => .mutBorrow hx) (fun hx => .mutBorrow hx)
            (ihc hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hk, hd⟩
              (Ty.WellFormed.mutBorrow_iff.mp hwT).2.2.1)
  case shrBorrow =>
      intros
      rename_i he₀ he₁ _ _ Γw _ _ _ _ hs _
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | mutLoanL he hk =>
          cases ofOpt_eq_m61D he
          exact seesOr_layer_m61D (fun hx => .mutLoanL (LftVar.monadLift_eq_ofOpt _) hx)
            (fun hx => .mutLoanL (LftVar.monadLift_eq_ofOpt _) hx)
            (ih (hw.trans (Ctx.Le.kill_self Γw _)) hlen
              (Sees_m61D.mono ⟨Γe, τe, hk, hd⟩ (Ctx.Le.kill_le (hw.lftLe hle)))
              (Ty.WellFormed.mutLoan_iff.mp hwT).1)
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | shrLoanL hk =>
          exact seesOr_map_m61D (fun hx => .shrLoanL hx) (fun hx => .shrLoanL hx)
            (ih hw hlen ⟨Γe, τe, hk, hd⟩ (Ty.WellFormed.shrLoan_iff.mp hwT).1)
  case resBorrow =>
      intros
      rename_i he₀ he₁ _ _ _ _ ihp _ Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | resBorrow hk =>
          exact seesOr_map_m61D (fun hx => .resBorrow hx) (fun hx => .resBorrow hx)
            (ihp hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hk, hd⟩
              (Ty.WellFormed.resBorrow_iff.mp hwT).2.1)
  case resBorrowActivate =>
      intros
      rename_i he₀ he₁ _ Γw _ _ _ _ hs _
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | resBorrow hk => exact .inl ⟨Γe, τe, .mutBorrow hk, hd⟩
  case resBorrowRight =>
      intros
      rename_i he₀ he₁ Γw _ _ _ _ hs _
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | mutBorrow hk => exact .inl ⟨Γe, τe, .resBorrow hk, hd⟩
  case resLoan =>
      intros
      rename_i he₀ he₁ _ hββ' _ _ _ _ ihc ihf Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | resLoanF he hk =>
          cases ofOpt_eq_m61D he
          exact seesOr_layer_m61D (fun hx => .resLoanF (LftVar.monadLift_eq_ofOpt _) hx)
            (fun hx => .resLoanF (LftVar.monadLift_eq_ofOpt _) hx)
            (ihf (hw.trans (Ctx.Le.kill_self Γw _)) hlen
              (Sees_m61D.mono ⟨Γe, τe, hk, hd⟩ (Ctx.Le.kill_le (hw.lftLe hββ')))
              (Ty.WellFormed.resLoan_iff.mp hwT).2.2.2.2.1)
      | resCur he hle hk =>
          cases ofOpt_eq_m61D he
          exact seesOr_map_m61D
            (fun hx => .resCur (LftVar.monadLift_eq_ofOpt _) (LftLe.trans hle (hw.lftLe hββ')) hx)
            (fun hx => .resCur (LftVar.monadLift_eq_ofOpt _) (LftLe.trans hle (hw.lftLe hββ')) hx)
            (ihc hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hk, hd⟩
              (Ty.WellFormed.resLoan_iff.mp hwT).2.2.2.1)
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ Γw _ _ _ _ hs _
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | resLoanF he hk =>
          cases ofOpt_eq_m61D he
          exact .inl ⟨Γe, τe, .mutLoanL (LftVar.monadLift_eq_ofOpt _) hk, hd⟩
      | resCur he hle _ =>
          cases ofOpt_eq_m61D he
          exact .inr (.resAct (LftVar.monadLift_eq_ofOpt _) hle)
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ Γw _ _ _ _ hs _
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | mutLoanL he hk =>
          cases ofOpt_eq_m61D he
          exact .inl ⟨Γe, τe, .resLoanF (LftVar.monadLift_eq_ofOpt _) hk, hd⟩
  case shrLoanSubsumed =>
      intros
      rename_i he₀ he₁ _ _ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | shrLoanL hk => exact ih hw hlen ⟨Γe, τe, hk, hd⟩ (Ty.WellFormed.shrLoan_iff.mp hwT).1
  case box =>
      intros
      rename_i he₀ he₁ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | box hk =>
          exact seesOr_map_m61D (fun hx => .box hx) (fun hx => .box hx)
            (ih hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hk, hd⟩ (Ty.WellFormed.box_iff.mp hwT))
  case tuple =>
      intros
      rename_i he₀ he₁ hlenτ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | tuple hk hrest =>
          obtain ⟨hi, hτ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hτ
          exact seesOr_map_m61D (fun hx => .tuple (List.getElem?_eq_getElem (hlenτ ▸ hi)) hx)
            (fun hx => .tuple (List.getElem?_eq_getElem (hlenτ ▸ hi)) hx)
            (ih _ hi hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd⟩
              (Ty.WellFormed.tuple_iff.mp hwT _ (List.getElem_mem hi)))
  case bot =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _
      subst he₁
      exact .inr .bot
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hd₀ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | mutLoanL he hk =>
          cases ofOpt_eq_m61D he
          rw [LftCtx.kill_eq_of_dead (hw.lftDead hd₀)] at hk
          exact ih hw hlen ⟨Γe, τe, hk, hd⟩ (Ty.WellFormed.mutLoan_iff.mp hwT).1
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | shrLoanL hk => exact ih hw hlen ⟨Γe, τe, hk, hd⟩ (Ty.WellFormed.shrLoan_iff.mp hwT).1
  case mutLoanRightForget =>
      intros
      rename_i he₀ he₁ _ _ ih _ Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      exact seesOr_layer_m61D (fun hx => .mutLoanL (LftVar.monadLift_eq_ofOpt _) hx)
        (fun hx => .mutLoanL (LftVar.monadLift_eq_ofOpt _) hx)
        (ih (hw.kill _) hlen (hs.mono (Ctx.Le.kill_self Γw _)) hwT)
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      exact seesOr_layer_m61D (fun hx => .mutLoanL (LftVar.monadLift_eq_ofOpt _) hx)
        (fun hx => .mutLoanL (LftVar.monadLift_eq_ofOpt _) hx)
        (ih (hw.trans (Ctx.Le.kill_self Γw _)) hlen (hs.mono (Ctx.Le.kill_self Γw _)) hwT)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih _ _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      exact seesOr_map_m61D (fun hx => .shrLoanL hx) (fun hx => .shrLoanL hx)
        (ih hw hlen hs hwT)
  case mutBorrowDeadRight =>
      intros
      rename_i he₁ hd _ _ _ _ _ _ hw _ _ _ _
      subst he₁
      exact .inr (.deadMut (LftVar.monadLift_eq_ofOpt _) (hw.lftDead hd))
  case shrBorrowDeadRight =>
      intros
      rename_i he₁ hd _ _ _ _ _ hw _ _ _ _
      subst he₁
      exact .inr (.deadShr (LftVar.monadLift_eq_ofOpt _) (hw.lftDead hd))
  case adt =>
      intros
      rename_i he₀ he₁ hT hlenα hα hlenτ hτ _ Γw γ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | adt he hT' hk hrest =>
          rw [LftVar.map_ofOpt_inj] at he
          subst he
          cases hT.unique hT'
          obtain ⟨τk', hk', hsub⟩ := adtFieldsMono_of_wf_m67D hD hT hwT hlenα hlenτ hα hτ hk
          exact seesOr_map_m61D (fun hx => .adt rfl hT hk' hx) (fun hx => .adt rfl hT hk' hx)
            (hOH _ (Nat.lt_of_succ_le hlen) _ _ _ _ hsub (fieldTypesExists_wf_m67D hD hT hwT hk)
              Γw γ hw ⟨Γe, τe, hrest, hd⟩)
  case cons =>
      intros
      rename_i he₀ he₁ _ _ hlenυ _ ih Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | cons hk hrest =>
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          exact seesOr_map_m61D (fun hx => .cons (List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (fun hx => .cons (List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (ih _ hi hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd⟩
              ((Ty.WellFormed.cons_iff.mp hwT).2.2 _ (List.getElem_mem hi)))
  case consAdt =>
      intros
      rename_i he₀ he₁ hT _ _ _ _ hf hlenυ _ ih _ hex Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | cons hk hrest =>
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          have hkey := fun (γs : List (Option Lifetime)) =>
            (TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ γs).trans hf
          exact seesOr_map_m61D
            (fun hx => .adt rfl hT (by rw [hkey]; exact List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (fun hx => .adt rfl hT (by rw [hkey]; exact List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (ih _ hi hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd⟩
              ((Ty.WellFormed.cons_iff.mp hwT).2.2 _ (List.getElem_mem hi)))
  case adtStruct =>
      intros
      rename_i he₀ he₁ hT _ h1 _ _ hf hlenυ _ ih _ hex Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | adt he hT' hk hrest =>
          rw [LftVar.map_ofOpt_inj] at he
          subst he
          cases hT.unique hT'
          cases fieldTypesExists_getElem?_of_one_m61D h1 hk
          have hwk := fieldTypesExists_wf_m67D hD hT hwT hk
          rw [TypeDecl.fieldTypes_of_ctorExists_nil hex, hf] at hk
          obtain ⟨hi, hτ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hτ
          exact seesOr_map_m61D (fun hx => .cons (List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (fun hx => .cons (List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (ih _ hi hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd⟩ hwk)
  case fnPtr =>
      intros
      rename_i hs _
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      exact .inl (WalkTo_m61D.of_replaceDead (by assumption) hwk hd)
  case symbolicElim =>
      intros
      rename_i he₀ _ Γw _ _ _ _ hs _
      subst he₀
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
  case symbolicSubtype =>
      intros
      rename_i he₀ _ _ _ Γw _ _ _ _ hs _
      subst he₀
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
  case ifThenElse =>
      intros
      rename_i he₀ he₁ _ _ ih₀ ih₁ Γw _ hw _ hlen hs hwT
      subst he₀
      subst he₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | @ite _ _ _ b _ _ _ _ hk =>
          cases b with
          | true =>
              exact seesOr_map_m61D (fun hx => .ite hx) (fun hx => .ite hx)
                (ih₀ hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hk, hd⟩
                  (Ty.WellFormed.ifThenElse_iff.mp hwT).2.1)
          | false =>
              exact seesOr_map_m61D (fun hx => .ite hx) (fun hx => .ite hx)
                (ih₁ hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hk, hd⟩
                  (Ty.WellFormed.ifThenElse_iff.mp hwT).2.2)
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case variants =>
      intros
      rename_i T T_d τs τs' V V' σ hv₀ hv₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen'
        _ ih Γw _ hw _ hlen hs hwT
      subst hv₀ hv₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | variants hn hk hrest =>
          obtain ⟨μs', hn'⟩ := Option.ne_none_iff_exists'.mp
            (hnone _ (by rw [hn]; exact Option.some_ne_none _))
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          have hl := hlenυ _ _ _ ⟨hn, hn'⟩
          exact seesOr_map_m61D (fun hx => .variants hn' (List.getElem?_eq_getElem (hl ▸ hi)) hx)
            (fun hx => .variants hn' (List.getElem?_eq_getElem (hl ▸ hi)) hx)
            (ih _ _ _ ⟨hn, hn'⟩ _ hi (hl ▸ hi) hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd⟩
              ((Ty.WellFormed.variants_inv hwT).2 _ _ hn _ hi))
  case variantsCons =>
      intros
      rename_i T T_d n τs τs' υs υs' V hv₀ hv₁ hd hV hlenτ hargs hn hnone hlenυ _ ih
        Γw _ hw _ hlen hs hwT
      subst hv₀ hv₁
      obtain ⟨Γe, τe, hwk, hd⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd⟩
      | @variants _ _ _ _ _ m _ _ _ _ _ _ hm hk hrest =>
          have hmn : m = n := by
            by_contra hne
            rw [hnone m hne] at hm
            cases hm
          subst hmn
          rw [hn] at hm
          cases hm
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          exact seesOr_map_m61D (fun hx => .cons (List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (fun hx => .cons (List.getElem?_eq_getElem (hlenυ ▸ hi)) hx)
            (ih _ hi hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd⟩
              ((Ty.WellFormed.variants_inv hwT).2 _ _ hn _ hi))
  case variantsAdt =>
      intros
      rename_i T T_d αs' τs τs' V σ hv₀ hv₁ hd hα hlenτ harity hargs hV hex hσ hlenf _ ih
        Γw _ hw _ hlen hs hwT
      subst hv₀ hv₁ hσ
      obtain ⟨Γe, τe, hwk, hd'⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd'⟩
      | @variants _ _ _ _ _ m γs k μs _ _ _ hm hk hrest =>
          obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hk
          subst hυ
          have hl := hlenf m μs hm
          have hkey : (T_d.fieldTypesExists m αs' τs' γs)[k]? =
              some (Ty.subst (T_d.substParams αs' τs') (T_d.ctor m).fields[k]) := by
            rw [TypeDecl.fieldTypes_of_ctorExists_nil (hex m μs hm),
              List.getElem?_eq_getElem (by rw [TypeDecl.length_fieldTypes]; omega),
              TypeDecl.getElem_fieldTypes _ (hl ▸ hi)]
          exact seesOr_map_m61D (fun hx => .adt rfl hd hkey hx) (fun hx => .adt rfl hd hkey hx)
            (ih m μs hm k hi (hl ▸ hi) hw (Nat.le_of_succ_le hlen) ⟨Γe, τe, hrest, hd'⟩
              ((Ty.WellFormed.variants_inv hwT).2 _ _ hm _ hi))
  case consVariants =>
      intros
      rename_i T T_d n τs υs V hv₀ hv₁ hd hV hn hnone Γw _ _ _ _ hs _
      subst hv₀ hv₁
      obtain ⟨Γe, τe, hwk, hd'⟩ := hs
      cases hwk with
      | nil => exact .inl ⟨Γw, _, .nil, hd'⟩
      | cons hk hrest => exact .inl ⟨Γe, τe, .variants hn hk hrest, hd'⟩
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case fVariants => intros; trivial

/-- **(C1), subtyping part, proved.** If `τ ≤ τ'` (regular mode) and the loan lifetime `γ` is
    reflected along `π` in `τ` (`Sees_m61D`), then it is reflected along `π` in `τ'` or the walk of
    `τ'` passes a hiding shape at a prefix of `π`. Premises: well-formed declarations and a
    well-formed source type (round m67D; `AdtFieldsMono_m61D` discharged). -/
theorem reflects_subtype_m61D {D : DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (π : List HStep_m61D) : Reflects_m61D D Δ π := by
  suffices hall : ∀ L : Nat, ∀ π : List HStep_m61D, π.length ≤ L → Reflects_m61D D Δ π from
    hall π.length π (Nat.le_refl _)
  intro L
  induction L with
  | zero =>
      intro π hπ Γ Α τ τ' h hwT Γw γ hw hs
      exact reflects_step_m61D hD 0 (fun π' hlt => absurd hlt (Nat.not_lt_zero _)) h hw hπ hs
        hwT
  | succ L ih =>
      intro π hπ Γ Α τ τ' h hwT Γw γ hw hs
      exact reflects_step_m61D hD (L + 1) (fun π' hlt => ih π' (Nat.lt_succ_iff.mp hlt)) h hw hπ
        hs hwT

/-! ## Towards the value-level (C1)

The BC view of a mutable loan `ML(γ)` is `mutLoan γ τ_f` (`Value.toBC`), and the view of a live
reservation of future lifetime `β` is `resLoan α τ_p v_c.toBC β τ_f`: both reflect their own
lifetime along the empty path (`sees_mutLoan_m61D`, `sees_resLoan_m61D`), and the structural
constructors of `WalkTo_m61D` lift this along the view's structure. `reflects_subtype_m61D` then
transports it through the field typing `v_k.toBC ≤ field type`.

Not covered here (value-level bridge, argued only): loans invisible to BC (`ML(vis = false)` views
as its future type, no loan layer); the reservation lifetime `α₀` of a live reservation (the walk
kills no reservation lifetime); views that drop content (DMB, CMB, PMB, `⊥(some)`: off the folded
spine); and nested folds, whose fields are typed at the fold's *stored* arguments while the walk reads
the enclosing type's arguments (this needs the Subtype-Adt instance at that position, i.e. the
LLBCα typing derivation, not only the BC subtyping of the views). -/

/-- A mutable-loan view reflects its own lifetime. -/
theorem sees_mutLoan_m61D {D : DeclCtx} {Γ : LftCtx} {γ : Option Lifetime} {τf : Ty} :
    Sees_m61D D Γ (.mutLoan (LftVar.ofOpt γ) τf) [] γ :=
  ⟨Γ.killOpt γ, τf, .mutLoanL rfl .nil, LftDead.killed Γ γ⟩

/-- A reserved-loan view reflects its future lifetime. -/
theorem sees_resLoan_m61D {D : DeclCtx} {Γ : LftCtx} {α : Option LftVar} {β : Option Lifetime}
    {τp τc τf : Ty} : Sees_m61D D Γ (.resLoan α τp τc (LftVar.ofOpt β) τf) [] β :=
  ⟨Γ.killOpt β, τf, .resLoanF rfl .nil, LftDead.killed Γ β⟩

end BorrowCheck.LLBCA.HidingShapes

end
