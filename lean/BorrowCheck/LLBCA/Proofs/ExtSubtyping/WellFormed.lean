/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.WellFormed — extended subtyping preserves
  well-formedness, and relates compatible types.

  The analogue of `SubtypeM.wellFormedL_compat` for extended subtyping
  (`doc/BC/07-extended-subtyping.typ`). The statement is phrased on
  `Value.WellFormedV` (closedness and recursive well-formedness), in both directions:
  `ExtCompat D Δ τ τ'` says that `τ ≤ τ'` is a compatibility as soon as either end is
  well formed, and compatibility transports `WellFormedV`
  (`Compat.wellFormedV_iff`).

  The rules whose premises are all in sealed contexts (`hide = reveal = ∅`) are
  erased to plain subtyping (`LLBCA.ExtSubtype.erase`) and use the plain lemma; the other
  rules (those with a premise in the context itself: the folds and unfolds
  ExtSubtype-Cons-Adt and ExtSubtype-Adt-Struct, the structural rules, and the rules
  with an extended forgettability premise) are proved case by case. As for plain
  subtyping, ExtSubtype-ReservedLoan-Activate needs the compatibility of the current
  and promised types of the activated borrow, which its extended forgettability
  premise records (`LLBCA.ExtForgettable.extForgetCompat`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Erase
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-! ### Compatibility under well-formedness of either end -/

/-- `τ ≤ τ'` is a compatibility as soon as `τ` or `τ'` is well formed (and closed).
    Proof-only. -/
def ExtCompat (D : DeclCtx) (Δ : TyVarCtx) (τ τ' : Value) : Prop :=
  (τ.WellFormedV D Δ → Compat D τ τ') ∧ (τ'.WellFormedV D Δ → Compat D τ τ')

/-- Compatibility transports closedness and recursive well-formedness. -/
theorem Compat.wellFormedV_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') : τ.WellFormedV D Δ ↔ τ'.WellFormedV D Δ := by
  constructor
  · intro hw
    exact Value.WellFormedL.toV ((h.wellFormedL_iff hD hw.closed).mp hw.toL)
      ((h.closed_iff hD).mp hw.closed)
  · intro hw
    have hc := (h.closed_iff hD).mpr hw.closed
    exact Value.WellFormedL.toV ((h.wellFormedL_iff hD hc).mpr hw.toL) hc

namespace ExtCompat

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem of_compat {τ τ' : Value} (h : Compat D τ τ') : ExtCompat D Δ τ τ' :=
  ⟨fun _ => h, fun _ => h⟩

theorem symm {τ τ' : Value} (h : ExtCompat D Δ τ τ') : ExtCompat D Δ τ' τ :=
  ⟨fun hw => (h.2 hw).symm, fun hw => (h.1 hw).symm⟩

theorem fwd (hD : D.WellFormed) {τ τ' : Value} (h : ExtCompat D Δ τ τ')
    (hw : τ.WellFormedV D Δ) : τ'.WellFormedV D Δ :=
  ((h.1 hw).wellFormedV_iff hD).mp hw

theorem bwd (hD : D.WellFormed) {τ τ' : Value} (h : ExtCompat D Δ τ τ')
    (hw : τ'.WellFormedV D Δ) : τ.WellFormedV D Δ :=
  ((h.2 hw).wellFormedV_iff hD).mpr hw

theorem trans (hD : D.WellFormed) {a b c : Value} (h₁ : ExtCompat D Δ a b)
    (h₂ : ExtCompat D Δ b c) : ExtCompat D Δ a c :=
  ⟨fun hw => (h₁.1 hw).trans (h₂.1 (h₁.fwd hD hw)),
    fun hw => (h₁.2 (h₂.bwd hD hw)).trans (h₂.2 hw)⟩

theorem of_subtypeM (hD : D.WellFormed) {Ξ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ τ' : Value} (h : SubtypeM D Δ Ξ Α m τ τ') : ExtCompat D Δ τ τ' :=
  ⟨fun hw => h.toCompatRec hD hw.toL hw.closed,
    fun hw => h.toCompatRec_target hD hw.toL hw.closed⟩

end ExtCompat

/-- The compatibility facts recorded by an extended forgettability derivation: the
    current and promised types of the mutable borrows reachable through loans and
    conditionals are related by `ExtCompat`. Proof-only. -/
def extForgetCompat (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .mutBorrow _ τ_p τ_c => ExtCompat D Δ τ_c τ_p
  | .resBorrow _ τ_p _ τ_f => ExtCompat D Δ τ_p τ_f
  | .mutLoan _ τ => extForgetCompat D Δ τ
  | .shrLoan _ τ => extForgetCompat D Δ τ
  | .resLoan _ τ_p τ_c _ τ_f => ExtCompat D Δ τ_c τ_p ∧ extForgetCompat D Δ τ_f
  | .ifThenElse _ τ₀ τ₁ => extForgetCompat D Δ τ₀ ∧ extForgetCompat D Δ τ₁
  | _ => True

/-! ### Cases with a premise in the context itself -/

namespace ExtCompat

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem mutBorrow {a b : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (ihp : ExtCompat D Δ τ'_p τ_p) (ihc : ExtCompat D Δ τ_c τ'_c) :
    ExtCompat D Δ (.mutBorrow a τ_p τ_c) (.mutBorrow b τ'_p τ'_c) := by
  constructor
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.mutBorrow_iff.mp hw.toL
    exact .mutBorrow rfl rfl (ihp.2 (hl.2.1.toV (by lcv_close))).symm
      (ihc.1 (hl.2.2.toV (by lcv_close)))
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.mutBorrow_iff.mp hw.toL
    exact .mutBorrow rfl rfl (ihp.1 (hl.2.1.toV (by lcv_close))).symm
      (ihc.2 (hl.2.2.toV (by lcv_close)))

private theorem resLoan_compat {a a' b b' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value} (hpc : Compat D τ_p τ_c) (hpf : Compat D τ_p τ_f)
    (hp : Compat D τ'_p τ_p) (hc : Compat D τ_c τ'_c) (hf : Compat D τ_f τ'_f) :
    Compat D (.resLoan a τ_p τ_c b τ_f) (.resLoan a' τ'_p τ'_c b' τ'_f) := by
  have hpc' : Compat D τ'_p τ'_c := hp.trans (hpc.trans hc)
  have hcf' : Compat D τ'_c τ'_f := (hpc'.symm.trans hp).trans (hpf.trans hf)
  exact .resLoan rfl hpc (hpc.symm.trans hpf)
    (hc.trans (.symm (.resLoan rfl hpc' hcf' (.refl rfl))))

theorem resLoan (hD : D.WellFormed) {a a' b b' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (ihp : ExtCompat D Δ τ'_p τ_p) (ihc : ExtCompat D Δ τ_c τ'_c)
    (ihf : ExtCompat D Δ τ_f τ'_f) :
    ExtCompat D Δ (.resLoan a τ_p τ_c b τ_f) (.resLoan a' τ'_p τ'_c b' τ'_f) := by
  constructor
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
    have hwp : τ_p.WellFormedV D Δ := hl.2.2.1.toV (by lcv_close)
    exact resLoan_compat hl.1 hl.2.1 (ihp.2 hwp) (ihc.1 (hl.2.2.2.1.toV (by lcv_close)))
      (ihf.1 (hl.2.2.2.2.toV (by lcv_close)))
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
    have hp : Compat D τ'_p τ_p := ihp.1 (hl.2.2.1.toV (by lcv_close))
    have hcc : Compat D τ_c τ'_c := ihc.2 (hl.2.2.2.1.toV (by lcv_close))
    have hff : Compat D τ_f τ'_f := ihf.2 (hl.2.2.2.2.toV (by lcv_close))
    have hpc : Compat D τ_p τ_c := hp.symm.trans (hl.1.trans hcc.symm)
    have hpf : Compat D τ_p τ_f := hp.symm.trans (hl.2.1.trans hff.symm)
    exact resLoan_compat (D := D) hpc hpf hp hcc hff

theorem resLoanActivate (hD : D.WellFormed) {a b b' : Option Lifetime}
    {τ_p τ_c τ_f τ'_f : Value} (hcf : Compat D τ_c τ_f) (ihfg : ExtCompat D Δ τ_c τ_p)
    (ihf : ExtCompat D Δ τ_f τ'_f) :
    ExtCompat D Δ (.resLoan a τ_p τ_c b τ_f) (.mutLoan b' τ'_f) := by
  have key : Compat D τ_p τ_c → Compat D τ_f τ'_f →
      Compat D (.resLoan a τ_p τ_c b τ_f) (.mutLoan b' τ'_f) := fun hpc hff =>
    .resLoan rfl hpc hcf (hcf.trans (hff.trans (.symm (.mutLoan rfl (.refl rfl)))))
  constructor
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
    exact key hl.1 (ihf.1 (hl.2.2.2.2.toV (by lcv_close)))
  · intro hw
    have hc := hw.closed
    have hwf' : τ'_f.WellFormedV D Δ :=
      (Value.WellFormedL.mutLoan_iff.mp hw.toL).toV (by lcv_close)
    have hwf : τ_f.WellFormedV D Δ := ihf.bwd hD hwf'
    have hwc : τ_c.WellFormedV D Δ := (hcf.wellFormedV_iff hD).mpr hwf
    exact key (ihfg.1 hwc).symm (ihf.2 hwf')

theorem box {τ τ' : Value} (ih : ExtCompat D Δ τ τ') :
    ExtCompat D Δ (.box τ) (.box τ') := by
  constructor
  · intro hw
    have hc := hw.closed
    exact .box rfl rfl (ih.1 ((Value.WellFormedL.box_iff.mp hw.toL).toV (by lcv_close)))
  · intro hw
    have hc := hw.closed
    exact .box rfl rfl (ih.2 ((Value.WellFormedL.box_iff.mp hw.toL).toV (by lcv_close)))

theorem mutLoanDeadLeft {a : Option Lifetime} {τ τ' : Value} (ih : ExtCompat D Δ τ τ') :
    ExtCompat D Δ (.mutLoan a τ) τ' := by
  constructor
  · intro hw
    have hc := hw.closed
    exact .mutLoan rfl (ih.1 ((Value.WellFormedL.mutLoan_iff.mp hw.toL).toV (by lcv_close)))
  · intro hw
    exact .mutLoan rfl (ih.2 hw)

theorem mutLoanRight {a : Option Lifetime} {τ τ' : Value} (ih : ExtCompat D Δ τ τ') :
    ExtCompat D Δ τ (.mutLoan a τ') := by
  constructor
  · intro hw
    exact (Compat.mutLoan rfl (ih.1 hw).symm).symm
  · intro hw
    have hc := hw.closed
    exact (Compat.mutLoan rfl
      (ih.2 ((Value.WellFormedL.mutLoan_iff.mp hw.toL).toV (by lcv_close))).symm).symm

theorem tuple {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), ExtCompat D Δ τs[i] τs'[i]) :
    ExtCompat D Δ (.tuple τs) (.tuple τs') := by
  constructor
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.tuple_iff.mp hw.toL
    refine .tuple rfl rfl hlen fun i hi => (ih i hi).1 ?_
    have hm := List.getElem_mem hi
    exact (hl _ hm).toV (by lcv_close)
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.tuple_iff.mp hw.toL
    refine .tuple rfl rfl hlen fun i hi => (ih i hi).2 ?_
    have hm := List.getElem_mem (hlen ▸ hi)
    exact (hl _ hm).toV (by lcv_close)

private theorem compat_cons_of_wellFormedL {T : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hw : (Value.cons T n τs υs).WellFormedL D Δ)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hfields : ∀ k (hk : k < υs.length), Compat D υs[k] υs'[k]) :
    Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
  obtain ⟨-, ⟨T_d, hd, -, hn, hlenf, hlayout⟩, -⟩ :=
    Value.WellFormedL.cons_iff.mp hw
  apply Compat.trans (τ'' := .adt T
    ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs)
  · exact .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
      hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm)
  · apply Compat.symm
    refine .consAdt rfl rfl hd (by simp) hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hn rfl (by omega) ?_
    intro k hk
    exact (hfields k (by omega)).symm.trans (hlayout k (by omega) (by omega)).symm

theorem cons {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length) (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (ih : ∀ k (hk : k < υs.length), ExtCompat D Δ υs[k] υs'[k]) :
    ExtCompat D Δ (.cons T n τs υs) (.cons T n τs' υs') := by
  constructor
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.cons_iff.mp hw.toL
    refine compat_cons_of_wellFormedL hw.toL hlenτ hargs hlenυ fun k hk => (ih k hk).1 ?_
    exact (hl.2.2 _ (List.getElem_mem hk)).toV (by lcv_close)
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.cons_iff.mp hw.toL
    refine (compat_cons_of_wellFormedL hw.toL hlenτ.symm (fun j hj => (hargs j (by omega)).symm)
      hlenυ.symm fun k hk => ((ih k (by omega)).2 ?_).symm).symm
    exact (hl.2.2 _ (List.getElem_mem hk)).toV (by lcv_close)

theorem ifThenElse {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value} (ih₀ : ExtCompat D Δ τ₀ τ'₀)
    (ih₁ : ExtCompat D Δ τ₁ τ'₁) :
    ExtCompat D Δ (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁) := by
  have key : Compat D τ₀ τ₁ → Compat D τ₀ τ'₀ → Compat D τ₁ τ'₁ →
      Compat D (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁) := fun h01 ha hb =>
    have hX : Compat D τ₀ (.ifThenElse s τ'₀ τ'₁) :=
      .symm (.ifThenElse rfl ha.symm (hb.symm.trans h01.symm))
    .ifThenElse rfl hX (h01.symm.trans hX)
  constructor
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.ifThenElse_iff.mp hw.toL
    exact key hl.1 (ih₀.1 (hl.2.1.toV (by lcv_close))) (ih₁.1 (hl.2.2.toV (by lcv_close)))
  · intro hw
    have hc := hw.closed
    have hl := Value.WellFormedL.ifThenElse_iff.mp hw.toL
    have ha := ih₀.2 (hl.2.1.toV (by lcv_close))
    have hb := ih₁.2 (hl.2.2.toV (by lcv_close))
    exact key (ha.trans (hl.1.trans hb.symm)) ha hb

theorem symbolicSubtype {s : SymbolId} {τ_lit τ'_lit : Literal.Ty}
    (ih : ExtCompat D Δ (.lit τ_lit) (.lit τ'_lit)) :
    ExtCompat D Δ (.symbolic s τ_lit) (.symbolic s τ'_lit) := by
  have hl : Compat D (.lit τ_lit) (.lit τ'_lit) :=
    ih.1 (Value.WellFormedL.toV (by simp) (by lcv_close))
  exact of_compat (.symbolic rfl (hl.trans (Compat.symbolic rfl (.refl rfl)).symm))

end ExtCompat

theorem ExtCompat.consAdt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)} {τs τs' υs : List Value}
    {γs : List (Option Lifetime)} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs'.length = T_d.lifetimes.length) (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.ctor n).fields.length)
    (ih : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' γs).length),
      ExtCompat D Δ υs[k] (T_d.fieldTypes n αs' τs' γs)[k]) :
    ExtCompat D Δ (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  have hlenf : ∀ γs : List (Option Lifetime),
      (T_d.fieldTypes n αs' τs' γs).length = (T_d.ctor n).fields.length := fun _ => by
    simp [TypeDecl.fieldTypes, Constructor.types]
  -- with well-formed type arguments, the field types at `γ⃗` and at `∅` are compatible
  have key : T_d.typeVars.length = τs'.length → (∀ v ∈ τs', v.WellFormedV D Δ) →
      (∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' γs).length),
        Compat D υs[k] (T_d.fieldTypes n αs' τs' γs)[k]) →
      Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
    intro hlenTV hw hf
    refine .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl (by rw [hlenf]; exact hlenυ)
      fun k hk => ?_
    exact (hf k hk (by rw [hlenf]; omega)).trans
      (TypeDecl.fieldTypes_compat_of_args hD hd hlenTV rfl
        (fun v hv => (hw v hv).toLayout) (fun v hv => (hw v hv).toLayout)
        (fun _ _ => .refl rfl) k _ _)
  constructor
  · intro hw
    have hc := hw.closed
    obtain ⟨hτw, ⟨T_d', hd', hlenTV, -⟩, hυw⟩ := Value.WellFormedL.cons_iff.mp hw.toL
    obtain rfl := hd.unique hd'
    have hτw' : ∀ v ∈ τs', v.WellFormedV D Δ := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hm := List.getElem_mem (hlenτ ▸ hj)
      exact ((hargs j (by omega)).wellFormedV_iff hD).mp ((hτw _ hm).toV (by lcv_close))
    refine key (hlenTV.trans hlenτ) hτw' fun k hk hk' => (ih k hk hk').1 ?_
    exact (hυw _ (List.getElem_mem hk)).toV (by lcv_close)
  · intro hw
    have hc := hw.closed
    have hτc : ∀ v ∈ τs', v.Closed := Values.LC_iff.mp (by lcv_close)
    obtain ⟨⟨T_d', hd', -, hlenTV⟩, hτw⟩ := Value.WellFormedL.adt_iff.mp hw.toL
    obtain rfl := hd.unique hd'
    refine key hlenTV (fun v hv => (hτw v hv).toV (hτc v hv)) fun k hk hk' => (ih k hk hk').2 ?_
    exact (TypeDecl.fieldTypes_wellFormedL hD hd hw.toL k hk' (Values.LC_iff.mpr hτc)).toV
      (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk'))

theorem ExtCompat.adtStruct {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τs' υs : List Value}
    {γs : List (Option Lifetime)} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = T_d.lifetimes.length) (hone : T_d.constructors.length = 1)
    (hlenτ : τs.length = τs'.length) (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = (T_d.ctor 0).fields.length)
    (ih : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes 0 αs τs γs).length),
      ExtCompat D Δ (T_d.fieldTypes 0 αs τs γs)[k] υs[k]) :
    ExtCompat D Δ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) :=
  (ExtCompat.consAdt hD hd hlenα hlenτ.symm (fun j hj => (hargs j (by omega)).symm)
    (by omega) hlenυ fun k hk hk' => (ih k hk hk').symm).symm

/-! ### Extended subtyping relates compatible types -/

open ExtLftCtx in
mutual

/-- **Extended subtyping relates compatible types**, as soon as one end is well formed;
    along regular extended subtyping, the compatibility facts of extended forgettability
    travel backwards (for ExtForgettable-Subtype). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.extCompat
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ') :
    ExtCompat D Δ τ τ' ∧ (m = .regular → extForgetCompat D Δ τ' → extForgetCompat D Δ τ) := by
  match h with
  | .refl h₀ h₁ _ =>
      subst h₀ h₁
      exact ⟨.of_compat (.refl rfl), fun _ hM => hM⟩
  | .literalValue h₀ h₁ =>
      refine ⟨.of_subtypeM hD (SubtypeM.literalValue (Γ := Γ.ctx) (Α := Α) (m := m) h₀ h₁),
        fun _ _ => ?_⟩
      subst h₀
      exact trivial
  | .transRule h₀ h₁ =>
      have ih₀ := h₀.extCompat hD
      have ih₁ := h₁.extCompat hD
      exact ⟨ih₀.1.trans hD ih₁.1, fun hm hM => ih₀.2 hm (ih₁.2 hm hM)⟩
  | .mutBorrow h₀ h₁ _ _ hp hc =>
      have ihp := hp.extCompat hD
      have ihc := hc.extCompat hD
      subst h₀ h₁
      exact ⟨.mutBorrow ihp.1 ihc.1, fun _ hM => (ihc.1.trans hD hM).trans hD ihp.1⟩
  | .shrBorrow h₀ h₁ hle _ hs =>
      refine ⟨.of_subtypeM hD (SubtypeM.shrBorrow (Α := Α) h₀ h₁ hle (hs.erase rfl rfl)), fun _ _ => ?_⟩
      subst h₀
      exact trivial
  | .mutLoan h₀ h₁ hle _ hs =>
      have ih := hs.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.mutLoan h₀ h₁ hle (hs.erase rfl rfl)), ?_⟩
      subst h₀ h₁
      exact ih.2
  | .resBorrow h₀ h₁ ha hb _ hp hf =>
      have ihp := hp.extCompat hD
      have ihf := hf.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.resBorrow h₀ h₁ ha hb (hp.erase rfl rfl)
        (hf.erase rfl rfl)), fun _ hM => ?_⟩
      subst h₀ h₁
      exact (ihp.1.trans hD hM).trans hD ihf.1
  | .resBorrowActivate h₀ h₁ hm hd _ =>
      refine ⟨.of_subtypeM hD (SubtypeM.resBorrowActivate (Γ := Γ.ctx) (Α := Α) h₀ h₁ hm hd),
        fun _ hM => ?_⟩
      subst h₀ h₁
      exact hM
  | .resBorrowRight h₀ h₁ _ =>
      refine ⟨.of_subtypeM hD (SubtypeM.resBorrowRight (Γ := Γ.ctx) (Α := Α) (m := m) h₀ h₁),
        fun _ hM => ?_⟩
      subst h₀ h₁
      exact hM
  | .resLoan h₀ h₁ _ _ _ hp hc hf =>
      have ihp := hp.extCompat hD
      have ihc := hc.extCompat hD
      have ihf := hf.extCompat hD
      subst h₀ h₁
      exact ⟨.resLoan hD ihp.1 ihc.1 ihf.1,
        fun hm hM => ⟨(ihc.1.trans hD hM.1).trans hD ihp.1, ihf.2 hm hM.2⟩⟩
  | .resLoanActivate h₀ h₁ _ _ _ _ hcf hfg hf =>
      have ihfg := hfg.extForgetCompat hD
      have ihf := hf.extCompat hD
      subst h₀ h₁
      exact ⟨.resLoanActivate hD hcf ihfg ihf.1, fun hm hM => ⟨ihfg, ihf.2 hm hM⟩⟩
  | .resLoanDeadRight h₀ h₁ hm hd _ _ _ hpc hcf =>
      refine ⟨.of_subtypeM hD (SubtypeM.resLoanDeadRight (Γ := Γ.ctx) (Α := Α) h₀ h₁ hm hd hpc
        hcf), fun _ hM => ?_⟩
      subst h₀ h₁
      exact hM.2
  | .shrLoan h₀ h₁ hle _ hs =>
      have ih := hs.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.shrLoan h₀ h₁ hle (hs.erase rfl rfl)), ?_⟩
      subst h₀ h₁
      exact ih.2
  | .shrLoanSubsumed h₀ h₁ hm hβ hle _ hs =>
      have ih := hs.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.shrLoanSubsumed h₀ h₁ hm hβ hle (hs.erase rfl rfl)), ?_⟩
      subst h₀ h₁
      exact ih.2
  | .box h₀ h₁ hs =>
      have ih := hs.extCompat hD
      subst h₀ h₁
      exact ⟨.box ih.1, fun _ _ => trivial⟩
  | .bot h₀ h₁ hf hc _ =>
      have ihf := hf.extForgetCompat hD
      subst h₀ h₁
      exact ⟨.of_compat (Compat.bot rfl hc).symm, fun _ _ => ihf⟩
  | .mutLoanDeadLeft h₀ h₁ _ _ hs =>
      have ih := hs.extCompat hD
      subst h₀ h₁
      exact ⟨.mutLoanDeadLeft ih.1, ih.2⟩
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih := hs.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.shrLoanDeadLeft h₀ h₁ hm hd (hs.erase rfl rfl)), ?_⟩
      subst h₀ h₁
      exact ih.2
  | .mutLoanRight h₀ h₁ _ _ hs hf =>
      have ih := hs.extCompat hD
      have ihf := hf.extForgetCompat hD
      subst h₀ h₁
      exact ⟨.mutLoanRight ih.1, fun _ _ => ihf⟩
  | .mutLoanSame h₀ h₁ _ hs =>
      have ih := hs.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.mutLoanSame h₀ h₁ (hs.erase rfl rfl)), ?_⟩
      subst h₀ h₁
      exact ih.2
  | .shrLoanRight h₀ h₁ _ hs =>
      have ih := hs.extCompat hD
      refine ⟨.of_subtypeM hD (SubtypeM.shrLoanRight h₀ h₁ (hs.erase rfl rfl)), ?_⟩
      subst h₀ h₁
      exact ih.2
  | .tuple h₀ h₁ hlen _ _ hall =>
      have ih := fun i hi => (hall i hi).extCompat hD
      subst h₀ h₁
      exact ⟨.tuple hlen fun i hi => (ih i hi).1, fun _ _ => trivial⟩
  | .adt h₀ h₁ hd hlenα hlenτ hα _ _ hτ =>
      refine ⟨.of_subtypeM hD (SubtypeM.adt (Γ := Γ.ctx) (Α := Α) h₀ h₁ hd hlenα hα hlenτ
        fun j hj => (hτ j hj).erase rfl rfl), fun _ _ => ?_⟩
      subst h₀
      exact trivial
  | .cons h₀ h₁ hlenτ hc hlenυ _ _ hall =>
      have ih := fun k hk => (hall k hk).extCompat hD
      subst h₀ h₁
      exact ⟨.cons hlenτ hc hlenυ fun k hk => (ih k hk).1, fun _ _ => trivial⟩
  | .consAdt h₀ h₁ hd hlenα hlenτ hc hn _ _ _ _ _ hτf hlenυ _ _ hall =>
      have ih := fun k hk hk' => (hall k hk hk').extCompat hD
      subst h₀ h₁ hτf
      exact ⟨.consAdt hD hd hlenα hlenτ hc hn hlenυ fun k hk hk' => (ih k hk hk').1,
        fun _ _ => trivial⟩
  | .adtStruct h₀ h₁ hd hlenα hone hlenτ hc _ _ _ _ _ hτf hlenυ _ _ hall =>
      have ih := fun k hk hk' => (hall k hk hk').extCompat hD
      subst h₀ h₁ hτf
      exact ⟨.adtStruct hD hd hlenα hone hlenτ hc hlenυ fun k hk hk' => (ih k hk hk').1,
        fun _ _ => trivial⟩
  | .fnPtr _ _ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret =>
      have hsub : ∀ (Θ : ExtLftCtx) (X : Finset Lifetime),
          Θ.ctx.lifetimes ∪ X ⊆ Θ.lifetimes ∪ X :=
        fun Θ X => Finset.union_subset_union_left Finset.subset_union_left
      have hsub' : ∀ (Θ : ExtLftCtx) (X Y : Finset Lifetime),
          Θ.ctx.lifetimes ∪ X ∪ Y ⊆ Θ.lifetimes ∪ X ∪ Y :=
        fun Θ X Y => Finset.union_subset_union_left (hsub Θ X)
      have hH₃ : _ := hΓ₃ ▸ hΓ₂ ▸ hΓ₁ ▸
        (show ((((Γ.seal.freshBelow _).extend _ _).freshBelow _).hide = ∅) by
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      have hR₃ : _ := hΓ₃ ▸ hΓ₂ ▸ hΓ₁ ▸
        (show ((((Γ.seal.freshBelow _).extend _ _).freshBelow _).reveal = ∅) by
          simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      have hpl : SubtypeM D Δ Γ.ctx Α m _ _ :=
        .fnPtr (fun hm => hγ (hsub' Γ _ _ hm)) (by rw [hΓ₁]; rfl) hv₀ hv₁ hlen
          (hfr.mono (hsub' _ _ _)) hC' (by rw [hΓ₂]; rfl) (fun hm => hδ (hsub' _ _ _ hm))
          (by rw [hΓ₃]; rfl) hιlen hιlive hC hsat
          (fun k hk => (hargs k hk).erase hH₃ hR₃) (hret.erase hH₃ hR₃)
      refine ⟨.of_subtypeM hD hpl, fun _ _ => ?_⟩
      unfold Value.replaceDead at hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      exact trivial
  | .symbolicElim h₀ h₁ hm =>
      refine ⟨.of_subtypeM hD (SubtypeM.symbolicElim (Γ := Γ.ctx) (Α := Α) h₀ h₁ hm),
        fun _ _ => ?_⟩
      subst h₀
      exact trivial
  | .symbolicSubtype h₀ h₁ _ hs =>
      have ih := hs.extCompat hD
      subst h₀ h₁
      exact ⟨.symbolicSubtype ih.1, fun _ _ => trivial⟩
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih₀ := hs₀.extCompat hD
      have ih₁ := hs₁.extCompat hD
      subst h₀ h₁
      exact ⟨.ifThenElse ih₀.1 ih₁.1, fun hm hM => ⟨ih₀.2 hm hM.1, ih₁.2 hm hM.2⟩⟩
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      refine ⟨.of_subtypeM hD (SubtypeM.sharedShrLoanLeft hm h₀ h₁ (hs.erase rfl rfl)),
        fun hr _ => ?_⟩
      rw [hm] at hr
      cases hr
  | .sharedBot hm h₀ h₁ hc =>
      refine ⟨.of_subtypeM hD (SubtypeM.sharedBot (Γ := Γ.ctx) (Α := Α) hm h₀ h₁ hc),
        fun hr _ => ?_⟩
      rw [hm] at hr
      cases hr
  | .sharedMutLoanRight hm h₀ h₁ _ hs =>
      refine ⟨.of_subtypeM hD (SubtypeM.sharedMutLoanRight hm h₀ h₁
        (hs.erase (by simp [ExtLftCtx.kill, ExtLftCtx.seal])
          (by simp [ExtLftCtx.kill, ExtLftCtx.seal]))), fun hr _ => ?_⟩
      rw [hm] at hr
      cases hr
  | .sharedResLoan hm h₀ h₁ _ _ _ hpc hc hf =>
      have ihc := hc.extCompat hD
      have ihf := hf.extCompat hD
      refine ⟨?_, fun hr _ => ?_⟩
      · subst h₀ h₁
        exact .resLoan hD (ExtCompat.of_compat hpc).symm ihc.1 ihf.1
      · rw [hm] at hr
        cases hr
  | .sharedResLoanActivate hm h₀ h₁ hd _ hpc hcf =>
      refine ⟨.of_subtypeM hD (SubtypeM.sharedResLoanActivate (Γ := Γ.ctx) (Α := Α) hm h₀ h₁ hd
        hpc hcf), fun hr _ => ?_⟩
      rw [hm] at hr
      cases hr

/-- The variance-indexed judgement relates compatible types. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.extCompat
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ' : Value}
    (h : LLBCA.ExtSubtypeV μ D Δ Γ m p τ τ') : ExtCompat D Δ τ τ' := by
  match h with
  | .covariant hs => exact (hs.extCompat hD).1
  | .contravariant hs => exact (hs.extCompat hD).1.symm
  | .invariant hs _ => exact (hs.extCompat hD).1

/-- Extended forgettability records the compatibility facts `extForgetCompat`. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.extForgetCompat
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable μ D Δ Γ α Α inside τ) : extForgetCompat D Δ τ := by
  match h with
  | .subtype _ hs hf =>
      have ih := hs.extCompat hD
      have ihf := hf.extForgetCompat hD
      exact ih.2 rfl ihf
  | .var hv _ => subst hv; exact trivial
  | .box hv _ => subst hv; exact trivial
  | .lit hv => subst hv; exact trivial
  | .shrBorrow hv _ => subst hv; exact trivial
  | .bot hv => subst hv; exact trivial
  | .fnPtr hv _ => subst hv; exact trivial
  | .tuple hv _ _ _ => subst hv; exact trivial
  | .mutLoan hv _ hf _ =>
      have ih := hf.extForgetCompat hD
      subst hv; exact ih
  | .shrLoan hv _ hf _ =>
      have ih := hf.extForgetCompat hD
      subst hv; exact ih
  | .mutBorrow hv _ _ hs _ =>
      have ih := hs.extCompat hD
      subst hv; exact ih.1
  | .resBorrow hv hf =>
      have ih := hf.extForgetCompat hD
      subst hv; exact ih
  | .resLoan hv hb hl =>
      have ihb := hb.extForgetCompat hD
      have ihl := hl.extForgetCompat hD
      subst hv; exact ⟨ihb, ihl⟩
  | .adt hv _ _ _ _ _ _ _ => subst hv; exact trivial
  | .cons hv _ _ _ _ _ _ _ => subst hv; exact trivial
  | .consExists hv _ _ _ _ _ _ _ _ _ _ _ => subst hv; exact trivial
  | .struct hv _ _ _ _ _ _ _ _ _ _ _ => subst hv; exact trivial
  | .symbolic hv => subst hv; exact trivial
  | .ifThenElse hv h₀ h₁ =>
      have ih₀ := h₀.extForgetCompat hD
      have ih₁ := h₁.extForgetCompat hD
      subst hv
      exact ⟨ih₀, ih₁⟩

end

/-- **Extended subtyping preserves well-formedness** (closedness included), forwards. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.wellFormedV_fwd
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ') (hw : τ.WellFormedV D Δ) : τ'.WellFormedV D Δ :=
  (h.extCompat hD).1.fwd hD hw

/-- **Extended subtyping preserves well-formedness** (closedness included), backwards. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.wellFormedV_bwd
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ') (hw : τ'.WellFormedV D Δ) : τ.WellFormedV D Δ :=
  (h.extCompat hD).1.bwd hD hw

/-- **Extended environment subtyping preserves the well-formedness of the bindings.** -/
theorem ExtEnvSubtype.wellFormedV {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ {Γ : ExtLftCtx} {Ω Ω' : Env}, ExtEnvSubtype D Δ Γ Ω Ω' →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) → ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ
  | _, ⟨[]⟩, ⟨[]⟩, _, _ => by simp
  | _, ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, h, hw => by
      unfold ExtEnvSubtype at h
      obtain ⟨-, Γ₁, Γ₂, -, hs, hrest⟩ := h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hs.toStrict.wellFormedV_fwd hD (hw _ List.mem_cons_self)
      · exact ExtEnvSubtype.wellFormedV hD hrest (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          q hq
  | _, ⟨[]⟩, ⟨_ :: _⟩, h, _ => by simp [ExtEnvSubtype] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, h, _ => by simp [ExtEnvSubtype] at h

end BorrowCheck.BC

end
