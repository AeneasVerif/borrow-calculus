module

public import BorrowCheck.BC.Proofs.LayoutEquivalentWrite
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.Moveable
public import BorrowCheck.BC.Proofs.EnvLegacy

@[expose] public section

namespace BorrowCheck.BC

theorem Value.LayoutEquivalent.compat {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) : Compat D v w :=
  Compat.ofShape hv hw h.shape_eq

/-- Layout equivalence implies compatibility once the target is fully
    well-formed and the source recursively well-formed. -/
theorem Value.LayoutEquivalent.compatRec {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedL D Δ) (hw : w.WellFormed D Δ) : Compat D v w :=
  Compat.ofShapeRec hv hw.toL ((h.closed_iff hD).mpr hw.closed) hw.closed h.shape_eq

/-- `Value.LayoutEquivalent.compat` from the split form of well-formedness of the target
    and recursive well-formedness of the source. -/
theorem Value.LayoutEquivalent.compatV {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedV D Δ) : Compat D v w := by
  have hcw : w.Closed := by lcv_close
  exact Compat.ofShapeRec hv hw.toL ((h.closed_iff hD).mpr hcw) hcw h.shape_eq

/-- `Value.LayoutEquivalent.subtype` in the split form of well-formedness. -/
theorem Value.LayoutEquivalent.subtypeV {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtype hD Δ Γ Α hv.toWF hw.toWF

/-- Forgettability along a layout equivalence, in the split form of well-formedness. -/
theorem Value.LayoutEquivalent.forgettableV {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w :=
  Forgettable.of_subtype (h.subtypeV hD Δ Γ Α hv hw).2 hf

/-- A layout-related actual input can enter a canonical subtyping derivation. -/
theorem Env.LayoutEquivalent.subtype_left
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedL D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hs : EnvSubtype D Δ Γ Ω Ω') : EnvSubtype D Δ Γ Ω_a Ω' := by
  rw [EnvSubtype.iff_forall₂] at hs ⊢
  unfold LayoutEquivalent at *
  generalize Ω_a.bindings = ps, Ω.bindings = qs, Ω'.bindings = rs at *
  induction h generalizing rs with
  | nil =>
      cases hs with
      | nil => exact .nil
  | @cons p q ps qs hp htail ih =>
      cases hs with
      | cons hq hrest =>
          refine .cons ⟨hp.1.trans hq.1, ?_⟩ ?_
          · have hwq := hw q (List.mem_cons_self ..)
            have hwp := hwa p (List.mem_cons_self ..)
            exact SubtypeM.transRule (hp.2.symm.subtypeRecCS hD .regular Δ Γ ∅ hwq.closed
              (by lcv_close) hwq.toL hwp).2 hq.2
          · exact ih _ (fun p hp => hwa p (List.mem_cons_of_mem _ hp))
              (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hrest

/-- `Env.LayoutEquivalent.subtype_left` in the split form of well-formedness. -/
theorem Env.LayoutEquivalent.subtype_leftV
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hs : EnvSubtype D Δ Γ Ω Ω') : EnvSubtype D Δ Γ Ω_a Ω' :=
  h.subtype_left hD (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toWF) hs

private theorem moveable_lists {D : DeclCtx} {Δ : TyVarCtx} {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].isMoveable D Δ ↔ ws[i].isMoveable D Δ) :
    ((∀ v ∈ vs, v.isMoveable D Δ) ↔ ∀ w ∈ ws, w.isMoveable D Δ) ∧
      ∀ C : List Bool,
        (∀ j (hj : j < vs.length), C[j]? = some true → vs[j].isMoveable D Δ) ↔
          ∀ j (hj : j < ws.length), C[j]? = some true → ws[j].isMoveable D Δ := by
  refine ⟨?_, fun C => ?_⟩
  · simp only [List.forall_mem_iff_getElem]
    constructor
    · intro hv j hj
      exact (h j (by omega)).mp (hv j (by omega))
    · intro hw j hj
      exact (h j hj).mpr (hw j (by omega))
  · constructor
    · intro hv j hj hc
      exact (h j (by omega)).mp (hv j (by omega) hc)
    · intro hw j hj hc
      exact (h j hj).mpr (hw j (by omega) hc)

theorem Value.LayoutEquivalent.isMoveable {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) (Δ : TyVarCtx) :
    v.isMoveable D Δ ↔ w.isMoveable D Δ := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      rw [Value.isMoveable_tuple, Value.isMoveable_tuple]
      exact (moveable_lists hlen ih).1
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.isMoveable_mutBorrow]
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.isMoveable_fnPtr]
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.isMoveable_shrBorrow]
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      rw [Value.isMoveable_mutLoan, Value.isMoveable_mutLoan]
      exact and_congr Iff.rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      rw [Value.isMoveable_shrLoan, Value.isMoveable_shrLoan]
      exact and_congr Iff.rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.isMoveable_resBorrow]
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      rw [Value.isMoveable_resLoan, Value.isMoveable_resLoan]
      exact and_congr Iff.rfl (and_congr Iff.rfl ihf)
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.isMoveable_box]
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      rw [Value.isMoveable_adt, Value.isMoveable_adt]
      exact and_congr Iff.rfl (exists_congr fun T_d => exists_congr fun C =>
        and_congr Iff.rfl (and_congr Iff.rfl
          (and_congr (by rw [hlen]) ((moveable_lists hlen ih).2 C))))
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      rw [Value.isMoveable_cons, Value.isMoveable_cons]
      exact (moveable_lists hlen ih).1
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.isMoveable_bot]
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      rw [Value.isMoveable_ifThenElse, Value.isMoveable_ifThenElse]
      exact and_congr iha ihb

/-- Copyability travels backwards along a layout equivalence: layout
    annotations play no role in it. -/
theorem Value.LayoutEquivalent.copyable {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) {Δ : TyVarCtx} (hcopy : Copyable D Δ w) :
    Copyable D Δ v := by
  induction h with
  | refl he => subst he; exact hcopy
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | tuple he hc =>
          cases he
          exact .tuple rfl (fun i hi => ih i hi (hc i (by omega)))
      | lit he | var he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrBorrow he =>
          cases he
          exact .shrBorrow rfl
      | lit he | var he | tuple he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrLoan he hc =>
          cases he
          exact .shrLoan rfl (ih hc)
      | lit he | var he | tuple he | shrBorrow he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | adt he hd' hC hlenτ hargs =>
          injection he with hT hαs hws
          subst hT hαs hws
          exact .adt rfl hd' hC (by omega) (fun j hj hj' => ih j hj (hargs j (by omega) hj'))
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | cons he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | cons he hc =>
          injection he with hT hn hus hws
          subst hT hn hus hws
          exact .cons rfl (fun k hk => ih k hk (hc k (by omega)))
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases hcopy with
      | fnPtr he =>
          cases he
          exact .fnPtr rfl
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | adt he | cons he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases hcopy with
      | ifThenElse he hc hd =>
          cases he
          exact .ifThenElse rfl (iha hc) (ihb hd)
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | fnPtr he
      | adt he | cons he => cases he

theorem Value.LayoutEquivalent.copy {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {τ : Value}
    (hcopy : Copy D Δ w τ) :
    ∃ υ, Copy D Δ v υ ∧ LayoutEquivalent D υ τ := by
  induction h generalizing τ with
  | refl he => subst he; exact ⟨_, hcopy, .refl rfl⟩
  | @tuple v w vs ws hv hw hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | tuple he ht hl hc =>
          cases he
          choose us hu hr using
            (fun i : Fin vs.length => ih i.val i.isLt (hc i.val (by omega)))
          refine ⟨.tuple (List.ofFn us), .tuple rfl rfl ?_ ?_, .tuple rfl ht ?_ ?_⟩
          · simp only [List.length_ofFn]
          · intro i hi
            simpa only [List.getElem_ofFn] using hu ⟨i, hi⟩
          · simp only [List.length_ofFn]
            omega
          · intro i hi
            simpa only [List.getElem_ofFn] using hr ⟨i, by simpa using hi⟩
      | lit he | var he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he =>
          cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrBorrow he ht =>
          cases he
          exact ⟨_, .shrBorrow rfl rfl, .shrBorrow rfl ht h⟩
      | lit he | var he | tuple he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he =>
          cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrLoan he hc =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih hc
          exact ⟨υ, .shrLoan rfl hυ, hr⟩
      | lit he | var he | tuple he | shrBorrow he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he =>
          cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he =>
          cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he =>
          cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | adt he ht hd' hC hlenτ hargs =>
          injection he with hT hαs hws
          subst hT hαs hws ht
          refine ⟨_, .adt rfl rfl hd' hC (by omega) (fun j hj hj' => ?_), .adt rfl rfl hd hlen hs⟩
          exact (hs j hj).copyable (hargs j (by omega) hj')
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | cons he =>
          cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | cons he hτ hl hc =>
          injection he with hT hn hus hws
          subst hT hn hus hws hτ
          choose us hu hr using
            (fun i : Fin _ => ih i.val i.isLt (hc i.val (by omega)))
          refine ⟨.cons _ _ _ (List.ofFn us), .cons rfl rfl ?_ ?_, .cons rfl rfl hlent ht ?_ ?_⟩
          · simp only [List.length_ofFn]
          · intro i hi
            simpa only [List.getElem_ofFn] using hu ⟨i, hi⟩
          · simp only [List.length_ofFn]
            omega
          · intro i hi
            simpa only [List.getElem_ofFn] using hr ⟨i, by simpa using hi⟩
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he =>
          cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he =>
          cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases hcopy with
      | fnPtr he ht =>
          cases he
          subst ht
          exact ⟨_, .fnPtr rfl rfl, .fnPtr rfl rfl hlen hs h⟩
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | adt he | cons he =>
          cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases hcopy with
      | ifThenElse he ht hc hd =>
          cases he
          obtain ⟨υ₀, hc', hr₀⟩ := iha hc
          obtain ⟨υ₁, hd', hr₁⟩ := ihb hd
          exact ⟨_, .ifThenElse rfl rfl hc' hd', .ifThenElse rfl ht hr₀ hr₁⟩
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | fnPtr he
      | adt he | cons he =>
          cases he

end BorrowCheck.BC
