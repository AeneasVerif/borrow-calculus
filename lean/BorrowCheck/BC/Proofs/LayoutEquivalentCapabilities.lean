module

public import BorrowCheck.BC.Proofs.LayoutEquivalentWrite
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

namespace BorrowCheck.BC

theorem Value.LayoutEquivalent.compat {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) : Compat D v w :=
  (h.subtype hD Δ .empty ∅ hv hw).1.toCompat hD hv

/-- Layout equivalence implies compatibility once the target is fully
    well-formed and the source recursively well-formed. -/
theorem Value.LayoutEquivalent.compatRec {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedRec D Δ) (hw : w.WellFormed D Δ) : Compat D v w :=
  ((h.symm.subtypeRec hD Δ .empty ∅ hw.toLC hw.toRec hv).1.toCompatRec hD hw.toRec).symm

/-- `Value.LayoutEquivalent.compat` from well-formedness outside the layout
    annotations. -/
theorem Value.LayoutEquivalent.compatV {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedRec D Δ) (hw : w.WellFormedV D Δ) : Compat D v w :=
  ((h.symm.subtypeRecV hD Δ .empty ∅ hw.1 hw.2 hv).1.toCompatRec hD hw.2).symm

/-- `Value.LayoutEquivalent.subtype` from well-formedness outside the layout
    annotations. -/
theorem Value.LayoutEquivalent.subtypeV {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hv : v.WellFormedV D Δ) (hw : w.WellFormedRec D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtypeRecV hD Δ Γ Α hv.1 hv.2 hw

/-- `Value.LayoutEquivalent.forgettable` from well-formedness outside the
    layout annotations. -/
theorem Value.LayoutEquivalent.forgettableV {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedV D Δ) (hw : w.WellFormedRec D Δ)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w :=
  Forgettable.of_subtypeRecV hD hw (h.lcv hv.1) (h.subtypeV hD Δ Γ Α hv hw).2 hf

/-- A layout-related actual input can enter a canonical subtyping derivation. -/
theorem Env.LayoutEquivalent.subtype_left
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedRec D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hs : EnvSubtype D Δ Γ Ω Ω') : EnvSubtype D Δ Γ Ω_a Ω' := by
  unfold LayoutEquivalent EnvSubtype at *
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
            exact ((hp.2.symm.subtypeRec hD Δ Γ ∅ hwq.toLC hwq.toRec
              (hwa p (List.mem_cons_self ..))).2).trans hq.2
          · exact ih _ (fun p hp => hwa p (List.mem_cons_of_mem _ hp))
              (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hrest

/-- `Env.LayoutEquivalent.subtype_left` from well-formedness outside the layout
    annotations. -/
theorem Env.LayoutEquivalent.subtype_leftV
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedRec D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hs : EnvSubtype D Δ Γ Ω Ω') : EnvSubtype D Δ Γ Ω_a Ω' := by
  unfold LayoutEquivalent EnvSubtype at *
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
            exact ((hp.2.symm.subtypeRecV hD Δ Γ ∅ hwq.1 hwq.2
              (hwa p (List.mem_cons_self ..))).2).trans hq.2
          · exact ih _ (fun p hp => hwa p (List.mem_cons_of_mem _ hp))
              (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hrest

private theorem moveable_lists {D : DeclCtx} {Δ : TyVarCtx} {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].isMoveable D Δ ↔ ws[i].isMoveable D Δ) :
    (Values.isMoveable D Δ vs ↔ Values.isMoveable D Δ ws) ∧
      ∀ C, Values.isMoveableSel D Δ vs C ↔ Values.isMoveableSel D Δ ws C := by
  have hs : List.Forall₂ (fun v w => v.isMoveable D Δ ↔ w.isMoveable D Δ) vs ws :=
    List.forall₂_of_length_eq_of_get hlen (fun i hi _ => h i hi)
  clear h hlen
  induction hs with
  | nil =>
      exact ⟨Iff.rfl, fun C => Iff.rfl⟩
  | cons hv hs ih =>
      refine ⟨and_congr hv ih.1, ?_⟩
      intro C
      cases C with
      | nil => rfl
      | cons b bs =>
          exact and_congr (imp_congr_right fun hb => hv) (ih.2 bs)

theorem Value.LayoutEquivalent.isMoveable {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) (Δ : TyVarCtx) :
    v.isMoveable D Δ ↔ w.isMoveable D Δ := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simpa only [Value.isMoveable] using (moveable_lists hlen ih).1
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.isMoveable]
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.isMoveable]
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.isMoveable]
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simpa only [Value.isMoveable] using and_congr Iff.rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simpa only [Value.isMoveable] using and_congr Iff.rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.isMoveable]
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simpa only [Value.isMoveable] using and_congr Iff.rfl (and_congr Iff.rfl ihf)
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.isMoveable]
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.isMoveable, (moveable_lists hlen ih).2]
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simpa only [Value.isMoveable] using (moveable_lists hlen ih).1
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.isMoveable]
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simpa only [Value.isMoveable] using and_congr iha ihb

theorem Value.LayoutEquivalent.copy {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {τ : Value}
    (hcopy : Copy Δ w τ) :
    ∃ υ, Copy Δ v υ ∧ LayoutEquivalent D υ τ := by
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
      | lit he | var he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrBorrow he ht =>
          cases he
          exact ⟨_, .shrBorrow rfl rfl, .shrBorrow rfl ht h⟩
      | lit he | var he | tuple he | shrLoan he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrLoan he hc =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih hc
          exact ⟨υ, .shrLoan rfl hυ, hr⟩
      | lit he | var he | tuple he | shrBorrow he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he =>
          cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases hcopy with
      | fnPtr he ht =>
          cases he
          subst ht
          exact ⟨_, .fnPtr rfl rfl, .fnPtr rfl rfl hlen hs h⟩
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he =>
          cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases hcopy with
      | ifThenElse he ht hc hd =>
          cases he
          obtain ⟨υ₀, hc', hr₀⟩ := iha hc
          obtain ⟨υ₁, hd', hr₁⟩ := ihb hd
          exact ⟨_, .ifThenElse rfl rfl hc' hd', .ifThenElse rfl ht hr₀ hr₁⟩
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | fnPtr he =>
          cases he

end BorrowCheck.BC
