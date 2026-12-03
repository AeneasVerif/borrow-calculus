module

public import BorrowCheck.BC.Proofs.LayoutEquivalentWrite
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.Moveable
public import BorrowCheck.BC.Proofs.EnvLegacy
public import BorrowCheck.BC.Proofs.VariantsPointwise

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.LayoutEquivalent.compat {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (h : LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) : Compat D v w :=
  Compat.ofShape hv hw h.shape_eq

/-- Layout equivalence implies compatibility once the target is fully
    well-formed and the source recursively well-formed. -/
theorem Ty.LayoutEquivalent.compatRec {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedL D Δ) (hw : w.WellFormed D Δ) : Compat D v w :=
  Compat.ofShapeRec hv hw.toL ((h.closed_iff hD).mpr hw.closed) hw.closed h.shape_eq

/-- `Ty.LayoutEquivalent.compat` from the split form of well-formedness of the target
    and recursive well-formedness of the source. -/
theorem Ty.LayoutEquivalent.compatV {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedV D Δ) : Compat D v w := by
  have hcw : w.Closed := by lcv_close
  exact Compat.ofShapeRec hv hw.toL ((h.closed_iff hD).mpr hcw) hcw h.shape_eq

/-- `Ty.LayoutEquivalent.subtype` in the split form of well-formedness. -/
theorem Ty.LayoutEquivalent.subtypeV {D : DeclCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtype hD Δ Γ Α hv.toWF hw.toWF

/-- Forgettability along a layout equivalence, in the split form of well-formedness. -/
theorem Ty.LayoutEquivalent.forgettableV {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v w : Ty}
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
    (hs : Env.Subtype D Δ Γ Ω Ω') : Env.Subtype D Δ Γ Ω_a Ω' := by
  rw [Env.Subtype.iff_forall₂] at hs ⊢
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
            exact SubtypeM.trans (hp.2.symm.subtypeRecCS hD .regular Δ Γ ∅ hwq.closed
              (by lcv_close) hwq.toL hwp).2 hq.2
          · exact ih _ (fun p hp => hwa p (List.mem_cons_of_mem _ hp))
              (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hrest

/-- `Env.LayoutEquivalent.subtype_left` in the split form of well-formedness. -/
theorem Env.LayoutEquivalent.subtype_leftV
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hs : Env.Subtype D Δ Γ Ω Ω') : Env.Subtype D Δ Γ Ω_a Ω' :=
  h.subtype_left hD (fun p hp => (hwa p hp).toL) (fun p hp => (hw p hp).toWF) hs

private theorem moveable_lists {D : DeclCtx} {Δ : TyVarCtx} {vs ws : List Ty}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].Moveable D Δ ↔ ws[i].Moveable D Δ) :
    ((∀ v ∈ vs, v.Moveable D Δ) ↔ ∀ w ∈ ws, w.Moveable D Δ) ∧
      ∀ C : List Bool,
        (∀ j (hj : j < vs.length), C[j]? = some true → vs[j].Moveable D Δ) ↔
          ∀ j (hj : j < ws.length), C[j]? = some true → ws[j].Moveable D Δ := by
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

/-- The fields of the present variants of `V` and `V'`, related by pointwise premises. -/
private theorem variants_lookup_pair {V V' : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (h : Variants.lookup V n = some υs) : ∃ υs', Variants.lookup V' n = some υs' := by
  cases h' : Variants.lookup V' n with
  | none => rw [(hnone n).mpr h'] at h; cases h
  | some υs' => exact ⟨υs', rfl⟩

/-- Moveability of a set of variants travels along pointwise premises. -/
private theorem moveable_variants_of {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {τs τs' : List Ty} {V V' : List (Option (List Ty))}
    (hnone : ∀ n, Variants.lookup V' n = none ↔ Variants.lookup V n = none)
    (hlen : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Ty.Moveable D Δ υs[k] →
        Ty.Moveable D Δ υs'[k])
    (hm : Ty.Moveable D Δ (.variants T τs V)) : Ty.Moveable D Δ (.variants T τs' V') := by
  cases hm with
  | variants he hυs =>
      injection he with hT hτ hV
      subst hT hτ hV
      refine .variants rfl fun n υs' hn' k hk' => ?_
      obtain ⟨υs, hn⟩ := variants_lookup_pair hnone hn'
      have hl := hlen n υs υs' hn hn'
      exact h n υs υs' hn hn' k (by omega) hk' (hυs n υs hn k (by omega))
  | _ => cases ‹_ = _›

theorem Ty.LayoutEquivalent.isMoveable {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) (Δ : TyVarCtx) :
    v.Moveable D Δ ↔ w.Moveable D Δ := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      rw [Ty.isMoveable_tuple, Ty.isMoveable_tuple]
      exact (moveable_lists hlen ih).1
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.isMoveable_mutBorrow]
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Ty.isMoveable_fnPtr]
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.isMoveable_shrBorrow]
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      rw [Ty.isMoveable_mutLoan, Ty.isMoveable_mutLoan]
      exact and_congr Iff.rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      rw [Ty.isMoveable_shrLoan, Ty.isMoveable_shrLoan]
      exact and_congr Iff.rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Ty.isMoveable_resBorrow]
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      rw [Ty.isMoveable_resLoan, Ty.isMoveable_resLoan]
      exact and_congr Iff.rfl (and_congr Iff.rfl ihf)
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.isMoveable_box]
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      rw [Ty.isMoveable_adt, Ty.isMoveable_adt]
      exact and_congr Iff.rfl (exists_congr fun T_d => exists_congr fun C =>
        and_congr Iff.rfl (and_congr Iff.rfl
          (and_congr (by rw [hlen]) ((moveable_lists hlen ih).2 C))))
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      rw [Ty.isMoveable_cons, Ty.isMoveable_cons]
      exact (moveable_lists hlen ih).1
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Ty.isMoveable_bot]
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      rw [Ty.isMoveable_ifThenElse, Ty.isMoveable_ifThenElse]
      exact and_congr iha ihb
  | variants hv hw _ _ _ hnone hlenυ _ ih =>
      subst hv; subst hw
      exact ⟨moveable_variants_of (fun n => (hnone n).symm) hlenυ
          (fun n υs υs' h h' k hk hk' hx => (ih n υs υs' h h' k hk hk').mp hx),
        moveable_variants_of hnone (fun n υs' υs h' h => (hlenυ n υs υs' h h').symm)
          (fun n υs' υs h' h k hk' hk hx => (ih n υs υs' h h' k hk hk').mpr hx)⟩

/-- Copyability travels backwards along a layout equivalence: layout
    annotations play no role in it. -/
theorem Ty.LayoutEquivalent.copyable {D : DeclCtx} {v w : Ty}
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
      | adt he | cons he | variants he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he | variants he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrBorrow he =>
          cases he
          exact .shrBorrow rfl
      | lit he | var he | tuple he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he | variants he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrLoan he hc =>
          cases he
          exact .shrLoan rfl (ih hc)
      | lit he | var he | tuple he | shrBorrow he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he | variants he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he | variants he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he | variants he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | adt he hd' hC hlenτ hargs =>
          injection he with hT hαs hws
          subst hT hαs hws
          exact .adt rfl hd' hC (by omega) (fun j hj hj' => ih j hj (hargs j (by omega) hj'))
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | cons he | variants he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases hcopy with
      | cons he hc =>
          injection he with hT hn hus hws
          subst hT hn hus hws
          exact .cons rfl (fun k hk => ih k hk (hc k (by omega)))
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | variants he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he | variants he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases hcopy with
      | fnPtr he =>
          cases he
          exact .fnPtr rfl
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | adt he | cons he | variants he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases hcopy with
      | ifThenElse he hc hd =>
          cases he
          exact .ifThenElse rfl (iha hc) (ihb hd)
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | fnPtr he
      | adt he | cons he | variants he => cases he
  | variants hv hw _ _ _ hnone hlenυ _ ih =>
      subst hv; subst hw
      cases hcopy with
      | variants he hc =>
          injection he with hT hτ hV
          subst hT hτ hV
          refine .variants rfl fun n υs hn k hk => ?_
          obtain ⟨υs', hn'⟩ := variants_lookup_pair hnone hn
          have hl := hlenυ n υs υs' hn hn'
          exact ih n υs υs' hn hn' k hk (by omega) (hc n υs' hn' k (by omega))
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he

theorem Ty.LayoutEquivalent.copy {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {τ : Ty}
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
      | adt he | cons he | variants he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he =>
          cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrBorrow he ht =>
          cases he
          exact ⟨_, .shrBorrow rfl rfl, .shrBorrow rfl ht h⟩
      | lit he | var he | tuple he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he =>
          cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | shrLoan he hc =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih hc
          exact ⟨υ, .shrLoan rfl hυ, hr⟩
      | lit he | var he | tuple he | shrBorrow he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he =>
          cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he =>
          cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he =>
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
      | cons he | variants he =>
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
      | adt he | variants he =>
          cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases hcopy with
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he | fnPtr he
      | adt he | cons he | variants he =>
          cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases hcopy with
      | fnPtr he ht =>
          cases he
          subst ht
          exact ⟨_, .fnPtr rfl rfl, .fnPtr rfl rfl hlen hs h⟩
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | adt he | cons he | variants he =>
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
      | adt he | cons he | variants he =>
          cases he
  | @variants _ _ T τs τs' V V' hv hw hlenτ hτ hV hnone hlenυ _ ih =>
      subst hv; subst hw
      cases hcopy with
      | @variants _ _ _ _ _ W he ht hVW hnoneW hlenW hc =>
          injection he with hT hτs hVeq
          subst hT hτs hVeq ht
          have hex : ∀ n υs, Variants.lookup V n = some υs → ∀ k, k < υs.length → ∃ y,
              ∀ υs₀ υs' ws, Variants.lookup V n = some υs₀ → Variants.lookup V' n = some υs' →
                Variants.lookup W n = some ws → ∀ (hk : k < υs₀.length) (hk' : k < ws.length),
                  Copy D Δ υs₀[k] y ∧ LayoutEquivalent D y ws[k] := by
            intro n υs hn k hk
            obtain ⟨υs', hn'⟩ := variants_lookup_pair hnone hn
            obtain ⟨ws, hnw⟩ := variants_lookup_pair hnoneW hn'
            have hl₁ := hlenυ n υs υs' hn hn'
            have hl₂ := hlenW n υs' ws ⟨hn', hnw⟩
            obtain ⟨y, hy, hr⟩ := ih n υs υs' hn hn' k hk (by omega)
              (hc n υs' ws ⟨hn', hnw⟩ k (by omega) (by omega))
            refine ⟨y, fun υs₀ υs'' ws' h₀ h₁ h₂ hk₀ hk₁ => ?_⟩
            obtain rfl := Option.some.inj (hn.symm.trans h₀)
            obtain rfl := Option.some.inj (hn'.symm.trans h₁)
            obtain rfl := Option.some.inj (hnw.symm.trans h₂)
            exact ⟨hy, hr⟩
          obtain ⟨U, hUlen, hUnone, hU⟩ := Variants.exists_pointwise_choice hex
          have hpair : ∀ n υs us, Variants.lookup V n = some υs → Variants.lookup U n = some us →
              ∃ υs' ws, Variants.lookup V' n = some υs' ∧ Variants.lookup W n = some ws ∧
                us.length = υs.length ∧ υs.length = ws.length := by
            intro n υs us hn hu
            obtain ⟨υs', hn'⟩ := variants_lookup_pair hnone hn
            obtain ⟨ws, hnw⟩ := variants_lookup_pair hnoneW hn'
            exact ⟨υs', ws, hn', hnw, (hU n υs us hn hu).1,
              (hlenυ n υs υs' hn hn').trans (hlenW n υs' ws ⟨hn', hnw⟩)⟩
          have hUW : ∀ n, Variants.lookup U n = none ↔ Variants.lookup W n = none :=
            fun n => (hUnone n).symm.trans ((hnone n).trans (hnoneW n))
          refine ⟨.variants T τs U, .variants rfl rfl hUlen.symm hUnone
            (fun n υs us h => (hU n υs us h.1 h.2).1.symm) (fun n υs us h k hk hk' => ?_),
            .variants rfl rfl hlenτ hτ (by rw [hUlen, hV, hVW]) hUW
              (fun n us ws hu hw' => ?_) (fun n us ws hu hw' k hk hk' => ?_)⟩
          · obtain ⟨υs', ws, hn', hnw, -, hl⟩ := hpair n υs us h.1 h.2
            exact ((hU n υs us h.1 h.2).2 k hk' υs υs' ws h.1 hn' hnw hk (by omega)).1
          · obtain ⟨υs, hn⟩ := variants_lookup_pair (fun n => (hUnone n).symm) hu
            obtain ⟨υs', ws', hn', hnw, hl₁, hl₂⟩ := hpair n υs us hn hu
            obtain rfl := Option.some.inj (hnw.symm.trans hw')
            omega
          · obtain ⟨υs, hn⟩ := variants_lookup_pair (fun n => (hUnone n).symm) hu
            obtain ⟨υs', ws', hn', hnw, hl₁, hl₂⟩ := hpair n υs us hn hu
            obtain rfl := Option.some.inj (hnw.symm.trans hw')
            exact ((hU n υs us hn hu).2 k hk υs υs' _ hn hn' hw' (by omega) hk').2
      | lit he | var he | tuple he | shrBorrow he | shrLoan he | symbolic he | ifThenElse he
      | fnPtr he | adt he | cons he => cases he

end BorrowCheck.BC
