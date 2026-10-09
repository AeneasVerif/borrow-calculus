module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedReorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.substLifetimes_eq_subst
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

private theorem values_valid_layout {Γ : LftCtx}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length),
      vs[i].AllValidLifetimes Γ ↔ ws[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs ↔ Values.AllValidLifetimes Γ ws := by
  have hs : List.Forall₂
      (fun v w => v.AllValidLifetimes Γ ↔ w.AllValidLifetimes Γ) vs ws :=
    List.forall₂_of_length_eq_of_get hlen (fun i hi _ => h i hi)
  clear h hlen
  induction hs with
  | nil => rfl
  | cons hv hs ih => exact and_congr hv ih

theorem Value.LayoutEquivalent.allValidLifetimes
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (Γ : LftCtx) :
    v.AllValidLifetimes Γ ↔ w.AllValidLifetimes Γ := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      exact values_valid_layout hlen ih
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp ihf))
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      exact and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr ihp (and_congr ihc ihf)))
  | box hv hw h ih =>
      subst hv; subst hw
      exact ih
  | adt hv hw hα hlen hs ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl (values_valid_layout hlen ih)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      exact values_valid_layout hlen ih
  | bot hv hw hc =>
      subst hv; subst hw
      exact Iff.rfl
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      exact and_congr iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      exact and_congr (values_valid_layout hlen ihs) ih

private theorem forall_mem_iff_of_get {P Q : Value → Prop}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), P vs[i] ↔ Q ws[i]) :
    (∀ v ∈ vs, P v) ↔ (∀ w ∈ ws, Q w) := by
  have hs : List.Forall₂ (fun v w => P v ↔ Q w) vs ws :=
    List.forall₂_of_length_eq_of_get hlen (fun i hi _ => h i hi)
  clear h hlen
  induction hs with
  | nil => simp
  | cons hv hs ih => simp only [List.mem_cons, forall_eq_or_imp, hv, ih]

/-- The lifetimes inspected by `AllLiveLifetimes` are not in layout annotations,
    so the predicate is invariant under layout equivalence. -/
theorem Value.LayoutEquivalent.allLiveLifetimes
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (Γ : LftCtx) :
    v.AllLiveLifetimes Γ ↔ w.AllLiveLifetimes Γ := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.AllLiveLifetimes, Values.allLive_iff]
      exact forall_mem_iff_of_get hlen ih
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      exact and_congr Iff.rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp ihf))
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      exact and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr ihp (and_congr ihc ihf)))
  | box hv hw h ih =>
      subst hv; subst hw
      exact ih
  | adt hv hw hα hlen hs ih =>
      subst hv; subst hw
      simp only [Value.AllLiveLifetimes, Values.allLive_iff]
      exact and_congr Iff.rfl (forall_mem_iff_of_get hlen ih)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.AllLiveLifetimes, Values.allLive_iff]
      exact forall_mem_iff_of_get hlen ih
  | bot hv hw hc =>
      subst hv; subst hw
      exact Iff.rfl
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      exact and_congr iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.AllLiveLifetimes, Values.allLive_iff]
      exact and_congr (forall_mem_iff_of_get hlen ihs) ih

/-- Callability ignores layout annotations (the type arguments of constructor
    applications; `⊥` is never callable), so it is invariant under layout
    equivalence, for any notion of liveness invariant under it. -/
theorem Value.LayoutEquivalent.callableAt
    {D : DeclCtx} {Δ : TyVarCtx} {live : Option Lifetime → Prop} {allLive : Value → Prop}
    (hall : ∀ a b, LayoutEquivalent D a b → (allLive a ↔ allLive b))
    {v w : Value} (h : LayoutEquivalent D v w) :
    v.CallableAt D Δ live allLive ↔ w.CallableAt D Δ live allLive := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      exact forall_mem_iff_of_get hlen ih
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      exact and_congr Iff.rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.CallableAt]
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.CallableAt]
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      exact ih
  | @adt v w T T_d αs vs ws hv hw hT hlen hs ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      have hlive : (∀ a ∈ vs, allLive a) ↔ (∀ b ∈ ws, allLive b) :=
        forall_mem_iff_of_get hlen (fun i hi => hall _ _ (hs i hi))
      constructor
      · rintro ⟨T_d', hT', hC, hα, hal, hτ⟩
        refine ⟨T_d', hT', hC, hα, hlive.mp hal, ?_⟩
        intro j hj hc
        have hj' : j < vs.length := by omega
        exact (ih j hj').mp (hτ j hj' hc)
      · rintro ⟨T_d', hT', hC, hα, hal, hτ⟩
        refine ⟨T_d', hT', hC, hα, hlive.mpr hal, ?_⟩
        intro j hj hc
        exact (ih j hj).mpr (hτ j (by omega) hc)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      exact forall_mem_iff_of_get hlen ih
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.CallableAt]
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Value.CallableAt]
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.CallableAt]
      exact and_congr (forall_mem_iff_of_get hlen ihs) ih

theorem Value.LayoutEquivalent.callable
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value} (h : LayoutEquivalent D v w) :
    v.Callable D Δ Γ ↔ w.Callable D Δ Γ :=
  h.callableAt (fun _ _ hab => hab.allLiveLifetimes Γ)

theorem Value.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {v w u : Value} (h : LayoutEquivalent D v w)
    {Γ : LftCtx} (he : EndLifetimes D Γ w u) : EndLifetimes D Γ v u := by
  induction h generalizing u with
  | refl hv => subst hv; exact he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      cases he with
      | tuple he hu hl hh =>
          cases he
          exact .tuple rfl hu (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | adt he | cons he | mutBorrowDead he | mutBorrowLive he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases he with
      | mutBorrowDead he hu hd hep hec =>
          cases he
          exact .mutBorrowDead rfl hu hd (ihp hep) (ihc hec)
      | mutBorrowLive he hu hl hep hec =>
          cases he
          exact .mutBorrowLive rfl hu hl (ihp hep) (ihc hec)
      | lit he | var he | tuple he | adt he | cons he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases he with
      | shrBorrowDead he hu hd hh =>
          cases he
          exact .shrBorrowDead rfl hu hd (ih hh)
      | shrBorrowLive he hu hl hh =>
          cases he
          exact .shrBorrowLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases he with
      | mutLoanDead he hu hd hh =>
          cases he
          exact .mutLoanDead rfl hu hd (ih hh)
      | mutLoanLive he hu hl hh =>
          cases he
          exact .mutLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases he with
      | shrLoanDead he hu hd hh =>
          cases he
          exact .shrLoanDead rfl hu hd (ih hh)
      | shrLoanLive he hu hl hh =>
          cases he
          exact .shrLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases he with
      | resBorrow he hu hα hβ hep hef =>
          cases he
          exact .resBorrow rfl hu hα hβ (ihp hep) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resLoan he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases he with
      | resLoan he hu hα hβ hep hec hef =>
          cases he
          exact .resLoan rfl hu hα hβ (ihp hep) (ihc hec) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases he with
      | box he hu hh =>
          cases he
          exact .box rfl hu (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases he with
      | adt he hu hl hh =>
          cases he
          exact .adt rfl hu (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | tuple he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases he with
      | cons he hu hlt hh hlf hf =>
          cases he
          exact .cons rfl hu (hlent.trans hlt)
            (fun i hi => (ht i hi).trans (hh i (by omega)))
            (hlen.trans hlf) (fun i hi => ih i hi (hf i (by omega)))
      | lit he | var he | tuple he | adt he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases he with
      | bot he hu hh =>
          cases he
          exact .bot rfl hu (hc.trans hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | symbolic he | ifThenElse he | fnPtr he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases he with
      | ifThenElse he hu hh₀ hh₁ =>
          cases he
          exact .ifThenElse rfl hu (iha hh₀) (ihb hh₁)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | fnPtr he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases he with
      | fnPtr he hu hl hh hτ =>
          cases he
          exact .fnPtr rfl hu (hlen.trans hl) (fun i hi => ihs i hi (hh i (by omega))) (ih hτ)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he => cases he

private theorem endable_lists_layout {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].Endable D Δ Γ → ws[i].Endable D Δ Γ) :
    (Values.EndableAll D Δ Γ vs → Values.EndableAll D Δ Γ ws) ∧
      ∀ C, Values.EndableSel D Δ Γ vs C → Values.EndableSel D Δ Γ ws C := by
  have hs : List.Forall₂ (fun v w => v.Endable D Δ Γ → w.Endable D Δ Γ) vs ws :=
    List.forall₂_of_length_eq_of_get hlen (fun i hi _ => h i hi)
  clear h hlen
  induction hs with
  | nil => exact ⟨id, fun C => id⟩
  | cons hv hs ih =>
      refine ⟨fun h => ⟨hv h.1, ih.1 h.2⟩, ?_⟩
      intro C
      cases C with
      | nil => exact id
      | cons b bs => exact fun h => ⟨fun hb => hv (h.1 hb), ih.2 bs h.2⟩

theorem Value.LayoutEquivalent.endable {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx} {Γ : LftCtx},
      v.WellFormed D Δ → w.WellFormed D Δ →
      v.Endable D Δ Γ → w.Endable D Δ Γ := by
  induction h with
  | refl he =>
      subst he
      intro Δ Γ hv hw he
      exact he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      exact (endable_lists_layout hlen (fun i hi => ih i hi
        (hv _ (List.getElem_mem hi)) (hw _ (List.getElem_mem (by omega))))).1 he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      have hps := hp.subtype hD Δ Γ ∅ hv.2.1 hw.2.1
      have hcs := hc.subtype hD Δ Γ ∅ hv.2.2 hw.2.2
      exact ⟨fun hd => hcs.2.trans ((he.1 hd).trans hps.1),
        ihc hv.2.2 hw.2.2 he.2⟩
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      trivial
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      exact ih hv hw he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      exact ih hv hw he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      have hps := hp.subtype hD Δ Γ ∅ hv.2.1 hw.2.1
      have hfs := hf.subtype hD Δ Γ ∅ hv.2.2 hw.2.2
      exact ⟨ihp hv.2.1 hw.2.1 he.1,
        fun hd => hps.2.trans ((he.2 hd).trans hfs.1)⟩
  | @resLoan v w α β p p' c c' f f' hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      have hmb : LayoutEquivalent D (.mutBorrow α p c) (.mutBorrow α p' c') :=
        .mutBorrow rfl rfl hp hc
      have hvm : WellFormed D Δ (.mutBorrow α p c) := by
        simp only [Value.WellFormed]
        exact ⟨hv.1, hv.2.2.1, hv.2.2.2.1⟩
      have hwm : WellFormed D Δ (.mutBorrow α p' c') := by
        simp only [Value.WellFormed]
        exact ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
      have hb : LayoutEquivalent D (.bot (.mutBorrow α p c)) (.bot (.mutBorrow α p' c')) :=
        .bot rfl rfl (hmb.compat hD hvm hwm)
      have hms := hmb.subtype hD Δ Γ ∅ hvm hwm
      have hvb : WellFormed D Δ (.bot (.mutBorrow α p c)) := by
        simpa only [Value.WellFormed] using hvm
      have hwb : WellFormed D Δ (.bot (.mutBorrow α p' c')) := by
        simpa only [Value.WellFormed] using hwm
      have hbs := hb.subtype hD Δ Γ ∅ hvb hwb
      exact ⟨ihc hv.2.2.2.1 hw.2.2.2.1 he.1,
        ihf hv.2.2.2.2 hw.2.2.2.2 he.2.1,
        fun hd => hms.2.trans ((he.2.2 hd).trans hbs.1)⟩
  | box hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      exact ih hv hw he
  | @adt v w T T_d αs vs ws hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      obtain ⟨T_d', hd', he⟩ := he
      refine ⟨T_d', hd', ?_⟩
      by_cases hp : AdtLftPending Γ αs
      · simp only [hp, ↓reduceIte] at he ⊢
        exact (LayoutEquivalent.adt rfl rfl hd hlen hs).forgettable hD hv hw he
      · simp only [hp, ↓reduceIte] at he ⊢
        simp only [Value.WellFormed] at hv hw
        exact (endable_lists_layout hlen (fun i hi => ih i hi
          (hv.2 _ (List.getElem_mem hi)) (hw.2 _ (List.getElem_mem (by omega))))).2
            T_d'.forget he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := WellFormed.cons_iff.mp hv
      have hw' := WellFormed.cons_iff.mp hw
      exact (endable_lists_layout hlen (fun i hi => ih i hi
        (hv'.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega))))).1 he
  | bot hv hw hc =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      trivial
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      simp only [Value.WellFormed] at hv hw
      exact ⟨iha hv.2.1 hw.2.1 he.1, ihb hv.2.2 hw.2.2 he.2⟩
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      trivial

theorem Env.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {Γ : LftCtx} {Ω_a Ω Ω' : Env}
    (h : LayoutEquivalent D Ω_a Ω) (he : EndLifetimes D Γ Ω Ω') :
    EndLifetimes D Γ Ω_a Ω' := by
  unfold LayoutEquivalent EndLifetimes at *
  generalize Ω_a.bindings = ps, Ω.bindings = qs, Ω'.bindings = rs at *
  induction h generalizing rs with
  | nil =>
      cases he with
      | nil => exact .nil
  | cons hp hs ih =>
      cases he with
      | cons hq ht =>
          exact .cons ⟨hp.1.trans hq.1, hp.2.endLifetimes_left hq.2⟩ (ih _ ht)

theorem Env.LayoutEquivalent.endable
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ)
    (he : BC.Endable D Δ Γ Ω) : BC.Endable D Δ Γ Ω' := by
  unfold LayoutEquivalent BC.Endable at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil =>
      intro p hp
      cases hp
  | cons hp hs ih =>
      intro p hmem
      cases hmem with
      | head =>
          exact hp.2.endable hD (hw _ (List.mem_cons_self ..))
            (hw' _ (List.mem_cons_self ..)) (he _ (List.mem_cons_self ..))
      | tail p hmem =>
          exact ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
            (fun q hq => hw' q (List.mem_cons_of_mem _ hq))
            (fun q hq => he q (List.mem_cons_of_mem _ hq)) p hmem

theorem Value.LayoutEquivalent.substSymbols
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (ρ : SymbolId → SymbolId) :
    LayoutEquivalent D (v.substSymbols ρ) (w.substSymbols ρ) := by
  induction h with
  | refl he => exact .refl (congrArg (Value.substSymbols ρ) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .adt rfl rfl hd (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .cons rfl rfl hlent ht (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .bot rfl rfl hc
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .ifThenElse rfl rfl iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.substSymbols]
      exact .fnPtr rfl rfl (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ihs i (by simpa using hi)) ih

theorem Value.LayoutEquivalent.subst
    {D : DeclCtx} {v w : Value} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) (σ : Subst) :
    ∀ {Δ : TyVarCtx}, v.WellFormed D Δ → w.WellFormed D Δ →
      LayoutEquivalent D (v.subst σ) (w.subst σ) := by
  induction h with
  | refl he =>
      intro Δ hv hw
      exact .refl (congrArg (Value.subst σ) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ih i hi (hv _ (List.getElem_mem hi)) (hw _ (List.getElem_mem (by omega)))
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .mutBorrow rfl rfl (ihp hv.2.1 hw.2.1) (ihc hv.2.2 hw.2.2)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .shrBorrow rfl rfl (ih hv hw)
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .mutLoan rfl rfl (ih hv hw)
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .shrLoan rfl rfl (ih hv hw)
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .resBorrow rfl rfl (ihp hv.2.1 hw.2.1) (ihf hv.2.2 hw.2.2)
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .resLoan rfl rfl (ihp hv.2.2.1 hw.2.2.1)
        (ihc hv.2.2.2.1 hw.2.2.2.1) (ihf hv.2.2.2.2 hw.2.2.2.2)
  | box hv hw h ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .box rfl rfl (ih hv hw)
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      refine .adt rfl rfl hd (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ih i hi (hv.2 _ (List.getElem_mem hi)) (hw.2 _ (List.getElem_mem (by omega)))
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      have hv' := WellFormed.cons_iff.mp hv
      have hw' := WellFormed.cons_iff.mp hw
      refine .cons rfl rfl (by simpa using hlent) ?_ (by simpa using hlen) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map] using
          LLBCA.Call.compat_subst hD (hv'.1 _ (List.getElem_mem hi)).arityOk (ht i hi)
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map] using
          ih i hi (hv'.2.2 _ (List.getElem_mem hi))
            (hw'.2.2 _ (List.getElem_mem (by omega)))
  | bot hv hw hc =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .bot rfl rfl (LLBCA.Call.compat_subst hD hv.arityOk hc)
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      simp only [Value.WellFormed] at hv hw
      exact .ifThenElse rfl rfl (iha hv.2.1 hw.2.1) (ihb hv.2.2 hw.2.2)
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Δ hv hw
      simp only [Value.subst]
      rw [Value.WellFormed.fnPtr_iff] at hv hw
      refine .fnPtr rfl rfl (by simpa using hlen) ?_ (ih hv.2 hw.2)
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihs i hi (hv.1 _ (List.getElem_mem hi)) (hw.1 _ (List.getElem_mem (by omega)))

theorem Value.LayoutEquivalent.substLifetimes
    {D : DeclCtx} {Δ : TyVarCtx} {v w : Value} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) (ρ : Lifetime → Lifetime)
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    LayoutEquivalent D (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  rw [LLBCA.Call.substLifetimes_eq_subst, LLBCA.Call.substLifetimes_eq_subst]
  exact h.subst hD _ hv hw

theorem Env.LayoutEquivalent.substLifetimes
    {D : DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : LayoutEquivalent D Ω Ω') (ρ : Lifetime → Lifetime)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) :
    LayoutEquivalent D (Ω.substLifetimes ρ) (Ω'.substLifetimes ρ) := by
  unfold LayoutEquivalent Env.substLifetimes at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substLifetimes hD ρ
        (hw _ (List.mem_cons_self ..)) (hw' _ (List.mem_cons_self ..))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw' p (List.mem_cons_of_mem _ hp)))

theorem Value.LayoutEquivalent.eq_of_lit_right
    {D : DeclCtx} {v : Value} {l : Literal.Ty}
    (h : LayoutEquivalent D v (.lit l)) : v = .lit l := by
  cases h with
  | refl he => exact he
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw
  | adt hv hw | cons hv hw | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem Value.LayoutEquivalent.eq_of_symbolic_right
    {D : DeclCtx} {v : Value} {s : SymbolId} {l : Literal.Ty}
    (h : LayoutEquivalent D v (.symbolic s l)) : v = .symbolic s l := by
  cases h with
  | refl he => exact he
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw
  | adt hv hw | cons hv hw | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem DirectReorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', DirectReorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  suffices h : ∃ Ω_a', DirectReorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' from by
    obtain ⟨Ω_a', he, hr⟩ := h
    exact ⟨Ω_a', he, hr, LLBCA.Call.directReorg_wellFormed hD he hwa⟩
  cases he with
  | endLifetimes hg hend hfinish hΓ =>
      exact ⟨Ω', .endLifetimes hg (hr.symm.endable hD hw hwa hend)
        (hr.endLifetimes_left hfinish) hΓ, .refl Ω'⟩
  | subtype hΓ hs hv =>
      exact ⟨Ω', .subtype hΓ (hr.subtype_left hD hwa hw hs) hv, .refl Ω'⟩
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨Ω_a, .equiv hle hge rfl, hr⟩
  | freshLifetime hf hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_a, .freshLifetime hf hΓ rfl, hr⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_a, .addConstraint hα hβ hΓ rfl, hr⟩
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ω'
      exact ⟨_, .collapseLifetimes hm he hn hf hΓ rfl,
        hr.substLifetimes hD _ hwa hw⟩
  | substLifetimes hi hf hΓ hΩ =>
      subst Ω'
      exact ⟨_, .substLifetimes hi hf hΓ rfl,
        hr.substLifetimes hD _ hwa hw⟩
  | freshSymbolic hf ha hwrite hΓ =>
      obtain ⟨v, ha', hv⟩ := hr.access ha
      obtain rfl := hv.eq_of_lit_right
      obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.refl rfl) hwrite
      exact ⟨Ω_a', .freshSymbolic (hr.symbols ▸ hf) ha' hwrite' hΓ, hr'⟩
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl hv hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compat hD hv' hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl hτ (.refl rfl)) hwrite
      exact ⟨Ω_a', .addIfThenElseTrue hg' ha' hc' hl hv hwrite' hΓ, hr'⟩
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl hv hwrite hΓ =>
      obtain ⟨guard, hg', hguard⟩ := hr.access hg
      obtain rfl := hguard.eq_of_symbolic_right
      obtain ⟨v, ha', hτ⟩ := hr.access ha
      have hv' := LLBCA.Call.envAccess_wellFormed hwa ha'
      have hτw := LLBCA.Call.envAccess_wellFormed hw ha
      have hc' := (hτ.compat hD hv' hτw).trans hc
      obtain ⟨Ω_a', hwrite', hr'⟩ :=
        hr.write (.ifThenElse rfl rfl (.refl rfl) hτ) hwrite
      exact ⟨Ω_a', .addIfThenElseFalse hg' ha' hc' hl hv hwrite' hΓ, hr'⟩

theorem Reorg.layoutEquivalent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' Ω_a : Env}
    (hD : D.WellFormed) (he : Reorg D Δ Γ Ω Γ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : Env.LayoutEquivalent D Ω_a Ω) :
    ∃ Ω_a', Reorg D Δ Γ Ω_a Γ' Ω_a' ∧
      Env.LayoutEquivalent D Ω_a' Ω' ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  have key : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen (fun s t : LftCtx × Env =>
        DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      (∀ p ∈ s.2.bindings, p.2.WellFormed D Δ) →
      ∀ Ω_a, (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
      Env.LayoutEquivalent D Ω_a s.2 →
      ∃ Ω_a', Reorg D Δ s.1 Ω_a t.1 Ω_a' ∧
        Env.LayoutEquivalent D Ω_a' t.2 ∧
        (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormed D Δ) := by
    intro s t h
    induction h with
    | refl =>
        intro hw Ω_a hwa hr
        exact ⟨Ω_a, .refl, hr, hwa, hw⟩
    | tail hpre hstep ih =>
        intro hw Ω_a hwa hr
        obtain ⟨Ω_i, hi, hri, hwi, hws⟩ := ih hw Ω_a hwa hr
        obtain ⟨Ω_a', he', hr', hw'⟩ := hstep.layoutEquivalent hD hws hwi hri
        exact ⟨Ω_a', hi.tail he', hr', hw',
          LLBCA.Call.directReorg_wellFormed hD hstep hws⟩
  obtain ⟨Ω_a', he', hr', hw', hwsource⟩ := key he hw Ω_a hwa hr
  exact ⟨Ω_a', he', hr', hw'⟩

theorem Value.LayoutEquivalent.shrBorrow_right
    {D : DeclCtx} {v w : Value} {α : Option Lifetime}
    (h : LayoutEquivalent D v (.shrBorrow α w)) :
    ∃ u, v = .shrBorrow α u ∧ LayoutEquivalent D u w := by
  cases h with
  | refl he => exact ⟨w, he, .refl rfl⟩
  | shrBorrow hv hw hh =>
      cases hw
      exact ⟨_, hv, hh⟩
  | tuple hv hw | mutBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem Value.LayoutEquivalent.fnPtr_right
    {D : DeclCtx} {v : Value} {τs : List Value} {τ : Value}
    (h : LayoutEquivalent D v (.fnPtr τs τ)) :
    ∃ τs' τ', v = .fnPtr τs' τ' ∧ τs'.length = τs.length ∧
      (∀ (i : Nat) τ₀, τs'[i]? = some τ₀ → ∃ τ₁, τs[i]? = some τ₁ ∧ LayoutEquivalent D τ₀ τ₁) ∧
      LayoutEquivalent D τ' τ := by
  cases h with
  | refl he =>
      refine ⟨τs, τ, he, rfl, ?_, .refl rfl⟩
      intro i τ₀ hget
      exact ⟨τ₀, hget, .refl rfl⟩
  | fnPtr hv hw hlen hs ht =>
      cases hw
      refine ⟨_, _, hv, hlen, ?_, ht⟩
      intro i τ₀ hget
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ⟨_, List.getElem?_eq_getElem (by omega), hs i hi⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw => cases hw

theorem Value.LayoutEquivalent.shrLoan_right
    {D : DeclCtx} {v w : Value} {α : Option Lifetime}
    (h : LayoutEquivalent D v (.shrLoan α w)) :
    ∃ u, v = .shrLoan α u ∧ LayoutEquivalent D u w := by
  cases h with
  | refl he => exact ⟨w, he, .refl rfl⟩
  | shrLoan hv hw hh =>
      cases hw
      exact ⟨_, hv, hh⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem Value.LayoutEquivalent.box_right
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v (.box w)) :
    ∃ u, v = .box u ∧ LayoutEquivalent D u w := by
  cases h with
  | refl he => exact ⟨w, he, .refl rfl⟩
  | box hv hw hh =>
      cases hw
      exact ⟨_, hv, hh⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private related_operand_chain
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands

theorem value_subst_identity (v : BC.Value) :
    v.subst ⟨id, BC.Value.var⟩ = v := by
  apply BC.Value.rec
    (motive_1 := fun v => v.subst ⟨id, BC.Value.var⟩ = v)
    (motive_2 := fun vs => vs.map (BC.Value.subst ⟨id, BC.Value.var⟩) = vs)
    (t := v)
  case lit | var | symbolic =>
    intros
    simp only [BC.Value.subst]
  case tuple =>
    intro vs ih
    simp only [BC.Value.subst, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [BC.Value.subst, Option.map_id, id_eq, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih
    simp only [BC.Value.subst, Option.map_id, id_eq, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Value.subst, Option.map_id, id_eq, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.subst, Option.map_id, id_eq, ihp, ihc, ihf]
  case box | bot =>
    intro v ih
    simp only [BC.Value.subst, ih]
  case adt =>
    intro T αs vs ih
    simp only [BC.Value.subst, Option.map_id, List.map_id, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [BC.Value.subst, iht, ihv]
  case ifThenElse =>
    intro s left right ihl ihr
    simp only [BC.Value.subst, ihl, ihr]
  case fnPtr =>
    intro τs τ ihs ih
    simp only [BC.Value.subst, ihs, ih]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, ih, ihs]

theorem evalOp_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (hD : D.WellFormed) (he : BC.EvalOp D Δ Γ Ω op τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    τ.WellFormed D Δ ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ := by
  have hm : FrozenForget.LftMorphism
      (Option.map (BC.Subst.applyLft ⟨id, BC.Value.var⟩)) Γ Γ := by
    refine ⟨rfl, ?_, ?_⟩
    · intro α β hl
      change BC.LftLe Γ (α.map id) (β.map id)
      simpa only [Option.map_id, id_eq] using hl
    · intro α hd
      change BC.LftDead Γ (α.map id)
      simpa only [Option.map_id, id_eq] using hd
  exact (evalOp_subst hD hm (fun α ha => ha)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v w hc => by simpa only [value_subst_identity] using hc) he hw).2

theorem evalOp_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalOp D Δ Γ Ω op τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ τ_a Ω_a', BC.EvalOp D Δ Γ Ω_a (operandWithSymbols ρ op) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      τ_a.WellFormed D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ := by
  suffices h : ∃ τ_a Ω_a', BC.EvalOp D Δ Γ Ω_a (operandWithSymbols ρ op) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) from by
    obtain ⟨τ_a, Ω_a', he, hτ, hΩ⟩ := h
    obtain ⟨hwτ, hwΩ⟩ := evalOp_wellFormed hD he hwa
    exact ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩
  induction he generalizing Ω_a with
  | move hop ha hm hwrite =>
      subst hop
      rename_i Ω₀ τ₀ Ω₁ p π
      simp only [operandWithSymbols]
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwτ := envAccess_wellFormed hw ha
      have hwv := envAccess_wellFormed hwa ha'
      have hc := (hv.compat hD hwv (hwτ.substSymbols ρ)).trans
        (hwτ.compat_substSymbols ρ).symm
      have hbot : BC.Value.LayoutEquivalent D (.bot v) ((BC.Value.bot τ₀).substSymbols ρ) := by
        simp only [BC.Value.substSymbols]
        exact .bot rfl rfl hc
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write hbot (hwrite.substSymbols ρ)
      have hm' := (hv.isMoveable Δ).mpr ((BC.Value.isMoveable_substSymbols _ ρ).mpr hm)
      exact ⟨v, Ω_a', .move rfl ha' hm' hwrite', hv, hΩ⟩
  | copy hop ha hc hΩ =>
      subst hop; subst hΩ
      simp only [operandWithSymbols]
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      obtain ⟨w, hc', hw⟩ := hv.copy (hc.substSymbols ρ)
      exact ⟨w, Ω_a, .copy rfl ha' hc' rfl, hw, hr⟩
  | lit hop hτ hΩ =>
      subst hop; subst hτ; subst hΩ
      simp only [operandWithSymbols]
      refine ⟨_, Ω_a, .lit rfl rfl rfl, ?_, hr⟩
      simp only [BC.Literal.Val.toType, BC.Value.substSymbols]
      exact .refl rfl
  | literalValue hop hτ hΩ =>
      subst hop; subst hτ; subst hΩ
      simp only [operandWithSymbols]
      refine ⟨_, Ω_a, .literalValue rfl rfl rfl, ?_, hr⟩
      simp only [BC.Value.substSymbols]
      exact .refl rfl
  | tuple hop hτ henv hzero hlast htypes hs ih =>
      subst hop; subst hτ
      rename_i Ω Ω' ops vs Ωs
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hwk => (evalOp_wellFormed hD (hs k hk) hwk).2)
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ p ∈ E.bindings, p.2.WellFormed D Δ) ∧
          BC.Env.LayoutEquivalent D E (Ωs[i.val].substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E (operandWithSymbols ρ ops[i.val]) v E' ∧
          BC.Value.LayoutEquivalent D v (vs[i.val].substSymbols ρ))
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hr'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv⟩, (evalOp_wellFormed hD he hi.1).2, hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      refine ⟨.tuple (List.ofFn ts), Es ⟨ops.length, by omega⟩, ?_, ?_, ?_⟩
      · simp only [operandWithSymbols]
        refine .tuple (Ωs := List.ofFn Es) rfl rfl ?_ ?_ ?_ ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
        · simpa using hEs
        · simp only [List.getElem_ofFn, List.length_map]
        · simp only [List.length_ofFn, List.length_map]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using
            (hPs ⟨i, by simpa only [List.length_map] using hi⟩).1
      · simp only [BC.Value.substSymbols]
        refine .tuple rfl rfl ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2
  | cons hop hτ hd hn hα hty hαlive hargsWF
      henv hzero hlast htypes hs hf hlenf hcompat ih =>
      subst hop; subst hτ
      rename_i Ω Ω' T n αs τargs ops vs τf Ωs T_d
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hwk => (evalOp_wellFormed hD (hs k hk) hwk).2)
      have hvals : ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD (hs k (by omega)) (hstates k (by omega))).1
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ p ∈ E.bindings, p.2.WellFormed D Δ) ∧
          BC.Env.LayoutEquivalent D E (Ωs[i.val].substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E (operandWithSymbols ρ ops[i.val]) v E' ∧
          BC.Value.LayoutEquivalent D v (vs[i.val].substSymbols ρ) ∧ v.WellFormed D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hr'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          obtain ⟨hwv, hwE'⟩ := evalOp_wellFormed hD he hi.1
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      have hfields : ∀ i (hi : i < vs.length),
          BC.Compat D τf[i] (ts ⟨i, by omega⟩) := by
        intro i hi
        have hwv := hvals i hi
        have hc := ((hPs ⟨i, by omega⟩).2.1.compat hD (hPs ⟨i, by omega⟩).2.2
          (hwv.substSymbols ρ)).symm
        exact (hcompat i hi).trans ((hwv.compat_substSymbols ρ).trans hc)
      refine ⟨.cons T n τargs (List.ofFn ts), Es ⟨ops.length, by omega⟩, ?_, ?_, ?_⟩
      · simp only [operandWithSymbols]
        refine .cons (Ωs := List.ofFn Es) (τf := τf)
          rfl rfl hd hn hα hty hαlive hargsWF ?_ ?_ ?_ ?_ ?_ hf ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
        · simpa using hEs
        · simp only [List.getElem_ofFn, List.length_map]
        · simp only [List.length_ofFn, List.length_map]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using
            (hPs ⟨i, by simpa only [List.length_map] using hi⟩).1
        · simp only [List.length_ofFn]
          omega
        · intro i hi
          simpa only [List.getElem_ofFn] using
            hfields i (by simp only [List.length_ofFn] at hi; omega)
      · simp only [BC.Value.substSymbols]
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2.1
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2

theorem evalRv_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (hD : D.WellFormed) (he : BC.EvalRv D Δ Γ Ω rv τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    τ.WellFormed D Δ ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ := by
  have hm : FrozenForget.LftMorphism
      (Option.map (BC.Subst.applyLft ⟨id, BC.Value.var⟩)) Γ Γ := by
    refine ⟨rfl, ?_, ?_⟩
    · intro α β hl
      change BC.LftLe Γ (α.map id) (β.map id)
      simpa only [Option.map_id, id_eq] using hl
    · intro α hd
      change BC.LftDead Γ (α.map id)
      simpa only [Option.map_id, id_eq] using hd
  exact (evalRv_subst hD hm (fun α ha => ha)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v w hc => by simpa only [value_subst_identity] using hc)
    (fun v w _ _ hs => by simpa only [value_subst_identity] using hs)
    (fun v inside _ hf => by simpa only [value_subst_identity] using hf)
    (fun v _ hc => by simpa only [value_subst_identity] using hc) he hw).2

theorem evalRv_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalRv D Δ Γ Ω rv τ Ω') (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbols ρ rv) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      τ_a.WellFormed D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ := by
  suffices h : ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a (rvalueWithSymbols ρ rv) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) from by
    obtain ⟨τ_a, Ω_a', he, hτ, hΩ⟩ := h
    obtain ⟨hwτ, hwΩ⟩ := evalRv_wellFormed hD he hwa
    exact ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩
  cases he with
  | op hrv hop =>
      subst hrv
      obtain ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw Ω_a hwa hr
      simp only [rvalueWithSymbols]
      exact ⟨τ_a, Ω_a', .op rfl he, hτ, hΩ⟩
  | mutBorrow hrv ha hc hl hb hge hwrite hτ =>
      subst hrv; subst hτ
      rename_i p τ_c τ_p π α β
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwp := (hc.wellFormed_iff hD).mpr hwc
      have hwv := envAccess_wellFormed hwa ha'
      have hc' := (hc.substSymbols hwp hwc ρ).trans
        (hv.compat hD hwv (hwc.substSymbols ρ)).symm
      have hl' := (allValidLifetimes_substSymbols ρ _ _).mpr hl
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write (.refl rfl) (hwrite.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hwrite'
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .mutBorrow rfl ha' hc' hl' hb hge hwrite' rfl,
        .mutBorrow rfl rfl (.refl rfl) hv, hΩ⟩
  | resBorrow hrv hτ ha hα hβ hge hpc hpf hlp hlf hwrite =>
      subst hrv; subst hτ
      rename_i p τ_p τ_c τ_f π α β
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwp := (hpc.wellFormed_iff hD).mpr hwc
      have hwf := (hpf.wellFormed_iff hD).mp hwp
      have hwv := envAccess_wellFormed hwa ha'
      have hpc' := (hpc.substSymbols hwp hwc ρ).trans
        (hv.compat hD hwv (hwc.substSymbols ρ)).symm
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ :=
        hr.write (.resLoan rfl rfl (.refl rfl) hv (.refl rfl)) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .resBorrow rfl rfl ha' hα hβ hge hpc'
        (hpf.substSymbols hwp hwf ρ)
        ((allValidLifetimes_substSymbols ρ _ _).mpr hlp)
        ((allValidLifetimes_substSymbols ρ _ _).mpr hlf) hwrite', .refl rfl, hΩ⟩
  | shrBorrowFresh hrv ha hb hge hss hl hwrite hτ =>
      subst hrv; subst hτ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      have hwc := envAccess_wellFormed hw ha
      have hwv := envAccess_wellFormed hwa ha'
      have hbridge := (hv.subtype hD Δ Γ ∅ hwv (hwc.substSymbols ρ)).1.toShared hD hwv
      have hss' := BC.SharedSubtype.transRule hbridge (hss.substSymbols_of_compat hD
        (fun h => h.compat_substSymbols ρ) hwc)
      have hwriteρ := hwrite.substSymbols ρ
      simp only [BC.Value.substSymbols] at hwriteρ
      obtain ⟨Ω_a', hwrite', hΩ⟩ :=
        hr.write (.shrLoan rfl rfl hv) hwriteρ
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .shrBorrowFresh rfl ha' hb hge hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) hwrite' rfl, .refl rfl, hΩ⟩
  | shrBorrowBorrow hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrBorrow_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbols ρ)
      have hroot := envAccess_wellFormed hwa ha'
      simp only [BC.Value.WellFormed] at hroot
      have hwv := read_wellFormed (access_read hproj') hroot
      have hwroot := envAccess_wellFormed hw ha
      simp only [BC.Value.WellFormed] at hwroot
      have hws := read_wellFormed (access_read hproj) hwroot
      have hbridge := (hwrel.subtype hD Δ Γ ∅ hwv (hws.substSymbols ρ)).1.toShared hD hwv
      have hss' := BC.SharedSubtype.transRule hbridge (hss.substSymbols_of_compat hD
        (fun h => h.compat_substSymbols ρ) hws)
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a, .shrBorrowBorrow rfl ha' hb hge hproj' hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) rfl rfl, .refl rfl, hr⟩
  | shrBorrowLoan hrv ha hb hge hproj hss hl hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.shrLoan_right
      obtain ⟨w, hproj', hwrel⟩ := hu.access (hproj.substSymbols ρ)
      have hroot := envAccess_wellFormed hwa ha'
      simp only [BC.Value.WellFormed] at hroot
      have hwv := read_wellFormed (access_read hproj') hroot
      have hwroot := envAccess_wellFormed hw ha
      simp only [BC.Value.WellFormed] at hwroot
      have hws := read_wellFormed (access_read hproj) hwroot
      have hbridge := (hwrel.subtype hD Δ Γ ∅ hwv (hws.substSymbols ρ)).1.toShared hD hwv
      have hss' := BC.SharedSubtype.transRule hbridge (hss.substSymbols_of_compat hD
        (fun h => h.compat_substSymbols ρ) hws)
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a, .shrBorrowLoan rfl ha' hb hge hproj' hss'
        ((allValidLifetimes_substSymbols ρ _ _).mpr hl) rfl rfl, .refl rfl, hr⟩
  | boolNeg hrv he hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, hwv, hwΩ⟩ :=
        evalOp_renameSymbols_layout ρ hD he hw Ω_a hwa hr
      simp only [BC.Value.substSymbols] at hv
      obtain rfl := hv.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .boolNeg rfl he' rfl, .refl rfl, hΩ⟩
  | u32Add hrv he₁ he₂ hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω₁, he₁', hv, hΩ₁, hwv, hwΩ₁⟩ :=
        evalOp_renameSymbols_layout ρ hD he₁ hw Ω_a hwa hr
      obtain ⟨w, Ω₂, he₂', hwrel, hΩ₂, hww, hwΩ₂⟩ :=
        evalOp_renameSymbols_layout ρ hD he₂ (evalOp_wellFormed hD he₁ hw).2
          Ω₁ hwΩ₁ hΩ₁
      simp only [BC.Value.substSymbols] at hv hwrel
      obtain rfl := hv.eq_of_lit_right
      obtain rfl := hwrel.eq_of_lit_right
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω₂, .u32Add rfl he₁' he₂' rfl, .refl rfl, hΩ₂⟩
  | new hrv he hτ =>
      subst hrv; subst hτ
      obtain ⟨v, Ω_a', he', hv, hΩ, hwv, hwΩ⟩ :=
        evalOp_renameSymbols_layout ρ hD he hw Ω_a hwa hr
      simp only [rvalueWithSymbols, BC.Value.substSymbols]
      exact ⟨_, Ω_a', .new rfl he' rfl, .box rfl rfl hv, hΩ⟩
  | fnPtr hrv hf hlα hlτ hs hsig hαs hτl hτw hcons hmove hforget hcall hcallsig hτ hΩ =>
      subst hrv; subst hΩ; subst hsig; subst hs; subst hτ
      have hτsym : ∀ τ ∈ _, BC.Value.symbols τ = ∅ := hsym
      simp only [rvalueWithSymbols]
      refine ⟨_, Ω_a, .fnPtr rfl hf hlα hlτ rfl rfl hαs hτl hτw hcons hmove hforget hcall
        hcallsig rfl rfl, ?_, hr⟩
      rw [BC.Value.substSymbols_eq_self_of_symbols _ (BC.FunDecl.sig_symbols (hD.2 _ _ hf) hτsym)]
      exact .refl rfl

theorem env_layout_substSymbols
    {D : BC.DeclCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω') (ρ : SymbolId → SymbolId) :
    BC.Env.LayoutEquivalent D (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold BC.Env.LayoutEquivalent BC.Env.substSymbols at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.substSymbols ρ⟩ ih

theorem env_layout_subst
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω Ω' : BC.Env}
    (hD : D.WellFormed) (h : BC.Env.LayoutEquivalent D Ω Ω') (σ : BC.Subst)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) :
    BC.Env.LayoutEquivalent D (substEnv σ Ω) (substEnv σ Ω') := by
  unfold BC.Env.LayoutEquivalent substEnv at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, hp.2.subst hD σ
        (hw _ (List.mem_cons_self ..)) (hw' _ (List.mem_cons_self ..))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw' p (List.mem_cons_of_mem _ hp)))

theorem value_layout_instantiateWithSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (h : BC.Value.LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    BC.Value.LayoutEquivalent D (instantiateValueWithSymbols ν σ v)
      (instantiateValueWithSymbols ν σ w) := by
  rw [← instantiateValueWithSymbols_conjugate ν σ η hη v,
    ← instantiateValueWithSymbols_conjugate ν σ η hη w]
  exact ((h.substSymbols η.symm).subst hD σ
    (hv.substSymbols η.symm) (hw.substSymbols η.symm)).substSymbols η

theorem env_layout_instantiateWithSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω Ω' : BC.Env}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (h : BC.Env.LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) :
    BC.Env.LayoutEquivalent D (instantiateEnvWithSymbols ν σ Ω)
      (instantiateEnvWithSymbols ν σ Ω') := by
  unfold BC.Env.LayoutEquivalent instantiateEnvWithSymbols at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, value_layout_instantiateWithSymbols ν σ η hη hD hp.2
        (hw _ (List.mem_cons_self ..)) (hw' _ (List.mem_cons_self ..))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw' p (List.mem_cons_of_mem _ hp)))

theorem operandWithSymbols_eq_self (ρ : SymbolId → SymbolId) (op : BC.Operand) :
    operandWithSymbols ρ op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbols ρ op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbols ρ) = ops)
    (t := op)
  case move | copy | lit =>
    intros
    simp only [operandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbols, ih]
  case cons =>
    intro T n αs τs ops ih
    simp only [operandWithSymbols, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem rvalueWithSymbols_eq_self (ρ : SymbolId → SymbolId) (rv : BC.Rvalue) :
    rvalueWithSymbols ρ rv = rv := by
  cases rv with
  | op op | unOp u op | new op | fnPtr =>
      simp only [rvalueWithSymbols, operandWithSymbols_eq_self]
  | binOp o a b => simp only [rvalueWithSymbols, operandWithSymbols_eq_self]
  | mutBorrow p | shrBorrow p | resBorrow p => rfl

theorem instantiateOperandWithSymbols_eq_subst
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (op : BC.Operand) :
    instantiateOperandWithSymbols ν σ op = op.subst σ := by
  have hl : σ.applyLft = σ.lft := by
    funext α
    simp only [BC.Subst.applyLft]
  apply BC.Operand.rec
    (motive_1 := fun op => instantiateOperandWithSymbols ν σ op = op.subst σ)
    (motive_2 := fun ops =>
      ops.map (instantiateOperandWithSymbols ν σ) = ops.map (BC.Operand.subst σ))
    (t := op)
  case move | copy | lit =>
    intros
    simp only [instantiateOperandWithSymbols, BC.Operand.subst]
  case tuple =>
    intro ops ih
    simp only [instantiateOperandWithSymbols, BC.Operand.subst, ih]
  case cons =>
    intro T n αs τs ops ih
    simp only [instantiateOperandWithSymbols, BC.Operand.subst, ih, hl]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRvalueWithSymbols_eq_subst
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (rv : BC.Rvalue) :
    instantiateRvalueWithSymbols ν σ rv = rv.subst σ := by
  cases rv with
  | op op | unOp u op | new op =>
      simp only [instantiateRvalueWithSymbols, BC.Rvalue.subst,
        instantiateOperandWithSymbols_eq_subst]
  | fnPtr => rfl
  | binOp o a b =>
      simp only [instantiateRvalueWithSymbols, BC.Rvalue.subst,
        instantiateOperandWithSymbols_eq_subst]
  | mutBorrow p | shrBorrow p | resBorrow p => rfl

theorem env_wellFormed_substSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω : BC.Env}
    (ρ : SymbolId → SymbolId) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ p ∈ (Ω.substSymbols ρ).bindings, p.2.WellFormed D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (hw q hq).substSymbols ρ

theorem env_wellFormed_subst
    {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {Ω : BC.Env} {σ : BC.Subst}
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ → (v.subst σ).WellFormed D Δ')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ p ∈ (substEnv σ Ω).bindings, p.2.WellFormed D Δ' := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hσ q.2 (hw q hq)

/-- Instantiating a symbol-free type by a symbol-free substitution yields a
    symbol-free type. -/
theorem value_subst_symbols_empty {σ : BC.Subst}
    (hσ : ∀ a, (σ.applyTy a).symbols = ∅) {τ : BC.Value} (hτ : τ.symbols = ∅) :
    (τ.subst σ).symbols = ∅ :=
  Finset.eq_empty_of_forall_notMem fun s =>
    value_subst_avoids (fun a => by simp only [hσ a, Finset.notMem_empty, not_false_eq_true])
      τ (by simp only [hτ, Finset.notMem_empty, not_false_eq_true])

theorem rvalueFnArgsSymbolFree_subst {σ : BC.Subst}
    (hσ : ∀ a, (σ.applyTy a).symbols = ∅) {rv : BC.Rvalue}
    (h : RvalueFnArgsSymbolFree rv) : RvalueFnArgsSymbolFree (rv.subst σ) := by
  cases rv with
  | fnPtr f αs τs =>
      intro τ hτ
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact value_subst_symbols_empty hσ (h τ₀ h₀)
  | op | mutBorrow | shrBorrow | resBorrow | binOp | unOp | new => trivial

theorem evalRv_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ {E E' rv τ}, (∀ p ∈ E.bindings, p.2.WellFormed D Δ_s) →
      BC.EvalRv D Δ_s Ξ E rv τ E' →
      BC.EvalRv D Δ Γ (substEnv σ E) (rv.subst σ) (τ.subst σ) (substEnv σ E'))
    (he : BC.EvalRv D Δ_s Ξ Ω rv τ Ω') (hsym : RvalueFnArgsSymbolFree rv)
    (hσsym : ∀ a, (σ.applyTy a).symbols = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a
        (instantiateRvalueWithSymbols ν σ (rvalueWithSymbols ρ rv)) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (instantiateValueWithSymbols ν σ (τ.substSymbols ρ)) ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      τ_a.WellFormed D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hconjV (v : BC.Value) :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  have hconjE (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  have hwθ := env_wellFormed_substSymbols θ hw
  obtain ⟨τ_r, Ω_r, he_r, hτ_r, hΩ_r, hwτ_r, hwΩ_r⟩ :=
    evalRv_renameSymbols_layout θ hD he hsym hw (Ω.substSymbols θ) hwθ (.refl _)
  have he_i := hraw hwθ he_r
  have hw_i := env_wellFormed_subst hσ hwθ
  obtain ⟨τ_a, Ω_a', he_a, hτ_a, hΩ_a, hwτ_a, hwΩ_a⟩ :=
    evalRv_renameSymbols_layout η hD he_i
      (by simpa only [rvalueWithSymbols_eq_self] using rvalueFnArgsSymbolFree_subst hσsym hsym)
      hw_i Ω_a hwa
      (by simpa only [hconjE] using hr)
  obtain ⟨hwτ, hwΩ⟩ := evalRv_wellFormed hD he hw
  have hτ_comp := (hτ_r.subst hD σ hwτ_r (hwτ.substSymbols θ)).substSymbols η
  have hΩ_comp := env_layout_substSymbols
    (env_layout_subst hD hΩ_r σ hwΩ_r (env_wellFormed_substSymbols θ hwΩ)) η
  rw [hconjV τ] at hτ_comp
  rw [hconjE Ω'] at hΩ_comp
  refine ⟨τ_a, Ω_a', ?_, hτ_a.trans hτ_comp, hΩ_a.trans hΩ_comp, hwτ_a, hwΩ_a⟩
  simpa only [rvalueWithSymbols_eq_self, instantiateRvalueWithSymbols_eq_subst] using he_a

theorem compat_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {v w : BC.Value}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hv : v.WellFormed D Δ_s) (hw : w.WellFormed D Δ_s) (hc : BC.Compat D v w) :
    BC.Compat D (instantiateValueWithSymbols ν σ (v.substSymbols ρ))
      (instantiateValueWithSymbols ν σ (w.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hcθ := hc.substSymbols hv hw θ
  have hcσ := compat_subst (σ := σ) hD (hv.substSymbols θ).arityOk hcθ
  have hcη := hcσ.substSymbols
    (hσ _ (hv.substSymbols θ)) (hσ _ (hw.substSymbols θ)) η
  have hconj (v : BC.Value) :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  simpa only [hconj] using hcη

theorem forgettable_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {v : BC.Value} {inside : Bool}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ v : BC.Value, ∀ inside, v.WellFormed D Δ_s →
      BC.Forgettable D Δ_s Ξ ∅ inside v →
      BC.Forgettable D Δ Γ ∅ inside (v.subst σ))
    (hw : v.WellFormed D Δ_s) (hf : BC.Forgettable D Δ_s Ξ ∅ inside v) :
    BC.Forgettable D Δ Γ ∅ inside (instantiateValueWithSymbols ν σ (v.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hfθ := hf.substSymbols_of_compat hD (fun h => h.compat_substSymbols θ) hw
  have hfσ := hraw _ inside (hw.substSymbols θ) hfθ
  have hfη := hfσ.substSymbols_of_compat hD (fun h => h.compat_substSymbols η)
    (hσ _ (hw.substSymbols θ))
  have hconj :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  simpa only [hconj] using hfη

theorem evalAssign_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {rv : BC.Rvalue} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.assign p rv) Out) (hsym : RvalueFnArgsSymbolFree rv)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.assign p rv))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  cases he with
  | assign he hrv ha hf hc hwrite hOut =>
      cases he
      rename_i τ_rv Ω₁ τ_dest π_dest Ω₂
      obtain ⟨hwτ, hw₁⟩ := evalRv_wellFormed hD hrv hw
      have hwdest := envAccess_wellFormed hw₁ ha
      obtain ⟨τ_a, Ω_a₁, hrv_a, hτ_a, hΩ_a₁, hwτ_a, hwΩ_a₁⟩ :=
        evalRv_renameSymbols_layout ρ hD hrv hsym hw Ω_a hwa hr
      obtain ⟨dest, ha_a, hdest⟩ := hΩ_a₁.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hwΩ_a₁ ha_a
      have hfρ := hf.substSymbols_of_compat hD (fun h => h.compat_substSymbols ρ) hwdest
      have hf_a := hdest.symm.forgettable hD (hwdest.substSymbols ρ) hwdest_a hfρ
      have hc_a := (hτ_a.compat hD hwτ_a (hwτ.substSymbols ρ)).trans
        ((hc.substSymbols hwτ hwdest ρ).trans
          (hdest.compat hD hwdest_a (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a₂, hwrite_a, hΩ_a₂⟩ := hΩ_a₁.write hτ_a (hwrite.substSymbols ρ)
      refine ⟨Ω₂, Ω_a₂, hOut, ?_, hΩ_a₂,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwΩ_a₁ hc_a⟩
      simp only [statementWithSymbols]
      exact .assign rfl hrv_a ha_a hf_a hc_a hwrite_a rfl
  | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

theorem evalAssign_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {rv : BC.Rvalue} {Out : Set BC.Outcome}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hrv : ∀ {E E' rv τ}, (∀ p ∈ E.bindings, p.2.WellFormed D Δ_s) →
      BC.EvalRv D Δ_s Ξ E rv τ E' →
      BC.EvalRv D Δ Γ (substEnv σ E) (rv.subst σ) (τ.subst σ) (substEnv σ E'))
    (hf : ∀ v : BC.Value, ∀ inside, v.WellFormed D Δ_s →
      BC.Forgettable D Δ_s Ξ ∅ inside v →
      BC.Forgettable D Δ Γ ∅ inside (v.subst σ))
    (he : BC.EvalStmt D Δ_s Ξ Ω (.assign p rv) Out) (hsym : RvalueFnArgsSymbolFree rv)
    (hσsym : ∀ a, (σ.applyTy a).symbols = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ (.assign p rv)))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  cases he with
  | assign he hrv_s ha hdrop hc hwrite hOut =>
      cases he
      rename_i τ_rv Ω₁ τ_dest π_dest Ω₂
      obtain ⟨hwτ, hw₁⟩ := evalRv_wellFormed hD hrv_s hw
      have hwdest := envAccess_wellFormed hw₁ ha
      obtain ⟨τ_a, Ω_a₁, hrv_a, hτ_a, hΩ_a₁, hwτ_a, hwΩ_a₁⟩ :=
        evalRv_instantiateRenamed_layout ν ρ σ η hη hD hσ hrv hrv_s hsym hσsym hw Ω_a hwa hr
      have ha_i := envAccess_instantiateWithSymbols ν σ η hη hm hlive (ha.substSymbols ρ)
      simp only [substCapa] at ha_i
      obtain ⟨dest, ha_a, hdest⟩ := hΩ_a₁.access ha_i
      have hwdest_a := envAccess_wellFormed hwΩ_a₁ ha_a
      have hwτ_i := instantiateValueWithSymbols_wellFormed ν σ η hη hσ (hwτ.substSymbols ρ)
      have hwdest_i := instantiateValueWithSymbols_wellFormed ν σ η hη hσ
        (hwdest.substSymbols ρ)
      have hf_i := forgettable_instantiateRenamed ν ρ σ η hη hD hσ hf hwdest hdrop
      have hf_a := hdest.symm.forgettable hD hwdest_i hwdest_a hf_i
      have hc_i := compat_instantiateRenamed ν ρ σ η hη hD hσ hwτ hwdest hc
      have hc_a := (hτ_a.compat hD hwτ_a hwτ_i).trans
        (hc_i.trans (hdest.compat hD hwdest_a hwdest_i).symm)
      have hwrite_i := envWrite_instantiateWithSymbols ν σ η hη (hwrite.substSymbols ρ)
      obtain ⟨Ω_a₂, hwrite_a, hΩ_a₂⟩ := hΩ_a₁.write hτ_a hwrite_i
      refine ⟨Ω₂, Ω_a₂, hOut, ?_, hΩ_a₂,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwΩ_a₁ hc_a⟩
      simp only [statementWithSymbols, instantiateStatementWithSymbols]
      exact .assign rfl hrv_a ha_a hf_a hc_a hwrite_a rfl
  | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

theorem evalFree_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.free p) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.free p))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  cases he with
  | free he ha hf hc hwrite hOut =>
      cases he
      rename_i τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ := BC.Value.WellFormed.box_iff.mp hwbox
      have hwb := (hc.wellFormed_iff hD).mpr hwbox
      obtain ⟨v, ha_a, hv⟩ := hr.access (ha.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.box_right
      have hwbox_a := envAccess_wellFormed hwa ha_a
      have hwu := BC.Value.WellFormed.box_iff.mp hwbox_a
      have hfρ := hf.substSymbols_of_compat hD (fun h => h.compat_substSymbols ρ) hwτ
      have hf_a := hu.symm.forgettable hD (hwτ.substSymbols ρ) hwu hfρ
      have hbox : BC.Value.LayoutEquivalent D (.box u) ((.box τ : BC.Value).substSymbols ρ) := by
        simp only [BC.Value.substSymbols]
        exact .box rfl rfl hu
      have hc_a := (hwb.compat_substSymbols ρ).trans
        ((hc.substSymbols hwb hwbox ρ).trans
          (hbox.compat hD hwbox_a (hwbox.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hr.write (.refl rfl) (hwrite.substSymbols ρ)
      simp only [BC.Value.substSymbols] at hwrite_a
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc),
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwa (.bot rfl hc_a)⟩
      simp only [statementWithSymbols]
      exact .free rfl ha_a hf_a hc_a hwrite_a rfl
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

theorem evalFree_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {Out : Set BC.Outcome}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hf : ∀ v : BC.Value, ∀ inside, v.WellFormed D Δ_s →
      BC.Forgettable D Δ_s Ξ ∅ inside v →
      BC.Forgettable D Δ Γ ∅ inside (v.subst σ))
    (he : BC.EvalStmt D Δ_s Ξ Ω (.free p) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ (.free p)))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  cases he with
  | free he ha hdrop hc hwrite hOut =>
      cases he
      rename_i τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ := BC.Value.WellFormed.box_iff.mp hwbox
      have hwb := (hc.wellFormed_iff hD).mpr hwbox
      have ha_i := envAccess_instantiateWithSymbols ν σ η hη hm hlive (ha.substSymbols ρ)
      simp only [substCapa] at ha_i
      obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
      simp only [BC.Value.substSymbols, instantiateValueWithSymbols] at hv
      obtain ⟨u, rfl, hu⟩ := hv.box_right
      have hwbox_a := envAccess_wellFormed hwa ha_a
      have hwu := BC.Value.WellFormed.box_iff.mp hwbox_a
      have hwτ_i := instantiateValueWithSymbols_wellFormed ν σ η hη hσ (hwτ.substSymbols ρ)
      have hwbox_i := instantiateValueWithSymbols_wellFormed ν σ η hη hσ (hwbox.substSymbols ρ)
      have hf_i := forgettable_instantiateRenamed ν ρ σ η hη hD hσ hf hwτ hdrop
      have hf_a := hu.symm.forgettable hD hwτ_i hwu hf_i
      have hbox : BC.Value.LayoutEquivalent D (.box u)
          (instantiateValueWithSymbols ν σ ((.box τ : BC.Value).substSymbols ρ)) := by
        simp only [BC.Value.substSymbols, instantiateValueWithSymbols]
        exact .box rfl rfl hu
      have hb₀ := compat_subst (σ := σ) hD hwb.arityOk (hwb.compat_substSymbols ρ)
      have hb₁ := instantiateValueWithSymbols_compat ν σ η hη hD hσ (hwb.substSymbols ρ)
      have hc_i := compat_instantiateRenamed ν ρ σ η hη hD hσ hwb hwbox hc
      have hc_a := hb₀.trans (hb₁.trans
        (hc_i.trans (hbox.compat hD hwbox_a hwbox_i).symm))
      have hwrite_i := envWrite_instantiateWithSymbols ν σ η hη (hwrite.substSymbols ρ)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hr.write (.refl rfl) hwrite_i
      simp only [BC.Value.substSymbols, instantiateValueWithSymbols] at hwrite_a
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc),
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwa (.bot rfl hc_a)⟩
      simp only [statementWithSymbols, instantiateStatementWithSymbols]
      exact .free rfl ha_a hf_a hc_a hwrite_a rfl
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | switch he | matchCons he | matchAdt he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

theorem wellFormed_names_congr {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : BC.Value) :
    v.WellFormed D Δ ↔ v.WellFormed D Δ' := by
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormed D Δ ↔ v.WellFormed D Δ')
    (motive_2 := fun vs =>
      (∀ v ∈ vs, v.WellFormed D Δ) ↔ (∀ v ∈ vs, v.WellFormed D Δ'))
    (t := v)
  case lit | symbolic =>
    intros
    simp only [BC.Value.WellFormed]
  case var =>
    intro a
    simp only [BC.Value.WellFormed, hn]
  case tuple =>
    intro vs ih
    simpa only [BC.Value.WellFormed] using ih
  case mutBorrow | resBorrow =>
    intros
    simp_all only [BC.Value.WellFormed]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    simp_all only [BC.Value.WellFormed]
  case resLoan =>
    intros
    simp_all only [BC.Value.WellFormed]
  case adt =>
    intros
    simp_all only [BC.Value.WellFormed]
  case cons =>
    intros
    simp_all only [BC.Value.WellFormed]
  case ifThenElse =>
    intros
    simp_all only [BC.Value.WellFormed]
  case fnPtr =>
    intros
    simp_all only [BC.Value.WellFormed.fnPtr_iff]
  case nil => simp only [List.not_mem_nil, false_implies, implies_true]
  case cons =>
    intro v vs ih ihs
    simp only [List.forall_mem_cons, ih, ihs]

theorem substFunDecl_substSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {v : BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hlen : f_d.typeVars.length = τs.length)
    (hwargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hw : v.WellFormed D f_d.tyVarCtx) (hs : v.symbols = ∅) :
    BC.Value.LayoutEquivalent D ((v.substFunDecl f_d αs τs).substSymbols ρ)
      (v.substFunDecl f_d αs (τs.map (BC.Value.substSymbols ρ))) := by
  have hlen' : f_d.binders.typeVars.length = τs.length := by
    simpa only [BC.FunDecl.binders, List.length_map] using hlen
  have hnames : f_d.tyVarCtx.names = f_d.binders.boundTyVarCtx.names := by
    ext a
    simp only [BC.FunDecl.tyVarCtx, BC.TypeDecl.boundTyVarCtx, BC.FunDecl.binders,
      BC.TypeDecl.boundTypeVars, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
    simp
  have hw' := (wellFormed_names_congr hnames v).mp hw
  have hok : BC.SubstWfOk D f_d.binders Δ τs (τs.map (BC.Value.substSymbols ρ)) := by
    refine ⟨hD, hlen', by simpa only [List.length_map] using hlen', hwargs, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact (hwargs v hv).substSymbols ρ
    · rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      exact (hwargs v hv).compat_substSymbols ρ |>.toShape
  exact BC.Value.substDecl_substSymbols_layoutEquivalent ρ hok hw' hs

theorem evalCall_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.call p f αs τs ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.abort, .state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.call p f αs τs ops))
        {.abort, .state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  cases he with
  | call he hd hα hty hmops hinputs hαlive hargsLive hargsWF
      hconstraints hmv hfg hcl hzero hops hargs hout ha hdrop hc hwrite hOut =>
      cases he
      rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs k).bindings, q.2.WellFormed D Δ := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD
              (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
              (ih (by omega))).2
      have hvals : ∀ k < m, (υs k).WellFormed D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD
          (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
          (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates m (by omega)) ha
      have hwout := (hc.wellFormed_iff hD).mpr hwdest
      have hdecl := hD.2 _ _ hd
      have hdeclsymbols :
          (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbols = ∅) ∧
          BC.Block.symbols f_d.body = ∅ := hdecl.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hdecltypes :
          ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
            τ.WellFormed D f_d.tyVarCtx := hdecl.2.2.2.2.2.2.2.2.2.2.1
      have hwoutput := hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hwargsρ : ∀ τ ∈ τs.map (BC.Value.substSymbols ρ), τ.WellFormed D Δ := by
        intro τ hτ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
        exact (hargsWF v hv).substSymbols ρ
      have houtrel :
          BC.Value.LayoutEquivalent D
            (f_d.output.substFunDecl f_d αs (τs.map (BC.Value.substSymbols ρ)))
            (τ_out.substSymbols ρ) := by
        rw [hout]
        exact (substFunDecl_substSymbols_layout ρ hD hty.symm hargsWF hwoutput
          (hdeclsymbols.1 _ (List.mem_append_right _ (List.mem_singleton_self _)))).symm
      have hwoutputρ := substFunDecl_wellFormed (αs := αs) hD
        (by simpa only [List.length_map] using hty) hwargsρ hwoutput
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := m)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormed D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs i.val).substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbols ρ (ops[i.val]'(by omega))) v E' ∧
          BC.Value.LayoutEquivalent D v ((υs i.val).substSymbols ρ) ∧
          v.WellFormed D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbols_layout ρ hD
              (hops i.val i.isLt ops[i.val] (List.getElem?_eq_getElem (by omega)))
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      let E : Nat → BC.Env := fun k => if h : k ≤ m then Es ⟨k, by omega⟩ else Ω_a
      let values : Nat → BC.Value := fun k => if h : k < m then ts ⟨k, h⟩ else .lit .bool
      have hEm : E m = Es ⟨m, by omega⟩ := by simp only [E, le_refl, ↓reduceDIte]
      have hEw : ∀ q ∈ (E m).bindings, q.2.WellFormed D Δ := by
        rw [hEm]
        exact (hRs ⟨m, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D (E m) ((Ωs m).substSymbols ρ) := by
        rw [hEm]
        exact (hRs ⟨m, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbols_of_compat hD (fun h => h.compat_substSymbols ρ) hwdest
      have hdrop_a := hdest.symm.forgettable hD (hwdest.substSymbols ρ) hwdest_a hdropρ
      have hc_a := (houtrel.compat hD hwoutputρ (hwout.substSymbols ρ)).trans
        ((hc.substSymbols hwout hwdest ρ).trans
          (hdest.compat hD hwdest_a (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write houtrel (hwrite.substSymbols ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates m (by omega)) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbols]
      refine .call (Ωs := E) (υs := values) rfl hd hα
        (by simpa only [List.length_map] using hty)
        (by simpa only [List.length_map] using hmops) hinputs hαlive ?_ hwargsρ
        hconstraints ?_ ?_ ?_ ?_ ?_ ?_ rfl ha_a hdrop_a hc_a hwrite_a rfl
      · intro τ hτ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
        exact (BC.Value.AllLiveLifetimes.substSymbols_iff ρ _).mpr (hargsLive v hv)
      · intro j τ hj hjmove
        rw [List.getElem?_map] at hj
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
        exact (BC.Value.isMoveable_substSymbols v ρ).mpr (hmv j v hv hjmove)
      · intro j τ hj hjforget
        rw [List.getElem?_map] at hj
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
        exact (hfg j v hv hjforget).substSymbols_of_compat hD
          (fun h => h.compat_substSymbols ρ) (hargsWF v (List.mem_of_getElem? hv))
      · intro j τ hj hjcall
        rw [List.getElem?_map] at hj
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
        exact callableAt_substSymbols ρ
          (fun τ h => (BC.Value.AllLiveLifetimes.substSymbols_iff ρ τ).mpr h) v
          (hcl j v hv hjcall)
      · simpa [E] using hEs
      · intro k hk op hget
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
        have hop : operandWithSymbols ρ ops[k] = op := Option.some.inj hget
        rw [← hop]
        simpa only [E, values, dif_pos (Nat.le_of_lt hk), dif_pos hk,
          dif_pos (Nat.succ_le_of_lt hk), Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
            (hPs ⟨k, hk⟩).1
      · intro k hk x τ_k hget
        have hmem := List.mem_of_getElem? hget
        have hwt := hdecltypes τ_k
          (List.mem_append_left _ (List.mem_map.mpr
            ⟨(x, τ_k), List.mem_append_left _ hmem, rfl⟩))
        have hsymbol := hdeclsymbols.1 τ_k
          (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ_k), hmem, rfl⟩))
        have hwtarg := substFunDecl_wellFormed (αs := αs) hD hty hargsWF hwt
        have hwtargρ := substFunDecl_wellFormed (αs := αs) hD
          (by simpa only [List.length_map] using hty) hwargsρ hwt
        have hsubρ := (hargs k hk x τ_k hget).substSymbols_of_compat hD
          (fun h => h.compat_substSymbols ρ) (hvals k hk)
        have hargrel := substFunDecl_substSymbols_layout (αs := αs) ρ hD hty.symm hargsWF hwt hsymbol
        have h₀ := ((hPs ⟨k, hk⟩).2.1.subtype hD Δ Γ ∅ (hPs ⟨k, hk⟩).2.2
          ((hvals k hk).substSymbols ρ)).1
        have h₁ := (hargrel.subtype hD Δ Γ ∅ (hwtarg.substSymbols ρ) hwtargρ).1
        simpa only [values, dif_pos hk] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he
  | switchSymbolic he | callPtr he => cases he

theorem evalCallPtr_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand}
    {Out : Set BC.Outcome}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalStmt D Δ Γ Ω (.callPtr p op ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ Ω' Ω_a',
      Out = {.abort, .state .unit Γ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a (statementWithSymbols ρ (.callPtr p op ops))
        {.abort, .state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  cases he with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ_dest π_dest Ω' τs Ωs υs
      he hzero hop hcl hmops hmτs hops hargs ha hdrop hc hwrite hOut =>
      injection he with hp hopeq hopseq
      subst hp; subst hopeq; subst hopseq
      have hw₀ : ∀ q ∈ (Ωs 0).bindings, q.2.WellFormed D Δ := hzero ▸ hw
      obtain ⟨hwfn, hw₁⟩ := evalOp_wellFormed hD hop hw₀
      have hwfn' := BC.Value.WellFormed.fnPtr_iff.mp hwfn
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormed D Δ := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD
              (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
              (ih (by omega))).2
      have hvals : ∀ k < m, (υs k).WellFormed D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD
          (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
          (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates m le_rfl) ha
      obtain ⟨v₀, E₁, hop_a, hv₀, hE₁, hwv₀, hwE₁⟩ :=
        evalOp_renameSymbols_layout ρ hD hop hw₀ Ω_a hwa (by simpa only [hzero] using hr)
      have hcl_a : v₀.Callable D Δ Γ := by
        apply (hv₀.callable).mpr
        exact callableAt_substSymbols ρ
          (fun τ h => (BC.Value.AllLiveLifetimes.substSymbols_iff ρ τ).mpr h) _ hcl
      simp only [BC.Value.substSymbols] at hv₀
      obtain ⟨τs', τ_out', rfl, hlenτ', hτs', hτ_out'⟩ := hv₀.fnPtr_right
      have hwv₀' := BC.Value.WellFormed.fnPtr_iff.mp hwv₀
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := m)
        (fun i E => (∀ q ∈ E.bindings, q.2.WellFormed D Δ) ∧
          BC.Env.LayoutEquivalent D E ((Ωs (i.val + 1)).substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E
          (operandWithSymbols ρ (ops[i.val]'(by omega))) v E' ∧
          BC.Value.LayoutEquivalent D v ((υs i.val).substSymbols ρ) ∧
          v.WellFormed D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hE', hwv, hwE'⟩ :=
            evalOp_renameSymbols_layout ρ hD
              (hops i.val i.isLt ops[i.val] (List.getElem?_eq_getElem (by omega)))
              (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hE'⟩)
        E₁ ⟨hwE₁, hE₁⟩
      let E : Nat → BC.Env := fun k =>
        if k = 0 then Ω_a else if h : k - 1 ≤ m then Es ⟨k - 1, by omega⟩ else Ω_a
      have hEsucc : ∀ k (hk : k ≤ m), E (k + 1) = Es ⟨k, by omega⟩ := by
        intro k hk
        simp only [E, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hk, dif_pos]
      let values : Nat → BC.Value := fun k => if h : k < m then ts ⟨k, h⟩ else .lit .bool
      have hEw : ∀ q ∈ (E (m + 1)).bindings, q.2.WellFormed D Δ := by
        rw [hEsucc m le_rfl]
        exact (hRs ⟨m, by omega⟩).1
      have hEr : BC.Env.LayoutEquivalent D (E (m + 1)) ((Ωs (m + 1)).substSymbols ρ) := by
        rw [hEsucc m le_rfl]
        exact (hRs ⟨m, by omega⟩).2
      obtain ⟨dest, ha_a, hdest⟩ := hEr.access (ha.substSymbols ρ)
      have hwdest_a := envAccess_wellFormed hEw ha_a
      have hdropρ := hdrop.substSymbols_of_compat hD (fun h => h.compat_substSymbols ρ) hwdest
      have hdrop_a := hdest.symm.forgettable hD (hwdest.substSymbols ρ) hwdest_a hdropρ
      have hc_a := (hτ_out'.compat hD hwv₀'.2 (hwfn'.2.substSymbols ρ)).trans
        ((hc.substSymbols hwfn'.2 hwdest ρ).trans
          (hdest.compat hD hwdest_a (hwdest.substSymbols ρ)).symm)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hEr.write hτ_out' (hwrite.substSymbols ρ)
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) (hstates m le_rfl) hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hEw hc_a⟩
      simp only [statementWithSymbols]
      have hE0 : E 0 = Ω_a := by simp only [E, if_true]
      have hE1 : E 1 = E₁ := by
        rw [hEsucc 0 (Nat.zero_le _)]
        exact hEs
      refine .callPtr (Ωs := E) (υs := values) rfl hE0 (by rw [hE0, hE1]; exact hop_a) hcl_a
        (by simpa only [List.length_map] using hmops)
        (by rw [hlenτ', List.length_map]; exact hmτs) ?_ ?_ ha_a hdrop_a hc_a hwrite_a rfl
      · intro k hk o hget
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
        have hop : operandWithSymbols ρ ops[k] = o := Option.some.inj hget
        rw [← hop, hEsucc k (by omega), hEsucc (k + 1) (by omega)]
        simpa only [values, dif_pos hk, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
          (hPs ⟨k, hk⟩).1
      · intro k hk τ_k hget
        obtain ⟨τ₁, hτ₁, hrel⟩ := hτs' k τ_k hget
        rw [List.getElem?_map] at hτ₁
        obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hτ₁
        have hwτ₀ := hwfn'.1 τ₀ (List.mem_of_getElem? hτ₀)
        have hwτ_k := hwv₀'.1 τ_k (List.mem_of_getElem? hget)
        have hsubρ := (hargs k hk τ₀ hτ₀).substSymbols_of_compat hD
          (fun h => h.compat_substSymbols ρ) (hvals k hk)
        have h₀ := ((hPs ⟨k, hk⟩).2.1.subtype hD Δ Γ ∅ (hPs ⟨k, hk⟩).2.2
          ((hvals k hk).substSymbols ρ)).1
        have h₁ := (hrel.subtype hD Δ Γ ∅ hwτ_k (hwτ₀.substSymbols ρ)).2
        simpa only [values, dif_pos hk] using h₀.trans (hsubρ.trans h₁)
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | loop he
  | switchSymbolic he | call he => cases he

theorem abort_state_pair_env_eq {r : BC.Result} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (h : ({BC.Outcome.abort, .state r Γ Ω} : Set BC.Outcome) =
      {.abort, .state r Γ Ω'}) : Ω = Ω' := by
  have hm : BC.Outcome.state r Γ Ω ∈
      ({BC.Outcome.abort, .state r Γ Ω'} : Set BC.Outcome) := by
    rw [← h]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases Set.mem_insert_iff.mp hm with he | he
  · cases he
  · exact (BC.Outcome.state.inj (Set.mem_singleton_iff.mp he)).2.2

theorem evalCall_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ {E E' p f αs τs ops},
      (∀ p ∈ E.bindings, p.2.WellFormed D Δ_s) →
      BC.EvalStmt D Δ_s Ξ E (.call p f αs τs ops) {.abort, .state .unit Ξ E'} →
      BC.EvalStmt D Δ Γ (substEnv σ E)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ E')})
    (he : BC.EvalStmt D Δ_s Ξ Ω (.call p f αs τs ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    ∃ Ω' Ω_a',
      Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ (.call p f αs τs ops)))
        {.abort, .state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hconjV (v : BC.Value) :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  have hconjE (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  have hwθ := env_wellFormed_substSymbols θ hw
  obtain ⟨Ω', Ω_r, hOut, he_r, hΩ_r, hwΩ', hwΩ_r⟩ :=
    evalCall_renameSymbols_layout θ hD he hw (Ω.substSymbols θ) hwθ (.refl _)
  simp only [statementWithSymbols] at he_r
  have he_i := hraw hwθ he_r
  have hw_i := env_wellFormed_subst hσ hwθ
  obtain ⟨Ω_i, Ω_a', hOut_i, he_a, hΩ_a, hwΩ_i, hwΩ_a⟩ :=
    evalCall_renameSymbols_layout η hD he_i hw_i Ω_a hwa
      (by simpa only [hconjE] using hr)
  have hΩ_i : Ω_i = substEnv σ Ω_r := abort_state_pair_env_eq hOut_i.symm
  subst Ω_i
  have hΩ_comp := env_layout_substSymbols
    (env_layout_subst hD hΩ_r σ hwΩ_r (env_wellFormed_substSymbols θ hwΩ')) η
  rw [hconjE Ω'] at hΩ_comp
  refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a.trans hΩ_comp, hwΩ', hwΩ_a⟩
  simpa only [statementWithSymbols, instantiateStatementWithSymbols, List.map_map,
    Function.comp_def, operandWithSymbols_eq_self, instantiateOperandWithSymbols_eq_subst,
    hconjV] using he_a

theorem evalCallPtr_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand}
    {Out : Set BC.Outcome}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ {E E' p op ops},
      (∀ p ∈ E.bindings, p.2.WellFormed D Δ_s) →
      BC.EvalStmt D Δ_s Ξ E (.callPtr p op ops) {.abort, .state .unit Ξ E'} →
      BC.EvalStmt D Δ Γ (substEnv σ E)
        (.callPtr p (op.subst σ) (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ E')})
    (he : BC.EvalStmt D Δ_s Ξ Ω (.callPtr p op ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    ∃ Ω' Ω_a',
      Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ (.callPtr p op ops)))
        {.abort, .state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hconjE (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  have hwθ := env_wellFormed_substSymbols θ hw
  obtain ⟨Ω', Ω_r, hOut, he_r, hΩ_r, hwΩ', hwΩ_r⟩ :=
    evalCallPtr_renameSymbols_layout θ hD he hw (Ω.substSymbols θ) hwθ (.refl _)
  simp only [statementWithSymbols] at he_r
  have he_i := hraw hwθ he_r
  have hw_i := env_wellFormed_subst hσ hwθ
  obtain ⟨Ω_i, Ω_a', hOut_i, he_a, hΩ_a, hwΩ_i, hwΩ_a⟩ :=
    evalCallPtr_renameSymbols_layout η hD he_i hw_i Ω_a hwa
      (by simpa only [hconjE] using hr)
  have hΩ_i : Ω_i = substEnv σ Ω_r := abort_state_pair_env_eq hOut_i.symm
  subst Ω_i
  have hΩ_comp := env_layout_substSymbols
    (env_layout_subst hD hΩ_r σ hwΩ_r (env_wellFormed_substSymbols θ hwΩ')) η
  rw [hconjE Ω'] at hΩ_comp
  refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a.trans hΩ_comp, hwΩ', hwΩ_a⟩
  simpa only [statementWithSymbols, instantiateStatementWithSymbols, List.map_map,
    Function.comp_def, operandWithSymbols_eq_self, instantiateOperandWithSymbols_eq_subst]
    using he_a

end BorrowCheck.LLBCA.Call
