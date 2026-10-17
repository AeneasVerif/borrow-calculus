module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedReorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.LayoutSkeleton
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.substLifetimes_eq_subst
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

local macro "unfold_wf" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormed.tuple_iff, Value.WellFormed.mutBorrow_iff,
    Value.WellFormed.shrBorrow_iff, Value.WellFormed.mutLoan_iff,
    Value.WellFormed.shrLoan_iff, Value.WellFormed.box_iff,
    Value.WellFormed.resLoan_iff, Value.WellFormed.resBorrow_iff,
    Value.WellFormed.bot_iff, Value.WellFormed.ifThenElse_iff,
    Value.WellFormed.adt_iff] at $hs*)

local macro "unfold_wfv" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedV.tuple_iff, Value.WellFormedV.mutBorrow_iff,
    Value.WellFormedV.shrBorrow_iff, Value.WellFormedV.mutLoan_iff,
    Value.WellFormedV.shrLoan_iff, Value.WellFormedV.box_iff,
    Value.WellFormedV.resLoan_iff, Value.WellFormedV.resBorrow_iff,
    Value.WellFormedV.bot_iff, Value.WellFormedV.ifThenElse_iff,
    Value.WellFormedV.adt_iff] at $hs*)

local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff] at $hs*)

theorem Value.LayoutEquivalent.allValidLifetimes
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (Γ : LftCtx) : v.AllValidLifetimes Γ ↔ w.AllValidLifetimes Γ :=
  LLBCA.BC.Value.LayoutEquivalent.allValid_iff h Γ

/-- Endability transfers along a layout equivalence whose source is
    well-formed outside its layout annotations and whose target is only recursively well-formed. -/
theorem Value.LayoutEquivalent.endableRec {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx} {Γ : LftCtx},
      v.WellFormedV D Δ → w.WellFormedL D Δ →
      v.Endable D Δ Γ → w.Endable D Δ Γ := by
  induction h with
  | refl he =>
      subst he
      intro Δ Γ hv hw he
      exact he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.tuple_iff.mp hv
      have hw' := Value.WellFormedL.tuple_iff.mp hw
      have he' := Value.Endable_tuple.mp he
      refine Value.Endable_tuple.mpr fun τ hτ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hv' _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))
        (he' _ (List.getElem_mem (by omega)))
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.mutBorrow_iff.mp hv
      have hw' := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2
      have hps := hp.subtypeV hD Δ Γ ∅ hv'.2.1 hw'.2.1
      have hcs := hc.subtypeV hD Δ Γ ∅ hv'.2.2.1 hw'.2.2
      have he' := Value.Endable_mutBorrow.mp he
      exact Value.Endable_mutBorrow.mpr ⟨fun hd => hcs.2.trans ((he'.1 hd).trans hps.1),
        ihc hv'.2.2.1 hw'.2.2 he'.2⟩
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp (Value.WellFormedV.shrBorrow_iff.mp hv).2
      exact Value.Endable_shrBorrow.mpr trivial
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.mutLoan_iff.mp hv
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2
      exact Value.Endable_mutLoan.mpr
        (ih hv'.1 (Value.WellFormedL.mutLoan_iff.mp hw) (Value.Endable_mutLoan.mp he))
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.shrLoan_iff.mp hv
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2
      exact Value.Endable_shrLoan.mpr
        (ih hv'.1 (Value.WellFormedL.shrLoan_iff.mp hw) (Value.Endable_shrLoan.mp he))
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.resBorrow_iff.mp hv
      have hw' := Value.WellFormedL.resBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.2
      have hps := hp.subtypeV hD Δ Γ ∅ hv'.2.1 hw'.2.1
      have hfs := hf.subtypeV hD Δ Γ ∅ hv'.2.2.1 hw'.2.2
      have he' := Value.Endable_resBorrow.mp he
      exact Value.Endable_resBorrow.mpr ⟨ihp hv'.2.1 hw'.2.1 he'.1,
        fun hd => hps.2.trans ((he'.2 hd).trans hfs.1)⟩
  | @resLoan v w α β p p' c c' f f' hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.resLoan_iff.mp hv
      have hw' := Value.WellFormedL.resLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.2.2.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.2.2.2
      have hmb : LayoutEquivalent D (.mutBorrow (LftVar.ofOpt a) p c)
          (.mutBorrow (LftVar.ofOpt a) p' c') :=
        .mutBorrow rfl rfl hp hc
      have hvm : WellFormedV D Δ (.mutBorrow (LftVar.ofOpt a) p c) :=
        Value.WellFormedV.mutBorrow_iff.mpr ⟨hv'.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.2.1⟩
      have hwm : WellFormedL D Δ (.mutBorrow (LftVar.ofOpt a) p' c') :=
        Value.WellFormedL.mutBorrow_iff.mpr ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1⟩
      have hb : LayoutEquivalent D (.bot (.mutBorrow (LftVar.ofOpt a) p c))
          (.bot (.mutBorrow (LftVar.ofOpt a) p' c')) :=
        .bot rfl rfl ((hmb.subtypeV hD Δ .empty ∅ hvm hwm).1.toCompatRec hD hvm.toL)
      have hms := hmb.subtypeV hD Δ Γ ∅ hvm hwm
      have hvb : WellFormedV D Δ (.bot (.mutBorrow (LftVar.ofOpt a) p c)) :=
        Value.WellFormedV.bot_iff.mpr hvm
      have hwb : WellFormedL D Δ (.bot (.mutBorrow (LftVar.ofOpt a) p' c')) :=
        Value.WellFormedL.bot_iff.mpr hwm
      have hbs := hb.subtypeV hD Δ Γ ∅ hvb hwb
      have he' := Value.Endable_resLoan.mp he
      exact Value.Endable_resLoan.mpr ⟨ihc hv'.2.2.2.1 hw'.2.2.2.1 he'.1,
        ihf hv'.2.2.2.2.1 hw'.2.2.2.2 he'.2.1,
        fun hd => hms.2.trans ((he'.2.2 hd).trans hbs.1)⟩
  | box hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      exact Value.Endable_box.mpr (ih (Value.WellFormedV.box_iff.mp hv)
        (Value.WellFormedL.box_iff.mp hw) (Value.Endable_box.mp he))
  | @adt v w T T_d αs vs ws hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hadt := Value.WellFormedV.adt_iff.mp hv
      obtain ⟨αs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hadt.2.2
      obtain ⟨T_d', hd', he⟩ := Value.Endable_adt.mp he
      refine Value.Endable_adt.mpr ⟨T_d', hd', ?_⟩
      by_cases hp : AdtLftPending Γ αs
      · simp only [hp, ↓reduceIte] at he ⊢
        exact (LayoutEquivalent.adt rfl rfl hd hlen hs).forgettableV hD hv hw he
      · simp only [hp, ↓reduceIte] at he ⊢
        have hw' := (Value.WellFormedL.adt_iff.mp hw).2
        intro j hj hf
        exact ih j (by omega) (hadt.2.1 _ (List.getElem_mem (by omega)))
          (hw' _ (List.getElem_mem hj)) (he j (by omega) hf)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := WellFormedV.cons_iff.mp hv
      have hw' := WellFormedL.cons_iff.mp hw
      have he' := Value.Endable_cons.mp he
      refine Value.Endable_cons.mpr fun υ hυ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
      exact ih i (by omega) (hv'.2.2 _ (List.getElem_mem (by omega)))
        (hw'.2.2 _ (List.getElem_mem hi)) (he' _ (List.getElem_mem (by omega)))
  | bot hv hw hc =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      exact Value.Endable_bot.mpr trivial
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Value.WellFormedV.ifThenElse_iff.mp hv
      have hw' := Value.WellFormedL.ifThenElse_iff.mp hw
      have he' := Value.Endable_ifThenElse.mp he
      exact Value.Endable_ifThenElse.mpr ⟨iha hv'.2.1 hw'.2.1 he'.1, ihb hv'.2.2 hw'.2.2 he'.2⟩
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      exact Value.Endable_fnPtr.mpr trivial

theorem Value.LayoutEquivalent.endable {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {Γ : LftCtx}
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) (he : v.Endable D Δ Γ) :
    w.Endable D Δ Γ :=
  h.endableRec hD hv.toV hw.toL he

theorem Env.LayoutEquivalent.endable
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedL D Δ)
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
          exact hp.2.endableRec hD (hw _ (List.mem_cons_self ..))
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
        (fun βs hβ i hi => by
          simpa only [List.getElem_map, Value.substSymbols_openBody] using
            ihs βs hβ i (by simpa using hi))
        (fun βs hβ => by simpa only [Value.substSymbols_openBody] using ih βs hβ)

/-- `LayoutEquivalent.substRec`, for a source whose ADT nodes have their declared
    arities (all its compatibility side conditions are on subterms of the source). -/
private theorem Value.LayoutEquivalent.substArity
    {D : DeclCtx} {v w : Value} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) :
    ∀ {σ : Subst}, (∀ x, (σ.ty x).ClosedIn []) → v.ArityOk D →
      LayoutEquivalent D (v.subst σ) (w.subst σ) := by
  induction h with
  | refl he =>
      intro σ _ _
      exact .refl (congrArg (Value.subst σ) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi hσc (Values.ArityOk.get ha i hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .mutBorrow rfl rfl (ihp hσc ha.1) (ihc hσc ha.2)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .shrBorrow rfl rfl (ih hσc ha)
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .mutLoan rfl rfl (ih hσc ha)
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .shrLoan rfl rfl (ih hσc ha)
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .resBorrow rfl rfl (ihp hσc ha.1) (ihf hσc ha.2)
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .resLoan rfl rfl (ihp hσc ha.1) (ihc hσc ha.2.1) (ihf hσc ha.2.2)
  | box hv hw h ih =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .box rfl rfl (ih hσc ha)
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      obtain ⟨_, _, _, hargs⟩ := ha
      simp only [Value.subst]
      refine .adt rfl rfl hd (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi hσc (Values.ArityOk.get hargs i hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro σ hσc ha
      obtain ⟨_, _, _, hτs, hυs⟩ := ha
      simp only [Value.subst]
      refine .cons rfl rfl (by simpa using hlent) ?_ (by simpa using hlen) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map] using
          LLBCA.Call.compat_subst hD (fun x _ => hσc x) (Values.ArityOk.get hτs i hi) (ht i hi)
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map] using ih i hi hσc (Values.ArityOk.get hυs i hi)
  | bot hv hw hc =>
      subst hv; subst hw
      intro σ hσc ha
      simp only [Value.subst]
      exact .bot rfl rfl (LLBCA.Call.compat_subst hD (fun x _ => hσc x) ha hc)
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro σ hσc ha'
      simp only [Value.subst]
      exact .ifThenElse rfl rfl (iha hσc ha'.1) (ihb hσc ha'.2)
  | @fnPtr _ _ n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro σ hσc ha
      classical
      obtain ⟨ζs, hlenζ, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          ((Value.fnPtr n C τs τ).subst σ).allLifetimes ∪
          ((Value.fnPtr n C τs' τ').subst σ).allLifetimes) n
      let σ' : Subst := { lft := fun x => if x ∈ ζs then x else σ.lft x, ty := σ.ty }
      have hσ'c : ∀ x, (σ'.ty x).ClosedIn [] := hσc
      have hcomp : ∀ (X : List Value) (y : Value), ∀ x, (x ∈ X ∨ x = y) →
          ∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C X y).allLifetimes := by
        intro X y x hx a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
        · exact Or.inr ha
      have hopen : ∀ x : Value, (∀ a ∈ x.allLifetimes, a ∉ ζs) →
          (x.subst σ).openBody (ζs.map some) = (x.openBody (ζs.map some)).subst σ' := by
        intro x hx
        have hζ : (ζs.map some).map (·.map σ'.lft) = ζs.map some := by
          simp only [List.map_map]
          exact List.map_congr_left (fun a ha => by simp [σ', ha])
        simp only [Value.openBody]
        rw [Value.subst_openLft hσ'c (ζs.map some) x 0, hζ]
        congr 1
        exact LLBCA.Call.subst_congr (σ := σ) (σ' := σ')
          (fun a ha => by simp [σ', hx a ha]) (fun _ _ => rfl)
      have hfr₀ : ∀ a ∈ (Value.fnPtr n C τs τ).allLifetimes, a ∉ ζs := fun a ha haζ =>
        hfr a haζ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
      have hfr₁ : ∀ a ∈ (Value.fnPtr n C τs' τ').allLifetimes, a ∉ ζs := fun a ha haζ =>
        hfr a haζ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
      have hfrS := hfr
      simp only [Value.subst, BC.Subst.shift_eq_of_LC hσc] at hfrS
      simp only [Value.subst]
      rw [BC.Subst.shift_eq_of_LC hσc]
      refine Value.LayoutEquivalent.fnPtr_fresh (by simpa using hlen) ζs hlenζ hnd
        (fun a haζ hm => ?_) (fun i hi => ?_) ?_
      · simp only [Finset.mem_union] at hm
        rcases hm with hm | hm
        · exact hfrS a haζ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        · exact hfrS a haζ (Finset.mem_union_right _ hm)
      · have hi' : i < τs.length := by simpa using hi
        simp only [List.getElem_map]
        rw [hopen _ (fun a ha => hfr₀ a (hcomp _ _ _ (Or.inl (List.getElem_mem hi')) a ha)),
          hopen _ (fun a ha => hfr₁ a (hcomp _ _ _ (Or.inl (List.getElem_mem (hlen ▸ hi'))) a ha))]
        exact ihs ζs hlenζ i hi' hσ'c ((Value.ArityOk.openLft_iff _ _ 0).mpr
          (Values.ArityOk.get ha.1 i hi'))
      · rw [hopen _ (fun a ha => hfr₀ a (hcomp _ _ _ (Or.inr rfl) a ha)),
          hopen _ (fun a ha => hfr₁ a (hcomp _ _ _ (Or.inr rfl) a ha))]
        exact ih ζs hlenζ hσ'c ((Value.ArityOk.openLft_iff _ _ 0).mpr ha.2)

theorem Value.LayoutEquivalent.substRec
    {D : DeclCtx} {v w : Value} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) :
    ∀ {σ : Subst} {Δ : TyVarCtx}, (∀ x ∈ Δ.names, (σ.ty x).ClosedIn []) →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      LayoutEquivalent D (v.subst σ) (w.subst σ) := by
  intro σ Δ hσ hv hw
  rw [← LLBCA.Call.subst_restrictSubst (σ := σ) (N := Δ.names) (LLBCA.Call.typeVars_mem_names hv),
    ← LLBCA.Call.subst_restrictSubst (σ := σ) (N := Δ.names) (LLBCA.Call.typeVars_mem_names hw)]
  exact h.substArity hD (LLBCA.Call.restrictSubst_closed hσ) hv.arityOk

theorem Value.LayoutEquivalent.subst
    {D : DeclCtx} {v w : Value} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) (σ : Subst) {Δ : TyVarCtx}
    (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    LayoutEquivalent D (v.subst σ) (w.subst σ) :=
  h.substRec hD hσc hv.toL hw.toL

theorem Value.LayoutEquivalent.substLifetimesRec
    {D : DeclCtx} {Δ : TyVarCtx} {v w : Value} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) (ρ : Lifetime → Lifetime)
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    LayoutEquivalent D (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  rw [LLBCA.Call.substLifetimes_eq_subst, LLBCA.Call.substLifetimes_eq_subst]
  exact h.substRec hD (fun _ _ => by simp only [Value.ClosedIn]) hv hw

theorem Env.LayoutEquivalent.substLifetimes
    {D : DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : LayoutEquivalent D Ω Ω') (ρ : Lifetime → Lifetime)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedL D Δ) :
    LayoutEquivalent D (Ω.substLifetimes ρ) (Ω'.substLifetimes ρ) := by
  unfold LayoutEquivalent Env.substLifetimes at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substLifetimesRec hD ρ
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

theorem Value.LayoutEquivalent.shrBorrow_right
    {D : DeclCtx} {v w : Value} {α : Option LftVar}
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

theorem Value.LayoutEquivalent.shrLoan_right
    {D : DeclCtx} {v w : Value} {α : Option LftVar}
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

private theorem rename_id_opt (α : Option BC.LftVar) : α.map (BC.LftVar.rename id) = α := by
  cases α with
  | none => rfl
  | some a =>
      cases a with
      | free a => rfl
      | bound b => rfl

theorem value_subst_identity (v : BC.Value) :
    v.subst ⟨id, BC.Value.var⟩ = v := by
  have hσ : BC.Subst.shift ⟨id, BC.Value.var⟩ = ⟨id, BC.Value.var⟩ := by
    simp only [BC.Subst.shift, BC.Value.shiftLft]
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
    simp only [BC.Value.subst, rename_id_opt, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih
    simp only [BC.Value.subst, rename_id_opt, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Value.subst, rename_id_opt, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.subst, rename_id_opt, ihp, ihc, ihf]
  case box | bot =>
    intro v ih
    simp only [BC.Value.subst, ih]
  case adt =>
    intro T αs vs ih
    simp only [BC.Value.subst, rename_id_opt, List.map_id', ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [BC.Value.subst, iht, ihv]
  case ifThenElse =>
    intro s left right ihl ihr
    simp only [BC.Value.subst, ihl, ihr]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [BC.Value.subst, hσ, ihs, ih, rename_id_opt, List.map_id']
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem map_applyLft_id (α : Option Lifetime) :
    α.map (BC.Subst.applyLft ⟨id, BC.Value.var⟩) = α := by
  cases α with
  | none => rfl
  | some a => rfl

theorem evalOp_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (hD : D.WellFormed) (he : BC.EvalOp D Δ Γ Ω op τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    τ.WellFormedV D Δ ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  have hm : FrozenForget.LftMorphism
      (Option.map (BC.Subst.applyLft ⟨id, BC.Value.var⟩)) Γ Γ := by
    refine ⟨rfl, ?_, ?_⟩
    · intro α β hl
      rw [map_applyLft_id, map_applyLft_id]
      exact hl
    · intro α hd
      rw [map_applyLft_id]
      exact hd
  exact (evalOp_subst hD hm (fun α ha => ha)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v w hc => by simpa only [value_subst_identity] using hc) he hw).2

theorem evalOp_renameSymbols_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (he : BC.EvalOp D Δ Γ Ω op τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) :
    ∃ τ_a Ω_a', BC.EvalOp D Δ Γ Ω_a (operandWithSymbols ρ op) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (τ.substSymbols ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbols ρ) ∧
      τ_a.WellFormedV D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ := by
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
      have hc := (hv.compatV hD hwv.toL (hwτ.substSymbols ρ)).trans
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
        (fun i E => (∀ p ∈ E.bindings, p.2.WellFormedV D Δ) ∧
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
      have hvals : ∀ k (hk : k < vs.length), vs[k].WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD (hs k (by omega)) (hstates k (by omega))).1
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ p ∈ E.bindings, p.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E (Ωs[i.val].substSymbols ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E (operandWithSymbols ρ ops[i.val]) v E' ∧
          BC.Value.LayoutEquivalent D v (vs[i.val].substSymbols ρ) ∧ v.WellFormedV D Δ)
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
        have hc := ((hPs ⟨i, by omega⟩).2.1.compatV hD (hPs ⟨i, by omega⟩).2.2.toL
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
    (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) :
    BC.Env.LayoutEquivalent D (substEnv σ Ω) (substEnv σ Ω') := by
  unfold BC.Env.LayoutEquivalent substEnv at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substRec hD (σ := σ) hσc
        (hw _ (List.mem_cons_self ..)).toL (hw' _ (List.mem_cons_self ..)).toL⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw' p (List.mem_cons_of_mem _ hp)))

theorem value_layout_instantiateWithSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (h : BC.Value.LayoutEquivalent D v w)
    (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ) :
    BC.Value.LayoutEquivalent D (instantiateValueWithSymbols ν σ v)
      (instantiateValueWithSymbols ν σ w) := by
  rw [← instantiateValueWithSymbols_conjugate ν σ η hη v,
    ← instantiateValueWithSymbols_conjugate ν σ η hη w]
  exact ((h.substSymbols η.symm).substRec hD (σ := σ) hσc
    (hv.substSymbols η.symm).toL (hw.substSymbols η.symm).toL).substSymbols η

theorem env_layout_instantiateWithSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω Ω' : BC.Env}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (h : BC.Env.LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) :
    BC.Env.LayoutEquivalent D (instantiateEnvWithSymbols ν σ Ω)
      (instantiateEnvWithSymbols ν σ Ω') := by
  unfold BC.Env.LayoutEquivalent instantiateEnvWithSymbols at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, value_layout_instantiateWithSymbols ν σ η hη hD hσc hp.2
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
    (ρ : SymbolId → SymbolId) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.substSymbols ρ).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (hw q hq).substSymbols ρ

theorem env_wellFormed_subst
    {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {Ω : BC.Env} {σ : BC.Subst}
    (hD : D.WellFormed) (hσ : ∀ v : BC.Value, v.WellFormed D Δ → (v.subst σ).WellFormed D Δ')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (substEnv σ Ω).bindings, p.2.WellFormedV D Δ' := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact LLBCA.Call.subst_wellFormedV_of_full hσ q.2 (hw q hq)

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

theorem compat_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {v w : BC.Value}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hv : v.WellFormedV D Δ_s) (hw : w.WellFormedV D Δ_s) (hc : BC.Compat D v w) :
    BC.Compat D (instantiateValueWithSymbols ν σ (v.substSymbols ρ))
      (instantiateValueWithSymbols ν σ (w.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hcθ := hc.substSymbolsRec hv.2 hw.2 hv.1.toLCv hw.1.toLCv θ
  have hcσ := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ)
    (hv.substSymbols θ).toL (hw.substSymbols θ).toL hcθ
  have hvσ := subst_wellFormedV_of_full hσ _ (hv.substSymbols θ)
  have hwσ := subst_wellFormedV_of_full hσ _ (hw.substSymbols θ)
  have hcη := hcσ.substSymbolsRec hvσ.2 hwσ.2 hvσ.1.toLCv hwσ.1.toLCv η
  have hconj (v : BC.Value) :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  simpa only [hconj] using hcη

theorem wellFormed_names_congr {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : BC.Value) :
    v.WellFormed D Δ ↔ v.WellFormed D Δ' :=
  BC.Value.WellFormed.names_congr hn v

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
    refine ⟨hD, hlen', by simpa only [List.length_map] using hlen',
      fun τ hτ => (hwargs τ hτ).toL, ?_, ?_, fun τ hτ => (hwargs τ hτ).closed, ?_⟩
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact ((hwargs v hv).substSymbols ρ).toL
    · rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      exact (hwargs v hv).compat_substSymbols ρ |>.toShape
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact ((hwargs v hv).substSymbols ρ).closed
  have hmap : αs.map (fun α => some (BC.LftVar.free α)) = (αs.map some).map BC.LftVar.ofOpt := by
    simp only [List.map_map, Function.comp_def, BC.LftVar.ofOpt, Option.map_some]
  simp only [BC.Value.substFunDecl, hmap]
  exact BC.Value.substDecl_substSymbols_layoutEquivalent ρ hok hw'.toL hw'.closed hs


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


end BorrowCheck.LLBCA.Call
