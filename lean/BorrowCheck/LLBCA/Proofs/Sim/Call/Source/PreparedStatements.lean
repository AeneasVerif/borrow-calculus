module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.BC.Proofs.SubstId
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedReorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.LayoutSkeleton
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.LayoutSubst
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.substLifetimes_eq_subst
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

local macro "unfold_wf" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Ty.WellFormed.tuple_iff, Ty.WellFormed.mutBorrow_iff,
    Ty.WellFormed.shrBorrow_iff, Ty.WellFormed.mutLoan_iff,
    Ty.WellFormed.shrLoan_iff, Ty.WellFormed.box_iff,
    Ty.WellFormed.resLoan_iff, Ty.WellFormed.resBorrow_iff,
    Ty.WellFormed.bot_iff, Ty.WellFormed.ifThenElse_iff,
    Ty.WellFormed.adt_iff] at $hs*)

local macro "unfold_wfv" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Ty.WellFormedV.tuple_iff, Ty.WellFormedV.mutBorrow_iff,
    Ty.WellFormedV.shrBorrow_iff, Ty.WellFormedV.mutLoan_iff,
    Ty.WellFormedV.shrLoan_iff, Ty.WellFormedV.box_iff,
    Ty.WellFormedV.resLoan_iff, Ty.WellFormedV.resBorrow_iff,
    Ty.WellFormedV.bot_iff, Ty.WellFormedV.ifThenElse_iff,
    Ty.WellFormedV.adt_iff] at $hs*)

local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Ty.WellFormedL.tuple_iff, Ty.WellFormedL.mutBorrow_iff,
    Ty.WellFormedL.shrBorrow_iff, Ty.WellFormedL.mutLoan_iff,
    Ty.WellFormedL.shrLoan_iff, Ty.WellFormedL.box_iff,
    Ty.WellFormedL.resLoan_iff, Ty.WellFormedL.resBorrow_iff,
    Ty.WellFormedL.bot_iff, Ty.WellFormedL.ifThenElse_iff,
    Ty.WellFormedL.adt_iff] at $hs*)

theorem Ty.LayoutEquivalent.allValidLifetimes
    {D : DeclCtx} {v w : Ty} (h : LayoutEquivalent D v w) (Γ : LftCtx) : v.ValidLifetimes Γ ↔ w.ValidLifetimes Γ :=
  LLBCA.BC.Ty.LayoutEquivalent.allValid_iff h Γ

theorem Ty.Endable_variants {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} :
    Ty.Endable D Δ Γ (.variants T τs V) ↔
      ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | variants heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .variants rfl h

/-- The fields of the present variants of a well-formed set of variants are well formed. -/
theorem Ty.WellFormedV.variants_field {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} (h : (Ty.variants T τs V).WellFormedV D Δ)
    {n : Nat} {υs : List Ty} (hn : Variants.lookup V n = some υs) (k : Nat)
    (hk : k < υs.length) : υs[k].WellFormedV D Δ := by
  have hc := h.closed
  simp only [Ty.Closed, Ty.ClosedIn, Variants.LC_iff] at hc
  exact ⟨hc.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk),
    (Ty.WellFormedL.variants_iff.mp h.toL).2.2 υs (Variants.lookup_mem hn) _
      (List.getElem_mem hk)⟩

/-- Endability transfers along a layout equivalence between well-formed types. -/
theorem Ty.LayoutEquivalent.endableRec {D : DeclCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx} {Γ : LftCtx},
      v.WellFormedV D Δ → w.WellFormedV D Δ →
      v.Endable D Δ Γ → w.Endable D Δ Γ := by
  induction h with
  | refl he =>
      subst he
      intro Δ Γ hv hw he
      exact he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.tuple_iff.mp hv
      have hw' := Ty.WellFormedV.tuple_iff.mp hw
      have he' := Ty.Endable_tuple.mp he
      refine Ty.Endable_tuple.mpr fun τ hτ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hv' _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))
        (he' _ (List.getElem_mem (by omega)))
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.mutBorrow_iff.mp hv
      have hw' := Ty.WellFormedV.mutBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2
      have hps := hp.subtypeV hD Δ Γ ∅ hv'.2.1 hw'.2.1
      have hcs := hc.subtypeV hD Δ Γ ∅ hv'.2.2.1 hw'.2.2.1
      have he' := Ty.Endable_mutBorrow.mp he
      exact Ty.Endable_mutBorrow.mpr ⟨fun hd => hcs.2.trans ((he'.1 hd).trans hps.1),
        ihc hv'.2.2.1 hw'.2.2.1 he'.2⟩
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp (Ty.WellFormedV.shrBorrow_iff.mp hv).2
      exact Ty.Endable_shrBorrow.mpr trivial
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.mutLoan_iff.mp hv
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2
      exact Ty.Endable_mutLoan.mpr
        (ih hv'.1 (Ty.WellFormedV.mutLoan_iff.mp hw).1 (Ty.Endable_mutLoan.mp he))
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.shrLoan_iff.mp hv
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2
      exact Ty.Endable_shrLoan.mpr
        (ih hv'.1 (Ty.WellFormedV.shrLoan_iff.mp hw).1 (Ty.Endable_shrLoan.mp he))
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.resBorrow_iff.mp hv
      have hw' := Ty.WellFormedV.resBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.2
      have hps := hp.subtypeV hD Δ Γ ∅ hv'.2.1 hw'.2.1
      have hfs := hf.subtypeV hD Δ Γ ∅ hv'.2.2.1 hw'.2.2.1
      have he' := Ty.Endable_resBorrow.mp he
      exact Ty.Endable_resBorrow.mpr ⟨ihp hv'.2.1 hw'.2.1 he'.1,
        fun hd => hps.2.trans ((he'.2 hd).trans hfs.1)⟩
  | @resLoan v w α β p p' c c' f f' hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.resLoan_iff.mp hv
      have hw' := Ty.WellFormedV.resLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.2.2.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hv'.2.2.2.2.2.2
      have hmb : LayoutEquivalent D (.mutBorrow (LftVar.ofOpt a) p c)
          (.mutBorrow (LftVar.ofOpt a) p' c') :=
        .mutBorrow rfl rfl hp hc
      have hvm : WellFormedV D Δ (.mutBorrow (LftVar.ofOpt a) p c) :=
        Ty.WellFormedV.mutBorrow_iff.mpr ⟨hv'.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.2.1⟩
      have hwm : WellFormedV D Δ (.mutBorrow (LftVar.ofOpt a) p' c') :=
        Ty.WellFormedV.mutBorrow_iff.mpr ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1, hv'.2.2.2.2.2.1⟩
      have hb : LayoutEquivalent D (.bot (.mutBorrow (LftVar.ofOpt a) p c))
          (.bot (.mutBorrow (LftVar.ofOpt a) p' c')) :=
        .bot rfl rfl ((hmb.subtypeV hD Δ .empty ∅ hvm hwm).1.toCompatRec hD hvm.toL)
      have hms := hmb.subtypeV hD Δ Γ ∅ hvm hwm
      have hvb : WellFormedV D Δ (.bot (.mutBorrow (LftVar.ofOpt a) p c)) :=
        Ty.WellFormedV.bot_iff.mpr hvm
      have hwb : WellFormedV D Δ (.bot (.mutBorrow (LftVar.ofOpt a) p' c')) :=
        Ty.WellFormedV.bot_iff.mpr hwm
      have hbs := hb.subtypeV hD Δ Γ ∅ hvb hwb
      have he' := Ty.Endable_resLoan.mp he
      exact Ty.Endable_resLoan.mpr ⟨ihc hv'.2.2.2.1 hw'.2.2.2.1 he'.1,
        ihf hv'.2.2.2.2.1 hw'.2.2.2.2.1 he'.2.1,
        fun hd => hms.2.trans ((he'.2.2 hd).trans hbs.1)⟩
  | box hv hw h ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      exact Ty.Endable_box.mpr (ih (Ty.WellFormedV.box_iff.mp hv)
        (Ty.WellFormedV.box_iff.mp hw) (Ty.Endable_box.mp he))
  | @adt v w T T_d αs vs ws hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hadt := Ty.WellFormedV.adt_iff.mp hv
      obtain ⟨αs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hadt.2.2
      obtain ⟨T_d', hd', he⟩ := Ty.Endable_adt.mp he
      refine Ty.Endable_adt.mpr ⟨T_d', hd', ?_⟩
      by_cases hp : AdtLftPending Γ αs
      · simp only [hp, ↓reduceIte] at he ⊢
        exact (LayoutEquivalent.adt rfl rfl hd hlen hs).forgettableV hD hv hw he
      · simp only [hp, ↓reduceIte] at he ⊢
        have hw' := (Ty.WellFormedV.adt_iff.mp hw).2.1
        intro j hj hf
        exact ih j (by omega) (hadt.2.1 _ (List.getElem_mem (by omega)))
          (hw' _ (List.getElem_mem hj)) (he j (by omega) hf)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := WellFormedV.cons_iff.mp hv
      have hw' := WellFormedV.cons_iff.mp hw
      have he' := Ty.Endable_cons.mp he
      refine Ty.Endable_cons.mpr fun υ hυ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
      exact ih i (by omega) (hv'.2.2 _ (List.getElem_mem (by omega)))
        (hw'.2.2 _ (List.getElem_mem hi)) (he' _ (List.getElem_mem (by omega)))
  | bot hv hw hc =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      exact Ty.Endable_bot.mpr trivial
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have hv' := Ty.WellFormedV.ifThenElse_iff.mp hv
      have hw' := Ty.WellFormedV.ifThenElse_iff.mp hw
      have he' := Ty.Endable_ifThenElse.mp he
      exact Ty.Endable_ifThenElse.mpr ⟨iha hv'.2.1 hw'.2.1 he'.1, ihb hv'.2.2 hw'.2.2 he'.2⟩
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      exact Ty.Endable_fnPtr.mpr trivial
  | @variants v w T τs τs' V V' hv hw hlenτ hτ hV hnone hlenυ hs ih =>
      subst hv; subst hw
      intro Δ Γ hv hw he
      have he' := Ty.Endable_variants.mp he
      refine Ty.Endable_variants.mpr fun m υs' hm' k hk => ?_
      obtain ⟨υs, hm⟩ : ∃ υs, Variants.lookup V m = some υs := by
        cases h : Variants.lookup V m with
        | none => exact absurd ((hnone m).mp h) (by simp [hm'])
        | some υs => exact ⟨υs, rfl⟩
      have hl := hlenυ m υs υs' hm hm'
      exact ih m υs υs' hm hm' k (by omega) hk (hv.variants_field hm k (by omega))
        (hw.variants_field hm' k hk) (he' m υs hm k (by omega))

theorem Ty.LayoutEquivalent.endable {D : DeclCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {Γ : LftCtx}
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) (he : v.Endable D Δ Γ) :
    w.Endable D Δ Γ :=
  h.endableRec hD hv.toV hw.toV he

theorem Env.LayoutEquivalent.endable
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed) (h : LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ)
    (he : BC.Env.Endable D Δ Γ Ω) : BC.Env.Endable D Δ Γ Ω' := by
  unfold LayoutEquivalent BC.Env.Endable at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil =>
      intro x τ hp
      cases hp
  | cons hp hs ih =>
      intro x τ hmem
      cases hmem with
      | head =>
          exact hp.2.endableRec hD (hw _ (List.mem_cons_self ..))
            (hw' _ (List.mem_cons_self ..)) (he _ _ (List.mem_cons_self ..))
      | tail _ hmem =>
          exact ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
            (fun q hq => hw' q (List.mem_cons_of_mem _ hq))
            (fun y υ hq => he y υ (List.mem_cons_of_mem _ hq)) x τ hmem

theorem Ty.LayoutEquivalent.substSymbolicIds
    {D : DeclCtx} {v w : Ty} (h : LayoutEquivalent D v w) (ρ : SymbolicId → SymbolicId) :
    LayoutEquivalent D (v.substSymbolicIds ρ) (w.substSymbolicIds ρ) := by
  induction h with
  | refl he => exact .refl (congrArg (Ty.substSymbolicIds ρ) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .adt rfl rfl hd (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .cons rfl rfl hlent ht (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .bot rfl rfl hc
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .ifThenElse rfl rfl iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .fnPtr rfl rfl (by simpa using hlen)
        (fun βs hβ i hi => by
          simpa only [List.getElem_map, Ty.substSymbolicIds_openBody] using
            ihs βs hβ i (by simpa using hi))
        (fun βs hβ => by simpa only [Ty.substSymbolicIds_openBody] using ih βs hβ)
  | variants hv hw hlenτ hτ hV hnone hlenυ hs ih =>
      subst hv; subst hw
      rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants]
      refine .variants rfl rfl hlenτ hτ (by simpa using hV) (fun n => by
        rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]
        exact hnone n) ?_ ?_
      · intro n ws ws' hm hm'
        obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm
        obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm'
        simpa using hlenυ n υs υs' h₀ h₀'
      · intro n ws ws' hm hm' k hk hk'
        obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm
        obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm'
        simpa only [List.getElem_map] using
          ih n υs υs' h₀ h₀' k (by simpa using hk) (by simpa using hk')

theorem Env.LayoutEquivalent.substSymbols
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (ρ : SymbolicId → SymbolicId) :
    LayoutEquivalent D (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  unfold LayoutEquivalent at *
  simp only [Env.substSymbolicIds]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (h.imp fun _ _ hp => ⟨hp.1, hp.2.substSymbolicIds ρ⟩))

theorem Ty.LayoutEquivalent.substLifetimesRec
    {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty} (hD : D.WellFormed)
    (h : LayoutEquivalent D v w) (ρ : Lifetime → Lifetime)
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    LayoutEquivalent D (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  rw [LLBCA.Call.substLifetimes_eq_subst, LLBCA.Call.substLifetimes_eq_subst]
  exact h.substRec hD (fun _ _ => by simp only [Ty.ClosedIn]) hv hw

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

theorem Ty.LayoutEquivalent.eq_of_lit_right
    {D : DeclCtx} {v : Ty} {l : Literal.Ty}
    (h : LayoutEquivalent D v (.lit l)) : v = .lit l := by
  cases h with
  | refl he => exact he
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw
  | adt hv hw | cons hv hw | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.eq_of_symbolic_right
    {D : DeclCtx} {v : Ty} {s : SymbolicId} {l : Literal.Ty}
    (h : LayoutEquivalent D v (.symbolic s l)) : v = .symbolic s l := by
  cases h with
  | refl he => exact he
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw
  | adt hv hw | cons hv hw | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.shrBorrow_right
    {D : DeclCtx} {v w : Ty} {α : Option LftVar}
    (h : LayoutEquivalent D v (.shrBorrow α w)) :
    ∃ u, v = .shrBorrow α u ∧ LayoutEquivalent D u w := by
  cases h with
  | refl he => exact ⟨w, he, .refl rfl⟩
  | shrBorrow hv hw hh =>
      cases hw
      exact ⟨_, hv, hh⟩
  | tuple hv hw | mutBorrow hv hw | mutLoan hv hw | shrLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.shrLoan_right
    {D : DeclCtx} {v w : Ty} {α : Option LftVar}
    (h : LayoutEquivalent D v (.shrLoan α w)) :
    ∃ u, v = .shrLoan α u ∧ LayoutEquivalent D u w := by
  cases h with
  | refl he => exact ⟨w, he, .refl rfl⟩
  | shrLoan hv hw hh =>
      cases hw
      exact ⟨_, hv, hh⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.box_right
    {D : DeclCtx} {v w : Ty} (h : LayoutEquivalent D v (.box w)) :
    ∃ u, v = .box u ∧ LayoutEquivalent D u w := by
  cases h with
  | refl he => exact ⟨w, he, .refl rfl⟩
  | box hv hw hh =>
      cases hw
      exact ⟨_, hv, hh⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | adt hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private related_operand_chain
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands

theorem value_subst_identity (v : BC.Ty) :
    v.subst (⟨id, BC.Ty.var⟩ : BC.RenSubst) = v :=
  BC.Ty.subst_id v

private theorem map_applyLft_id (α : Option Lifetime) :
    α.map (BC.RenSubst.applyLft ⟨id, BC.Ty.var⟩) = α := by
  cases α with
  | none => rfl
  | some a => rfl

theorem evalOp_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Ty}
    (hD : D.WellFormed) (he : BC.EvalOp D Δ Γ Ω op τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    τ.WellFormedV D Δ ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  have hm : FrozenForget.LftMorphism
      (Option.map (BC.RenSubst.applyLft ⟨id, BC.Ty.var⟩)) Γ Γ := by
    refine ⟨rfl, ?_, ?_⟩
    · intro α β hl
      rw [map_applyLft_id, map_applyLft_id]
      exact hl
    · intro α hd
      rw [map_applyLft_id]
      exact hd
  obtain ⟨-, -, -, hwτ, hwΩ⟩ := evalOp_subst hD hm (fun α ha => ha)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v hv => by simpa only [value_subst_identity] using hv)
    (fun v w hc => ⟨w.subst (⟨id, BC.Ty.var⟩ : BC.RenSubst),
      by simpa only [value_subst_identity] using hc,
      .refl rfl⟩) he hw
  exact ⟨hwτ, hwΩ⟩

theorem evalOp_renameSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (he : BC.EvalOp D Δ Γ Ω op τ Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) :
    ∃ τ_a Ω_a', BC.EvalOp D Δ Γ Ω_a (operandWithSymbolicIds ρ op) τ_a Ω_a' ∧
      BC.Ty.LayoutEquivalent D τ_a (τ.substSymbolicIds ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) ∧
      τ_a.WellFormedV D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ := by
  suffices h : ∃ τ_a Ω_a', BC.EvalOp D Δ Γ Ω_a (operandWithSymbolicIds ρ op) τ_a Ω_a' ∧
      BC.Ty.LayoutEquivalent D τ_a (τ.substSymbolicIds ρ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (Ω'.substSymbolicIds ρ) from by
    obtain ⟨τ_a, Ω_a', he, hτ, hΩ⟩ := h
    obtain ⟨hwτ, hwΩ⟩ := evalOp_wellFormed hD he hwa
    exact ⟨τ_a, Ω_a', he, hτ, hΩ, hwτ, hwΩ⟩
  induction he generalizing Ω_a with
  | move hop ha hm hwrite =>
      subst hop
      rename_i Ω₀ τ₀ Ω₁ p π
      simp only [operandWithSymbolicIds]
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      have hwτ := envAccess_wellFormed hw ha
      have hwv := envAccess_wellFormed hwa ha'
      have hc := (hv.compatV hD hwv.toL (hwτ.substSymbolicIds ρ)).trans
        (hwτ.compat_substSymbolicIds ρ).symm
      have hbot : BC.Ty.LayoutEquivalent D (.bot v) ((BC.Ty.bot τ₀).substSymbolicIds ρ) := by
        simp only [BC.Ty.substSymbolicIds]
        exact .bot rfl rfl hc
      obtain ⟨Ω_a', hwrite', hΩ⟩ := hr.write hbot (hwrite.substSymbolicIds ρ)
      have hm' := (hv.isMoveable Δ).mpr ((BC.Ty.isMoveable_substSymbolicIds _ ρ).mpr hm)
      exact ⟨v, Ω_a', .move rfl ha' hm' hwrite', hv, hΩ⟩
  | copy hop ha hc =>
      subst hop
      simp only [operandWithSymbolicIds]
      obtain ⟨v, ha', hv⟩ := hr.access (ha.substSymbolicIds ρ)
      obtain ⟨w, hc', hw⟩ := hv.copy (hc.substSymbolicIds ρ)
      exact ⟨w, Ω_a, .copy rfl ha' hc', hw, hr⟩
  | literal hop hτ =>
      subst hop; subst hτ
      simp only [operandWithSymbolicIds]
      refine ⟨_, Ω_a, .literal rfl rfl, ?_, hr⟩
      simp only [BC.Literal.Val.toType, BC.Ty.substSymbolicIds]
      exact .refl rfl
  | literalValue hop hτ =>
      subst hop; subst hτ
      simp only [operandWithSymbolicIds]
      refine ⟨_, Ω_a, .literalValue rfl rfl, ?_, hr⟩
      simp only [BC.Ty.substSymbolicIds]
      exact .refl rfl
  | tuple hop hτ hops htypes henv hzero hlast hs ih =>
      subst hop; subst hτ
      rename_i Ω Ω' n ops vs Ωs
      subst hops
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hwk => (evalOp_wellFormed hD (hs k hk) hwk).2)
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ p ∈ E.bindings, p.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E (Ωs[i.val].substSymbolicIds ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E (operandWithSymbolicIds ρ ops[i.val]) v E' ∧
          BC.Ty.LayoutEquivalent D v (vs[i.val].substSymbolicIds ρ))
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hr'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨v, E', ⟨he, hv⟩, (evalOp_wellFormed hD he hi.1).2, hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      refine ⟨.tuple (List.ofFn ts), Es ⟨ops.length, by omega⟩, ?_, ?_, ?_⟩
      · simp only [operandWithSymbolicIds]
        refine .tuple (n := ops.length) (Ωs := List.ofFn Es) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [List.length_map]
        · simp only [List.length_ofFn]
        · simp only [List.length_ofFn]
        · simpa using hEs
        · simp only [List.getElem_ofFn]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using (hPs ⟨i, hi⟩).1
      · simp only [BC.Ty.substSymbolicIds]
        refine .tuple rfl rfl ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2
  | cons hop hτ hd hn hty hargsWF hmf hops htypes henv hzero hlast hs hσd hcompat ih =>
      subst hop; subst hτ
      rename_i Ω Ω' T n m τargs ops vs Ωs T_d σd
      subst hops
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hwk => (evalOp_wellFormed hD (hs k hk) hwk).2)
      have hvals : ∀ k (hk : k < vs.length), vs[k].WellFormedV D Δ := by
        intro k hk
        exact (evalOp_wellFormed hD (hs k (by omega)) (hstates k (by omega))).1
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ p ∈ E.bindings, p.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E (Ωs[i.val].substSymbolicIds ρ))
        (fun i E v E' => BC.EvalOp D Δ Γ E (operandWithSymbolicIds ρ ops[i.val]) v E' ∧
          BC.Ty.LayoutEquivalent D v (vs[i.val].substSymbolicIds ρ) ∧ v.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨v, E', he, hv, hr'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          obtain ⟨hwv, hwE'⟩ := evalOp_wellFormed hD he hi.1
          exact ⟨v, E', ⟨he, hv, hwv⟩, hwE', hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      refine ⟨.cons T n τargs (List.ofFn ts), Es ⟨ops.length, by omega⟩, ?_, ?_, ?_⟩
      · simp only [operandWithSymbolicIds]
        refine .cons (m := ops.length) (Ωs := List.ofFn Es)
          rfl rfl hd hn hty hargsWF hmf (by simp) (by simp) (by simp) ?_ ?_ ?_ hσd ?_
        · simpa using hEs
        · simp only [List.getElem_ofFn]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using (hPs ⟨i, hi⟩).1
        · intro i hi
          have hi' : i < vs.length := by omega
          have hwv := hvals i hi'
          have hc := ((hPs ⟨i, hi⟩).2.1.compatV hD (hPs ⟨i, hi⟩).2.2.toL
            (hwv.substSymbolicIds ρ)).symm
          simpa only [List.getElem_ofFn] using
            (hcompat i hi).trans ((hwv.compat_substSymbolicIds ρ).trans hc)
      · simp only [BC.Ty.substSymbolicIds]
        refine .cons rfl rfl rfl (fun _ _ => .refl) ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2.1
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2

theorem env_layout_substSymbolicIds
    {D : BC.DeclCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω') (ρ : SymbolicId → SymbolicId) :
    BC.Env.LayoutEquivalent D (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  unfold BC.Env.LayoutEquivalent BC.Env.substSymbolicIds at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.substSymbolicIds ρ⟩ ih

theorem env_layout_subst
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω Ω' : BC.Env}
    (hD : D.WellFormed) (h : BC.Env.LayoutEquivalent D Ω Ω') (σ : BC.RenSubst)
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

theorem value_layout_instantiateWithSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Ty}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (h : BC.Ty.LayoutEquivalent D v w)
    (hv : v.WellFormedV D Δ) (hw : w.WellFormedV D Δ) :
    BC.Ty.LayoutEquivalent D (instantiateValueWithSymbolicIds ν σ v)
      (instantiateValueWithSymbolicIds ν σ w) := by
  rw [← instantiateValueWithSymbolicIds_conjugate ν σ η hη v,
    ← instantiateValueWithSymbolicIds_conjugate ν σ η hη w]
  exact ((h.substSymbolicIds η.symm).substRec hD (σ := σ) hσc
    (hv.substSymbolicIds η.symm).toL (hw.substSymbolicIds η.symm).toL).substSymbolicIds η

theorem env_layout_instantiateWithSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω Ω' : BC.Env}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ.names, (σ.ty x).ClosedIn [])
    (h : BC.Env.LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) :
    BC.Env.LayoutEquivalent D (instantiateEnvWithSymbolicIds ν σ Ω)
      (instantiateEnvWithSymbolicIds ν σ Ω') := by
  unfold BC.Env.LayoutEquivalent instantiateEnvWithSymbolicIds at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      exact .cons ⟨hp.1, value_layout_instantiateWithSymbolicIds ν σ η hη hD hσc hp.2
        (hw _ (List.mem_cons_self ..)) (hw' _ (List.mem_cons_self ..))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw' p (List.mem_cons_of_mem _ hp)))

theorem operandWithSymbolicIds_eq_self (ρ : SymbolicId → SymbolicId) (op : BC.Operand) :
    operandWithSymbolicIds ρ op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbolicIds ρ op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbolicIds ρ) = ops)
    (t := op)
  case move | copy | lit =>
    intros
    simp only [operandWithSymbolicIds]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbolicIds, ih]
  case cons =>
    intro T n τs ops ih
    simp only [operandWithSymbolicIds, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem rvalueWithSymbolicIds_eq_self (ρ : SymbolicId → SymbolicId) (rv : BC.Rvalue) :
    rvalueWithSymbolicIds ρ rv = rv := by
  cases rv with
  | op op | unOp u op | cast op τ | new op | fnPtr =>
      simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | binOp o a b => simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | mutBorrow p | shrBorrow p | resBorrow p => rfl

theorem instantiateOperandWithSymbolicIds_eq_subst
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (op : BC.Operand) :
    instantiateOperandWithSymbolicIds ν σ op = op.subst σ := by
  apply BC.Operand.rec
    (motive_1 := fun op => instantiateOperandWithSymbolicIds ν σ op = op.subst σ)
    (motive_2 := fun ops =>
      ops.map (instantiateOperandWithSymbolicIds ν σ) = ops.map (BC.Operand.subst σ))
    (t := op)
  case move | copy | lit =>
    intros
    simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst]
  case tuple =>
    intro ops ih
    simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst, ih]
  case cons =>
    intro T n τs ops ih
    simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRvalueWithSymbolicIds_eq_subst
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (rv : BC.Rvalue) :
    instantiateRvalueWithSymbolicIds ν σ rv = rv.subst σ := by
  cases rv with
  | op op | unOp u op | cast op τ | new op =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | fnPtr => rfl
  | binOp o a b =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | mutBorrow p | shrBorrow p | resBorrow p => rfl

theorem env_wellFormed_substSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω : BC.Env}
    (ρ : SymbolicId → SymbolicId) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.substSymbolicIds ρ).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (hw q hq).substSymbolicIds ρ

theorem env_wellFormed_subst
    {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {Ω : BC.Env} {σ : BC.Subst}
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ → (v.subst σ).WellFormed D Δ')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (substEnv σ Ω).bindings, p.2.WellFormedV D Δ' := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact LLBCA.Call.subst_wellFormedV_of_full hσ q.2 (hw q hq)

/-- Instantiating a symbol-free type by a symbol-free substitution yields a
    symbol-free type. -/
theorem value_subst_symbolicIds_empty {σ : BC.RenSubst}
    (hσ : ∀ a, (σ.applyTy a).symbolicIds = ∅) {τ : BC.Ty} (hτ : τ.symbolicIds = ∅) :
    (τ.subst σ).symbolicIds = ∅ :=
  Finset.eq_empty_of_forall_notMem fun s =>
    value_subst_avoids (fun a => by simp only [hσ a, Finset.notMem_empty, not_false_eq_true])
      τ (by simp only [hτ, Finset.notMem_empty, not_false_eq_true])

theorem rvalueFnArgsSymbolFree_subst {σ : BC.RenSubst}
    (hσ : ∀ a, (σ.applyTy a).symbolicIds = ∅) {rv : BC.Rvalue}
    (h : RvalueFnArgsSymbolFree rv) : RvalueFnArgsSymbolFree (rv.subst σ) := by
  cases rv with
  | fnPtr f αs τs =>
      intro τ hτ
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact value_subst_symbolicIds_empty hσ (h τ₀ h₀)
  | op | mutBorrow | shrBorrow | resBorrow | binOp | unOp | cast | new => trivial

theorem compat_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {v w : BC.Ty}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hv : v.WellFormedV D Δ_s) (hw : w.WellFormedV D Δ_s) (hc : BC.Compat D v w) :
    BC.Compat D (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ))
      (instantiateValueWithSymbolicIds ν σ (w.substSymbolicIds ρ)) := by
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hcθ := hc.substSymbolicIdsRec hv.toL hw.toL hv.1.toLCv hw.1.toLCv θ
  have hcσ := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ)
    (hv.substSymbolicIds θ).toL (hw.substSymbolicIds θ).toL hcθ
  have hvσ := subst_wellFormedV_of_full hσ _ (hv.substSymbolicIds θ)
  have hwσ := subst_wellFormedV_of_full hσ _ (hw.substSymbolicIds θ)
  have hcη := hcσ.substSymbolicIdsRec hvσ.toL hwσ.toL hvσ.1.toLCv hwσ.1.toLCv η
  have hconj (v : BC.Ty) :
      ((v.substSymbolicIds θ).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ) := by
    rw [← BC.Ty.substSymbolicIds_comp]
    exact instantiateValueWithSymbolicIds_conjugate ν σ η hη (v.substSymbolicIds ρ)
  simpa only [hconj] using hcη

theorem substFunDecl_substSymbolicIds_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Ty} {v : BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hlen : f_d.typeVars.length = τs.length)
    (hwargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hw : v.WellFormed D f_d.tyVarCtx) (hs : v.symbolicIds = ∅) :
    BC.Ty.LayoutEquivalent D ((v.substFunDecl f_d αs τs).substSymbolicIds ρ)
      (v.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ρ))) := by
  have hlen' : f_d.binders.typeVars.length = τs.length := by
    simpa only [BC.FunDecl.binders, List.length_map] using hlen
  have hnames : f_d.tyVarCtx.names = f_d.binders.boundTyVarCtx.names := by
    ext a
    simp only [BC.FunDecl.tyVarCtx, BC.TypeDecl.boundTyVarCtx, BC.FunDecl.binders,
      BC.TypeDecl.boundTypeVars, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
    simp
  have hw' := BC.Ty.WellFormedLayout.names_mono (fun _ h => hnames ▸ h) v hw.toLayout
  have hok : BC.SubstWfOk D f_d.binders Δ τs (τs.map (BC.Ty.substSymbolicIds ρ)) := by
    refine ⟨hD, hlen', by simpa only [List.length_map] using hlen',
      fun τ hτ => (hwargs τ hτ).toL, ?_, ?_, fun τ hτ => (hwargs τ hτ).closed, ?_⟩
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact ((hwargs v hv).substSymbolicIds ρ).toL
    · rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      exact (hwargs v hv).compat_substSymbolicIds ρ |>.toShape
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact ((hwargs v hv).substSymbolicIds ρ).closed
  have hmap : αs.map (fun α => some (BC.LftVar.free α)) = (αs.map some).map BC.LftVar.ofOpt := by
    simp only [List.map_map, Function.comp_def, BC.LftVar.ofOpt, Option.map_some]
  simp only [BC.Ty.substFunDecl, hmap]
  exact BC.Ty.substDecl_substSymbolicIds_layoutEquivalent ρ hok hw'.toL (hw'.closed _) hs


theorem state_singleton_env_eq {r : BC.Result} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (h : ({.state r Γ Ω} : Set BC.Outcome) = {.state r Γ Ω'}) : Ω = Ω' :=
  (BC.Outcome.state.inj (Set.singleton_injective h)).2.2


end BorrowCheck.LLBCA.Call
