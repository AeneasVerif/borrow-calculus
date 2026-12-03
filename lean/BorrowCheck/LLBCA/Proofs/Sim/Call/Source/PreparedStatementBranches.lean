module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.expand_eq_of_not_mem
  BorrowCheck.LLBCA.Call.expand_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

private theorem tyArg_layout {D : DeclCtx} (T_d : TypeDecl)
    {ts us : List Ty} (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), Ty.LayoutEquivalent D ts[i] us[i])
    (a : String) :
    Ty.LayoutEquivalent D ((T_d.tyArg ts a).getD (.var a))
      ((T_d.tyArg us a).getD (.var a)) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => exact .refl rfl
  | some i =>
      by_cases hi : i < ts.length
      · have hi' : i < us.length := by omega
        simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
          Option.getD_some] using hr i hi
      · have hi' : ¬ i < us.length := by omega
        simp only [List.getElem?_eq_none (Nat.le_of_not_gt hi),
          List.getElem?_eq_none (Nat.le_of_not_gt hi'), Option.getD_none]
        exact .refl rfl

theorem Ty.LayoutEquivalent.shiftLft {D : DeclCtx} (hD : D.WellFormed) {v w : Ty}
    (h : LayoutEquivalent D v w) (c : Nat) :
    LayoutEquivalent D (v.shiftLft c) (w.shiftLft c) := by
  induction h generalizing c with
  | refl he => exact .refl (congrArg (Ty.shiftLft c) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi) c)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .mutBorrow rfl rfl (ihp c) (ihc c)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .shrBorrow rfl rfl (ih c)
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .mutLoan rfl rfl (ih c)
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .shrLoan rfl rfl (ih c)
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .resBorrow rfl rfl (ihp c) (ihf c)
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .resLoan rfl rfl (ihp c) (ihc c) (ihf c)
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .box rfl rfl (ih c)
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .adt rfl rfl hd (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi) c)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .cons rfl rfl (by simpa using hlent)
        (fun i hi => by
          simpa only [List.getElem_map] using (ht i (by simpa using hi)).shiftLft hD c)
        (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi) c)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .bot rfl rfl (hc.shiftLft hD c)
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      exact .ifThenElse rfl rfl (iha c) (ihb c)
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Ty.shiftLft]
      refine .fnPtr rfl rfl (by simpa using hlen) (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · simp only [List.getElem_map]
        rw [Ty.openLft_shiftLft_succ _ _ (Nat.zero_le c),
          Ty.openLft_shiftLft_succ _ _ (Nat.zero_le c)]
        exact ihs βs hβ i (by simpa using hi) (c + 1)
      · rw [Ty.openLft_shiftLft_succ _ _ (Nat.zero_le c),
          Ty.openLft_shiftLft_succ _ _ (Nat.zero_le c)]
        exact ih βs hβ (c + 1)
  | variants hv hw hlenτ hτ hV hnone hlenυ hs ih =>
      subst hv; subst hw
      rw [Ty.shiftLft_variants, Ty.shiftLft_variants]
      exact .variants_map _ hlenτ (fun i hi => (hτ i hi).shiftLft hD c) hV hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' c)

/-- Two layout-equivalent instantiations of the type variables of `T_d`. -/
private structure LayoutArgs (D : DeclCtx) (Δ : TyVarCtx) (T_d : TypeDecl)
    (ts us : List Ty) : Prop where
  len : T_d.typeVars.length = ts.length
  len' : ts.length = us.length
  args : ∀ v ∈ ts, v.WellFormedL D Δ
  args' : ∀ v ∈ us, v.WellFormedL D Δ
  closed : ∀ v ∈ ts, v.Closed
  closed' : ∀ v ∈ us, v.Closed
  shape : ts.map Ty.shape = us.map Ty.shape
  layout : ∀ i (hi : i < ts.length), Ty.LayoutEquivalent D ts[i] us[i]

private theorem LayoutArgs.shift {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {ts us : List Ty} (h : LayoutArgs D Δ T_d ts us) (hD : D.WellFormed) :
    LayoutArgs D Δ T_d (ts.map (Ty.shiftLft 0)) (us.map (Ty.shiftLft 0)) where
  len := by simpa only [List.length_map] using h.len
  len' := by simpa only [List.length_map] using h.len'
  args v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Ty.WellFormedL.shiftLft hD w 0 (h.args w hw)
  args' v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Ty.WellFormedL.shiftLft hD w 0 (h.args' w hw)
  closed v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [Ty.shiftLft_of_LC w [] 0 (h.closed w hw) (Nat.zero_le _)]
    exact h.closed w hw
  closed' v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [Ty.shiftLft_of_LC w [] 0 (h.closed' w hw) (Nat.zero_le _)]
    exact h.closed' w hw
  shape := by
    simpa only [List.map_map, Function.comp_def, Ty.shape_shiftLft] using h.shape
  layout i hi := by
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (h.layout i hi).shiftLft hD 0

private theorem LayoutArgs.compat {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Ty} (h : LayoutArgs D Δ T_d ts us)
    (hD : D.WellFormed) (v : Ty) (hw : v.WellFormedL D T_d.boundTyVarCtx)
    (hv : v.Closed) :
    Compat D (v.substDecl T_d (αs.map LftVar.ofOpt) ts) (v.substDecl T_d (αs.map LftVar.ofOpt) us) :=
  Compat.ofShapeRec
    (Ty.WellFormedL.substDecl hD v αs ts h.len h.args hw h.closed hv)
    (Ty.WellFormedL.substDecl hD v αs us (h.len.trans h.len') h.args' hw h.closed' hv)
    (Ty.Closed.substDecl_ofOpt hv (Tys.LC_iff.mpr h.closed))
    (Ty.Closed.substDecl_ofOpt hv (Tys.LC_iff.mpr h.closed'))
    (Ty.shape_substDecl h.shape v)

private theorem substDecl_layout_argsRec {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hD : D.WellFormed) (v : Ty) :
    ∀ (αs : List (Option Lifetime)) (ts us : List Ty), LayoutArgs D Δ T_d ts us →
      v.WellFormedL D T_d.boundTyVarCtx → v.Closed →
      Ty.LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts) (v.substDecl T_d (αs.map LftVar.ofOpt) us) := by
  suffices key : ∀ v : Ty, ∀ (T_d : TypeDecl) (αs : List (Option Lifetime))
      (ts us : List Ty), LayoutArgs D Δ T_d ts us → v.WellFormedL D T_d.boundTyVarCtx →
      v.Closed → Ty.LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts)
        (v.substDecl T_d (αs.map LftVar.ofOpt) us) from key v T_d
  intro v
  refine Ty.induct_open (motive := fun v => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ts us : List Ty),
      LayoutArgs D Δ T_d ts us → v.WellFormedL D T_d.boundTyVarCtx → v.Closed →
      Ty.LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts)
        (v.substDecl T_d (αs.map LftVar.ofOpt) us))
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants v
  case lit | symbolic =>
    intros
    simp only [Ty.substDecl]
    exact .refl rfl
  case var =>
    intro a T_d αs ts us ha hw hc
    simp only [Ty.substDecl]
    exact tyArg_layout T_d ha.len' ha.layout a
  case tuple =>
    intro vs ih T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    refine .tuple rfl rfl (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) T_d αs ts us ha (hw _ (List.getElem_mem hi)) (by lcv_close)
  case mutBorrow =>
    intro α p c ihp ihc T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .mutBorrow rfl rfl (ihp T_d αs ts us ha hw.2.1 (by lcv_close))
      (ihc T_d αs ts us ha hw.2.2 (by lcv_close))
  case shrBorrow =>
    intro α v ih T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .shrBorrow rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case mutLoan =>
    intro α v ih T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .mutLoan rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case shrLoan =>
    intro α v ih T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .shrLoan rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case resBorrow =>
    intro α p β f ihp ihf T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .resBorrow rfl rfl (ihp T_d αs ts us ha hw.2.1 (by lcv_close))
      (ihf T_d αs ts us ha hw.2.2 (by lcv_close))
  case resLoan =>
    intro α p c β f ihp ihc ihf T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .resLoan rfl rfl (ihp T_d αs ts us ha hw.2.2.1 (by lcv_close))
      (ihc T_d αs ts us ha hw.2.2.2.1 (by lcv_close)) (ihf T_d αs ts us ha hw.2.2.2.2 (by lcv_close))
  case box =>
    intro v ih T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .box rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case adt =>
    intro T βs vs ih T_d αs ts us ha hw hc
    obtain ⟨⟨T_d', hd, hα, hτ⟩, hargs⟩ := Ty.WellFormedL.adt_iff.mp hw
    simp only [Ty.substDecl]
    refine .adt rfl rfl hd (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) T_d αs ts us ha (hargs _ (List.getElem_mem hi)) (by lcv_close)
  case cons =>
    intro T n vs fs ihv ihf T_d αs ts us ha hw hc
    obtain ⟨hvs, hdecl, hfs⟩ := Ty.WellFormedL.cons_iff.mp hw
    simp only [Ty.substDecl]
    refine .cons rfl rfl (by simp only [List.length_map]) ?_
      (by simp only [List.length_map]) ?_
    · intro i hi
      simp only [List.length_map] at hi
      have hw := hvs _ (List.getElem_mem hi)
      simpa only [List.getElem_map] using
        ha.compat hD _ hw (by lcv_close)
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihf _ (List.getElem_mem hi) T_d αs ts us ha (hfs _ (List.getElem_mem hi)) (by lcv_close)
  case bot =>
    intro v ih T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .bot rfl rfl (ha.compat hD _ hw (by lcv_close))
  case ifThenElse =>
    intro s left right ihl ihr T_d αs ts us ha hw hc
    simp only [Ty.WellFormedL] at hw
    simp only [Ty.substDecl]
    exact .ifThenElse rfl rfl (ihl T_d αs ts us ha hw.2.1 (by lcv_close))
      (ihr T_d αs ts us ha hw.2.2 (by lcv_close))
  case fnPtr =>
    intro n C vs w _ _ ihopen T_d αs ts us ha hw hc
    obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
      (T_d.boundLifetimes ∪ (Ty.fnPtr n C vs w).fullLifetimes ∪
        ((Ty.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) ts).fullLifetimes ∪
        ((Ty.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) us).fullLifetimes) n
    have hT : ∀ β ∈ ηs, β ∉ T_d.boundLifetimes := fun β hβ hm =>
      hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hcomp : ∀ x, (x ∈ vs ∨ x = w) → ∀ β ∈ ηs, β ∉ x.fullLifetimes := by
      intro x hx β hβ hm
      refine hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      simp only [Ty.fullLifetimes, Finset.mem_union]
      rcases hx with hx | rfl
      · exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx hm))
      · exact Or.inr hm
    have hβs : (ηs.map some).length = n := by simpa using hlenη
    have hwo := Ty.WellFormedL.fnPtr_open hD hw hc (ηs.map some) hβs
    have hcl := hc
    simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl
    have ha' : LayoutArgs D Δ (T_d.extendLfts ηs) ts us :=
      ⟨ha.len, ha.len', ha.args, ha.args', ha.closed, ha.closed', ha.shape, ha.layout⟩
    have hfr' := hfr
    simp only [Ty.substDecl] at hfr'
    simp only [Ty.substDecl]
    refine Ty.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
      (fun a ha hm => ?_) (fun i hi => ?_) ?_
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hfr' a ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact hfr' a ha (Finset.mem_union_right _ hm)
    · have hi' : i < vs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      rw [Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs ha.closed,
        Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs ha.closed']
      exact (ihopen 0 (ηs.map some)).1 _ hm (T_d.extendLfts ηs) (T_d.padArgs αs ηs) ts us ha'
        (hwo.2.1 _ hm) (Ty.LC_openBody hβs (hcl.2.1 _ hm))
    · rw [Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs ha.closed,
        Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs ha.closed']
      exact (ihopen 0 (ηs.map some)).2 (T_d.extendLfts ηs) (T_d.padArgs αs ηs) ts us ha'
        hwo.2.2 (Ty.LC_openBody hβs hcl.2.2)
  case variants =>
    intro U vs V ihv ihV T_d αs ts us ha hw hc
    obtain ⟨hvs, -, hfs⟩ := Ty.WellFormedL.variants_iff.mp hw
    have hcV := hc
    simp only [Ty.Closed, Ty.ClosedIn, Variants.LC_iff] at hcV
    rw [Ty.substDecl_variants, Ty.substDecl_variants]
    refine .variants rfl rfl (by simp only [List.length_map]) ?_ (by simp only [List.length_map])
      (fun n => by rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none])
      ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ha.compat hD _ (hvs _ (List.getElem_mem hi)) (Tys.LC_iff.mp hcV.1 _ (List.getElem_mem hi))
    · intro n ws ws' hm hm'
      obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm
      obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm'
      obtain rfl := Option.some.inj (h₀.symm.trans h₀')
      simp only [List.length_map]
    · intro n ws ws' hm hm' k hk hk'
      obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm
      obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm'
      obtain rfl := Option.some.inj (h₀.symm.trans h₀')
      simp only [List.length_map] at hk
      have hmem := Variants.lookup_mem h₀
      simpa only [List.getElem_map] using
        ihV υs hmem _ (List.getElem_mem hk) T_d αs ts us ha (hfs υs hmem _ (List.getElem_mem hk))
          (hcV.2 υs hmem _ (List.getElem_mem hk))


theorem Ty.substDecl_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Ty}
    (hD : D.WellFormed) (hlen : T_d.typeVars.length = ts.length)
    (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ)
    (hu : ∀ v ∈ us, v.WellFormedL D Δ)
    (hr : ∀ i (hi : i < ts.length), LayoutEquivalent D ts[i] us[i]) :
    ∀ v : Ty, v.WellFormedLayout D T_d.boundTyVarCtx →
      LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts) (v.substDecl T_d (αs.map LftVar.ofOpt) us) := by
  have hshape : ts.map Ty.shape = us.map Ty.shape := by
    apply List.ext_getElem (by simpa only [List.length_map] using hlen')
    intro i hi hi'
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact ((hr i hi).symm.compatV hD (hu _ (List.getElem_mem (hlen' ▸ hi)))
      (ht _ (List.getElem_mem hi))).symm.toShape
  intro v hv
  have hcu : ∀ w ∈ us, w.Closed := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ((hr i (hlen' ▸ hi)).closed_iff hD).mp (ht _ (List.getElem_mem _)).closed
  exact substDecl_layout_argsRec hD v _ ts us
    ⟨hlen, hlen', fun w hw => (ht w hw).toL, hu, fun w hw => (ht w hw).closed, hcu, hshape, hr⟩
    hv.toL (hv.closed _)

theorem TypeDecl.fieldTypes_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Ty} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length = ts.length) (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ) (hu : ∀ v ∈ us, v.WellFormedL D Δ)
    (hr : ∀ i (hi : i < ts.length), Ty.LayoutEquivalent D ts[i] us[i])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    Ty.LayoutEquivalent D (T_d.fieldTypes n αs ts)[k]
      ((T_d.fieldTypes n αs us)[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hw := hD.ctor_wellFormedLayout hd n (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes, List.getElem_map, Constructor.types, Ty.subst_substParams]
    using Ty.substDecl_layout_args hD hlen hlen' ht hu hr _ hw

theorem Ty.LayoutEquivalent.cons_head
    {D : DeclCtx} {v : Ty} {T : String} {n : Nat} {ts vs : List Ty}
    (h : LayoutEquivalent D v (.cons T n ts vs)) :
    ∃ us ws, v = .cons T n us ws := by
  cases h with
  | refl he => exact ⟨ts, vs, he⟩
  | cons hv hw =>
      cases hw
      exact ⟨_, _, hv⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.adt_right
    {D : DeclCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)} {ts : List Ty}
    (h : LayoutEquivalent D v (.adt T (αs.map BC.LftVar.ofOpt) ts)) :
    ∃ us, ∃ hlen : us.length = ts.length,
      v = .adt T (αs.map BC.LftVar.ofOpt) us ∧
        ∀ i (hi : i < us.length), LayoutEquivalent D us[i] ts[i] := by
  cases h with
  | refl he => exact ⟨ts, rfl, he, fun _ _ => .refl rfl⟩
  | adt hv hw hd hlen hs =>
      cases hw
      exact ⟨_, hlen, hv, hs⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.expandFn
    {D : DeclCtx} {v w : Ty} (h : LayoutEquivalent D v w) (symbol : SymbolicId) (b : Bool) :
    LayoutEquivalent D (v.expandFn symbol b) (w.expandFn symbol b) := by
  induction h with
  | refl he => exact .refl (congrArg (Ty.expandFn symbol b) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .cons rfl rfl hlent ht (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .bot rfl rfl hc
  | @ifThenElse v w s a b' c d hv hw ha hb iha ihb =>
      subst hv; subst hw
      by_cases hs : symbol = s
      · subst s
        cases b with
        | false => simpa only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihb
        | true => simpa only [Ty.expandFn, ↓reduceIte] using iha
      · simp only [Ty.expandFn, hs, ↓reduceIte]
        exact .ifThenElse rfl rfl iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · simpa only [List.getElem_map, Ty.openLft_expand] using
          ihs βs hβ i (by simpa only [List.length_map] using hi)
      · simpa only [Ty.openLft_expand] using ih βs hβ
  | variants hv hw hlenτ hτ hV hnone hlenυ hs ih =>
      subst hv; subst hw
      rw [Ty.expandFn_variants, Ty.expandFn_variants]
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

theorem Env.LayoutEquivalent.expandFn
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (symbol : SymbolicId) (b : Bool) :
    LayoutEquivalent D (Ω.expandFn symbol b) (Ω'.expandFn symbol b) := by
  unfold LayoutEquivalent Env.expandFn at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.expandFn symbol b⟩ ih

theorem Env.expand_wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} (hD : D.WellFormed) (symbol : SymbolicId) (b : Bool)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expandFn symbol b).bindings, p.2.WellFormedV D Δ :=
  LLBCA.Call.expand_wellFormed hD symbol b Ω hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private expand_eq_of_not_mem
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

theorem instantiateRenamed_expand
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds)
    (s : SymbolicId) (b : Bool) (v : BC.Ty) :
    (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)).expandFn (ρ s) b =
      instantiateValueWithSymbolicIds ν σ ((v.expandFn s b).substSymbolicIds ρ) := by
  revert σ havoid
  apply BC.Ty.rec
    (motive_1 := fun v => ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)).expandFn (ρ s) b =
        instantiateValueWithSymbolicIds ν σ ((v.expandFn s b).substSymbolicIds ρ))
    (motive_2 := fun vs => ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.expandFn (ρ s) b)) =
      (((vs.map (BC.Ty.expandFn s b)).map (BC.Ty.substSymbolicIds ρ)).map
        (instantiateValueWithSymbolicIds ν σ)))
    (motive_3 := fun V => ∀ vs, some vs ∈ V → ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.expandFn (ρ s) b)) =
      (((vs.map (BC.Ty.expandFn s b)).map (BC.Ty.substSymbolicIds ρ)).map
        (instantiateValueWithSymbolicIds ν σ)))
    (motive_4 := fun vs? => ∀ vs, vs? = some vs → ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.expandFn (ρ s) b)) =
      (((vs.map (BC.Ty.expandFn s b)).map (BC.Ty.substSymbolicIds ρ)).map
        (instantiateValueWithSymbolicIds ν σ)))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn]
  case var =>
    intro a σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn]
    exact expand_eq_of_not_mem _ _ _ (havoid s a)
  case tuple =>
    intro vs ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case mutBorrow =>
    intro α p c ihp ihc σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihp σ havoid, ihc σ havoid]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case resBorrow =>
    intro α p β f ihp ihf σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihp σ havoid, ihf σ havoid]
  case resLoan =>
    intro α p c β f ihp ihc ihf σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihp σ havoid, ihc σ havoid, ihf σ havoid]
  case box =>
    intro v ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case adt =>
    intro T αs vs ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case cons =>
    intro T n ts vs iht ihv σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihv σ havoid]
  case fnPtr =>
    intro n C τs τ ihs ih σ havoid
    have hshift : ∀ s a, ρ s ∉ ((σ.shift.applyTy a).substSymbolicIds ν).symbolicIds := by
      intro s a
      simpa only [BC.RenSubst.applyTy, BC.RenSubst.shift, BC.Ty.substSymbolicIds_shiftLft,
        BC.Ty.symbolicIds_shiftLft] using havoid s a
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihs σ.shift hshift, ih σ.shift hshift]
  case ifThenElse =>
    intro t left right ihl ihr σ havoid
    by_cases hs : s = t
    · subst t
      cases b with
      | false =>
          simpa only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
            BC.Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr σ havoid
      | true =>
          simpa only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
            BC.Ty.expandFn, ↓reduceIte] using ihl σ havoid
    · have hne : ρ s ≠ ρ t := fun he => hs (hρ he)
      simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
        hs, hne, ↓reduceIte, ihl σ havoid, ihr σ havoid]
  case variants =>
    intro T τs V _ ihV σ havoid
    have hinst : ∀ W, instantiateValueWithSymbolicIds ν σ (.variants T τs W) =
        .variants T (τs.map (BC.Ty.subst σ))
          (W.map (Option.map (List.map (instantiateValueWithSymbolicIds ν σ)))) := by
      intro W
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [BC.Ty.substSymbolicIds_variants, hinst, BC.Ty.expandFn_variants,
      BC.Ty.expandFn_variants, BC.Ty.substSymbolicIds_variants, hinst,
      BC.Variants.map_optMap_map, BC.Variants.map_optMap_map, BC.Variants.map_optMap_map,
      BC.Variants.map_optMap_map]
    congr 1
    apply BC.Variants.map_optMap_congr
    intro υs hυs
    have h := ihV υs hυs σ havoid
    simp only [List.map_map] at h ⊢
    exact h
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs σ havoid
    simp only [List.map_cons, ih σ havoid, ihs σ havoid]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

theorem instantiateRenamedEnv_expand
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds)
    (s : SymbolicId) (b : Bool) (Ω : BC.Env) :
    (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)).expandFn (ρ s) b =
      instantiateEnvWithSymbolicIds ν σ ((Ω.expandFn s b).substSymbolicIds ρ) := by
  simp only [instantiateEnvWithSymbolicIds, BC.Env.expandFn, BC.Env.substSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateRenamed_expand ν ρ σ hρ havoid s b p.2)

theorem unfold_cons_compat
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Ty} {n : Nat}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts)) (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Ty.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  exact .consAdtOld rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl) hn rfl rfl
    (fun _ _ => .refl) hτ.symm

theorem unfold_cons_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts us : List BC.Ty} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hwt : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ)
    (hwu : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) us).WellFormedL D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Ty.LayoutEquivalent D ts[i] us[i]) :
    BC.Ty.LayoutEquivalent D (.cons T n ts (T_d.fieldTypes n αs ts))
      (.cons T n us (T_d.fieldTypes n αs us)) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hwt
  have hU := hd.unique hu
  subst U_d
  have hargs' := (BC.Ty.WellFormedL.adt_iff.mp hwu).2
  refine .cons rfl rfl hlen ?_ ?_ ?_
  · intro i hi
    exact ((hr i hi).symm.compatV hD (hargs' _ (List.getElem_mem (by omega)))
      (hargs _ (List.getElem_mem hi))).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    exact BC.TypeDecl.fieldTypes_layout_args hD hd hτ hlen hargs hargs' hr k hk

theorem folded_layout_front
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω_c Ω_a : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs αs_c : List (Option BC.Lifetime)}
    {ts ts_c : List BC.Ty} {branches : BC.PartialMap Nat BC.Block}
    {Ωs : Nat → BC.Env} (Φ : BC.Env → BC.Env) (V : Nat → BC.Ty)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (ha : BC.Env.PlaceProj Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (ha_c : BC.Env.PlaceProj Γ Ω_c p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) ts_c) π)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hwrites : ∀ k b, branches[k]? = some b →
      BC.Env.Write Ω π (.cons T k ts (T_d.fieldTypes k αs ts)) (Ωs k))
    (hwrites_c : ∀ k b, branches[k]? = some b →
      BC.Env.Write Ω_c π (V k) (Φ (Ωs k)))
    (hbridge : ∀ n < T_d.constructors.length,
      BC.Ty.LayoutEquivalent D (.cons T n ts_c (T_d.fieldTypes n αs_c ts_c)) (V n))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hwc : ∀ p ∈ Ω_c.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω_c) :
    ∃ us, ∃ Es : Nat → BC.Env,
      BC.Env.PlaceProj Γ Ω_a p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) us) π ∧
      ∀ k b, branches[k]? = some b →
        BC.Env.Write Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us)) (Es k) ∧
        BC.Env.LayoutEquivalent D (Es k) (Φ (Ωs k)) ∧
        (∀ p ∈ (Es k).bindings, p.2.WellFormedV D Δ) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D Δ_s) := by
  classical
  obtain ⟨v, ha_a, hv⟩ := hr.access ha_c
  obtain ⟨us, hlen, rfl, hargs⟩ := hv.adt_right
  have hwroot := envAccess_wellFormed hw ha
  have hwroot_c := envAccess_wellFormed hwc ha_c
  have hwroot_a := envAccess_wellFormed hwa ha_a
  have hsteps : ∀ k : Nat, ∃ E, ∀ b, branches[k]? = some b →
      BC.Env.Write Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us)) E ∧
      BC.Env.LayoutEquivalent D E (Φ (Ωs k)) ∧
      (∀ p ∈ E.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D Δ_s) := by
    intro k
    cases hget : branches[k]? with
    | none =>
        refine ⟨Ω_a, ?_⟩
        intro b hb
        cases hb
    | some b =>
        have hn := hbounds k (BC.PartialMap.mem_of_getElem? hget)
        have hnew := (unfold_cons_layout hD hd hwroot_a hwroot_c.toL hlen hargs).trans
          (hbridge _ hn)
        obtain ⟨E, he, hrE⟩ := hr.write hnew (hwrites_c k b hget)
        refine ⟨E, ?_⟩
        intro b' hb'
        exact ⟨he, hrE,
          envWrite_wellFormed hD he (envAccess_read ha_a) hwa (unfold_cons_compat hd hn hwroot_a),
          envWrite_wellFormed hD (hwrites k b hget)
            (envAccess_read ha) hw (unfold_cons_compat hd hn hwroot)⟩
  choose Es hEs using hsteps
  exact ⟨us, Es, ha_a, fun k b hget => hEs k b hget⟩

theorem substSymbolicIds_wf_okRec
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormedL D Δ) (hcl : ∀ v ∈ ts, v.Closed) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Ty.substSymbolicIds ρ)) := by
  refine ⟨hD, hlen, by simpa only [List.length_map] using hlen, hw, ?_, ?_, hcl, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hw u hu).substSymbolicIds (BC.Ty.ClosedIn.toLCv (hcl u hu)) ρ
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hw v hv).compat_substSymbolicIds (BC.Ty.ClosedIn.toLCv (hcl v hv)) ρ |>.toShape
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact BC.Ty.ClosedIn.substSymbolicIds ρ (hcl u hu)

theorem substSymbolicIds_wf_ok
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Ty.substSymbolicIds ρ)) :=
  substSymbolicIds_wf_okRec ρ hD hlen (fun v hv => (hw v hv).toL) (fun v hv => (hw v hv).closed)

theorem unfold_cons_rename_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Ty} {n : Nat}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedL D Δ)
    (hcl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).Closed) :
    BC.Ty.LayoutEquivalent D
      (.cons T n (ts.map (BC.Ty.substSymbolicIds ρ))
        (T_d.fieldTypes n αs (ts.map (BC.Ty.substSymbolicIds ρ))))
      ((BC.Ty.cons T n ts (T_d.fieldTypes n αs ts)).substSymbolicIds ρ) := by
  obtain ⟨⟨U_d, hu, -, hτ⟩, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hcl
  have hok := substSymbolicIds_wf_okRec ρ hD hτ hargs hcl.2
  simp only [BC.Ty.substSymbolicIds]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ((hargs _ (List.getElem_mem hi)).compat_substSymbolicIds
        (BC.Ty.ClosedIn.toLCv (hcl.2 _ (List.getElem_mem hi))) ρ).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (BC.TypeDecl.fieldTypes_substSymbolicIds_layoutEquivalent ρ hok hd hn k hk').symm

end BorrowCheck.LLBCA.Call
