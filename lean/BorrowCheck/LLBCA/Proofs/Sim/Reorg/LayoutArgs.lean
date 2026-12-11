module

public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities
public import BorrowCheck.BC.Proofs.SubstDecl

/-!
# Layout-equivalent instantiations of declared types

Instantiating the declared types of a declaration at pointwise layout-equivalent type arguments
gives layout-equivalent types (`Value.substDecl_layout_args`, `TypeDecl.fieldTypes_layout_args`).
Moved here from `Call/Source/PreparedStatementBranches.lean`, unchanged, so that the
reorganization simulation can use it.
-/

@[expose] public section

namespace BorrowCheck.BC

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
  | variants hv hw hlenτ hτ hV hnone hlenυ _ ih =>
      subst hv; subst hw
      rw [Ty.shiftLft_variants, Ty.shiftLft_variants]
      exact .variants_map _ hlenτ (fun i hi => (hτ i hi).shiftLft hD c) hV hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' c)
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
  case variants =>
    intro T τs V _ ihV T_d αs ts us ha hw hc
    obtain ⟨hτw, -, hVw⟩ := Ty.WellFormedL.variants_iff.mp hw
    have hcl : (∀ τ ∈ τs, τ.Closed) ∧ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.Closed := by
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact ⟨fun τ hτ => Tys.LC_iff.mp hc.1 τ hτ,
        fun υs h υ hυ => Variants.LC_iff.mp hc.2 υs h υ hυ⟩
    rw [Ty.substDecl_variants, Ty.substDecl_variants]
    refine .variants rfl rfl (by simp only [List.length_map]) ?_ (by simp only [List.length_map])
      ?_ ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ha.compat hD _ (hτw _ (List.getElem_mem hi)) (hcl.1 _ (List.getElem_mem hi))
    · intro n
      simp only [Variants.lookup_map_optMap, Option.map_eq_none_iff]
    · intro n υs υs' h h'
      rw [Variants.lookup_map_optMap] at h h'
      obtain ⟨μs, hμ, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hμ] at h'
      cases h'
      simp only [List.length_map]
    · intro n υs υs' h h' k hk hk'
      rw [Variants.lookup_map_optMap] at h h'
      obtain ⟨μs, hμ, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hμ] at h'
      cases h'
      simp only [List.length_map] at hk
      have hm := Variants.lookup_mem hμ
      simpa only [List.getElem_map] using
        ihV μs hm _ (List.getElem_mem hk) T_d αs ts us ha (hVw μs hm _ (List.getElem_mem hk))
          (hcl.2 μs hm _ (List.getElem_mem hk))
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
    {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length = ts.length) (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ) (hu : ∀ v ∈ us, v.WellFormedL D Δ)
    (hr : ∀ i (hi : i < ts.length), Ty.LayoutEquivalent D ts[i] us[i])
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs ts γs).length) :
    Ty.LayoutEquivalent D (T_d.fieldTypesExists n αs ts γs)[k]
      ((T_d.fieldTypesExists n αs us γs)[k]'(by
        simpa only [TypeDecl.length_fieldTypesExists] using hk)) := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.length_fieldTypesExists] using hk
  have hw := hD.ctor_wellFormedLayout hd n (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] using
    Ty.substDecl_layout_args (T_d := T_d.ctorBinders n) hD hlen hlen' ht hu hr _ hw

end BorrowCheck.BC
