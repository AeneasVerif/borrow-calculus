module

public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.ExpandAnnotations
public import BorrowCheck.BC.Proofs.OpenMap

/-! BC's judgements keep every type of the environment well formed (`Env.WellFormed`). -/

@[expose] public section

namespace BorrowCheck.BL.Inv

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

section Ty

theorem tyPlaceProj_wf {Γ : LftCtx} :
    ∀ {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems},
      Ty.PlaceProj Γ τ P k τ' Pi → τ.WellFormed D Δ → τ'.WellFormed D Δ
  | _, _, _, _, _, .base _ _, h => h
  | _, _, _, _, _, .derefBox e _ _ hp, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.box_iff.mp h)
  | _, _, _, _, _, .derefMutBorrow e _ _ hp _, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.mutBorrow_iff.mp h).2.2.1
  | _, _, _, _, _, .derefShrBorrow e _ _ hp _, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.shrBorrow_iff.mp h).1
  | _, _, _, _, _, .enterMutLoan e _ _ hp, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.mutLoan_iff.mp h).1
  | _, _, _, _, _, .enterShrLoan e _ _ hp, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.shrLoan_iff.mp h).1
  | _, _, _, _, _, .enterResLoan e _ _ _ hp, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.resLoan_iff.mp h).2.2.2.1
  | _, _, _, _, _, .fieldTuple e _ _ hi hp, h => by
    subst e; exact tyPlaceProj_wf hp (Ty.WellFormed.tuple_iff.mp h _ (List.getElem_mem hi))
  | _, _, _, _, _, .fieldCons e _ _ hf hp, h => by
    subst e; exact tyPlaceProj_wf hp ((Ty.WellFormed.cons_iff.mp h).2.2 _ (List.getElem_mem hf))

theorem read_nil {τ τo : Ty} (h : Ty.Read τ [] τo) : τo = τ := by
  cases h <;> simp_all

/-- A constructor application whose fields fit the declaration is compatible with its folded ADT. -/
theorem compat_cons_adt {T : String} {T_d : TypeDecl} {n : Nat} {τs υs : List Ty} (hT : D.HasTypeDecl T T_d)
    (hτl : T_d.typeVars.length = τs.length) (hn : n < T_d.constructors.length)
    (hlen : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length = υs.length)
    (hc : ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
      (hk' : k < υs.length), Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k] υs[k]) :
    Compat D (.cons T n τs υs)
      (.adt T ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs) := by
  have hl : υs.length = (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hlen.symm
  refine .consAdt rfl rfl hT (by simp) rfl hτl.symm (fun _ _ => .refl) hn rfl hl fun k hk => ?_
  have := (hc k (by rw [hlen]; exact hk) hk).symm
  simpa [TypeDecl.fieldTypes, Constructor.types] using this

/-- Writing a type compatible with the one it replaces keeps a well-formed type well formed and
    compatible with what it was. -/
theorem tyWrite_wf (hD : D.WellFormed) : ∀ {τ τn τ' τo : Ty} {Pi : PathElems},
    Ty.Write τ Pi τn τ' → Ty.Read τ Pi τo → τ.WellFormed D Δ → Compat D τn τo →
      τ'.WellFormed D Δ ∧ Compat D τ τ'
  | _, _, _, _, _, .empty e, hr, h, hc => by
    subst e; cases read_nil hr
    exact ⟨hc.wf_bwd hD h, hc.symm⟩
  | _, _, _, _, _, .derefBox e e₁ e' hw, hr, h, hc => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first
      | (have ih := tyWrite_wf hD hw ‹_› (Ty.WellFormed.box_iff.mp h) hc
         exact ⟨Ty.WellFormed.box_iff.mpr ih.1, .box rfl rfl ih.2⟩)
      | simp_all
  | _, _, _, _, _, .mutBorrow e e₁ e' hw, hr, h, hc => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first
      | (obtain ⟨hpc, hp, hcw, hα⟩ := Ty.WellFormed.mutBorrow_iff.mp h
         have ih := tyWrite_wf hD hw ‹_› hcw hc
         exact ⟨Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans ih.2, hp, ih.1, hα⟩,
           .mutBorrow rfl rfl .refl ih.2⟩)
      | simp_all
  | _, _, _, _, _, .shrBorrow e e₁ e' hw, hr, h, hc => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first
      | (obtain ⟨hw', hα⟩ := Ty.WellFormed.shrBorrow_iff.mp h
         have ih := tyWrite_wf hD hw ‹_› hw' hc
         exact ⟨Ty.WellFormed.shrBorrow_iff.mpr ⟨ih.1, hα⟩, .shrBorrow rfl rfl ih.2⟩)
      | simp_all
  | _, _, _, _, _, .mutLoan e e₁ e' hw, hr, h, hc => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first
      | (obtain ⟨hw', hα⟩ := Ty.WellFormed.mutLoan_iff.mp h
         have ih := tyWrite_wf hD hw ‹_› hw' hc
         exact ⟨Ty.WellFormed.mutLoan_iff.mpr ⟨ih.1, hα⟩,
           .mutLoan rfl (.symm (.mutLoan rfl ih.2.symm))⟩)
      | simp_all
  | _, _, _, _, _, .shrLoan e e₁ e' hw, hr, h, hc => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first
      | (obtain ⟨hw', hα⟩ := Ty.WellFormed.shrLoan_iff.mp h
         have ih := tyWrite_wf hD hw ‹_› hw' hc
         exact ⟨Ty.WellFormed.shrLoan_iff.mpr ⟨ih.1, hα⟩,
           .shrLoan rfl (.symm (.shrLoan rfl ih.2.symm))⟩)
      | simp_all
  | _, _, _, _, _, .resLoan e e₁ e' hw, hr, h, hc => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first
      | (obtain ⟨hpc, hpf, hp, hcw, hf, hα, hβ⟩ := Ty.WellFormed.resLoan_iff.mp h
         have ih := tyWrite_wf hD hw ‹_› hcw hc
         exact ⟨Ty.WellFormed.resLoan_iff.mpr ⟨hpc.trans ih.2, hpf, hp, ih.1, hf, hα, hβ⟩,
           .resLoan rfl hpc (hpc.symm.trans hpf)
             (.symm (.resLoan rfl (hpc.trans ih.2) (ih.2.symm.trans (hpc.symm.trans hpf)) ih.2.symm))⟩)
      | simp_all
  | _, _, _, _, _, .fieldTuple (f := f) e e₁ e' hf hw, hr, h, hc => by
    subst e e₁ e'
    obtain ⟨_, hr⟩ := read_tuple_inv hr
    have hs := Ty.WellFormed.tuple_iff.mp h
    have ih := tyWrite_wf hD hw hr (hs _ (List.getElem_mem hf)) hc
    refine ⟨Ty.WellFormed.tuple_iff.mpr fun σ hσ => ?_, .tuple rfl rfl (by simp) fun i hi => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
      · exact hs σ hσ
      · exact ih.1
    · by_cases hif : f = i
      · subst hif; simpa using ih.2
      · rw [List.getElem_set_ne hif]; exact .refl
  | _, _, _, _, _, .fieldCons (n := n) (τs := τs) (υs := υs) (υ' := υ') (f := f) e e₁ e' hf hw, hr, h, hc => by
    subst e e₁ e'
    obtain ⟨_, hr⟩ := read_cons_inv hr
    obtain ⟨hτs, ⟨T_d, hT, hτl, hn, hlen, hcomp⟩, hυs⟩ := Ty.WellFormed.cons_iff.mp h
    have ih := tyWrite_wf hD hw hr (hυs _ (List.getElem_mem hf)) hc
    have hlen' : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length =
        (υs.set f υ').length := by rw [List.length_set]; exact hlen
    have hcomp' : ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
        (hk' : k < (υs.set f υ').length),
        Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k] (υs.set f υ')[k] := by
      intro k hk hk'
      by_cases hfk : f = k
      · subst hfk; simpa using (hcomp f hk hf).trans ih.2
      · rw [List.getElem_set_ne hfk]; exact hcomp k hk (by simpa using hk')
    refine ⟨Ty.WellFormed.cons_iff.mpr ⟨hτs, ⟨T_d, hT, hτl, hn, hlen', hcomp'⟩, fun σ hσ => ?_⟩, ?_⟩
    · rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
      · exact hυs σ hσ
      · exact ih.1
    · exact (compat_cons_adt hT hτl hn hlen hcomp).trans (compat_cons_adt hT hτl hn hlen' hcomp').symm

end Ty

section Env

theorem placeProj_wf {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path}
    (hΩ : Env.WellFormed D Δ Ω) (h : Env.PlaceProj Γ Ω p k τ π) : τ.WellFormed D Δ := by
  obtain ⟨_, _, _, hl, hp⟩ := h
  obtain ⟨x, hx⟩ := lookup_mem hl
  exact tyPlaceProj_wf hp (hΩ _ _ hx)

theorem envWrite_wf (hD : D.WellFormed) {Ω Ω' : Env} {π : Path} {τ τo : Ty}
    (hΩ : Env.WellFormed D Δ Ω) (hr : Env.Read Ω π τo) (hc : Compat D τ τo)
    (h : Env.Write Ω π τ Ω') : Env.WellFormed D Δ Ω' := by
  obtain ⟨e, rfl, hl, hw⟩ := h
  obtain ⟨e', hl', hr⟩ := hr
  rw [e] at e'; cases e'
  rw [hl] at hl'; cases hl'
  obtain ⟨x, hx⟩ := lookup_mem hl
  intro y σ hσ
  rcases update_mem hσ with hσ | rfl
  · exact hΩ _ _ hσ
  · exact (tyWrite_wf hD hw hr (hΩ _ _ hx) hc).1

theorem write_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {k : Capa} {π : Path}
    {τ τ_d : Ty} (hΩ : Env.WellFormed D Δ Ω) (hp : Env.PlaceProj Γ Ω p k τ_d π) (hc : Compat D τ τ_d)
    (hw : Env.Write Ω π τ Ω') : Env.WellFormed D Δ Ω' :=
  envWrite_wf hD hΩ hp.toRead hc hw

theorem matchCons_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {T : String}
    {T_d : TypeDecl} {k : Nat} {αs : List (Option Lifetime)} {τs : List Ty} (hΩ : Env.WellFormed D Δ Ω)
    (hp : Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π) (hT : D.HasTypeDecl T T_d)
    (hk : k < T_d.constructors.length)
    (hw : Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParams αs τs)))) Ω') :
    Env.WellFormed D Δ Ω' := by
  obtain ⟨⟨T_d', hT', hα, hτ⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp (placeProj_wf hΩ hp)
  cases hT.unique hT'
  refine write_wf hD hΩ hp (.consAdt rfl rfl hT (by simpa using hα.symm) rfl hτ.symm (fun _ _ => .refl) hk rfl
    (by simp [Constructor.types]) fun j hj => ?_) hw
  simp [Constructor.types]
  exact .refl

/-- Instantiating a declared field with existential lifetimes yields a type compatible with
    instantiating the declaration's own binders (they differ only on free lifetimes). -/
theorem field_substParamsExists_compat (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hT : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)} {τs : List Ty}
    {γs : List (Option Lifetime)} (hτl : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) {k : Nat} (hk : k < (T_d.ctor n).fields.length) :
    Compat D (Ty.subst (T_d.substParamsExists n αs τs γs) (T_d.ctor n).fields[k])
      (Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k]) := by
  have hwf := TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs) (γs := γs) hD hT hτl hargs k
    (by simpa [TypeDecl.length_fieldTypesExists, Constructor.types] using hk)
  simp only [TypeDecl.fieldTypesExists, Constructor.types, List.getElem_map] at hwf
  refine hwf.compat_of_eraseFree ?_
  have h1 : (Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k].type).eraseFree =
      ((T_d.ctor n).fields[k].type.substTy T_d τs).eraseFree := by
    rw [Ty.subst_substParams]
    exact Ty.eraseFree_substDecl (T_d := T_d) (fun v hv => (hargs v hv).closed) _ _ (fun α hα => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα; exact LftVar.LC_ofOpt [] a)
  have h2 : (Ty.subst (T_d.substParamsExists n αs τs γs) (T_d.ctor n).fields[k].type).eraseFree =
      ((T_d.ctor n).fields[k].type.substTy T_d τs).eraseFree := by
    rw [TypeDecl.substParamsExists_eq_ctorBinders, Ty.subst_substParams,
      Ty.eraseFree_substDecl (T_d := T_d.ctorBinders n) (fun v hv => (hargs v hv).closed) _ _ (fun α hα => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα; exact LftVar.LC_ofOpt [] a),
      Ty.substTy_ctorBinders]
  exact h1.trans h2.symm

theorem matchConsExists_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {c : Capa} {π : Path}
    {T : String} {T_d : TypeDecl} {k : Nat} {αs : List (Option Lifetime)} {τs : List Ty}
    {γs : List (Option Lifetime)} (hΩ : Env.WellFormed D Δ Ω)
    (hp : Env.PlaceProj Γ Ω p c (.adt T (αs.map LftVar.ofOpt) τs) π) (hT : D.HasTypeDecl T T_d)
    (hk : k < T_d.constructors.length)
    (hw : Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParamsExists k αs τs γs)))) Ω') :
    Env.WellFormed D Δ Ω' := by
  obtain ⟨⟨T_d', hT', hα, hτ⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp (placeProj_wf hΩ hp)
  cases hT.unique hT'
  refine write_wf hD hΩ hp (.consAdt rfl rfl hT (by simpa using hα.symm) rfl hτ.symm (fun _ _ => .refl) hk rfl
    (by simp [Constructor.types]) fun j hj => ?_) hw
  simp only [Constructor.types, List.getElem_map]
  exact field_substParamsExists_compat hD hT hτ hargs (by simpa [Constructor.types] using hj)

theorem matchVariants_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {T : String}
    {T_d : TypeDecl} {k : Nat} {τs : List Ty} {V : List (Option (List Ty))} {υs : List Ty}
    (hΩ : Env.WellFormed D Δ Ω)
    (hp : Env.PlaceProj Γ Ω p .immut (.variants T τs V) π) (hT : D.HasTypeDecl T T_d)
    (hk : k < T_d.constructors.length) (hlu : Variants.lookup V k = some υs)
    (hw : Env.Write Ω π (.cons T k τs υs) Ω') :
    Env.WellFormed D Δ Ω' := by
  have hwf := placeProj_wf hΩ hp
  cases hwf with
  | variants hv _ hT' hτ hV hσ hfl hfc _ =>
    injection hv with hTe hτe hVe
    subst hTe hτe hVe hσ
    cases hT.unique hT'
    have hc1 : Compat D (.cons T k τs υs) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
      .consAdt rfl rfl hT (by simp [TypeDecl.emptyLftArgs]) rfl hτ.symm (fun _ _ => .refl) hk rfl
        (hfl k υs hlu).symm (fun j hj => (hfc k υs hlu j hj (by rw [hfl k υs hlu]; exact hj)).symm)
    have hc2 : Compat D (.variants T τs V) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
      .variantsAdt rfl rfl hT (by simp [TypeDecl.emptyLftArgs]) rfl hτ.symm (fun _ _ => .refl) hV.symm rfl
        (fun n υs' hn => (hfl n υs' hn).symm)
        (fun n υs' hn j hj hj' => (hfc n υs' hn j hj hj').symm)
    exact write_wf hD hΩ hp (hc1.trans hc2.symm) hw
  | lit hv | var hv | tuple hv | adt hv | cons hv | box hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv | bot hv | symbolic hv | ifThenElse hv
  | fnPtr hv => cases hv

theorem envSubtype_wfAux (hD : D.WellFormed) {Γ : LftCtx} :
    ∀ (l l' : List (String × Ty)), Env.Subtype D Δ Γ ⟨l⟩ ⟨l'⟩ →
      (∀ p ∈ l, p.2.WellFormed D Δ) → ∀ p ∈ l', p.2.WellFormed D Δ
  | [], [], _, _ => by simp
  | (x, τ) :: l, (x', τ') :: l', h, hf => by
    simp only [Env.Subtype] at h
    obtain ⟨-, hs, h⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hs.wf_fwd hD (hf _ List.mem_cons_self)
    · exact envSubtype_wfAux hD l l' h (fun q hq => hf q (List.mem_cons_of_mem _ hq)) p hp
  | [], _ :: _, h, _ => by simp [Env.Subtype] at h
  | _ :: _, [], h, _ => by simp [Env.Subtype] at h

theorem envSubtype_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} (h : Env.Subtype D Δ Γ Ω Ω')
    (hΩ : Env.WellFormed D Δ Ω) : Env.WellFormed D Δ Ω' := by
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  intro x τ hx
  exact envSubtype_wfAux hD l l' h (fun p hp => hΩ p.1 p.2 hp) (x, τ) hx

end Env

section Judgements

theorem evalOp_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty}
    (h : EvalOp D Δ Γ Ω op τ Ω') (hΩ : Env.WellFormed D Δ Ω) : Env.WellFormed D Δ Ω' := by
  induction h using EvalOp.rec with
  | move _ hp _ hw => exact write_wf hD hΩ hp (.bot rfl .refl) hw
  | copy _ _ _ => exact hΩ
  | literal _ _ => exact hΩ
  | literalValue _ _ => exact hΩ
  | tuple _ e hops hτs hΩs h0 hn _ ih =>
    subst hn
    exact chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hΩ) (fun i hi hvi => ih i hi hvi) _ le_rfl
  | cons _ e _ _ _ hwf _ _ hυs hΩs h0 hm _ _ _ ih =>
    subst hm
    exact chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hΩ) (fun i hi hvi => ih i hi hvi) _ le_rfl

/-- A copy of a well-formed type is well formed and compatible with it. -/
theorem copy_compat_wf {τ τ' : Ty} (h : Copy D Δ τ τ') :
    τ.WellFormed D Δ → Compat D τ τ' ∧ τ'.WellFormed D Δ := by
  induction h with
  | lit h1 h2 => subst h1 h2; exact fun hw => ⟨.refl, hw⟩
  | var h1 h2 => subst h1 h2; exact fun hw => ⟨.refl, hw⟩
  | shrBorrow h1 h2 => subst h1 h2; exact fun hw => ⟨.refl, hw⟩
  | symbolic h1 h2 => subst h1 h2; exact fun hw => ⟨.refl, hw⟩
  | fnPtr h1 h2 => subst h1 h2; exact fun hw => ⟨.refl, hw⟩
  | adt h1 h2 => subst h1 h2; exact fun hw => ⟨.refl, hw⟩
  | tuple h1 h2 hlen _ ih =>
    subst h1 h2
    intro hw
    have hs := fun i (hi : i < _) => ih i hi (Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi))
    refine ⟨.tuple rfl rfl hlen fun i hi => (hs i hi).1, Ty.WellFormed.tuple_iff.mpr fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hs i (by omega)).2
  | shrLoan h1 _ ih =>
    subst h1
    intro hw
    have hs := ih (Ty.WellFormed.shrLoan_iff.mp hw).1
    exact ⟨.shrLoan rfl hs.1, hs.2⟩
  | ifThenElse h1 h2 _ _ ih₀ ih₁ =>
    subst h1 h2
    intro hw
    rw [Ty.WellFormed.ifThenElse_iff] at hw
    obtain ⟨h₀, w₀⟩ := ih₀ hw.2.1
    obtain ⟨h₁, w₁⟩ := ih₁ hw.2.2
    exact ⟨.ifThenElse rfl (.symm (.ifThenElse rfl h₀.symm (h₁.symm.trans hw.1.symm)))
        (.symm (.ifThenElse rfl (h₀.symm.trans hw.1) h₁.symm)),
      Ty.WellFormed.ifThenElse_iff.mpr ⟨h₀.symm.trans (hw.1.trans h₁), w₀, w₁⟩⟩
  | @cons v v' T n τs υs υs' h1 h2 hlen _ ih =>
    subst h1 h2
    intro hw
    obtain ⟨hwτ, ⟨T_d, hT, hl, hn, hlf, hcf⟩, hwυ⟩ := Ty.WellFormed.cons_iff.mp hw
    have hs := fun k (hk : k < _) => ih k hk (hwυ _ (List.getElem_mem hk))
    have hcf' : ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) _).length)
        (hk' : k < υs'.length), Compat D _ υs'[k] := fun k hk hk' => (hcf k hk (by omega)).trans (hs k (by omega)).1
    refine ⟨(compat_cons_adt hT hl hn hlf hcf).trans (compat_cons_adt hT hl hn (hlf.trans hlen) hcf').symm,
      Ty.WellFormed.cons_iff.mpr ⟨hwτ, ⟨T_d, hT, hl, hn, hlf.trans hlen, hcf'⟩, fun x hx => ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact (hs k (by omega)).2
  | @variants v v' T τs V V' h1 h2 hlen hnone hlenυ _ ih =>
    subst h1 h2
    intro hw
    cases hw with
    | @variants _ _ _ _ T_d _ hv hwτ hT hl hVlen hσ hfl hcf hwυ =>
      injection hv with hTe hτe hVe
      subst hTe hτe hVe hσ
      have hlookup : ∀ n υs', Variants.lookup V' n = some υs' →
          ∃ υs, Variants.lookup V n = some υs ∧ υs.length = υs'.length := by
        intro n υs' hlu'
        cases hlu : Variants.lookup V n with
        | none =>
          have := (hnone n).mp hlu
          rw [hlu'] at this
          cases this
        | some υs => exact ⟨υs, rfl, hlenυ n υs υs' ⟨hlu, hlu'⟩⟩
      have hfl' : ∀ n υs', Variants.lookup V' n = some υs' → (T_d.ctor n).fields.length = υs'.length := by
        intro n υs' hlu'
        obtain ⟨υs, hlu, heq⟩ := hlookup n υs' hlu'
        exact (hfl n υs hlu).trans heq
      have hcf' : ∀ n υs', Variants.lookup V' n = some υs' →
          ∀ k (hk : k < υs'.length) (hk' : k < (T_d.ctor n).fields.length),
            Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]) υs'[k] := by
        intro n υs' hlu' k hk hk'
        obtain ⟨υs, hlu, heq⟩ := hlookup n υs' hlu'
        exact (hcf n υs hlu k (by omega) hk').trans (ih n υs υs' ⟨hlu, hlu'⟩ k (by omega) hk (hwυ n υs hlu k (by omega))).1
      have hc1 : Compat D (.variants T τs V) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
        .variantsAdt rfl rfl hT (by simp [TypeDecl.emptyLftArgs]) rfl hl.symm (fun _ _ => .refl) hVlen.symm rfl
          (fun n υs hlu => (hfl n υs hlu).symm)
          (fun n υs hlu k hk hk' => (hcf n υs hlu k hk hk').symm)
      have hc2 : Compat D (.variants T τs V') (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
        .variantsAdt rfl rfl hT (by simp [TypeDecl.emptyLftArgs]) rfl hl.symm (fun _ _ => .refl) (hVlen.trans hlen).symm rfl
          (fun n υs' hlu' => (hfl' n υs' hlu').symm)
          (fun n υs' hlu' k hk hk' => (hcf' n υs' hlu' k hk hk').symm)
      refine ⟨hc1.trans hc2.symm, .variants rfl hwτ hT hl (hVlen.trans hlen) rfl hfl' hcf' ?_⟩
      intro n υs' hlu' k hk
      obtain ⟨υs, hlu, heq⟩ := hlookup n υs' hlu'
      exact (ih n υs υs' ⟨hlu, hlu'⟩ k (by omega) hk (hwυ n υs hlu k (by omega))).2
    | lit hv | var hv | tuple hv | adt hv | cons hv | box hv | mutBorrow hv | shrBorrow hv
    | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv | bot hv | symbolic hv | ifThenElse hv
    | fnPtr hv => cases hv

/-- The type of an operand of a well-formed environment is well formed. -/
theorem evalOp_ty_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty}
    (h : EvalOp D Δ Γ Ω op τ Ω') (hΩ : Env.WellFormed D Δ Ω) : τ.WellFormed D Δ := by
  induction h using EvalOp.rec with
  | move _ hp _ _ => exact placeProj_wf hΩ hp
  | copy _ hp hc => exact (copy_compat_wf hc (placeProj_wf hΩ hp)).2
  | literal _ e => subst e; cases ‹Literal.Val› <;> exact .lit rfl
  | literalValue _ e => exact .lit e
  | tuple _ e hops hτs hΩs h0 hn hev ih =>
    subst e
    have hc := chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hΩ)
      (fun i hi hvi => evalOp_wf hD (hev i hi) hvi)
    refine Ty.WellFormed.tuple_iff.mpr fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ih i (by omega) (hc i (by omega))
  | cons _ e hT hn hl hwf hm hops hυs hΩs h0 hm' hev hσ hcp ih =>
    subst e
    have hc := chain (I := Env.WellFormed D Δ) hΩs (by rw [h0]; exact hΩ)
      (fun i hi hvi => evalOp_wf hD (hev i hi) hvi)
    exact .cons rfl hwf hT hl hn (by omega) hσ (fun k hk => hcp k (by omega))
      (fun k hk => ih k (by omega) (hc k (by omega)))

theorem evalRv_wf (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (h : EvalRv D Δ Γ Ω rv τ Ω') (hΩ : Env.WellFormed D Δ Ω) : Env.WellFormed D Δ Ω' := by
  cases h with
  | op _ hop => exact evalOp_wf hD hop hΩ
  | mutBorrow _ hp hc _ _ _ hw _ => exact write_wf hD hΩ hp (.mutLoan (α := some _) rfl hc) hw
  | shrBorrowFresh _ hp _ _ _ hw _ => exact write_wf hD hΩ hp (.shrLoan (α := some _) rfl .refl) hw
  | shrBorrowBorrow => exact hΩ
  | shrBorrowLoan => exact hΩ
  | resBorrow _ hp _ _ hc₁ hc₂ _ _ hw _ =>
    exact write_wf hD hΩ hp (.resLoan (α := some _) (β := some _) rfl hc₁ (hc₁.symm.trans hc₂) .refl) hw
  | fnPtr => exact hΩ
  | boolNot _ hop _ => exact evalOp_wf hD hop hΩ
  | binOpArith _ h₁ h₂ _ => exact evalOp_wf hD h₂ (evalOp_wf hD h₁ hΩ)
  | binOpCmp _ h₁ h₂ _ => exact evalOp_wf hD h₂ (evalOp_wf hD h₁ hΩ)
  | binOpBoolCmp _ h₁ h₂ _ => exact evalOp_wf hD h₂ (evalOp_wf hD h₁ hΩ)
  | intNot _ hop _ => exact evalOp_wf hD hop hΩ
  | intNeg _ hop _ _ => exact evalOp_wf hD hop hΩ
  | binOpBit _ h₁ h₂ _ => exact evalOp_wf hD h₂ (evalOp_wf hD h₁ hΩ)
  | binOpBoolBit _ h₁ h₂ _ => exact evalOp_wf hD h₂ (evalOp_wf hD h₁ hΩ)
  | binOpShift _ h₁ h₂ _ => exact evalOp_wf hD h₂ (evalOp_wf hD h₁ hΩ)
  | intCast _ hop _ => exact evalOp_wf hD hop hΩ
  | boolCast _ hop _ => exact evalOp_wf hD hop hΩ
  | new _ hop _ => exact evalOp_wf hD hop hΩ

theorem substLifetimes_wf (σ : Lifetime → Lifetime) {Ω : Env} (hΩ : Env.WellFormed D Δ Ω) :
    Env.WellFormed D Δ (Env.substLifetimes σ Ω) := by
  intro x τ' hx
  simp only [Env.substLifetimes, List.mem_map, Prod.mk.injEq] at hx
  obtain ⟨⟨y, τ⟩, hy, rfl, rfl⟩ := hx
  exact (hΩ _ _ hy).substLifetimes σ

theorem reorg_wf (hD : D.WellFormed) {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω')
    (hΩ : Env.WellFormed D Δ Ω) : Env.WellFormed D Δ Ω' := by
  induction h using Reorg.rec with
  | refl => exact hΩ
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | endLifetimes _ _ hend _ =>
    intro x τ' hx
    obtain ⟨⟨y, τ⟩, hm, _, hτ⟩ := forall₂_mem hend hx
    have hw := hΩ _ _ hm
    exact Ty.WellFormed.iff_closed_L.mpr
      ⟨hτ.closed hD (hw.closed _), (hτ.wellFormedL_iff hD (hw.closed _)).mp hw.toL⟩
  | equiv _ _ => exact hΩ
  | freshLifetime _ => exact hΩ
  | addConstraint _ _ => exact hΩ
  | collapseLifetimes _ _ _ _ => exact substLifetimes_wf _ hΩ
  | substLifetimes _ _ _ eΩ => subst eΩ; exact substLifetimes_wf _ hΩ
  | subtype hs _ => exact envSubtype_wf hD hs hΩ
  | fold hp hfold _ _ _ _ hw _ _ =>
    cases hfold with
    | @cons T T_d n αs' τs τs' υs τf e₀ e₁ hT hn hα hlenτ hcomp _ _ htf hlenυ hsub =>
      subst e₀ e₁ htf
      obtain ⟨hwτs, ⟨T_d', hT', hτl, -, -, -⟩, hwυs⟩ := Ty.WellFormed.cons_iff.mp (placeProj_wf hΩ hp)
      cases hT.unique hT'
      have hτl' : T_d.typeVars.length = τs'.length := hτl.trans hlenτ
      have hargs' : ∀ τ ∈ τs', τ.WellFormed D Δ := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (hcomp j (hlenτ ▸ hj)).wf_fwd hD (hwτs _ (List.getElem_mem (hlenτ ▸ hj)))
      have hlenF : υs.length = (T_d.ctor n).fields.length := by
        simpa [TypeDecl.length_fieldTypesExists, Constructor.types] using hlenυ
      have hcompat : Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') :=
        .consAdt rfl rfl hT hα hlenτ hτl'.symm hcomp hn rfl hlenF fun k hk => by
          have hsc := (hsub k hk).wf_compat hD (hwυs _ (List.getElem_mem hk))
          simp only [TypeDecl.fieldTypesExists, Constructor.types, List.getElem_map] at hsc
          exact hsc.trans (field_substParamsExists_compat hD hT hτl' hargs' (hlenF ▸ hk))
      exact write_wf hD hΩ hp hcompat.symm hw
  | unfold hp hT hlen1 _ _ hw => exact matchConsExists_wf hD hΩ hp hT (by omega) hw
  | forgetMutBorrow hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw _ _ =>
    exact write_wf hD hΩ hp (.bot rfl .refl) hw
  | freshSymbolic _ hp hw => exact write_wf hD hΩ hp (.symbolic rfl .refl) hw
  | addIfThenElseTrue _ hp hc _ _ hw => exact write_wf hD hΩ hp (.ifThenElse rfl .refl hc.symm) hw
  | addIfThenElseFalse _ hp hc _ _ hw => exact write_wf hD hΩ hp (.ifThenElse rfl hc.symm .refl) hw

theorem expand_wf (hD : D.WellFormed) {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (h : Env.Expand s b Ω Ω')
    (hΩ : Env.WellFormed D Δ Ω) : Env.WellFormed D Δ Ω' := by
  intro x τ' hx
  obtain ⟨⟨y, τ⟩, hy, -, he⟩ := forall₂_mem h hx
  exact he.wellFormed hD (hΩ y τ hy)

theorem fnEnv_wf {f_d : FunDecl} (hwf : f_d.WellFormed D) : Env.WellFormed D f_d.tyVarCtx f_d.env := by
  intro x τ hx
  have hty := hwf.typesWf
  simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
  rcases hx with (⟨p, hp, e⟩ | hx) | e
  · cases e
    exact .bot rfl (hty _ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨p, .inr hp, rfl⟩))
  · exact hty _ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨_, .inl hx, rfl⟩)
  · cases e
    exact .bot rfl (hty _ (by simp))

end Judgements

section Main

theorem env_wellFormed_formed {Ω : Env} (hΩ : Env.WellFormed D Δ Ω) : Env.Formed D Ω :=
  fun x τ hx => (hΩ x τ hx).formed

theorem reorg_formed (hD : D.WellFormed) {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω')
    (hΩ : Env.WellFormed D Δ Ω) : Env.Formed D Ω' :=
  env_wellFormed_formed (reorg_wf hD h hΩ)

theorem preserves_wf (hD : D.WellFormed) : Preserves D Δ (fun _ Ω => Env.WellFormed D Δ Ω) where
  reorg h hΩ := reorg_wf hD h hΩ
  op h hΩ := evalOp_wf hD h hΩ
  assign hrv hp hc hw hΩ := write_wf hD (evalRv_wf hD hrv hΩ) hp hc hw
  write _ hp hc hw hΩ := write_wf hD hΩ hp hc hw
  matchAdt hp hT hk _ _ hw hΩ := matchConsExists_wf hD hΩ hp hT hk hw
  matchVariants hp hT hk hlu hw hΩ := matchVariants_wf hD hΩ hp hT hk hlu hw
  loop _ hs _ hΩ := envSubtype_wf hD hs hΩ
  expand he hΩ := expand_wf hD he hΩ

end Main

end BorrowCheck.BL.Inv
