module

public import BorrowCheck.BC.Proofs.VarianceTransport
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BL.Spec.FnCodesSubst

@[expose] public section

set_option linter.unusedSectionVars false

/-! A copy of BC's private `WfVariance.substDecl_comp` (BC/Proofs/VarianceTransport.lean), made available: a template
    well varianced for `U_d`, instantiated inside a type well varianced for `T_d`, is well varianced for `T_d` at the
    composed variance. -/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ### Variance composition

A declared type of `U` that is well varianced for `U`'s binders becomes well
varianced for `T_d`'s binders once `U`'s binders are instantiated by arguments
well varianced for `T_d`. Under a function-pointer binder the instantiation is
taken at the extension of `U` by the fresh lifetimes opening the binder
(`TypeDecl.extendLfts`), which are neither binders of `U` nor of `T_d`. -/

private theorem LftVariance.of_le' {T_d : TypeDecl} {α : Option Lifetime} {p q : Variance}
    (h : LftVariance T_d α q) (hpq : p ≤ q) : LftVariance T_d α p := by
  rcases α with _ | a
  · trivial
  · rw [LftVariance.some_iff_old] at h ⊢
    rcases h with ha | ⟨i, hi, hname, hle⟩
    · exact .inl ha
    · exact .inr ⟨i, hi, hname, Variance.le_trans hpq hle⟩

/-- **`WfVariance` is antitone in the polarity.** -/
private theorem WfVariance.of_le' {T_d : TypeDecl} {q : Variance} :
    ∀ {τ : Ty}, WfVariance D q T_d τ →
      ∀ {p : Variance}, p ≤ q → WfVariance D p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact fun _ => .lit heq
  | var hi heq hname hle => exact fun hpq => .varOld hi heq hname (Variance.le_trans hpq hle)
  | tuple heq _ ih => exact fun hpq => .tuple heq (fun i hi => ih i hi hpq)
  | mutBorrow heq hℓ _ _ ihp ihc =>
      exact fun hpq => .mutBorrow heq (hℓ.of_le' hpq)
        (ihp (Variance.reverse_le_reverse hpq)) (ihc hpq)
  | shrBorrow heq hℓ _ ih =>
      exact fun hpq => .shrBorrow heq (hℓ.of_le' hpq) (ih hpq)
  | mutLoan heq hℓ _ ih =>
      exact fun hpq => .mutLoan heq (hℓ.of_le' (Variance.reverse_le_reverse hpq)) (ih hpq)
  | resBorrow heq hℓ hℓ' _ _ ihp ihf =>
      exact fun hpq => .resBorrow heq (hℓ.of_le' (Variance.reverse_le_reverse hpq))
        (hℓ'.of_le' hpq) (ihp hpq) (ihf (Variance.reverse_le_reverse hpq))
  | resLoan heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      exact fun hpq => .resLoan heq (hℓ.of_le' hpq)
        (hℓ'.of_le' (Variance.reverse_le_reverse hpq))
        (ihp (Variance.reverse_le_reverse hpq)) (ihc hpq) (ihf hpq)
  | shrLoan heq hℓ _ ih =>
      exact fun hpq => .shrLoan heq (hℓ.of_le' (Variance.reverse_le_reverse hpq))
        (ih hpq)
  | box heq _ ih => exact fun hpq => .box heq (ih hpq)
  | adt heq hd hlenα hlenτ hl _ ih =>
      exact fun hpq => .adt heq hd hlenα hlenτ
        (fun i hi => (hl i hi).of_le' (Variance.compose_le_compose hpq _))
        (fun j hj => ih j hj (Variance.compose_le_compose hpq _))
  | cons heq _ ihw => exact fun hpq => .cons heq (fun k hk => ihw k hk hpq)
  | fnPtr heq hfr _ _ hcl hC ihs ih =>
      exact fun hpq => .fnPtrOld heq hfr (fun k hk => ihs k hk (Variance.reverse_le_reverse hpq))
        (ih hpq) hcl (fun c hc => ⟨(hC c hc).1.of_le' (Variance.reverse_le_reverse hpq),
          (hC c hc).2.of_le' hpq⟩)
  | bot heq => exact fun _ => .bot heq

private theorem TypeDecl.extendLfts_append (U : TypeDecl) (e f : List Lifetime) :
    (U.extendLfts e).extendLfts f = U.extendLfts (e ++ f) := by
  simp [TypeDecl.extendLfts, List.append_assoc]

private theorem TypeDecl.extendLfts_nil (U : TypeDecl) : U.extendLfts [] = U := by
  simp [TypeDecl.extendLfts]

private theorem TypeDecl.mem_boundLifetimes_extendLfts {U : TypeDecl} {e : List Lifetime}
    {x : Lifetime} :
    x ∈ (U.extendLfts e).boundLifetimes ↔ x ∈ U.boundLifetimes ∨ x ∈ e := by
  simp [TypeDecl.boundLifetimes, TypeDecl.extendLfts]

private theorem List.range_map_getD_none {xs : List (Option Lifetime)} {n : Nat}
    (h : xs.length = n) : (List.range n).map (fun i => (xs[i]?).getD none) = xs := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

private theorem TypeDecl.extendArgsOpt_nil {U : TypeDecl} {βs : List (Option Lifetime)}
    (h : βs.length = U.lifetimes.length) : U.extendArgsOpt βs [] = βs := by
  simp [TypeDecl.extendArgsOpt, List.range_map_getD_none h]

private theorem TypeDecl.extendArgsOpt_append (U : TypeDecl) (βs : List (Option Lifetime))
    (e f : List Lifetime) :
    (U.extendLfts e).extendArgsOpt (U.extendArgsOpt βs e) f = U.extendArgsOpt βs (e ++ f) := by
  have hlen : (U.extendArgsOpt βs e).length = (U.extendLfts e).lifetimes.length := by
    simp [TypeDecl.extendArgsOpt, TypeDecl.extendLfts]
  conv_lhs => rw [TypeDecl.extendArgsOpt, List.range_map_getD_none hlen]
  simp [TypeDecl.extendArgsOpt, List.append_assoc]

/-- The lifetime arguments of the extended instantiation. -/
private theorem TypeDecl.lftArg_extendOpt {U : TypeDecl} {βs : List (Option Lifetime)}
    {ext : List Lifetime} {a : Lifetime} :
    (U.extendLfts ext).lftArg (U.extendArgsOpt βs ext) a =
      if a ∈ U.boundLifetimes then U.lftArg βs a else if a ∈ ext then some a else none := by
  have key := TypeDecl.lftArg_map (T_d := U.extendLfts ext) (αs := U.extendArgsOpt βs ext)
    (f := LftVar.ofOpt) rfl (α := a)
  rw [← TypeDecl.extendArgs_map_ofOpt] at key
  split_ifs with hb he
  · rw [TypeDecl.lftArg_extend_of_bound hb, ← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl] at key
    exact LftVar.ofOpt_inj.mp key
  · rw [TypeDecl.lftArg_extend_of_fresh hb he] at key
    exact LftVar.ofOpt_inj.mp (by rw [key]; rfl)
  · rw [TypeDecl.lftArg_extend_none hb he] at key
    exact LftVar.ofOpt_inj.mp (by rw [key]; rfl)

/-- **Variance composition.** -/
theorem WfVariance.substDecl_comp' {T_d U_d : TypeDecl} {p : Variance}
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hlα : βs.length = U_d.lifetimes.length)
    (hcl : ∀ i (hi : i < βs.length), LftVariance T_d βs[i] (p.compose (U_d.lftVariance i)))
    (hlτ : υs.length = U_d.typeVars.length)
    (hυ : ∀ j (hj : j < υs.length),
      WfVariance D (p.compose (U_d.tyVarVariance j)) T_d υs[j])
    (hυc : ∀ v ∈ υs, v.Closed) :
    ∀ (N : Nat) (g : Ty), g.nodes < N → ∀ {q : Variance} {ext : List Lifetime},
      WfVariance D q U_d g →
      (∀ x ∈ ext, x ∉ T_d.boundLifetimes) → (∀ x ∈ ext, x ∉ U_d.boundLifetimes) →
      WfVariance D (p.compose q) T_d
        (g.substDecl (U_d.extendLfts ext) ((U_d.extendArgsOpt βs ext).map LftVar.ofOpt) υs) := by
  have hυs0 : υs.map (Ty.shiftLft 0) = υs := by
    conv_rhs => rw [← List.map_id υs]
    exact List.map_congr_left fun v hv => Ty.shiftLft_of_LC v [] 0 (hυc v hv) (by simp)
  have hatom : ∀ {ext : List Lifetime} {q : Variance} {α : Option Lifetime},
      (∀ x ∈ ext, x ∉ T_d.boundLifetimes) → LftVariance U_d α q →
      LftVariance T_d (α.bind ((U_d.extendLfts ext).lftArg (U_d.extendArgsOpt βs ext)))
        (p.compose q) := by
    intro ext q α hT h
    rcases α with _ | a
    · trivial
    · simp only [Option.bind_some, TypeDecl.lftArg_extendOpt]
      rw [LftVariance.some_iff_old] at h
      rcases h with ha | ⟨i, hi, rfl, hle⟩
      · rw [ite_eq_right ha]
        split_ifs with he
        · simp only [LftVariance]
          exact Or.inl (hT _ he)
        · trivial
      · have hb : (U_d.lifetimes[i]).name ∈ U_d.boundLifetimes := by
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hi, rfl⟩
        have hiβ : i < βs.length := by omega
        rw [ite_eq_left hb, TypeDecl.lftArg_getElem hnd hi, List.getElem?_eq_getElem hiβ,
          Option.getD_some]
        exact (hcl i hiβ).of_le' (Variance.compose_le_compose_right
          (by rwa [TypeDecl.lftVariance_getElem hi]) p)
  intro N
  induction N with
  | zero => intro g hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro g hN q ext h hT hU
  cases h with
  | lit heq => subst heq; simp only [Ty.substDecl]; exact .lit rfl
  | @var _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      simp only [Ty.substDecl, TypeDecl.extendLfts_tyArg, TypeDecl.tyArg_getElem hndt hi]
      have hiυ : i < υs.length := by omega
      rw [List.getElem?_eq_getElem hiυ, Option.getD_some]
      have h₀ := (hυ i hiυ).of_le' (Variance.compose_le_compose_right
        (by rwa [TypeDecl.tyVarVariance_getElem hi]) p)
      exact h₀
  | @tuple _ _ _ vs heq hvs =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact IH vs[i] (by have := Tys.nodes_getElem_le vs i hi; omega) (hvs i hi) hT hU
  | mutBorrow heq hα hp hc =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .mutBorrow rfl (hatom hT hα) ?_ (IH _ (by omega) hc hT hU)
      rw [Variance.compose_reverse]
      exact IH _ (by omega) hp hT hU
  | shrBorrow heq hα h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl (hatom hT hα) (IH _ (by omega) h₀ hT hU)
  | mutLoan heq hα h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .mutLoan rfl ?_ (IH _ (by omega) h₀ hT hU)
      rw [Variance.compose_reverse]
      exact hatom hT hα
  | resBorrow heq hα hβ hp hf =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .resBorrow rfl ?_ (hatom hT hβ) (IH _ (by omega) hp hT hU) ?_
      · rw [Variance.compose_reverse]; exact hatom hT hα
      · rw [Variance.compose_reverse]; exact IH _ (by omega) hf hT hU
  | resLoan heq hα hβ hp hc hf =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .resLoan rfl (hatom hT hα) ?_ ?_ (IH _ (by omega) hc hT hU)
        (IH _ (by omega) hf hT hU)
      · rw [Variance.compose_reverse]; exact hatom hT hβ
      · rw [Variance.compose_reverse]; exact IH _ (by omega) hp hT hU
  | shrLoan heq hα h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      refine .shrLoan rfl ?_ (IH _ (by omega) h₀ hT hU)
      rw [Variance.compose_reverse]
      exact hatom hT hα
  | box heq h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl]
      exact .box rfl (IH _ (by omega) h₀ hT hU)
  | @adt _ _ _ U V cs ts heq hd hlenα hlenτ hcs hts =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact hatom hT (hcs i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact IH ts[j] (by have := Tys.nodes_getElem_le ts j hj; omega) (hts j hj) hT hU
  | @cons _ _ _ U n ts ws heq hws =>
      subst heq
      simp only [Ty.nodes] at hN
      simp only [Ty.substDecl]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact IH ws[k] (by have := Tys.nodes_getElem_le ws k hk; omega) (hws k hk) hT hU
  | bot heq => subst heq; simp only [Ty.substDecl]; exact .bot rfl
  | @fnPtr _ _ _ n C fs f₀ βs₀ heq hfr hfs hf₀ hcl₀ hC₀ =>
      subst heq
      have hwv : WfVariance D q U_d (.fnPtr n C fs f₀) := .fnPtrOld rfl hfr hfs hf₀ hcl₀ hC₀
      simp only [Ty.nodes] at hN
      set U := U_d.extendLfts ext with hUdef
      set A := (U_d.extendArgsOpt βs ext).map LftVar.ofOpt with hAdef
      obtain ⟨γs, hγ⟩ := Fresh.exists (T_d.boundLifetimes ∪
        ((Ty.fnPtr n C fs f₀).substDecl U A υs).lifetimes ∪ U_d.boundLifetimes ∪
        (Ty.fnPtr n C fs f₀).fullLifetimes ∪ ext.toFinset) n
      have hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγU : ∀ γ ∈ γs, γ ∉ U_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγE : ∀ γ ∈ γs, γ ∉ ext := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union, List.mem_toFinset]; tauto)
      have hγP : ∀ γ ∈ γs, γ ∉ (Ty.fnPtr n C fs f₀).fullLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [Finset.mem_union]; tauto)
      have hγUx : ∀ γ ∈ γs, γ ∉ U.boundLifetimes := fun γ hb hm =>
        (TypeDecl.mem_boundLifetimes_extendLfts.mp hm).elim (hγU γ hb) (hγE γ hb)
      obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := γs)
        (hγ.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · tauto
          · exact Or.inl (Or.inr (Ty.lifetimes_subset_fullLifetimes _ hx)))
      obtain ⟨hCv, hfsv, hf₀v⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
        (τs := fs) (τ := f₀)
      have hT' : ∀ x ∈ ext ++ γs, x ∉ T_d.boundLifetimes := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hT x h
        · exact hγT x h
      have hU' : ∀ x ∈ ext ++ γs, x ∉ U_d.boundLifetimes := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hU x h
        · exact hγU x h
      have hargs : U.extendArgs (A.map (·.map (LftVar.shift 0))) γs =
          (U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt := by
        rw [hAdef, LftVar.map_map_ofOpt_shift, TypeDecl.extendArgs_map_ofOpt, hUdef,
          TypeDecl.extendArgsOpt_append]
      have hopen : ∀ w : Ty,
          (∀ x ∈ w.fullLifetimes, x ∈ (Ty.fnPtr n C fs f₀).fullLifetimes) →
          (w.substDecl U (A.map (·.map (LftVar.shift 0))) (υs.map (Ty.shiftLft 0))).open
            (γs.map some) =
          (w.open (γs.map some)).substDecl (U_d.extendLfts (ext ++ γs))
            ((U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt) υs := by
        intro w hw
        have := Ty.substDecl_openLft_extend (T_d := U) (βs := γs) hγUx w 0 A υs
          (fun γ hb hm => hγP γ hb (hw γ hm))
        rw [this, hargs, hυs0, hUdef, TypeDecl.extendLfts_append]
      have hconstr : LftVarConstraint.open (γs.map some) 0
            (U.substConstraints (A.map (·.map (LftVar.shift 0))) C) =
          (U_d.extendLfts (ext ++ γs)).substConstraints
            ((U_d.extendArgsOpt βs (ext ++ γs)).map LftVar.ofOpt)
            (LftVarConstraint.open (γs.map some) 0 C) := by
        have := TypeDecl.substConstraints_openLft_extend (T_d := U) (βs := γs) hγUx 0 A (C := C)
          (fun γ hb hm => hγP γ hb (hCv γ hm))
        rw [this, hargs, hUdef, TypeDecl.extendLfts_append]
      have hfrR : Fresh n γs (T_d.boundLifetimes ∪
          ((Ty.fnPtr n C fs f₀).substDecl U A υs).lifetimes) :=
        hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
      simp only [Ty.substDecl] at hfrR ⊢
      refine .fnPtrOld rfl hfrR (fun k hk => ?_) ?_ ?_ ?_
      · have hk' : k < fs.length := by simpa using hk
        simp only [List.getElem_map]
        rw [hopen _ (hfsv _ (List.getElem_mem hk')), Variance.compose_reverse]
        exact IH _ (by
            rw [Ty.nodes_openBody]
            have := Tys.nodes_getElem_le fs k hk'
            omega) (hfs' k hk') hT' hU'
      · rw [hopen _ hf₀v]
        exact IH _ (by rw [Ty.nodes_openBody]; omega) hf₀' hT' hU'
      · rw [hconstr]
        intro c hc
        simp only [TypeDecl.substConstraints, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).1
        obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).2
        simp only [ha, hb, TypeDecl.substLftVar_ofOpt]
        exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩
      · intro c hc
        rw [LftVarConstraint.openFree, hconstr] at hc
        simp only [TypeDecl.substConstraints, List.map_map, List.mem_map,
          Function.comp_apply] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).1
        obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl' c₀ hc₀).2
        have hmem : (⟨a, b⟩ : LftOptConstraint) ∈
            LftVarConstraint.openFree (γs.map some) C := by
          simp only [LftVarConstraint.openFree, List.mem_map]
          exact ⟨c₀, hc₀, by simp [LftVarConstraint.toFree, ha, hb]⟩
        have hab := hC' _ hmem
        simp only [LftVarConstraint.toFree, ha, hb, TypeDecl.substLftVar_ofOpt,
          LftVar.toFree?_ofOpt]
        refine ⟨?_, hatom hT' hab.2⟩
        rw [Variance.compose_reverse]
        exact hatom hT' hab.1

theorem WfVariance.adt_inv' {p} {T_d : TypeDecl} {U : String}
    {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (h : WfVariance D p T_d (.adt U (cs.map LftVar.ofOpt) gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), LftVariance T_d cs[i] (p.compose (U_d.lftVariance i))) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfVariance D (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  cases h with
  | adt heq hd' hlα hl hlτ hg =>
      injection heq with hU hc hgs
      rw [LftVar.map_ofOpt_inj] at hc
      subst hU; subst hc; subst hgs
      have he := hd.unique hd'
      subst he
      exact ⟨hlα.symm, hlτ, hl.symm, hg⟩
  | _ => simp only [reduceCtorEq] at *

/-- **A template instantiated inside a well-declared type** (`WfDeclTy.fieldType` for any template of the inner
    declaration, not only a field): without empty lifetime outside annotations, and well declared for the outer
    declaration at the composed variance once the empty lifetimes inside annotations are filled. -/
theorem WfDeclTy.substTemplate (hD : D.WellFormed) {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {q : Variance} {g : Ty}
    (hg : WfDeclTy D q U_d g) :
    (g.substDecl U_d (βs.map LftVar.ofOpt) υs).eraseLayout.noEmptyLifetime ∧
      ∃ η, WfDeclTy D (p.compose q) T_d ((g.substDecl U_d (βs.map LftVar.ofOpt) υs).fillEmpty η) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  obtain ⟨hlα, hcl, hlτ, hυ⟩ := WfVariance.adt_inv' hd hadt.variance
  have hwadt := Ty.WellFormed.adt_iff.mp hadt.wf
  have hυc : ∀ v ∈ υs, v.Closed := fun v hv => (hwadt.2.1 v hv).closed
  have hne := hadt.noEmpty
  simp only [Ty.noEmptyLifetime] at hne
  have hneL : (g.substDecl U_d (βs.map LftVar.ofOpt) υs).eraseLayout.noEmptyLifetime := by
    rw [← Ty.eraseLayout_substDecl_eraseLayout]
    refine Ty.noEmptyLifetime_eraseLayout _ (Ty.noEmptyLifetime_substDecl
      (by simpa using hlα.symm) (fun b hb => ?_) hne.2
      (Ty.noEmptyLifetime_eraseLayout _ hg.noEmpty)
      (fun x hx => hg.lftScoped x (Ty.fullLifetimes_eraseLayout g x hx)))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact fun hnone => hne.1 _ (List.mem_map_of_mem ha) (by rw [hnone])
  obtain ⟨η, hη⟩ := Infinite.exists_notMem_finset T_d.boundLifetimes
  have hwg : (g.substDecl U_d (βs.map LftVar.ofOpt) υs).WellFormed D T_d.tyVarCtx :=
    Ty.WellFormed.substDecl hD (fun α hα => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hα
        cases b <;> trivial) (by omega) hwadt.2.1
      (Ty.WellFormed.names_mono (fun a ha => by simpa [TypeDecl.tyVarCtx, TypeDecl.boundTyVarCtx] using ha) g hg.wf)
  refine ⟨hneL, η, ⟨?_, hwg.fillEmpty hD η, Ty.noEmptyLifetime_fillEmpty η _, ?_, ?_⟩⟩
  · have hres := WfVariance.substDecl_comp' hnd hndt hlα hcl hlτ hυ hυc _ _
      (Nat.lt_succ_self _) hg.variance (ext := []) (by simp) (by simp)
    rw [TypeDecl.extendLfts_nil, TypeDecl.extendArgsOpt_nil hlα] at hres
    exact WfVariance.of_eraseLayout_eq hres (Ty.eraseLayout_fillEmpty hneL)
  · intro a ha
    rw [Ty.lifetimes_fillEmpty hneL] at ha
    by_contra hnot
    have hsub : ∀ x ∈ (Ty.adt U (βs.map LftVar.ofOpt) υs).lifetimes,
        x ∈ T_d.boundLifetimes := hadt.lftScoped
    refine Ty.not_mem_lifetimes_substDecl (T_d := U_d) (αs := βs.map LftVar.ofOpt)
      (τs := υs) (b := a) g ?_ ?_ ha
    · intro α hα hmem
      exact hnot (hsub a (by
        simp only [Ty.lifetimes, Finset.mem_union]
        left
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
          ⟨α, hα, by simpa [LftVar.freeLifetimes] using hmem⟩)))
    · intro v hv hmem
      exact hnot (hsub a (by
        simp only [Ty.lifetimes, Finset.mem_union]
        right
        exact Tys.mem_foldl_lifetimes hv hmem))
  · intro a ha
    have ha' := Ty.InFnVars.of_mapOptLifetimes _ ha
    exact hadt.fnv a (Ty.InFnVars.substDecl_adt hd hndt hlτ (fun b hb => hg.fnv b hb) ha')

section DeclSym
variable {D : DeclCtx}

/-- A well-varianced template has no symbol outside its annotations. -/
theorem WfVariance.symbolicIds_eq_empty {p : Variance} {T_d : TypeDecl} {τ : Ty} (h : WfVariance D p T_d τ) :
    τ.symbolicIds = ∅ := by
  have hl : ∀ τs : List Ty, (∀ τ ∈ τs, τ.symbolicIds = ∅) →
      τs.foldl (fun (acc : Finset SymbolicId) (τ : Ty) => acc ∪ τ.symbolicIds) ∅ = ∅ := by
    intro τs h
    ext x
    simp only [BorrowCheck.BL.mem_foldl_unionS, Finset.notMem_empty, false_or, iff_false, not_exists, not_and]
    intro τ hτ hx
    rw [h τ hτ] at hx; exact Finset.notMem_empty x hx
  induction h with
  | lit hv | var _ hv | bot hv => subst hv; simp [Ty.symbolicIds]
  | tuple hv _ ih =>
    subst hv; simp only [Ty.symbolicIds]
    exact hl _ fun τ hτ => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ; exact ih i hi
  | mutBorrow hv _ _ _ ihp ihc => subst hv; simp [Ty.symbolicIds, ihp, ihc]
  | shrBorrow hv _ _ ih | mutLoan hv _ _ ih | shrLoan hv _ _ ih | box hv _ ih =>
    subst hv; simp [Ty.symbolicIds, ih]
  | resBorrow hv _ _ _ _ ihp ihf => subst hv; simp [Ty.symbolicIds, ihp, ihf]
  | resLoan hv _ _ _ _ _ ihp ihc ihf => subst hv; simp [Ty.symbolicIds, ihp, ihc, ihf]
  | adt hv _ _ _ _ _ ih =>
    subst hv; simp only [Ty.symbolicIds]
    exact hl _ fun τ hτ => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ; exact ih i hi
  | cons hv _ ih =>
    subst hv; simp only [Ty.symbolicIds]
    exact hl _ fun τ hτ => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ; exact ih i hi
  | fnPtr hv _ _ _ _ _ ihs ih =>
    subst hv; simp only [Ty.symbolicIds]
    rw [Ty.symbolicIds_openLft] at ih
    rw [hl _ fun τ hτ => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      have := ihs i hi; rwa [Ty.symbolicIds_openLft] at this, ih]
    simp

end DeclSym

end BorrowCheck.BC

namespace BorrowCheck.BC

theorem Ty.resolve_eraseLayout (s : SymbolicId → Literal.Ty → Literal.Val) :
    ∀ τ : Ty, τ.eraseLayout.resolve s = τ.resolve s := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₀ ih₁; simp only [Ty.eraseLayout, Ty.resolve, ih₀, ih₁]
  case tuple => intro τs ih; simp only [Ty.eraseLayout, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h
  case adt => intro _ _ τs ih; simp only [Ty.eraseLayout, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h
  case cons => intro _ _ _ υs _ ih; simp only [Ty.eraseLayout, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.eraseLayout, Ty.resolve, List.map_map, ih]; congr 1
    exact List.map_congr_left fun τ h => ihs τ h
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.eraseLayout_variants, Ty.resolve_variants, Ty.resolve_variants, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)
  all_goals intros; simp_all [Ty.eraseLayout, Ty.resolve]

/-- Filling the empty lifetimes inside annotations does not change the resolution. -/
theorem Ty.resolve_fillEmpty (s : SymbolicId → Literal.Ty → Literal.Val) {η : Lifetime} {τ : Ty}
    (h : τ.eraseLayout.noEmptyLifetime) : (τ.fillEmpty η).resolve s = τ.resolve s := by
  rw [← Ty.resolve_eraseLayout, Ty.eraseLayout_fillEmpty h, Ty.resolve_eraseLayout]

theorem Ty.fillEmpty_fnPtr (η : Lifetime) {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    ∃ C' τs' τ', (Ty.fnPtr n C τs τ).fillEmpty η = .fnPtr n C' τs' τ' := by
  simp [Ty.fillEmpty, Ty.mapOptLifetimes]

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

variable {A : Type}

/-- At a pointer type the reading depends only on the resolution and the shape. -/
theorem shareR_fnPtr_congr {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape} {sym : SymbolicId → Literal.Ty → Literal.Val}
    {F G : Ty} (hF : ∃ n C τs τ, F = .fnPtr n C τs τ) (hG : ∃ n C τs τ, G = .fnPtr n C τs τ)
    (hr : F.resolve sym = G.resolve sym) (hs : F.shape = G.shape) :
    shareR lft shp ck ca ty sym F = shareR lft shp ck ca ty sym G := by
  obtain ⟨n, C, τs, τ, rfl⟩ := hF
  obtain ⟨n', C', τs', τ', rfl⟩ := hG
  simp only [shareR]
  rw [hr, hs]

/-- **`fillEmpty` is invisible at a pointer node**: filling empty lifetimes that occur only inside annotations. -/
theorem shareR_fillEmpty_fnPtr {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape} {sym : SymbolicId → Literal.Ty → Literal.Val}
    {G : Ty} (hG : ∃ n C τs τ, G = .fnPtr n C τs τ) {η : Lifetime} (h : G.eraseLayout.noEmptyLifetime) :
    shareR lft shp ck ca ty sym (G.fillEmpty η) = shareR lft shp ck ca ty sym G := by
  refine shareR_fnPtr_congr ?_ hG (Ty.resolve_fillEmpty sym h) (Ty.shape_mapOptLifetimes _ G)
  obtain ⟨n, C, τs, τ, rfl⟩ := hG
  obtain ⟨C', τs', τ', e⟩ := Ty.fillEmpty_fnPtr η (n := n) (C := C) (τs := τs) (τ := τ)
  exact ⟨n, C', τs', τ', e⟩

end BorrowCheck.BL
