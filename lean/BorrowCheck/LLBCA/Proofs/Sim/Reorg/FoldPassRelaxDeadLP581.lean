module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRelaxDeadDR581
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FieldWalkSplit

/-!
# DR-FIELD's header in the LIFETIME-PARAMETER class (round m581B)

`reports/bc3-wB-m581.md`. A characterization lemma for the leftover of the (LS1) producer
`fold_pass_ls1Chain_m581B` (it is not needed by the wiring: the producer decides admissibility by
cases): when the nested fold `K`'s field `k` is declared `&'x mut (P₀ | C₀)` with `'x` a COVARIANT
lifetime parameter not occurring in `P₀`, `C₀`, re-heading `'x ↦ ∅` is an admissible DR-FIELD
header up to the new header's BC forgettability (`Env.drFieldAdmK_m581B`). Kept in its own module
because it reads the substitution congruence `BC.Ty.subst_congr_fws` (`Environment/FieldWalkSplit`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The lifetime arguments of the instantiation, with one lifetime argument erased**
    (round m581B): `T_d.substParamsExists` at `αs.set i none` agrees with the one at `αs` off the
    `i`-th lifetime parameter, and maps it to `∅`. -/
theorem BC.TypeDecl.substLftSet_m581B {T_d : BC.TypeDecl} {n i : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {x : Lifetime}
    (hfind : (T_d.lifetimes.map BC.LftBinder.name ++ T_d.ctorExists n).findIdx?
      (fun b => decide (b = x)) = some i)
    (hi : i < T_d.lifetimes.length) (hlenα : αs.length = T_d.lifetimes.length) :
    (T_d.substParamsExists n αs τs γs).lftVars x = αs[i]'(hlenα ▸ hi) ∧
      (T_d.substParamsExists n (αs.set i none) τs γs).lftVars x = none ∧
      ∀ y, y ≠ x → (T_d.substParamsExists n (αs.set i none) τs γs).lftVars y =
        (T_d.substParamsExists n αs τs γs).lftVars y := by
  have hiα : i < αs.length := hlenα ▸ hi
  obtain ⟨hil, hxi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  simp only [decide_eq_true_eq] at hxi
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · simp only [BC.TypeDecl.substParamsExists, BC.Subst.ofParams, hfind]
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_mapIdx]
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiα]
  · simp only [BC.TypeDecl.substParamsExists, BC.Subst.ofParams, hfind]
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_mapIdx]
    simp [List.getElem?_eq_getElem hi, List.getElem?_set_self hiα]
  · simp only [BC.TypeDecl.substParamsExists, BC.Subst.ofParams]
    split
    · rename_i j hj
      obtain ⟨hjl, hyj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      simp only [decide_eq_true_eq] at hyj
      have hji : j ≠ i := by
        rintro rfl
        exact hy (hyj.symm.trans hxi)
      by_cases hjL : j < T_d.lifetimes.length
      · rw [List.getElem?_append_left (by simpa using hjL),
          List.getElem?_append_left (by simpa using hjL), List.getElem?_mapIdx,
          List.getElem?_mapIdx]
        simp only [List.getElem?_set_ne (Ne.symm hji)]
      · rw [List.getElem?_append_right (by simpa using hjL),
          List.getElem?_append_right (by simpa using hjL)]
        simp
    · rfl

/-- **The header facts of the LIFETIME-PARAMETER class** (round m581B): `K`'s field `k` declared
    `&'x mut (P₀ | C₀)`, `'x` the `i`-th lifetime parameter, COVARIANT, not occurring in `P₀`, `C₀`:
    the header `αs.set i ∅` has P-RELAX's data (first disjunct, Lft-Dead-Le), valid arguments, and
    turns the instantiated field type `&αs[i] mut (P | C)` (well formed) into `&∅ mut (P | C)`. -/
theorem Env.lpHeader_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {ηs : List Lifetime} {k i : Nat} {x : Lifetime} {P₀ C₀ : BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hτlen : T_d.typeVars.length = τs.length)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC)
    (hαv : ∀ a ∈ αs, BC.LftValid Γh a) (hlenα : αs.length = T_d.lifetimes.length)
    (hty : (T_d.ctor n).types[k]? = some (.mutBorrow (some (.free x)) P₀ C₀))
    (hfind : (T_d.lifetimes.map BC.LftBinder.name ++ T_d.ctorExists n).findIdx?
      (fun b => decide (b = x)) = some i)
    (hi : i < T_d.lifetimes.length) (hvar : T_d.lftVariance i = .covariant)
    (hxP : x ∉ P₀.fullLifetimes) (hxC : x ∉ C₀.fullLifetimes) :
    ∃ (β : Option Lifetime) (P C : BC.Ty),
      Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs (αs.set i none) τs τs ηs ∧
      (∀ a ∈ αs.set i none, BC.LftValid Γh a) ∧
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some (.mutBorrow β P C) ∧
      (BC.Ty.mutBorrow β P C).WellFormed D Δ.toBC ∧
      (T_d.fieldTypesExists n (αs.set i none) τs (ηs.map some))[k]? =
        some (.mutBorrow (none : Option Lifetime) P C) := by
  have hiα : i < αs.length := hlenα ▸ hi
  obtain ⟨hσx, hσ'x, hσy⟩ := BC.TypeDecl.substLftSet_m581B (τs := τs) (γs := ηs.map some) hfind hi
    hlenα
  set σ := T_d.substParamsExists n αs τs (ηs.map some) with hσ
  set σ' := T_d.substParamsExists n (αs.set i none) τs (ηs.map some) with hσ'
  have hcongr : ∀ τ : BC.Ty, x ∉ τ.fullLifetimes → τ.subst σ' = τ.subst σ := fun τ hx =>
    BC.Ty.subst_congr_fws τ σ' σ (fun y hy => hσy y (fun h => hx (h ▸ hy))) (fun _ _ => rfl)
  have hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? =
      some (.mutBorrow (αs[i]'hiα : Option Lifetime) (P₀.subst σ) (C₀.subst σ)) := by
    simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hty, Option.map_some,
      BC.Ty.subst, BC.LftVar.subst, ← hσ, hσx, BC.LftVar.monadLift_eq_ofOpt]
  have hF'k : (T_d.fieldTypesExists n (αs.set i none) τs (ηs.map some))[k]? =
      some (.mutBorrow (none : Option Lifetime) (P₀.subst σ) (C₀.subst σ)) := by
    simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hty, Option.map_some,
      BC.Ty.subst, BC.LftVar.subst, ← hσ', hσ'x, hcongr P₀ hxP, hcongr C₀ hxC]
    rfl
  obtain ⟨hk, hFk'⟩ := List.getElem_of_getElem? hFk
  have hFwf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (Δ := Δ.toBC) (n := n) (αs := αs)
    (γs := ηs.map some) hD hT hτlen hτwf k hk
  rw [hFk'] at hFwf
  have hlen : αs.length = (αs.set i none).length := (List.length_set ..).symm
  have hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs (αs.set i none) τs τs ηs := by
    refine .inl ⟨hlen, rfl, fun j hj => ?_, fun j hj => BC.SubtypeMV.refl_self,
      fun j hj => .refl, hτwf⟩
    rw [List.getElem_set]
    split
    · rename_i hij
      subst hij
      rw [hvar]
      exact .deadLe (.emptyDead rfl)
    · exact BC.LftComp.refl_self
  have hα'v : ∀ a ∈ αs.set i none, BC.LftValid Γh a := by
    intro a ha
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · exact hαv a ha
    · exact .inl rfl
  exact ⟨_, _, _, hdata, hα'v, hFk, hFwf, hF'k⟩

/-- **DR-FIELD's header in the LIFETIME-PARAMETER class** (round m581B): the judged node is the
    nested fold `K` itself (`R₂ = []`), `K`'s field `k` is declared `&'x mut (P₀ | C₀)` with `'x`
    the `i`-th lifetime parameter, COVARIANT, not occurring in `P₀`, `C₀`, and `K`'s field value
    `f` is a mutable borrow typed against the instantiated field type at `K`'s index. Then
    `αs.set i ∅` is an admissible DR-FIELD header as soon as the re-headed fold is BC-forgettable at
    `Α'` outside a box (`hfg`). -/
theorem Env.drFieldAdmLP_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {t : BC.Ty}
    {k i : Nat} {x : Lifetime} {P₀ C₀ : BC.Ty} {f : Value}
    {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty} {wf : Value}
    (hT : D.HasTypeDecl T T_d)
    (hj' : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC t)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hτlen : T_d.typeVars.length = τs.length)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hτv : ∀ v ∈ τs, v.ValidLifetimes Γh)
    (hαv : ∀ a ∈ αs, BC.LftValid Γh a) (hlenα : αs.length = T_d.lifetimes.length)
    (hty : (T_d.ctor n).types[k]? = some (.mutBorrow (some (.free x)) P₀ C₀))
    (hfind : (T_d.lifetimes.map BC.LftBinder.name ++ T_d.ctorExists n).findIdx?
      (fun b => decide (b = x)) = some i)
    (hi : i < T_d.lifetimes.length) (hvar : T_d.lftVariance i = .covariant)
    (hxP : x ∉ P₀.fullLifetimes) (hxC : x ∉ C₀.fullLifetimes)
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    (hfwf : (BC.Ty.mutBorrow αf τf wf.toBC).WellFormed D Δ.toBC)
    (hfty : ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γh ΑK f.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfg : BC.Forgettable D Δ.toBC Γh Α' false
      (.adt T ((αs.set i none).map BC.LftVar.ofOpt) τs)) :
    Env.DrFieldAdm_m581B D Δ Γh ΑK T T_d n αs (αs.set i none) θ τs τs vs ηs φ
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [] Α' t k f := by
  obtain ⟨β, P, C, hdata, hα'v, hFk, hFwf, hF'k⟩ := Env.lpHeader_m581B (ΑK := ΑK) hD hT hτlen hτwf
    hαv hlenα hty hfind hi hvar hxP hxC
  obtain ⟨hk, hFk'⟩ := List.getElem_of_getElem? hFk
  have hfty' := hfty hk
  rw [hFk'] at hfty'
  exact Env.drFieldAdmK_m581B hD hT hj' ht hKwf hdata hτv hα'v hFk hFwf hF'k (.emptyDead rfl) hfMB
    hfwf hfty' hfg

/-! ## Contravariant positions are empty in both classes -/

/-- **A type parameter declared as a field type is not contravariant** (round m581B): the
    well-formed variance conditions check every declared field at the covariant polarity
    (`TypeDecl.WfVarianceCond`, WfVariance-Cons), so a field `var a'` needs `a'`'s declared variance
    to accommodate covariance (WfVariance-Var; the binders are distinct, so the binder found is the
    `j`-th). In the type-variable class of DR-FIELD only an INVARIANT parameter is left. -/
theorem BC.TypeDecl.varFieldNotContra_m581B (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    {n k j : Nat} {a' : String} (hT : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j) :
    T_d.tyVarVariance j ≠ .contravariant := by
  obtain ⟨hcons, -, hvar, -⟩ := hD.typeDecl hT
  obtain ⟨-, -, -, -, -, hnd, -⟩ := hcons
  obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp hty
  have h := hvar n hn
  cases h with
  | @cons _ _ _ _ _ _ _ hv hfs =>
      cases hv
      have hf := hfs k hk
      rw [hk'] at hf
      cases hf with
      | var hi heqv hti hle =>
          cases heqv
          rename_i i
          obtain ⟨hjl, hja, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
          simp only [decide_eq_true_eq] at hja
          have hia : (T_d.typeVars.map BC.TyVarBinder.name)[i]'(by simpa using hi) = a' := by
            simp only [List.getElem_map, hti]
          obtain rfl : j = i := (List.Nodup.getElem_inj_iff hnd).mp (hja.trans hia.symm)
          simp only [BC.TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi, Option.map_some,
            Option.getD_some]
          intro hc
          rw [hc] at hle
          simp [LE.le, BC.Variance.Le] at hle
      | _ => simp_all
  | _ => simp_all

/-- **A lifetime parameter declared as a field's mutable-borrow region is not contravariant**
    (round m581B): WfVariance-MutBorrow checks the region at the field's (covariant) polarity
    (`LftVariance`; the lifetime binders are distinct). In the lifetime-parameter class of DR-FIELD
    only an INVARIANT parameter is left. -/
theorem BC.TypeDecl.lftFieldNotContra_m581B (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    {n k i : Nat} {x : Lifetime} {P₀ C₀ : BC.Ty} (hT : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hty : (T_d.ctor n).types[k]? = some (.mutBorrow (some (.free x)) P₀ C₀))
    (hfind : (T_d.lifetimes.map BC.LftBinder.name ++ T_d.ctorExists n).findIdx?
      (fun b => decide (b = x)) = some i)
    (hi : i < T_d.lifetimes.length) :
    T_d.lftVariance i ≠ .contravariant := by
  obtain ⟨hcons, -, hvar, -⟩ := hD.typeDecl hT
  obtain ⟨-, -, -, -, hnd, -⟩ := hcons
  obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp hty
  obtain ⟨hil, hxi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  simp only [decide_eq_true_eq] at hxi
  have hix : (T_d.lifetimes.map BC.LftBinder.name)[i]'(by simpa using hi) = x := by
    rw [List.getElem_append_left (by simpa using hi)] at hxi
    exact hxi
  have h := hvar n hn
  cases h with
  | @cons _ _ _ _ _ _ _ hv hfs =>
      cases hv
      have hf := hfs k hk
      rw [hk'] at hf
      cases hf with
      | @mutBorrow _ _ _ α _ _ hv hlv _ _ =>
          simp only [BC.Ty.mutBorrow.injEq] at hv
          obtain ⟨hα, -, -⟩ := hv
          have hα' := congrArg BC.LftVar.toFree? hα
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'
          simp only [BC.LftVar.toFree?] at hα'
          subst hα'
          rcases hlv with hnb | ⟨i', hi', var, hti', hle⟩
          · exact absurd (List.mem_toFinset.mpr (hix ▸ List.getElem_mem _)) hnb
          · have hia : (T_d.lifetimes.map BC.LftBinder.name)[i']'(by simpa using hi') = x := by
              simp [hti']
            obtain rfl : i = i' := (List.Nodup.getElem_inj_iff hnd).mp (hix.trans hia.symm)
            simp only [BC.TypeDecl.lftVariance, List.getElem?_eq_getElem hi, hti', Option.map_some,
              Option.getD_some]
            rintro rfl
            cases hle
      | _ => simp_all
  | _ => simp_all

/-! ## The judged node strictly above the nested fold -/

/-- **DR-FIELD's admissibility, any judged node** (round m581B; `Env.drFieldAdmK_m581B` with the
    node judgement at the re-headed node `N'` and the OLD header's forgettability as hypotheses):
    the old instantiated field type `k` is `&β mut (P | C)`, the new one `&β' mut (P | C)` with `β'`
    dead, `f` a mutable borrow typed against the old one. -/
theorem Env.drFieldAdmG_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {N : Value}
    {R₂ : PathElems} {t : BC.Ty} {k : Nat} {β β' : Option Lifetime} {P C : BC.Ty} {f : Value}
    {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty} {wf : Value}
    (hT : D.HasTypeDecl T T_d)
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hfgOld : ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC Γh Α'' ins (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs)
    (hτ'v : ∀ v ∈ τs', v.ValidLifetimes Γh) (hα'v : ∀ a ∈ αs', BC.LftValid Γh a)
    (hNJ : ∀ N', Write N R₂ (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
      BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t)
    (hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some (.mutBorrow β P C))
    (hFwf : (BC.Ty.mutBorrow β P C).WellFormed D Δ.toBC)
    (hF'k : (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]? = some (.mutBorrow β' P C))
    (hβ' : BC.LftDead Γh β')
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    (hfwf : (BC.Ty.mutBorrow αf τf wf.toBC).WellFormed D Δ.toBC)
    (hfty : BC.Subtype D Δ.toBC Γh ΑK f.toBC (.mutBorrow β P C)) :
    Env.DrFieldAdm_m581B D Δ Γh ΑK T T_d n αs αs' θ τs τs' vs ηs φ N R₂ Α' t k f := by
  obtain ⟨Α'', ins, hfo⟩ := hfgOld
  have hh := hfo.forgetHead hD hKwf
  simp only [BC.ForgetHead] at hh
  have hαs : (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
    simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
  have hmem := List.mem_of_getElem? hFk
  rw [← hαs] at hmem
  have hfgF : BC.Forgettable D Δ.toBC Γh Α'' ins (.mutBorrow β P C) :=
    hh T_d hT n (ηs.map some) _ hmem
  have hto : f.toBC = .mutBorrow αf τf wf.toBC := by rw [hfMB, Value.toBC]
  rw [hto] at hfty
  have hffK : BC.Forgettable D Δ.toBC Γh ΑK false (.mutBorrow αf τf wf.toBC) :=
    .subtype hfty (BC.Forgettable.mutBorrow_anyIndex_m361I hD hFwf hfgF ΑK false)
  have hcomp₁ : BC.Compat D (.mutBorrow αf τf wf.toBC) (.mutBorrow β P C) :=
    BC.Subtype.toCompat_target hD hfty hFwf
  have hcomp₂ : BC.Compat D (.mutBorrow β P C) (.mutBorrow β' P C) := .mutBorrow rfl rfl .refl .refl
  exact ⟨hdata, hτ'v, hα'v, hNJ, ℓf, αf₀, αf, τf_0, τf, wf, β', P, C, hfMB, hF'k, hβ',
    fun Α => BC.Forgettable.mutBorrow_anyIndex_m361I hD hfwf hffK Α false, .trans hcomp₁ hcomp₂⟩

/-- **Below a `⊥` judgement, a node reached through loans is forgettable** (round m581B): along a
    BC loan path `P` from `σ` to an ADT, a trans-free `σ ≤ ⊥ A` is Subtype-Bot at `σ` (then the ADT
    is forgettable, `BC.Ty.LoanAtFP.forgettable_m362B`) or a loan's left rule (Subtype-SharedLoan-
    Subsumed / -Dead-Left, Subtype-MutableLoan-Dead-Left) peeling the head loan, where the induction
    applies; no other rule has a `⊥` target from such a head. -/
theorem BC.Ty.LoanAtFP.botForg_m581B (hD : D.WellFormed) {T : String} {αs : List (Option BC.LftVar)}
    {τs : List BC.Ty} : ∀ {σ : BC.Ty} {P : BC.PathElems} {m : BC.Ty}, BC.Ty.LoanAtFP σ P m →
      m = .adt T αs τs →
      σ.WellFormed D Δ.toBC → ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {A : BC.Ty},
      BC.SubtypeTF D Δ.toBC Γ Α σ (.bot A) →
      ∃ (Α'' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ.toBC Γ Α'' ins (.adt T αs τs) := by
  intro σ P m h
  induction h with
  | nil =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact ⟨_, _, hfg⟩
      | _ => simp only [reduceCtorEq] at *
  | box h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.box h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | tuple hg h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.tuple hg h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | cons hg h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.cons hg h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.mutBorrow h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | mutLoan h' ih =>
      intro hm hw Γ Α A hsub
      subst hm
      have hwτ := (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.mutLoan h') hw hfg
      | mutLoanDeadLeft h0 h1 _ hτ =>
          simp only [BC.Ty.mutLoan.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          subst h1
          exact ih rfl hwτ hτ
      | _ => simp only [reduceCtorEq] at *
  | shrLoan h' ih =>
      intro hm hw Γ Α A hsub
      subst hm
      have hwτ := (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.shrLoan h') hw hfg
      | shrLoanSubsumed h0 h1 _ _ hτ =>
          simp only [BC.Ty.shrLoan.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          subst h1
          exact ih rfl hwτ hτ
      | shrLoanDeadLeft h0 h1 _ hτ =>
          simp only [BC.Ty.shrLoan.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          subst h1
          exact ih rfl hwτ hτ
      | _ => simp only [reduceCtorEq] at *
  | ite0 h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.ite0 h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | ite1 h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.ite1 h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | variants hl hg h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.variants hl hg h') hw hfg
      | _ => simp only [reduceCtorEq] at *

/-- **The old header is forgettable below any (LS1) node judgement** (round m581B): the judged
    node `N` (Subtype-Bot, through loans, or Dead-Right with `N` forgettable) holds the nested fold
    `K` at an `SLPathFP` path `R₂`; forgettability descends along the BC path
    (`BC.Ty.LoanAtFP.botForg_m581B`, `BC.Ty.LoanAtFP.forgettable_m362B`). -/
theorem Env.ls1OldForgN_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {Α' : BC.LftSet} {N : Value}
    {R₂ : PathElems} {P' : BC.PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {t : BC.Ty}
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hNwf : N.toBC.WellFormed D Δ.toBC) (hsl : N.SLPathFP R₂ P')
    (hK : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) :
    ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC Γh Α'' ins (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
  have hL := hsl.read_toBC hK
  rw [Value.toBC_adt_folded_m460A T n αs θ τs vs ηs none φ] at hL
  rcases hj with ⟨A, rfl, hb⟩ | ⟨ρ, τ', rfl, -, -, -⟩ | ⟨-, hfg, -⟩
  · exact BC.Ty.LoanAtFP.botForg_m581B hD hL rfl hNwf hb
  · exfalso
    rcases ht with ⟨A, h⟩ | ⟨β, p, c, h | h⟩
    · cases h
    · cases h
    · cases h
  · exact BC.Ty.LoanAtFP.forgettable_m362B hD hL hNwf hfg

/-- **The node judgement at the re-headed node, the judged node strictly above the nested fold**
    (round m581B; `Env.relaxDeadBotK_m576F` for `N` above `K`): a Subtype-Bot judgement of `N`
    (the rule itself at `N`: `N` forgettable, `Compat`) survives re-heading the nested fold `K` read at an `SLPathFP` path `R₂` of `N` crossing no
    mutable borrow (`Value.SLPathFP.noMB_m458B`), as soon as the new header is BC-forgettable at `Α'`
    and `K`'s declaration is not a one-constructor existential-free structure (its forgettability is
    then index-free, `BC.Forgettable.adtIndexFree_m464I`, and free inside an indirection): the
    re-headed `N'` stays forgettable (`BC.Forgettable.replace_m361I`) and compatible
    (`BC.Ty.LoanReplaceFP.wf_m348A`). -/
theorem Env.relaxDeadBotN_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {Α' : BC.LftSet} {N : Value}
    {R₂ : PathElems} {P' : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {A : BC.Ty}
    (hfgN : BC.Forgettable D Δ.toBC Γh Α' false N.toBC) (hcA : BC.Compat D A N.toBC)
    (hwA : A.WellFormed D Δ.toBC)
    (hNwf : N.toBC.WellFormed D Δ.toBC) (hsl : N.SLPathFP R₂ P')
    (hK : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hnoMB : ∀ X S y, R₂ = X ++ S → S ≠ [] → Read N X y → ¬ y.IsMB_m434B)
    (hT : D.HasTypeDecl T T_d) (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hK'wf : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormed D Δ.toBC)
    (hcK : BC.Compat D (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hfg : BC.Forgettable D Δ.toBC Γh Α' false (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∀ N', Write N R₂ (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
      BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC (.bot A) := by
  intro N' hW
  have hrep := hsl.write_toBC hK hW
  rw [Value.toBC_adt_folded_m460A T n αs θ τs vs ηs none φ,
    Value.toBC_adt_folded_m460A T n αs' θ τs' vs ηs none φ] at hrep
  have hw : ∀ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC Γh Α ins (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
    fun Α _ => (BC.Forgettable.adtIndexFree_m464I hD hT hns hK'wf hfg Α).to_inside
  have hfgN' := BC.Forgettable.replace_m361I hD hw hrep hNwf (hsl.noMB_m458B hnoMB) hfgN
  obtain ⟨-, hcN⟩ := hrep.wf_m348A hNwf hK'wf hcK
  exact .bot rfl rfl hfgN' (.trans hcA hcN) hwA

/-- **The header facts of the TYPE-VARIABLE class** (round m581B; the header part of
    `Env.drFieldAdmTV_m581B`): `K`'s field `k` declared `var a'`, `a'` the COVARIANT `j`-th type
    parameter with argument `&β mut (P | C)`: the header `τs.set j (&∅ mut (P | C))` has P-RELAX's
    data (first disjunct, Lft-Dead-Le), valid arguments, and turns the field type `&β mut (P | C)`
    (well formed) into `&∅ mut (P | C)`. -/
theorem Env.tvHeader_m581B {Γh : BC.LftCtx} {ΑK : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime} {k j : Nat}
    {a' : String} {β : Option Lifetime} {P C : BC.Ty}
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j)
    (hvar : T_d.tyVarVariance j = .covariant) (hj : j < τs.length)
    (hτj : τs[j] = .mutBorrow β P C)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hτv : ∀ v ∈ τs, v.ValidLifetimes Γh) :
    Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs τs
      (τs.set j (.mutBorrow (none : Option Lifetime) P C)) ηs ∧
    (∀ v ∈ τs.set j (.mutBorrow (none : Option Lifetime) P C), v.ValidLifetimes Γh) ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some (.mutBorrow β P C) ∧
    (BC.Ty.mutBorrow β P C).WellFormed D Δ.toBC ∧
    (T_d.fieldTypesExists n αs (τs.set j (.mutBorrow (none : Option Lifetime) P C))
      (ηs.map some))[k]? = some (.mutBorrow (none : Option Lifetime) P C) := by
  set τ' : BC.Ty := .mutBorrow (none : Option Lifetime) P C with hτ'
  have hτjm : τs[j] ∈ τs := List.getElem_mem hj
  have hwfj := hτwf _ hτjm
  rw [hτj] at hwfj
  obtain ⟨hcPC, hPwf, hCwf, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwfj
  have hτ'wf : τ'.WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcPC, hPwf, hCwf, by simp [BC.LftVar.ClosedIn]⟩
  have hτ'v : τ'.ValidLifetimes Γh := by
    have hvj := hτv _ hτjm
    rw [hτj] at hvj
    refine BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun x hx => ?_
    refine BC.Ty.allValidLifetimes_iff_lifetimes.mp hvj x ?_
    simp only [hτ', BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hx
    · exact .inl (.inr hx)
    · exact .inr hx
  have hlenτ : τs.length = (τs.set j τ').length := (List.length_set ..).symm
  refine ⟨.inl ⟨rfl, hlenτ, fun i hi => BC.LftComp.refl_self, fun i hi => ?_, fun i hi => ?_,
      fun v hv => ?_⟩, fun v hv => ?_, ?_, hwfj, ?_⟩
  · rw [List.getElem_set]
    split
    · rename_i hij
      subst hij
      rw [hvar, hτj]
      exact .covariant (.mutBorrow rfl rfl (.deadLe (.emptyDead rfl)) .refl .refl)
    · exact BC.SubtypeMV.refl_self
  · rw [List.getElem_set]
    split
    · rename_i hij
      subst hij
      rw [hτj]
      exact .mutBorrow rfl rfl .refl .refl
    · exact .refl
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hτwf v hv
    · exact hτ'wf
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hτv v hv
    · exact hτ'v
  · rw [← hτj]
    exact BC.TypeDecl.fieldTypesExists_var_m576F hty hfind hj
  · have h := BC.TypeDecl.fieldTypesExists_var_m576F (αs := αs) (γs := ηs.map some) hty hfind
      (hlenτ ▸ hj)
    rw [List.getElem_set_self] at h
    exact h

/-- **DR-FIELD in the TYPE-VARIABLE class, any judged node** (round m581B): as
    `Env.drFieldAdmTV_m581B` with the OLD header's forgettability (`Env.ls1OldForgN_m581B`) and the
    node judgement at the re-headed node (`Env.relaxDeadBotK_m576F` at `K`,
    `Env.relaxDeadBotN_m581B` above it) as hypotheses. -/
theorem Env.drFieldAdmTVN_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {N : Value}
    {R₂ : PathElems} {t : BC.Ty} {k j : Nat} {a' : String} {β : Option Lifetime} {P C : BC.Ty}
    {f : Value} {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty}
    {wf : Value} (hT : D.HasTypeDecl T T_d)
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hfgOld : ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC Γh Α'' ins (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j)
    (hvar : T_d.tyVarVariance j = .covariant) (hj : j < τs.length)
    (hτj : τs[j] = .mutBorrow β P C)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hτv : ∀ v ∈ τs, v.ValidLifetimes Γh)
    (hαv : ∀ x ∈ αs, BC.LftValid Γh x)
    (hNJ : ∀ N', Write N R₂ (.adt T n false (some (αs, θ))
        (τs.set j (.mutBorrow (none : Option Lifetime) P C)) vs ηs none φ) N' →
      BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t)
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    (hfwf : (BC.Ty.mutBorrow αf τf wf.toBC).WellFormed D Δ.toBC)
    (hfty : BC.Subtype D Δ.toBC Γh ΑK f.toBC (.mutBorrow β P C)) :
    Env.DrFieldAdm_m581B D Δ Γh ΑK T T_d n αs αs θ τs
      (τs.set j (.mutBorrow (none : Option Lifetime) P C)) vs ηs φ N R₂ Α' t k f := by
  obtain ⟨hdata, hτ'v, hFk, hFwf, hF'k⟩ := Env.tvHeader_m581B (Γh := Γh) (ΑK := ΑK) (T := T)
    (αs := αs) (ηs := ηs) hty hfind hvar hj hτj hτwf hτv
  exact Env.drFieldAdmG_m581B hD hT hKwf hfgOld hdata hτ'v hαv hNJ hFk hFwf hF'k (.emptyDead rfl)
    hfMB hfwf hfty

/-- **DR-FIELD in the TYPE-VARIABLE class, the judged node strictly above the nested fold**
    (round m581B): `N` judged by the Subtype-Bot rule itself (forgettable, `Compat` with the `⊥`'s
    type), `K` at an `SLPathFP` path `R₂` of `N` crossing no mutable borrow, `K` hiding (not a
    one-constructor existential-free structure), the new header well formed and BC-forgettable at
    `Α'`: DR-FIELD is admissible. -/
theorem Env.drFieldAdmTVAbove_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {N : Value}
    {R₂ : PathElems} {P' : BC.PathElems} {A : BC.Ty} {k j : Nat} {a' : String}
    {β : Option Lifetime} {P C : BC.Ty}
    {f : Value} {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty}
    {wf : Value} (hT : D.HasTypeDecl T T_d)
    (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hfgN : BC.Forgettable D Δ.toBC Γh Α' false N.toBC) (hcA : BC.Compat D A N.toBC)
    (hwA : A.WellFormed D Δ.toBC)
    (hNwf : N.toBC.WellFormed D Δ.toBC) (hsl : N.SLPathFP R₂ P')
    (hK : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hnoMB : ∀ X S y, R₂ = X ++ S → S ≠ [] → Read N X y → ¬ y.IsMB_m434B)
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j)
    (hvar : T_d.tyVarVariance j = .covariant) (hj : j < τs.length)
    (hτj : τs[j] = .mutBorrow β P C)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hτv : ∀ v ∈ τs, v.ValidLifetimes Γh)
    (hαv : ∀ x ∈ αs, BC.LftValid Γh x)
    (hK'wf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt)
      (τs.set j (.mutBorrow (none : Option Lifetime) P C))).WellFormed D Δ.toBC)
    (hfg : BC.Forgettable D Δ.toBC Γh Α' false
      (.adt T (αs.map BC.LftVar.ofOpt) (τs.set j (.mutBorrow (none : Option Lifetime) P C))))
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    (hfwf : (BC.Ty.mutBorrow αf τf wf.toBC).WellFormed D Δ.toBC)
    (hfty : BC.Subtype D Δ.toBC Γh ΑK f.toBC (.mutBorrow β P C)) :
    Env.DrFieldAdm_m581B D Δ Γh ΑK T T_d n αs αs θ τs
      (τs.set j (.mutBorrow (none : Option Lifetime) P C)) vs ηs φ N R₂ Α' (.bot A) k f := by
  obtain ⟨hdata, -, -, -, -⟩ := Env.tvHeader_m581B (Γh := Γh) (ΑK := ΑK) (T := T) (αs := αs)
    (ηs := ηs) hty hfind hvar hj hτj hτwf hτv
  have hcK : BC.Compat D (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) (τs.set j (.mutBorrow (none : Option Lifetime) P C))) := by
    rcases hdata with ⟨hlen, hlenτ, -, -, hcτ, -⟩ | ⟨hlen, hlenτ, hcτ, -⟩
    · exact .adt rfl rfl hlen hlenτ hcτ
    · exact .adt rfl rfl hlen hlenτ hcτ
  have hfgOld := Env.ls1OldForgN_m581B hD (.inl ⟨A, rfl, .bot rfl rfl hfgN hcA hwA⟩)
    (.inl ⟨A, rfl⟩) hNwf hsl hK
  exact Env.drFieldAdmTVN_m581B hD hT hKwf hfgOld hty hfind hvar hj hτj hτwf hτv hαv
    (Env.relaxDeadBotN_m581B hD hfgN hcA hwA hNwf hsl hK hnoMB hT hns hK'wf hcK hfg) hfMB hfwf hfty

end BorrowCheck.LLBCA

end
