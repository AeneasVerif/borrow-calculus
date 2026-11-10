module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBFolds

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the LLBCα step (lemma 14)

BC's Reorg-Forget-MutableBorrow hiding `H ≠ ∅`, after the move to `Γ₀ = hideBase(Γ, H)`, becomes
LLBCα Reorg-Forget-MutableBorrow at the same place: the LLBCα borrow is found by
`forgetMB_place`, BC's folds are moved to the LLBCα namespace (`bcForgetSteps_substSymbols`) and
transferred (`forget_fold_sequence`), and the BC image of the written bottom is BC's (F-4). -/

/-- The fold sequence in the indexed form of the rule. -/
theorem ForgetSteps.indexed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us') :
    ∃ (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenv : vs.length = n + 1)
      (hlenu : us.length = n) (hlenu' : us'.length = n),
      vs[0] = v₀ ∧ vs[n] = vN ∧
      (∀ k (hk : k < n),
        vs[k].FoldPath Pis[k] ∧
        Read vs[k] Pis[k] us[k] ∧
        FoldValue D Δ Γ (some β) γss[k] us[k] us'[k] ∧
        Write vs[k] Pis[k] us'[k] vs[k + 1]) ∧
      (∀ k (hk : k < n), γss[k] ≠ []) := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, hne⟩ := h
  refine ⟨by omega, hlγ, hlv, hlu, hlu', ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  · rw [List.getElem?_eq_getElem (by omega)] at hN
    exact Option.some.inj hN
  · exact hst k _ _ _ _ _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _)
  · exact hne k _ (List.getElem?_eq_getElem _)

/-- A BC write at a path can write any other value there. -/
theorem bcWrite_change {v n out : BC.Value} {P : BC.PathElems} (h : BC.Write v P n out)
    (n' : BC.Value) : ∃ out', BC.Write v P n' out' := by
  induction h with
  | base hP _ => exact ⟨n', .base hP rfl⟩
  | derefBox hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .derefBox hv hP rfl ho⟩
  | derefMutBorrow hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .derefMutBorrow hv hP rfl ho⟩
  | mutLoan hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .mutLoan hv hP rfl ho⟩
  | derefShrBorrow hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .derefShrBorrow hv hP rfl ho⟩
  | shrLoan hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .shrLoan hv hP rfl ho⟩
  | resLoan hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .resLoan hv hP rfl ho⟩
  | fieldTuple hv hget hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .fieldTuple hv hget hP rfl ho⟩
  | fieldCons hv hget hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .fieldCons hv hget hP rfl ho⟩

theorem bcEnvWrite_change {Ω Ω' : BC.Env} {π : BC.Path} {n : BC.Value}
    (h : BC.EnvWrite Ω π n Ω') (n' : BC.Value) : ∃ Ω'', BC.EnvWrite Ω π n' Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o, ho⟩ := bcWrite_change hw n'
      exact ⟨_, .base hl ho rfl⟩

theorem BC.LftSet.filterLe_empty (Γ : BC.LftCtx) (α : Option Lifetime) :
    BC.LftSet.filterLe Γ α ∅ = ∅ := by
  cases α with
  | none => rfl
  | some a =>
      ext x
      simp [BC.LftSet.filterLe]

/-- **BC Reorg-Forget-MutableBorrow hiding `H`, transferred to LLBCα** (lemma 14 (b)/(c)). In the
    namespace `η` of the simulation, BC's access, folds and write at `Γ` give the LLBCα place of a
    mutable borrow at `Γ₀ = hideBase(Γ, H)`, the LLBCα fold sequence (only the folds with
    existential lifetimes; the same hidden lifetimes), the kill-step of the folded current
    (`τ_c' ≤ τ_p` in `kill(Γ, β)`), and the LLBCα write of the new bottom. The bottom's BC
    annotation is the borrow's view in the LLBCα namespace, while BC's is in its own (renaming does
    not enter bottoms); the two bottoms are related by Subtype-Bot (`Compat`), so the LLBCα result
    is a BC Reorg-Subtype away from BC's result, in the LLBCα namespace. -/
theorem forget_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {p : BC.Place} {π_r : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Value} {n : Nat}
    {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Value}
    (η : Equiv.Perm SymbolId) (hh : HideCtx Γ γss.flatten)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γss.flatten) [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut (.mutBorrow (some β) τ_p τ_c) π_r)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n) (h0 : τs[0] = τ_c)
    (hsteps : ∀ k (hk : k < n),
      BC.FoldPath τs[k] Pis[k] ∧
      BC.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ.toBC (Γ.kill (some β)) γss[k] υs[k] υs'[k] ∧
      BC.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hkill : BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ τs[n] τ_p)
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols η) π_r (.bot (.mutBorrow (some β) τ_p τ_c)) Ω_r') :
    ∃ (π : Path) (ℓ : LoanId) (β₀ : Lifetime) (τ_p₀ τ_p' : BC.Value) (v₀ : Value) (n' : Nat)
      (Pis' : List PathElems) (γss' : List (List Lifetime)) (vs us us' : List Value) (vN : Value)
      (Ω' : Env),
      Place (hideBase Γ γss.flatten) Ω p .mut (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) π ∧
      Ω.MutablePath π (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) ∧ Ω.UnfoldedPath π ∧
      PathElem.bot ∉ π.projs ∧
      ForgetSteps D Δ (hideBase Γ γss.flatten) β v₀ vN n' Pis' γss' vs us us' ∧
      γss'.flatten = γss.flatten ∧
      BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ vN.toBC τ_p' ∧
      EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
        (.mutBorrow (some β) τ_p' v₀.toBC)) Ω' ∧
      ∀ Γ' : BC.LftCtx, BC.EnvSubtype D Δ.toBC Γ' Ω'.toBC (Ω_r'.substSymbols η.symm) := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γss.flatten) Ω :=
    hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hcons Ω ▸ hinv.closedCycles
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i_r, Pi⟩ := π_r
  have hacc₀ : BC.EnvAccess (hideBase Γ γss.flatten) (Ω.toBCWithSymbols η) p .mut
      (.mutBorrow (some β) τ_p τ_c) ⟨i_r, Pi⟩ :=
    bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm) hh.le_base.2.2 hacc
  obtain ⟨i_l, ℓ, β₀, τ_p₀, τ_p', v₀, hpl, hτp, hτc, hu, hm⟩ :=
    forgetMB_place η.injective hwf hhw hcc hacc₀
  -- BC's borrow is well formed
  have hwa : (BC.Value.mutBorrow (some β) τ_p τ_c).WellFormedV D Δ.toBC :=
    ⟨access_toBCWithSymbols_closed η hwf hacc₀, access_toBCWithSymbols_wellFormed η hwf hacc₀⟩
  obtain ⟨-, hwp, hwc, -⟩ := BC.Value.WellFormedV.mutBorrow_iff.mp hwa
  -- BC's folds, in the LLBCα namespace
  obtain ⟨hchain, hstepsL⟩ := bcForgetSteps_substSymbols hD hlenPi hlenγ hlenτ hlenυ hlenυ'
    hsteps (by simpa only [h0] using hwc) η.symm
  have hτc' : τ_c.substSymbols η.symm = v₀.toBC := by
    rw [← hτc]
    have h := substSymbols_perm_symm η.symm v₀.toBC
    rwa [Equiv.symm_symm] at h
  have hτp' : τ_p.substSymbols η.symm = τ_p' := by
    rw [← hτp]
    have h := substSymbols_perm_symm η.symm τ_p'
    rwa [Equiv.symm_symm] at h
  -- the borrow's current is a leaf of the forget sequence
  have hr := place_envRead hpl
  obtain ⟨root, hlook, -⟩ : ∃ root, Ω.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
  have hmbwf := (hwf.bindingsWf (b, root) hmem).mutRead (hm root hlook)
  obtain ⟨-, -, -, hv₀wf, -⟩ := hmbwf
  rw [BC.LftSet.filterLe_empty] at hv₀wf
  have hr₀ : EnvRead Ω ⟨i_l, BC.PathElems.toLLBCA Pi ++ [.deref]⟩ v₀ :=
    hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))
  have hleaf₀ : ForgetLeaf D Δ (Env.hctx (hideBase Γ γss.flatten) Ω) Ω v₀ :=
    .inl ⟨_, hr₀, by simp [BC.PathElems.cycle_not_mem_toLLBCA Pi], hv₀wf,
      hwf.allLive_read_hctx hr₀⟩
  have hrel₀ : ForgetRel D Δ (Γ.kill (some β)) (ForgetLeaf D Δ
      (Env.hctx (hideBase Γ γss.flatten) Ω) Ω) v₀
      ((τs.map (BC.Value.substSymbols η.symm))[0]'(by simp; omega)) := by
    simp only [List.getElem_map, h0, hτc']
    exact .leaf hleaf₀
  obtain ⟨n', Pis', γss', vs, us, us', vN, hseq, hfl, hrelN⟩ :=
    forget_fold_sequence (forgetLeaf_closed hcc) forgetLeaf_folded
      (hh.ctxLe_base.kill (some β)) hlenPi hlenγ (by simpa using hlenτ) (by simpa using hlenυ)
      (by simpa using hlenυ') hstepsL hrel₀
  -- the kill-step of the folded current, in the LLBCα namespace
  have hwn := hchain n le_rfl
  have hkillL : BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ (τs[n].substSymbols η.symm) τ_p' := by
    rw [← hτp']
    exact hkill.substSymbols_of_compatRec hD (fun hw hl => hw.compat_substSymbols hl _) hwn.toL
      hwn.closed hwp.closed
  have hsubN : BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ vN.toBC τ_p' := by
    have h := hrelN.subtype
    simp only [List.getElem_map] at h
    exact .transRule h hkillL
  -- the write of the new bottom
  obtain ⟨Ω', hw⟩ := writeExists_of_place hpl (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
    (.mutBorrow (some β) τ_p' v₀.toBC))
  refine ⟨⟨i_l, BC.PathElems.toLLBCA Pi⟩, ℓ, β₀, τ_p₀, τ_p', v₀, n', Pis', γss', vs, us, us', vN,
    Ω', hpl, hm, hu, BC.PathElems.bot_not_mem_toLLBCA Pi, hseq, hfl, hsubN, hw, ?_⟩
  -- the LLBCα result against BC's, in the LLBCα namespace
  have haccL : BC.EnvAccess (hideBase Γ γss.flatten) Ω.toBC p .mut
      (.mutBorrow (some β) τ_p' v₀.toBC) ⟨i_r, Pi⟩ := by
    have h := hacc₀.substSymbols η.symm
    simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols, hτp', hτc'] at h
    exact h
  have hwB : BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ (.bot (.mutBorrow (some β) τ_p τ_c))
      (Ω_r'.substSymbols η.symm) := by
    have h := hwrite.substSymbols η.symm
    simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] at h
    exact h
  obtain ⟨Ω_L, hwL⟩ := bcEnvWrite_change hwB (.bot (.mutBorrow (some β) τ_p' v₀.toBC))
  have hΩL : Ω'.toBC = Ω_L :=
    envWrite_toBC hpl haccL hw hwL (by simp only [Value.toBC]) hcc hm hu
  have hcAB : BC.Compat D (.mutBorrow (some β) τ_p τ_c) (.mutBorrow (some β) τ_p' v₀.toBC) := by
    have h := hwa.compat_substSymbols η.symm
    simp only [BC.Value.substSymbols, hτp', hτc'] at h
    exact h
  intro Γ'
  rw [hΩL]
  exact bcEnvSubtype_of_access_write_congr haccL hwL hwB fun Α =>
    .bot rfl rfl (.bot rfl) (BC.Compat.bot rfl hcAB.symm).symm fun _ => ⟨_, rfl⟩

/-- **The hidden lifetimes and anchor pairs of the fold sequence**: each fold at the anchor `β`
    adds its hidden list `γ⃗_k` and the pairs `(β, h)`, `h ∈ γ⃗_k`. -/
theorem ForgetSteps.hidden_anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us') :
    vN.hidden.Perm (v₀.hidden ++ γss.flatten) ∧
      vN.anchorList.Perm (v₀.anchorList ++ γss.flatten.map fun η => (β, η)) := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h
  suffices key : ∀ k (hk : k ≤ n), ∀ v, vs[k]? = some v →
      v.hidden.Perm (v₀.hidden ++ (γss.take k).flatten) ∧
      v.anchorList.Perm (v₀.anchorList ++ (γss.take k).flatten.map fun η => (β, η)) by
    have h := key n le_rfl vN hN
    rwa [List.take_of_length_le (by omega)] at h
  intro k
  induction k with
  | zero =>
      intro _ v hv
      rw [h0] at hv
      cases hv
      simp
  | succ k ih =>
      intro hk v hv
      obtain ⟨P, hP⟩ : ∃ P, Pis[k]? = some P := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨γs, hγ⟩ : ∃ γs, γss[k]? = some γs := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, vs[k]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, hu⟩ : ∃ u, us[k]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u', hu'⟩ : ∃ u', us'[k]? = some u' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨-, hrd, hfv, hwr⟩ := hst k P γs w u u' v hP hγ hw hu hu' hv
      obtain ⟨ihH, ihA⟩ := ih (by omega) w hw
      have htake : (γss.take (k + 1)).flatten = (γss.take k).flatten ++ γs := by
        rw [List.take_add_one, hγ, Option.toList_some, List.flatten_append,
          List.flatten_singleton]
      rw [htake]
      obtain ⟨T, T_d, n₀, αs', τs, τs', τf, υs, φ, hu₀, hu₁⟩ : ∃ T T_d n₀ αs' τs τs' τf υs φ,
          u = .adt T n₀ true none τs υs [] none false ∧
          u' = .adt T n₀ false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
            (some β) φ := by
        cases hfv with
        | @value T T_d n₀ αs' τs τs' τf υs φ hv₀ hv₁ =>
            exact ⟨T, T_d, n₀, αs', τs, τs', τf, υs, φ, hv₀, hv₁⟩
      subst hu₀ hu₁
      obtain ⟨r, hr, hpH⟩ := hwr.hidden_perm
      obtain rfl := Read.det hr hrd
      obtain ⟨r', hr', hpF⟩ := hwr.folds_perm
      obtain rfl := Read.det hr' hrd
      constructor
      · simp only [Value.hidden, List.nil_append] at hpH
        have h' : (v.hidden ++ Values.hidden υs).Perm
            ((w.hidden ++ γs) ++ Values.hidden υs) := by
          simpa only [List.append_assoc] using hpH
        exact ((List.perm_append_right_iff _).mp h').trans
          ((ihH.append_right γs).trans (by simp))
      · have hA := hpF.flatMap_right foldAnchors
        simp only [List.flatMap_append, Value.folds, List.flatMap_cons, foldAnchors] at hA
        have h' : (v.anchorList ++ (Values.folds υs).flatMap foldAnchors).Perm
            ((w.anchorList ++ γs.map fun η => (β, η)) ++ (Values.folds υs).flatMap foldAnchors) := by
          simpa [Value.anchorList, List.append_assoc] using hA
        exact ((List.perm_append_right_iff _).mp h').trans
          ((ihA.append_right _).trans (by simp))

/-- **BC Reorg-Forget-MutableBorrow hiding `H ≠ ∅`, from `Γ₀ = hideBase(Γ, H)`** (lemma 14), in
    the namespace `η`: LLBCα Reorg-Forget-MutableBorrow reaches `kill(Γ, H)` and keeps `sim_inv`;
    its result is a BC Reorg-Subtype (of the new bottom's annotation, Subtype-Bot) away from BC's
    result pulled back to the LLBCα namespace. -/
theorem reorganization_forget_hide_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env} {p : BC.Place} {π_r : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Value}
    {n : Nat} {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Value}
    (η : Equiv.Perm SymbolId) (hh : HideCtx Γ γss.flatten)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γss.flatten) [] Ω)
    (hdvp : Env.DeadVisiblePinned γss.flatten Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut (.mutBorrow (some β) τ_p τ_c) π_r)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n) (h0 : τs[0] = τ_c)
    (hsteps : ∀ k (hk : k < n),
      BC.FoldPath τs[k] Pis[k] ∧
      BC.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ.toBC (Γ.kill (some β)) γss[k] υs[k] υs'[k] ∧
      BC.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hnd : γss.flatten.Nodup) (hβ : β ∉ γss.flatten.toFinset)
    (hlft : γss.flatten.toFinset ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅)
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols η))
    (hkill : BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ τs[n] τ_p)
    (hforg : BC.Forgettable D Δ.toBC (Γ.extendConstraints (γss.flatten.toFinset.image
      (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols η) π_r (.bot (.mutBorrow (some β) τ_p τ_c)) Ω_r')
    (hvalid : BC.Env.AllValidLifetimes (Γ.killSet γss.flatten.toFinset) Ω_r') :
    ∃ Ω', Reorg D Δ (hideBase Γ γss.flatten) Ω (Γ.killSet γss.flatten.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet γss.flatten.toFinset) [] Ω' ∧
      BC.EnvSubtype D Δ.toBC (Γ.killSet γss.flatten.toFinset) Ω'.toBC
        (Ω_r'.substSymbols η.symm) := by
  obtain ⟨π, ℓ, β₀, τ_p₀, τ_p', v₀, n', Pis', γss', vs, us, us', vN, Ω', hpl, hm, hu, hn, hseq,
    hfl, hsubN, hw, hsub⟩ :=
    forget_transfer η hh hinv hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hsteps hkill hwrite
  obtain ⟨hlenPi', hlenγ', hlenv', hlenu', hlenu'', h0', hN', hsteps', hne'⟩ := hseq.indexed
  have h₀ := hh.base_hide
  have hH : γss.flatten.toFinset = γss'.flatten.toFinset := by rw [hfl]
  have hwN : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vs[n']))
      (.mutBorrow (some β) τ_p' v₀.toBC)) Ω' := by
    rw [hN']
    exact hw
  have hreorg : Reorg D Δ (hideBase Γ γss.flatten) Ω (Γ.killSet γss.flatten.toFinset) Ω' :=
    .single (.forgetMutBorrow hpl hlenPi' hlenγ' hH hlenv' hlenu' hlenu'' h0' hsteps' hne'
      (hfl ▸ hnd) h₀.live h₀.notFrozen hβ h₀.unconstrained hwN hh.base_kill.symm)
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γss.flatten) Ω :=
    hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.hiddenWf
  -- `β` is live in `Γ₀`, hence not hidden
  have hβlive : β ∈ (hideBase Γ γss.flatten).live := by
    obtain ⟨i_r, Pi⟩ := π_r
    have hacc₀ : BC.EnvAccess (hideBase Γ γss.flatten) (Ω.toBCWithSymbols η) p .mut
        (.mutBorrow (some β) τ_p τ_c) ⟨i_r, Pi⟩ :=
      bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm) hh.le_base.2.2 hacc
    have hv := BC.Value.AllValidLifetimes_mutBorrow.mp
      (access_toBCWithSymbols_valid η hwf hhw hacc₀)
    have h := (BC.LftLiveOptV_ofOpt (a := some β)).mp hv.1
    simpa [BC.LftLiveOpt, BC.LftLive] using h
  have hβh : β ∉ Ω.hidden := by
    intro hb
    have hm : β ∈ Ω.hidden.toFinset ∩ (hideBase Γ γss.flatten).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, BC.LftCtx.live_sub_lifetimes _ β hβlive⟩
    rw [hhw.2.1] at hm
    exact Finset.notMem_empty β hm
  -- the hidden lifetimes and anchor pairs of the result: `H` and `(β, h)`, `h ∈ H`, are added
  have hold := place_envRead hpl
  obtain ⟨hvH, hvA⟩ := hseq.hidden_anchors
  rw [hfl] at hvH hvA
  have hperm : Ω'.hidden.Perm (Ω.hidden ++ γss.flatten) := by
    have h : (Ω'.hidden ++ v₀.hidden).Perm (Ω.hidden ++ vN.hidden) := by
      have h₀ := hw.hidden_perm hold
      exact h₀
    have h' : (Ω'.hidden ++ v₀.hidden).Perm ((Ω.hidden ++ γss.flatten) ++ v₀.hidden) :=
      (h.trans ((hvH.append_left Ω.hidden).trans (List.perm_append_comm.append_left _))).trans
        (List.Perm.of_eq (List.append_assoc ..).symm)
    exact (List.perm_append_right_iff _).mp h'
  have hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γss.flatten := fun a => by
    rw [hperm.mem_iff, List.mem_append]
  have hpermA : Ω'.anchors.Perm (Ω.anchors ++ γss.flatten.map fun η => (β, η)) := by
    have h : (Ω'.anchors ++ v₀.anchorList).Perm (Ω.anchors ++ vN.anchorList) := by
      have h₀ := hw.anchors_perm hold
      exact h₀
    have h' : (Ω'.anchors ++ v₀.anchorList).Perm
        ((Ω.anchors ++ γss.flatten.map fun η => (β, η)) ++ v₀.anchorList) :=
      (h.trans ((hvA.append_left Ω.anchors).trans (List.perm_append_comm.append_left _))).trans
        (List.Perm.of_eq (List.append_assoc ..).symm)
    exact (List.perm_append_right_iff _).mp h'
  have hmemA : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors ∨ (q.1 = β ∧ q.2 ∈ γss.flatten) := by
    intro q
    rw [hpermA.mem_iff, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨η, hη, rfl⟩)
      · exact .inl h
      · exact .inr ⟨rfl, hη⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨q.2, h2, by rw [← h1]⟩
  -- L10: the new pairs leave `β`, which no pair enters (`β` is not hidden)
  have haa : Env.AnchorsAcyclic Ω' := by
    refine (show Env.AnchorsAcyclic Ω from hinv.anchorsAcyclic.real).addSource (β := β)
      (fun q hq => ((hmemA q).mp hq).imp_right fun h => h.1) fun q hq he => ?_
    have hq2 := Env.mem_hidden_of_mem_anchors (show (q.1, q.2) ∈ Ω'.anchors from hq)
    rw [he] at hq2
    rcases (hmemH β).mp hq2 with h | h
    · exact hβh h
    · exact hβ (List.mem_toFinset.mpr h)
  -- `Γ₀^Ω ≤ kill(Γ, H)^Ω'`: `H` stays live as hidden, the anchor pairs are kept
  have hle₀ : BC.Ctx.Le (Env.hctx (hideBase Γ γss.flatten) Ω)
      (Env.hctx (Γ.killSet γss.flatten.toFinset) Ω') :=
    Env.hctx_le (by rw [hh.kill_extend hmemH]; exact BC.Ctx.Le.refl _)
      fun _ _ h _ => .inl ((hmemA _).mpr (.inl h))
  -- lemma 15: `anchors_contained` of the new bottom (its anchor `β ≤ β₀` is dead in `kill(β₀)`)
  have hac' : Env.AnchorsContained (Γ.killSet γss.flatten.toFinset) Ω' := by
    have hac : Env.AnchorsContained (hideBase Γ γss.flatten) Ω :=
      hcons Ω ▸ hinv.anchorsContained
    obtain ⟨root, hlook, -⟩ : ∃ root, Ω.lookup π.pos = some root ∧
        Read root π.projs (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) := by
      cases hold with
      | base hl hrd => exact ⟨_, hl, hrd⟩
    obtain ⟨b₀, hmem₀⟩ := Env.mem_bindings_of_lookup hlook
    have hmbwf := (hwf.bindingsWf (b₀, root) hmem₀).mutRead (hm root hlook)
    have hβd : BC.LftDead ((Env.hctx (hideBase Γ γss.flatten) Ω).kill (some β₀)) (some β) :=
      BC.LftDead.of_le_kill ((BC.Ctx.Le.kill_self _ (some β₀)).lftLe hmbwf.1)
    have hmbAC : (Value.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vs[0]).AnchorsContained
        (Env.hctx (hideBase Γ γss.flatten) Ω) := by
      rw [h0']
      exact hold.anchorsContained hac
    have hnew := Value.AnchorsContained.forgetMutBorrow
      (τ_b := .mutBorrow (some β) τ_p' v₀.toBC) (hlenPi'.trans hlenγ') hlenγ' hlenv' hlenu'
      hlenu'' hsteps' hβd hmbAC
    rw [hN'] at hnew
    intro b w hm'
    exact (hw.anchorsContained hold hnew (fun _ _ => trivial) hac b w hm').ctxLe hle₀
  /- TODO(selfref): the other conjuncts of `sim_inv` after LLBCα Reorg-Forget-MutableBorrow, in
     `kill(Γ, H)` (`forget_hide_sim`, v17.1 §3.1′, modelled on `fold_hide_sim`): WF of the new
     bottom (`Forgettable` of the forgotten borrow from BC's `hforg`, its current `vN` typed by
     `hsubN` in `kill(Γ, β)`; `Γ^Ω'` is `Γ₀^Ω` plus the pairs `β ≤ h`, `hmemH`/`hmemA`),
     `hidden_wf` (`H` hidden below the bottom, `hperm`), `prot ∪ H ⊆ prot'`
     (`Env.prot_forget_superset`), L7.1/L7.2 by monotonicity, FKS of the bottom's folded values
     (anchor `β`, the live form vacuous below `⊥`). -/
  obtain ⟨hcore, hcc', hbd, hhw', hpinK, hlinks', hfks, horc, hp2, hvf'⟩ :
      Env.CoreSimInvariant D Δ (Γ.killSet γss.flatten.toFinset) [] Ω' ∧
      Env.ClosedCycles (Env.consAnonList [] Ω') ∧
      (Env.consAnonList [] Ω').BorrowDepAcyclic ∧
      Env.HiddenWf (Γ.killSet γss.flatten.toFinset) (Env.consAnonList [] Ω') ∧
      Env.HiddenPinned (Γ.killSet γss.flatten.toFinset) (Env.consAnonList [] Ω') ∧
      Env.PinnedLinks D Δ (Γ.killSet γss.flatten.toFinset) (Env.consAnonList [] Ω') ∧
      Env.FrozenKillStepsHeld D Δ (Γ.killSet γss.flatten.toFinset) 0
        (Env.consAnonList [] Ω') ∧
      Env.OuterRevealedCovered D Δ (Γ.killSet γss.flatten.toFinset) (Env.consAnonList [] Ω') ∧
      Env.HiddenPinned2 (Γ.killSet γss.flatten.toFinset) (Env.consAnonList [] Ω') ∧
      Env.VarPayloadsFrozen (Γ.killSet γss.flatten.toFinset) (Env.consAnonList [] Ω') := by
    sorry
  have hinv' : Env.SimInvariant D Δ (Γ.killSet γss.flatten.toFinset) [] Ω' :=
    Env.SimInvariant.PreFlip.toSimV (hvf := hvf') ⟨hcore, hcc', hbd, hhw', hpinK, hlinks', hfks,
      horc, hac', Env.HiddenPinned2W.ofReal hp2,
      Env.AnchorsAcyclicW.ofReal ((hcons Ω').symm ▸ haa), Env.FrozenKillSteps2W.intro⟩
  exact ⟨Ω', hreorg, hinv', hsub _⟩

end BorrowCheck.LLBCA

end
