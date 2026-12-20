module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqHide418
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OuterLandingHide
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBValues
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenFold
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitPhi
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBReveal
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Transfers

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the LLBCα step (lemma 14)

BC's Reorg-Forget-MutableBorrow hiding `H ≠ ∅`, after the move to `Γ₀ = hideBase(Γ, H)`, becomes
LLBCα Reorg-Forget-MutableBorrow at the same place: the LLBCα borrow is found by
`forgetMB_place`, BC's folds are moved to the LLBCα namespace (`bcForgetSteps_substSymbols`) and
transferred (`forget_fold_sequence`), and the BC image of the written bottom is BC's (F-4). -/

/-- A BC write at a path can write any other value there. -/
theorem bcWrite_change {v n out : BC.Ty} {P : BC.PathElems} (h : BC.Ty.Write v P n out)
    (n' : BC.Ty) : ∃ out', BC.Ty.Write v P n' out' := by
  induction h with
  | empty hP _ => exact ⟨n', .emptyOld hP rfl⟩
  | derefBox hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .derefBox hv hP rfl ho⟩
  | mutBorrow hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .mutBorrow hv hP rfl ho⟩
  | mutLoan hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .mutLoan hv hP rfl ho⟩
  | shrBorrow hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .shrBorrow hv hP rfl ho⟩
  | shrLoan hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .shrLoan hv hP rfl ho⟩
  | resLoan hv hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .resLoan hv hP rfl ho⟩
  | fieldTuple hv hget hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .fieldTupleOld hv hget hP rfl ho⟩
  | fieldCons hv hget hP _ _ ih =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨_, .fieldConsOld hv hget hP rfl ho⟩

theorem bcEnvWrite_change {Ω Ω' : BC.Env} {π : BC.Path} {n : BC.Ty}
    (h : BC.Env.Write Ω π n Ω') (n' : BC.Ty) : ∃ Ω'', BC.Env.Write Ω π n' Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o, ho⟩ := bcWrite_change hw n'
      exact ⟨_, .baseOld hl ho rfl⟩

theorem BC.LftSet.filterLe_empty (Γ : BC.LftCtx) (α : Option Lifetime) :
    BC.LftSet.filterLe Γ α ∅ = ∅ := by
  cases α with
  | none => rfl
  | some a =>
      ext x
      simp [BC.LftSet.filterLe]

/-- The lifetimes of a list of BC values after replacing one of them by a value with the same
    lifetimes. -/
theorem BC.foldl_lifetimes_set_congr (τs : List BC.Ty) (i : Nat) {a b : BC.Ty}
    (h : a.lifetimes = b.lifetimes) :
    (τs.set i a).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
      (τs.set i b).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  have key : ∀ l : List BC.Ty, l.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
      (l.map BC.Ty.lifetimes).foldl (fun acc s => acc ∪ s) ∅ := fun l => by
    rw [List.foldl_map]
  rw [key, key, List.map_set, List.map_set, h]

/-- **Two BC writes at the same path of values with the same lifetimes** give results with the
    same lifetimes. -/
theorem BC.Write.lifetimes_congr {v n n' out out' : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.Write v P n out) (h' : BC.Ty.Write v P n' out') (hn : n.lifetimes = n'.lifetimes) :
    out.lifetimes = out'.lifetimes := by
  induction h generalizing out' with
  | empty hP hout =>
      subst hP hout
      cases h' with
      | empty _ hout' =>
          subst hout'
          exact hn
      | _ => simp_all
  | derefBox hv hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | derefBox hv' hP' hout' hw' =>
          cases hv'
          cases hP'
          subst hout'
          simp only [BC.Ty.lifetimes]
          exact ih hw' hn
      | _ => simp_all
  | mutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | mutBorrow hv' hP' hout' hw' =>
          cases hP'
          subst hout'
          simp only [BC.Ty.mutBorrow.injEq] at hv'
          obtain ⟨h1, rfl, rfl⟩ := hv'
          simp only [BC.Ty.lifetimes, h1, ih hw' hn]
      | _ => simp_all
  | mutLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | mutLoan hv' hP' hout' hw' =>
          cases hP'
          subst hout'
          simp only [BC.Ty.mutLoan.injEq] at hv'
          obtain ⟨h1, rfl⟩ := hv'
          simp only [BC.Ty.lifetimes, h1, ih hw' hn]
      | _ => simp_all
  | shrBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | shrBorrow hv' hP' hout' hw' =>
          cases hP'
          subst hout'
          simp only [BC.Ty.shrBorrow.injEq] at hv'
          obtain ⟨h1, rfl⟩ := hv'
          simp only [BC.Ty.lifetimes, h1, ih hw' hn]
      | _ => simp_all
  | shrLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | shrLoan hv' hP' hout' hw' =>
          cases hP'
          subst hout'
          simp only [BC.Ty.shrLoan.injEq] at hv'
          obtain ⟨h1, rfl⟩ := hv'
          simp only [BC.Ty.lifetimes, h1, ih hw' hn]
      | _ => simp_all
  | resLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | resLoan hv' hP' hout' hw' =>
          cases hP'
          subst hout'
          simp only [BC.Ty.resLoan.injEq] at hv'
          obtain ⟨h1, rfl, rfl, h2, rfl⟩ := hv'
          simp only [BC.Ty.lifetimes, h1, h2, ih hw' hn]
      | _ => simp_all
  | fieldTuple hv hi hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | fieldTuple hv' hi' hP' hout' hw' =>
          cases hv'
          cases hP'
          subst hout'
          rw [hi] at hi'
          cases hi'
          simp only [BC.Ty.lifetimes]
          exact BC.foldl_lifetimes_set_congr _ _ (ih hw' hn)
      | _ => simp_all
  | fieldCons hv hi hP hout _ ih =>
      subst hv hP hout
      cases h' with
      | fieldCons hv' hi' hP' hout' hw' =>
          cases hv'
          cases hP'
          subst hout'
          rw [hi] at hi'
          cases hi'
          simp only [BC.Ty.lifetimes]
          exact BC.foldl_lifetimes_set_congr _ _ (ih hw' hn)
      | _ => simp_all

/-- **Two BC environment writes at the same path of values with the same lifetimes** give
    environments whose bindings have, name by name, the same lifetimes. -/
theorem BC.EnvWrite.lifetimes_congr {Ω Ω₁ Ω₂ : BC.Env} {π : BC.Path} {n n' : BC.Ty}
    (h : BC.Env.Write Ω π n Ω₁) (h' : BC.Env.Write Ω π n' Ω₂) (hn : n.lifetimes = n'.lifetimes) :
    ∀ x τ, (x, τ) ∈ Ω₁.bindings → ∃ τ', (x, τ') ∈ Ω₂.bindings ∧ τ.lifetimes = τ'.lifetimes := by
  cases h with
  | base hl hw he =>
    cases h' with
    | base hl' hw' he' =>
      rw [hl] at hl'
      cases hl'
      have hlt := BC.Write.lifetimes_congr hw hw' hn
      subst he he'
      obtain ⟨⟨b, τ₀⟩, hget, -⟩ := Option.map_eq_some_iff.mp hl
      have hlen : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      intro x τ hm
      simp only [BC.Env.update, hget] at hm ⊢
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
      by_cases hji : π.pos = j
      · subst hji
        rw [List.getElem?_set_self hlen] at hj
        cases hj
        exact ⟨_, List.mem_iff_getElem?.mpr ⟨π.pos, List.getElem?_set_self hlen⟩, hlt⟩
      · rw [List.getElem?_set_ne hji] at hj
        exact ⟨τ, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne hji, hj]⟩, rfl⟩

/-- **BC Reorg-Forget-MutableBorrow hiding `H`, transferred to LLBCα** (lemma 14 (b)/(c)). In the
    namespace `η` of the simulation, BC's access, folds and write at `Γ` give the LLBCα place of a
    mutable borrow at `Γ₀ = hideBase(Γ, H)`, the LLBCα fold sequence (only the folds with
    existential lifetimes; the same hidden lifetimes), the kill-step of the folded current
    (`τ_c' ≤ τ_p` in `kill(Γ, β)`), and the LLBCα write of the new bottom. The bottom's BC
    annotation is the borrow's view in the LLBCα namespace, while BC's is in its own (renaming does
    not enter bottoms); the two bottoms are related by Subtype-Bot (`Compat`), so the LLBCα result
    is a BC Reorg-Subtype away from BC's result, in the LLBCα namespace. -/
theorem forget_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {p : BC.Place} {π_r : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Ty} {n : Nat}
    {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Ty}
    (η : Equiv.Perm SymbolicId) (hh : HideCtx Γ γss.flatten)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γss.flatten) [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut (.mutBorrow (some β) τ_p τ_c) π_r)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n) (h0 : τs[0] = τ_c)
    (hsteps : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath τs[k] Pis[k] ∧
      BC.Ty.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ.toBC (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hkill : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅ τs[n] τ_p)
    (hforg : BC.Forgettable D Δ.toBC (Γ.extendConstraints (γss.flatten.toFinset.image
      (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) π_r (.bot (.mutBorrow (some β) τ_p τ_c)) Ω_r') :
    ∃ (π : Path) (ℓ : LoanId) (β₀ : Lifetime) (τ_p₀ τ_p' : BC.Ty) (v₀ : Value) (n' : Nat)
      (Pis' : List PathElems) (γss' : List (List Lifetime)) (vs us us' : List Value) (vN : Value)
      (Ω' : Env),
      Place (hideBase Γ γss.flatten) Ω p .mut (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) π ∧
      Ω.MutablePath π (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) ∧ Ω.UnfoldedPath π ∧
      PathElem.bot ∉ π.projs ∧
      ForgetSteps D Δ (hideBase Γ γss.flatten) β v₀ vN n' Pis' γss' vs us us' ∧
      γss'.flatten = γss.flatten ∧
      BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅ vN.toBC τ_p' ∧
      EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
        (.mutBorrow (some β) τ_p' v₀.toBC)) Ω' ∧
      (∀ Γ' : BC.LftCtx, BC.Env.Subtype D Δ.toBC Γ' Ω'.toBC (Ω_r'.substSymbolicIds η.symm)) ∧
      (∀ x τ, (x, τ) ∈ Ω'.toBC.bindings →
        ∃ τ', (x, τ') ∈ (Ω_r'.substSymbolicIds η.symm).bindings ∧ τ.lifetimes = τ'.lifetimes) ∧
      (∀ u' ∈ us', ∃ υ ∈ υs', u'.toBC = υ.substSymbolicIds η.symm) ∧
      BC.Forgettable D Δ.toBC (Γ.extendConstraints (γss.flatten.toFinset.image
        (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true v₀.toBC ∧
      (BC.Ty.mutBorrow (some β) τ_p' v₀.toBC).WellFormed D Δ.toBC := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γss.flatten) Ω :=
    hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hcons Ω ▸ hinv.closedCycles
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i_r, Pi⟩ := π_r
  have hacc₀ : BC.Env.PlaceProj (hideBase Γ γss.flatten) (Ω.toBCWithSymbolicIds η) p .mut
      (.mutBorrow (some β) τ_p τ_c) ⟨i_r, Pi⟩ :=
    bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm)
      (fun _ _ hab => (BC.Ctx.Le.of_lftCtxLe hh.le_base hh.base_le).lftLe hab) hacc
  obtain ⟨i_l, ℓ, β₀, τ_p₀, τ_p', v₀, hpl, hτp, hτc, hu, hm⟩ :=
    forgetMB_place η.injective hwf hhw hcc hacc₀
  -- BC's borrow is well formed
  have hwa : (BC.Ty.mutBorrow (some β) τ_p τ_c).WellFormedV D Δ.toBC :=
    ⟨access_toBCWithSymbolicIds_closed η hwf hacc₀, access_toBCWithSymbolicIds_wellFormed η hwf hacc₀⟩
  obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
  -- BC's folds, in the LLBCα namespace
  obtain ⟨hchain, hstepsL⟩ := bcForgetSteps_substSymbols hD hlenPi hlenγ hlenτ hlenυ hlenυ'
    hsteps (by simpa only [h0] using hwc) η.symm
  have hτc' : τ_c.substSymbolicIds η.symm = v₀.toBC := by
    rw [← hτc]
    have h := substSymbolicIds_perm_symm η.symm v₀.toBC
    rwa [Equiv.symm_symm] at h
  have hτp' : τ_p.substSymbolicIds η.symm = τ_p' := by
    rw [← hτp]
    have h := substSymbolicIds_perm_symm η.symm τ_p'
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
  have hrel₀ : ForgetRel D Δ (Γ.killOpt (some β)) (ForgetLeaf D Δ
      (Env.hctx (hideBase Γ γss.flatten) Ω) Ω) v₀
      ((τs.map (BC.Ty.substSymbolicIds η.symm))[0]'(by simp; omega)) := by
    simp only [List.getElem_map, h0, hτc']
    exact .leaf hleaf₀
  obtain ⟨n', Pis', γss', vs, us, us', vN, hseq, hfl, hrelN, hhd⟩ :=
    forget_fold_sequence (forgetLeaf_closed hcc) forgetLeaf_folded
      (hh.ctxLe_base.kill (some β)) hlenPi hlenγ (by simpa using hlenτ) (by simpa using hlenυ)
      (by simpa using hlenυ') hstepsL
      (fun k hk => by
        simpa only [List.getElem_map] using ((hchain k hk).substSymbolicIds η.symm).arityOk)
      hrel₀
  -- the kill-step of the folded current, in the LLBCα namespace
  have hwn := hchain n le_rfl
  have hkillL : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅ (τs[n].substSymbolicIds η.symm) τ_p' := by
    rw [← hτp']
    exact hkill.substSymbolicIds_of_compatRec hD (fun hw hl => hw.compat_substSymbolicIds hl _) hwn.toL
      hwn.closed hwp.closed
  have hsubN : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅ vN.toBC τ_p' := by
    have h := hrelN.subtype
    simp only [List.getElem_map] at h
    exact .trans h hkillL
  -- the write of the new bottom
  obtain ⟨Ω', hw⟩ := writeExists_of_place hpl (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
    (.mutBorrow (some β) τ_p' v₀.toBC))
  refine ⟨⟨i_l, BC.PathElems.toLLBCA Pi⟩, ℓ, β₀, τ_p₀, τ_p', v₀, n', Pis', γss', vs, us, us', vN,
    Ω', hpl, hm, hu, BC.PathElems.bot_not_mem_toLLBCA Pi, hseq, hfl, hsubN, hw, ?_⟩
  -- the LLBCα result against BC's, in the LLBCα namespace
  have haccL : BC.Env.PlaceProj (hideBase Γ γss.flatten) Ω.toBC p .mut
      (.mutBorrow (some β) τ_p' v₀.toBC) ⟨i_r, Pi⟩ := by
    have h := hacc₀.substSymbolicIds η.symm
    simp only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds, hτp', hτc'] at h
    exact h
  have hwB : BC.Env.Write Ω.toBC ⟨i_r, Pi⟩ (.bot (.mutBorrow (some β) τ_p τ_c))
      (Ω_r'.substSymbolicIds η.symm) := by
    have h := hwrite.substSymbolicIds η.symm
    simp only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] at h
    exact h
  obtain ⟨Ω_L, hwL⟩ := bcEnvWrite_change hwB (.bot (.mutBorrow (some β) τ_p' v₀.toBC))
  have hΩL : Ω'.toBC = Ω_L :=
    envWrite_toBC hpl haccL hw hwL (by simp only [Value.toBC]) hcc hm hu
  have hcAB : BC.Compat D (.mutBorrow (some β) τ_p τ_c) (.mutBorrow (some β) τ_p' v₀.toBC) := by
    have h := hwa.compat_substSymbolicIds η.symm
    simp only [BC.Ty.substSymbolicIds, hτp', hτc'] at h
    exact h
  have hforgL := hforg.substSymbolicIds_of_compatRec (ρ := η.symm) hD
    (fun hw hl => hw.compat_substSymbolicIds hl _) hwc.toL hwc.closed
  rw [hτc'] at hforgL
  have hwaL := hwa.toWF.substSymbolicIds η.symm
  simp only [BC.Ty.substSymbolicIds, hτp', hτc'] at hwaL
  refine ⟨fun Γ' => ?_, ?_, fun u' hu' => ?_, hforgL, hwaL⟩
  · rw [hΩL]
    exact bcEnvSubtype_of_access_write_congr haccL hwL hwB fun Α =>
      .botOld rfl rfl (.bot rfl) (BC.Compat.bot rfl hcAB.symm).symm fun _ => ⟨_, rfl⟩
  · rw [hΩL]
    exact BC.EnvWrite.lifetimes_congr hwL hwB (by simp [BC.Ty.lifetimes])
  · obtain ⟨υ, hυ, he⟩ := hhd u' hu'
    obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
    exact ⟨υ₀, hυ₀, he⟩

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

/-- **The fold sequence of Reorg-Forget-MutableBorrow keeps the value-level form**: each fold
    keeps the fields of the folded value, and its no-borrow-loan path crosses no pinned mutable
    borrow (`Value.NoBorrowLoanPath.not_pinned_above`), so the anchored fold it writes is below no
    pinned content. -/
theorem Value.PmbAnchorsHidden.forgetSteps {D : BC.DeclCtx} {K : BC.LftCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {β : Lifetime} {v₀ vN : Value} {n : Nat} {Pis : List PathElems}
    {γss : List (List Lifetime)} {vs us us' : List Value}
    (hs : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us') (h : Value.PmbAnchorsHidden K v₀) :
    Value.PmbAnchorsHidden K vN := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := hs
  suffices key : ∀ k (hk : k ≤ n), ∀ v, vs[k]? = some v → Value.PmbAnchorsHidden K v from
    key n le_rfl vN hN
  intro k
  induction k with
  | zero =>
      intro _ v hv
      rw [h0] at hv
      cases hv
      exact h
  | succ k ih =>
      intro hk v hv
      obtain ⟨P, hP⟩ : ∃ P, Pis[k]? = some P := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨γs, hγ⟩ : ∃ γs, γss[k]? = some γs := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, vs[k]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, hu⟩ : ∃ u, us[k]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u', hu'⟩ : ∃ u', us'[k]? = some u' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨hfp, hrd, hfv, hwr⟩ := hst k P γs w u u' v hP hγ hw hu hu' hv
      have hw' := ih (by omega) w hw
      cases hfv with
      | @value T T_d n₀ αs' τs τs' τf υs φ hv₀ hv₁ =>
          subst hv₀ hv₁
          refine Value.PmbAnchorsHidden.write hwr hrd hw' (hw'.read hrd).adt_fields ?_
          rintro ⟨R, S, ℓ, α₀, β', τ_p_0, τ_p, τ_c, u₀, rfl, hR⟩
          exact absurd hR (Value.NoBorrowLoanPath.not_pinned_above hfp)

open Classical in
/-- **Reorg-Forget-MutableBorrow keeps `Env.PmbAnchorsHidden`**: the written value is a bottom
    (its fold anchors are hidden), the pinned borrows of its content are those of the forgotten
    borrow's content (`Value.PmbAnchorsHidden.forgetSteps`), and the hidden lifetimes `H` are
    taken from the live ones (`ForgetSteps.hidden_anchors`). -/
theorem Env.PmbAnchorsHidden.forgetMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {β₀ β : Lifetime} {τ_p_0 τ_p τ_b : BC.Ty} {v₀ vN : Value} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    (h : Env.PmbAnchorsHidden Γ Ω) (hr : EnvRead Ω π (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v₀))
    (hs : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us') (hH : γss.flatten.toFinset ⊆ Γ.live)
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vN)) τ_b) Ω') :
    Env.PmbAnchorsHidden (Γ.kill γss.flatten.toFinset) Ω' := by
  have hv := h.envRead hr
  have hv₀ : Value.PmbAnchorsHidden (Env.hctx Γ Ω) v₀ := hv.read (Read.derefMutBorrow rfl rfl
    (Read.base rfl rfl))
  have hvN := hv₀.forgetSteps hs
  have hp := hw.hidden_perm hr
  simp only [Value.hidden] at hp
  have hp' : Ω'.hidden.Perm (Ω.hidden ++ γss.flatten) := by
    have h' : (Ω'.hidden ++ v₀.hidden).Perm ((Ω.hidden ++ γss.flatten) ++ v₀.hidden) := by
      have := hp.trans ((hs.hidden_anchors.1.append_left Ω.hidden).trans
        (List.perm_append_comm.append_left _))
      simpa only [List.append_assoc] using this
    exact (List.perm_append_right_iff _).mp h'
  refine h.envWrite hw hr ?_ ?_ (fun _ _ => trivial)
  · intro x hx
    rw [Env.hctx_live] at hx ⊢
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hx).1
    · rcases List.mem_append.mp (hp'.mem_iff.mp (List.mem_toFinset.mp hx)) with hx | hx
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
      · exact Finset.mem_union_left _ (hH (List.mem_toFinset.mpr hx))
  · intro Q ℓ' α₀' β' τ_p_0' τ_p' τ_c' u hread hα
    cases Q with
    | nil => cases Read.det hread (Read.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hread
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases Q with
            | nil => cases Read.det hrc (Read.base rfl rfl)
            | cons e Q =>
                obtain ⟨c', hc', hrc'⟩ := Read.cons_iff.mp hrc
                cases e with
                | deref =>
                    simp only [Value.childAt, Option.some.injEq] at hc'
                    subst hc'
                    exact hvN Q ℓ' α₀' β' τ_p_0' τ_p' τ_c' u hrc' hα
                | var | loan | bot | cycle | field _ | ifThenElse =>
                    simp [Value.childAt] at hc'
        | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hc

/-- **The fold sequence of Reorg-Forget-MutableBorrow keeps `phi_fold_exists`**: each fold keeps
    the fields of the folded value and sets `φ` with a non-empty list of hidden lifetimes. -/
theorem ForgetSteps.phiFoldExists {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (hs : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    (h : v₀.PhiFoldExists) : vN.PhiFoldExists := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, hne⟩ := hs
  suffices key : ∀ k (hk : k ≤ n), ∀ v, vs[k]? = some v → v.PhiFoldExists from
    key n le_rfl vN hN
  intro k
  induction k with
  | zero =>
      intro _ v hv
      rw [h0] at hv
      cases hv
      exact h
  | succ k ih =>
      intro hk v hv
      obtain ⟨P, hP⟩ : ∃ P, Pis[k]? = some P := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨γs, hγ⟩ : ∃ γs, γss[k]? = some γs := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, vs[k]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, hu⟩ : ∃ u, us[k]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u', hu'⟩ : ∃ u', us'[k]? = some u' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨-, hrd, hfv, hwr⟩ := hst k P γs w u u' v hP hγ hw hu hu' hv
      have hw' := ih (by omega) w hw
      cases hfv with
      | @value T T_d n₀ αs' τs τs' τf υs φ hv₀ hv₁ =>
          subst hv₀ hv₁
          exact hw'.write hwr (Value.PhiOk.phiFoldExists
            ⟨fun _ => hne k γs hγ, ((hw'.read hrd).phiOk).2⟩)

/-- **Dead forms in the content of a forgotten borrow** (formerly R-DF-FMB; `reports/bc3-w2-kc2.md`,
    `reports/bc3-inv-anon-phi.md`, `reports/bc3-inv-fold-unfold.md` side finding). It is the
    in-content row of `pinned_dead_forms` at the post-Forget state (former residue R-FMB-E2, closed
    in `reorganization_forget_hide_core_write`). A dead mutable
    borrow read in the value written by Reorg-Forget-MutableBorrow (below the new virtual `⊥`)
    keeps its give-back typing in the target context.

    The forgotten borrow is live (`some β`), so the dead one lies in its content `vN`, the result of
    the fold sequence `hseq` on `v₀`, at a path where it is also read in `v₀`
    (`ForgetSteps.read_iff`). The rule's premise `hF₀` makes `v₀` forgettable in the target context
    `K`; `v₀` is well formed there (`Value.WellFormed.mono` from the source, `hle`, `hfrz`, its hidden
    lifetimes kept, `hhid`) and anchor-closed (its anchors kept, `hanc`). The descent of the
    `Forgettable` derivation (`ForgetMB.forms`: Forgettable-Adt's field premises hold whatever `φ`
    and the header of the fold; type-variable payloads are passed by `TyVarForget` and the payload's
    well-formedness) reaches the borrow's Forgettable-MutableBorrow node, whose premise is the form.
    No BC header is used (so neither the header-less/visible/folded case split nor the shape of
    `Env.BCHeaderAt`). -/
private theorem forget_deadForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ' : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {β₀ β : Lifetime} {τ_p₀ τ_p' : BC.Ty}
    {v₀ vN : Value} {τ_b : BC.Ty} {S : PathElems} {ℓ' : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {K : BC.LftCtx} {n : Nat} {Pis : List PathElems}
    {γss : List (List Lifetime)} {vs us us' : List Value}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀))
    (hseq : ForgetSteps D Δ K β v₀ vN n Pis γss vs us us')
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω) (Env.hctx Γ' Ω'))
    (hfrz : (Env.hctx Γ₀ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen)
    (hhid : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden) (hanc : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors)
    (hF₀ : Forgettable D Δ (Env.hctx Γ' Ω') ∅ true v₀)
    (hS : Read (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN)) τ_b) S
      (.mutBorrow ℓ' α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' Ω') ∅ w τ_p := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf₀ : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf₀.declsWf
  -- the borrow is read in `vN`, hence in `v₀`, at the same path
  obtain ⟨S', hrN⟩ : ∃ S', Read vN S' (.mutBorrow ℓ' α₀ none τ_p_0 τ_p w) := by
    cases S with
    | nil => cases Read.det hS (Read.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hS
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil => cases Read.det hrc (Read.base rfl rfl)
            | cons e S =>
                obtain ⟨c', hc', hrc'⟩ := Read.cons_iff.mp hrc
                cases e with
                | deref =>
                    simp only [Value.childAt, Option.some.injEq] at hc'
                    subst hc'
                    exact ⟨S, hrc'⟩
                | var | loan | bot | cycle | field _ | ifThenElse =>
                    simp [Value.childAt] at hc'
        | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have hr₀ : Read v₀ S' (.mutBorrow ℓ' α₀ none τ_p_0 τ_p w) :=
    (hseq.read_iff (x := .mutBorrow ℓ' α₀ none τ_p_0 τ_p w) trivial).mp hrN
  -- `v₀` in the target context
  obtain ⟨pos, projs⟩ := π
  have hrv : EnvRead Ω ⟨pos, projs ++ [.deref]⟩ v₀ :=
    EnvRead.append hr (Read.derefMutBorrow rfl rfl (.base rfl rfl))
  have hwfv := Env.wellFormed_read_at hwf₀.bindingsWf hrv hD
  have hlive : ∀ η ∈ v₀.hidden, η ∈ (Env.hctx Γ' Ω').live := fun η hη =>
    (Env.hctx_live_mem_iff Γ' Ω' η).mpr (.inr (hhid η (hrv.hidden_subset η hη)))
  have hwfK : v₀.WellFormed D Δ (Env.hctx Γ' Ω') (Ω.alphaAt (Env.hctx Γ₀ Ω) ⟨pos, projs ++ [.deref]⟩)
      true :=
    Value.WellFormed.mono hD hle hfrz (fun h => absurd h (by simp)) hwfv fun η hη _ => hlive η hη
  have hancK : v₀.AnchorClosed (Env.hctx Γ' Ω') := by
    intro ηs z hf hz η hη
    refine Env.hctx_has_anchor (hanc _ (Env.mem_anchors.mpr ⟨ηs, ?_, hη⟩)) hz
    cases hrv with
    | base hl hrd =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
        exact List.mem_flatMap.mpr ⟨_, hmem, hrd.folds_subset _ hf⟩
  have h := ForgetMB.forms hD hF₀ hwfK hlive hancK hr₀
  rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at h

/-- A no-borrow-loan path enters no variable value. -/
theorem Value.NoBorrowLoanPath.var_not_mem : ∀ {v : Value} {P : PathElems}, v.NoBorrowLoanPath P →
    PathElem.var ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.NoBorrowLoanPath.var_not_mem (v := _) h
  | .tuple _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.NoBorrowLoanPath.var_not_mem hw
  | .adt _ _ true _ _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.NoBorrowLoanPath.var_not_mem hw

/-- **The fold sequence keeps the variable payloads**: a fold keeps the fields of the node. -/
theorem ForgetSteps.varPayloads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us') :
    Call.varPayloads vN = Call.varPayloads v₀ := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h.indexed
  suffices key : ∀ k (hk : k ≤ n), Call.varPayloads (vs[k]'(by omega)) = Call.varPayloads v₀ by
    rw [← hN]
    exact key n le_rfl
  intro k
  induction k with
  | zero => intro _; rw [h0]
  | succ k ih =>
      intro hk
      obtain ⟨hfp, hrd, hfv, hwr⟩ := hst k (by omega)
      rw [← ih (by omega)]
      refine Write.varPayloads_eq_of_no_var hrd hwr hfp.var_not_mem ?_
      cases hfv with
      | value hv₀ hv₁ =>
          rw [hv₀, hv₁]
          simp [Call.varPayloads]

/-- A no-borrow-loan path crosses no cyclic owner. -/
theorem Value.NoBorrowLoanPath.cycleFreePath : ∀ {v : Value} {P : PathElems}, v.NoBorrowLoanPath P →
    v.CycleFreePath P
  | _, [], _ => trivial
  | .box w, .deref :: _, h => ⟨trivial, fun c hc => by
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact Value.NoBorrowLoanPath.cycleFreePath (v := w) h⟩
  | .tuple _, .field _ :: _, h => by
      obtain ⟨w, hw, hf⟩ := h
      refine ⟨trivial, fun c hc => ?_⟩
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact Value.NoBorrowLoanPath.cycleFreePath hf
  | .adt _ _ true _ _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, hw, hf⟩ := h
      refine ⟨trivial, fun c hc => ?_⟩
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact Value.NoBorrowLoanPath.cycleFreePath hf

/-- **The fold sequence keeps the local cycles closed**: a fold keeps the fields of the node, and
    a no-borrow-loan path crosses no cyclic owner. -/
theorem ForgetSteps.closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    (h₀ : v₀.ClosedCycles) : vN.ClosedCycles := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h.indexed
  suffices key : ∀ k (hk : k ≤ n), (vs[k]'(by omega)).ClosedCycles by
    rw [← hN]
    exact key n le_rfl
  intro k
  induction k with
  | zero => intro _; rw [h0]; exact h₀
  | succ k ih =>
      intro hk
      obtain ⟨hfp, hrd, hfv, hwr⟩ := hst k (by omega)
      have hk' := ih (by omega)
      have hu := hk'.read_without_cycle hrd hfp.cycleFreePath
      refine hk'.write ?_ hwr hfp.cycleFreePath
      cases hfv with
      | value hv₀ hv₁ =>
          rw [hv₀] at hu
          rw [hv₁]
          exact .adt fun i hi => hu.child trivial (e := .field i)
            (by simp [Value.childAt, List.getElem?_eq_getElem hi])

/-- **The fold sequence keeps the zero-distance borrow bounds**: a fold keeps the fields. -/
theorem ForgetSteps.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    {R : LoanId → LoanId → Prop} (h₀ : v₀.BorrowBound R) :
    (∀ ℓ, v₀.ZeroBound R ℓ → vN.ZeroBound R ℓ) ∧ vN.BorrowBound R := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h.indexed
  suffices key : ∀ k (hk : k ≤ n), (∀ ℓ, v₀.ZeroBound R ℓ → (vs[k]'(by omega)).ZeroBound R ℓ) ∧
      (vs[k]'(by omega)).BorrowBound R by
    rw [← hN]
    exact key n le_rfl
  intro k
  induction k with
  | zero =>
      intro _
      rw [h0]
      exact ⟨fun _ h => h, h₀⟩
  | succ k ih =>
      intro hk
      obtain ⟨hfp, hrd, hfv, hwr⟩ := hst k (by omega)
      obtain ⟨ihZ, ihB⟩ := ih (by omega)
      have hu := ihB.read hrd
      obtain ⟨hZ, hB⟩ : (∀ ℓ, us[k].ZeroBound R ℓ → us'[k].ZeroBound R ℓ) ∧
          us'[k].BorrowBound R := by
        cases hfv with
        | value hv₀ hv₁ =>
            rw [hv₀] at hu ⊢
            rw [hv₁]
            exact ⟨fun _ h => by simpa [Value.ZeroBound, Value.zeroLoans] using h,
              by simpa [Value.BorrowBound] using hu⟩
      obtain ⟨hwZ, hwB⟩ := hwr.borrowBound hrd hZ hB
      exact ⟨fun ℓ h => hwZ ℓ (ihZ ℓ h), hwB ihB⟩

/-- Extending a context with constraints whose longer side is live kills nothing (as
    `Call.extendConstraints_eq_extendPre`, which this module does not import). -/
theorem BC.LftCtx.extendConstraints_eq_extendPre_of_live {Γ : BC.LftCtx}
    {C : Finset BC.LftConstraint} (hC : ∀ c ∈ C, c.longer ∈ Γ.live) :
    Γ.extendConstraints C = Γ.extendPre []
      (C.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint)) := by
  unfold BC.LftCtx.extendConstraints
  rw [BC.LftCtx.extend_eq_killSet]
  have hk : Γ.extendKilled []
      (C.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hc
    exact BC.LftDead.not_live (α := d.longer) hd
      (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hC d (Finset.mem_toList.mp hd'))))
  rw [hk]
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]

open Classical in
/-- Killing a visible lifetime of `Γ` after the hidden extension weakens killing it before. -/
theorem Env.hctx_kill_le {Γ : BC.LftCtx} {Ω : Env} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : Env.UpWf Γ Ω) {β : Lifetime} (hβ : β ∉ Ω.hidden)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill {β}).live) :
    BC.Ctx.Le (Env.hctx (Γ.killOpt (some β)) Ω) ((Env.hctx Γ Ω).killOpt (some β)) := by
  have hK : ∀ x, x ∈ (Env.hctx Γ Ω).live →
      (BC.LftLe (Env.hctx Γ Ω) (some x) (some β) → x ∈ Γ.live ∧ BC.LftLe Γ (some x) (some β)) := by
    intro x hx hle
    obtain ⟨hxl, γ, hγ, hle'⟩ := (Env.hctx_killed_iff (Alpha := {β}) hX hup hup_live hx).mp
      ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self β, hβ⟩, hle⟩
    rw [Finset.mem_singleton] at hγ
    subst hγ
    exact ⟨hxl, hle'⟩
  have hHl : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx Γ Ω).live := fun x hx =>
    (Env.hctx_live_mem_iff Γ Ω x).mpr (.inr hx)
  have hΓl : ∀ x ∈ Γ.live, x ∈ (Env.hctx Γ Ω).live := fun x hx =>
    (Env.hctx_live_mem_iff Γ Ω x).mpr (.inl hx)
  have hnot : ∀ x, x ∈ (Env.hctx (Γ.killOpt (some β)) Ω).live →
      ¬ BC.LftLe (Env.hctx Γ Ω) (some x) (some β) := by
    intro x hx hle
    rcases (Env.hctx_live_mem_iff _ Ω x).mp hx with hx | hx
    · change x ∈ (Γ.kill {β}).live at hx
      simp only [BC.LftCtx.kill, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
        at hx
      exact hx.2 (hK x (hΓl x hx.1) hle).2
    · exact hX x hx (hK x (hHl x hx) hle).1
  refine ⟨fun c hc => .assum ?_, fun x hx => .dead rfl fun hxl => hx ?_⟩
  · change c ∈ ((Env.hctx Γ Ω).kill {β}).constraints
    simp only [BC.LftCtx.kill, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    have hcl := (Env.hctx (Γ.killOpt (some β)) Ω).liveValid c hc
    refine ⟨?_, fun h => h.elim (hnot _ hcl.1) (hnot _ hcl.2)⟩
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hc, hs⟩ | ⟨hc, hsh, hlo, hlon⟩
    · change c ∈ (Γ.kill {β}).constraints at hc
      exact Env.mem_hctx_constraints.mpr (.inl (Finset.mem_filter.mp hc).1)
    · refine Env.mem_hctx_constraints.mpr (.inr (.inl ⟨hc, hs.imp_left fun hs => ?_⟩))
      change c.shorter ∈ (Γ.kill {β}).live at hs
      exact (Finset.mem_filter.mp hs).1
    · change c.longer ∈ (Γ.kill {β}).live at hlo
      exact Env.mem_hctx_constraints.mpr (.inr (.inr ⟨hc, hsh, (Finset.mem_filter.mp hlo).1, hlon⟩))
  · change x ∈ ((Env.hctx Γ Ω).kill {β}).live at hxl
    simp only [BC.LftCtx.kill, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
      at hxl
    obtain ⟨hxl, hn⟩ := hxl
    rcases (Env.hctx_live_mem_iff Γ Ω x).mp hxl with hx' | hx'
    · refine (Env.hctx_live_mem_iff _ Ω x).mpr (.inl ?_)
      change x ∈ (Γ.kill {β}).live
      simp only [BC.LftCtx.kill, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
      exact ⟨hx', fun h => hn (Env.lftLe_hctx_of_live h x rfl hx')⟩
    · exact (Env.hctx_live_mem_iff _ Ω x).mpr (.inr hx')

/-- **`frozen_kill_steps` (v1) across the forget write.** A borrow of `Ω'` is a borrow of `Ω`
    at the same position or one `⊥` deeper: an ancestor of `π` is visible; a borrow below `π`
    visible in `Ω` (the forgotten one included) has its initial lifetime protected if hidden
    (`hidden_pinned`, then lemma 13), so it is exempt; the others keep `Ω`'s clauses, their folded
    ancestors being kept by the folds and their visible folded ancestors lying outside `π`. -/
theorem forget_fks {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ' : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {root₁ : Value} {x : String} {ℓ : LoanId} {β₀ : Lifetime} {a : Option Lifetime}
    {τ_p₀ τ_p : BC.Ty} {v₀ vN : Value} {τ_b : BC.Ty} {H : List Lifetime}
    (hfks₀ : Env.FrozenKillStepsV1 D Δ Γ₀ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root₁)) (hl : Ω.lookup π.pos = some root₁)
    (hmr : MutRead root₁ π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hu : root₁.UnfoldedPath π.projs) (hvis : root₁.VisibleAlong π.projs)
    (hlt : π.pos < Ω.curFrame.bindings.length)
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    (hfold : ∀ (R : PathElems) (T : String) (k : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (fs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      Read v₀ R (.adt T k false αs τs fs ηs ζ φ) → Read vN R (.adt T k false αs τs fs ηs ζ φ))
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ H)
    (hprotH : ∀ a ∈ H, a ∈ Env.prot Γ' Ω')
    (hprot : Env.prot Γ₀ Ω ⊆ Env.prot Γ' Ω')
    (hpin : ∀ a ∈ Ω.hidden, a ∈ root₁.initLfts → a ∈ Env.prot Γ₀ Ω)
    (hfr : Γ₀.frozen ⊆ Γ'.frozen)
    (hch : ∀ a, ∀ η ∈ Env.chain Ω a, η ∈ Env.chain Ω' a)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω) (Env.hctx Γ' Ω')) :
    Env.FrozenKillStepsV1 D Δ Γ' Ω' := by
  intro ρ ℓ' α₀' α' τ₀' τ' c ⟨hx, hnv, hprem, hex⟩
  have hold : EnvRead Ω π (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀) := .base hl hmr.toRead
  have hbot := hw.read_written
  -- the premise, back in `Ω`, at a path of the same position
  have hprem₀ : ∀ ρ₀ : Path, ρ₀.pos = ρ.pos → (α₀' ∈ Ω.hidden.toFinset \ Env.prot Γ₀ Ω ∨
      (Ω.OutsideCurFrame ρ₀ ∧ α₀' ∉ Γ₀.frozen ∪ Ω.hidden.toFinset)) := by
    intro ρ₀ hpos
    rcases hprem with h | ⟨hout, hnf⟩
    · obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp h
      rcases (hmemH α₀').mp (List.mem_toFinset.mp hh) with h' | h'
      · exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h', fun hp => hnp (hprot hp)⟩)
      · exact absurd (hprotH _ h') hnp
    · refine .inr ⟨?_, fun h => hnf ?_⟩
      · unfold Env.OutsideCurFrame at hout ⊢
        rw [hpos, ← hcur]
        exact hout
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_left _ (hfr h)
        · exact Finset.mem_union_right _
            (List.mem_toFinset.mpr ((hmemH _).mpr (.inl (List.mem_toFinset.mp h))))
  -- at the position of `π`, the premise asks a hidden initial lifetime not protected
  have hatπ : ρ.pos = π.pos → α₀' ∈ Ω'.hidden.toFinset ∧ α₀' ∉ Env.prot Γ' Ω' := by
    intro hpos
    rcases hprem with h | ⟨hout, -⟩
    · exact Finset.mem_sdiff.mp h
    · unfold Env.OutsideCurFrame at hout
      rw [hcur, hpos] at hout
      omega
  -- a visible borrow of the root has a protected initial lifetime, if hidden
  have hvisprot : ∀ {P : PathElems} {ℓ'' : LoanId} {a₀ : Lifetime} {a' : Option Lifetime}
      {p₀ p : BC.Ty} {w : Value}, Read root₁ P (.mutBorrow ℓ'' a₀ a' p₀ p w) →
      root₁.VisibleAlong P → a₀ ∈ Ω'.hidden.toFinset → a₀ ∈ Env.prot Γ' Ω' := by
    intro P ℓ'' a₀ a' p₀ p w hr hv hh
    rcases (hmemH a₀).mp (List.mem_toFinset.mp hh) with h | h
    · exact hprot (hpin a₀ h (Read.initLfts_of_visible hr hv))
    · exact hprotH a₀ h
  -- the clauses of a borrow kept from `Ω`
  have hconcl : ∀ ρ₀ : Path, EnvRead Ω ρ₀ (.mutBorrow ℓ' α₀' α' τ₀' τ' c) →
      ¬ Ω.VisiblePath ρ₀ → ρ₀.pos = ρ.pos →
      (¬ Ω.InsideFoldedHidingChain ρ₀ α₀') →
      (Ω'.InsideFoldedNotHiding ρ α₀' → α' = none ∨ Ω.InsideFoldedNotHiding ρ₀ α₀') →
      (α' = none ∨ Ω'.InsideFoldedNotHiding ρ α₀' → HasType D Δ (Env.hctx Γ' Ω') ∅ c τ') ∧
        (α' ≠ none → HasType D Δ ((Env.hctx Γ' Ω').killOpt (some α₀')) ∅ c τ') := by
    intro ρ₀ hr₀ hnv₀ hpos hex₀ hnh
    obtain ⟨h1, h2⟩ := hfks₀ ρ₀ ℓ' α₀' α' τ₀' τ' c ⟨hr₀, hnv₀, hprem₀ ρ₀ hpos, hex₀⟩
    refine ⟨fun h => (h1 ?_).mono hle, fun h => (h2 h).mono (hle.kill _)⟩
    rcases h with h | h
    · exact .inl h
    · exact hnh h
  -- no folded value of `Ω'` lies strictly above `π`
  have hnoanc : ∀ {π_f : Path} {S : PathElems} {T : String} {k : Nat} {αs : Option AdtHeader}
      {τs : List BC.Ty} {fs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool}, π = π_f ++ S → S ≠ [] →
      EnvRead Ω' π_f (.adt T k false αs τs fs ηs ζ φ) → False := by
    intro π_f S T k αs τs fs ηs ζ φ hπ hS hr
    rcases EnvWrite.read_cases hw hr with ⟨hd, -⟩ | ⟨S', hS', -⟩ | ⟨S', hπ', hne', old, hold', hwo⟩
    · exact hd.2 ⟨by rw [hπ]; rfl, ⟨S, by rw [hπ]; rfl⟩⟩
    · have h := congrArg (fun q : Path => q.projs.length) hπ
      rw [hS'] at h
      simp only [Path.append_projs, List.length_append] at h
      cases S with
      | nil => exact hS rfl
      | cons => simp only [List.length_cons] at h; omega
    · cases S' with
      | nil => exact hne' rfl
      | cons e S'' =>
          obtain ⟨a', τs', vs', ηs', ζ', φ', rfl⟩ := hwo.folded_of_cons
          have hpf : π_f.pos = π.pos := by rw [hπ']; rfl
          cases hold' with
          | base hl' hrd' =>
              rw [hpf, hl] at hl'
              cases hl'
              have hP : π.projs = π_f.projs ++ e :: S'' := by rw [hπ']; rfl
              rw [hP] at hu
              exact Value.UnfoldedPath.not_folded hu hrd'
  -- no folded value visible up to folded values lies strictly below `π`
  have hnobelow : ∀ {π_f : Path}, Ω'.VisiblePathUpToFolded π_f →
      ∀ (e : PathElem) (S : PathElems), π_f ≠ π ++ (e :: S) := by
    intro π_f hvf e S he
    subst he
    have h := ((hw.visiblePathUpToFolded_append (e :: S)).mp hvf).2
    simp [Value.VisibleAlongUpToFolded] at h
  have hπfold : ∀ {T : String} {k : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
      {fs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      EnvRead Ω' π (.adt T k false αs τs fs ηs ζ φ) → False := by
    intro T k αs τs fs ηs ζ φ hr
    obtain ⟨p, P⟩ := π
    cases EnvRead.det hr hbot
  rcases EnvWrite.forget_read_back hold hw hrel hx trivial with ⟨-, he⟩ |
      ⟨ρ₀, hρ, h | ⟨rfl, he⟩ | ⟨S, hπS, hne, old, hold', hwo⟩⟩
  · cases he
  · by_cases hpre : π.IsPrefix ρ₀
    · obtain ⟨hp, S, hS⟩ := hpre
      obtain ⟨p₀, P₀⟩ := ρ₀
      simp only at hp hS
      subst hp hS
      have hρ' : ρ = π ++ (PathElem.bot :: S) := hρ.trans (Path.underBot_append π S)
      have hrd : Read root₁ (π.projs ++ S) (.mutBorrow ℓ' α₀' α' τ₀' τ' c) := by
        cases h with
        | base hl' hrd =>
            rw [hl] at hl'
            cases hl'
            exact hrd
      obtain ⟨hh, hnp⟩ := hatπ (by rw [hρ']; rfl)
      by_cases hv₀ : root₁.VisibleAlong (π.projs ++ S)
      · exact absurd (hvisprot hrd hv₀ hh) hnp
      have hT : ∀ b, Ω.InsideFoldedHiding ⟨π.pos, π.projs ++ S⟩ b →
          Ω'.InsideFoldedHiding ρ b := by
        rintro b ⟨⟨pf, Q⟩, e, S', T, k, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩
        simp only at hpos hQ
        subst hpos
        have hrQ : Read root₁ Q (.adt T k false αs τs υs ηs ζ φ) := by
          cases hr with
          | base hl' hrd' =>
              rw [hl] at hl'
              cases hl'
              exact hrd'
        rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hSa⟩ | ⟨c', hπc, -⟩
        · cases a' with
          | nil =>
              rw [List.append_nil] at hQa
              subst hQa
              cases Read.det hrQ hmr.toRead
          | cons d a'' =>
              subst hQa
              obtain ⟨mid, hmid, hrest⟩ := Read.split hrQ
              cases Read.det hmid hmr.toRead
              obtain ⟨cc, hcc, hccR⟩ := Read.cons_iff.mp hrest
              cases d with
              | deref =>
                  simp only [Value.childAt, Option.some.injEq] at hcc
                  subst hcc
                  have hR := hfold _ _ _ _ _ _ _ _ _ hccR
                  refine ⟨⟨π.pos, π.projs ++ PathElem.bot :: PathElem.deref :: a''⟩, e, S', T, k,
                    αs, τs, υs, ηs, ζ, φ, by rw [hρ']; rfl, ?_, ?_, hη⟩
                  · rw [hρ', hSa]
                    simp
                  · exact hbot.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hR⟩⟩)
              | _ => simp [Value.childAt] at hcc
        · cases c' with
          | nil =>
              rw [List.append_nil] at hπc
              rw [← hπc] at hrQ
              cases Read.det hrQ hmr.toRead
          | cons d c'' =>
              rw [hπc] at hu
              exact (Value.UnfoldedPath.not_folded hu hrQ).elim
      refine hconcl _ h ?_ (by rw [hρ']; rfl) ?_ ?_
      · rintro ⟨x', v', hg, hva⟩
        change Ω.bindings[π.pos]? = _ at hg
        rw [hget] at hg
        cases hg
        exact hv₀ hva
      · exact fun hc => hex (Env.InsideFoldedHidingChain.transport (hch α₀') hT hc)
      · rintro ⟨⟨pf, Q⟩, kk, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, -, -, -⟩
        exfalso
        rw [hρ'] at hpos hQ
        simp only [Path.append_pos, Path.append_projs] at hpos hQ
        subst hpos
        rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hSa⟩ | ⟨c', hπc, -⟩
        · cases a' with
          | nil => simp at hSa
          | cons d a'' => exact hnobelow hvf d a'' (by rw [hQa]; rfl)
        · cases c' with
          | nil =>
              rw [List.append_nil] at hπc
              rw [← hπc] at hrQ
              exact hπfold hrQ
          | cons d c'' =>
              exact hnoanc (π_f := ⟨π.pos, Q⟩) (S := d :: c'')
                (by
                  show π = ⟨π.pos, Q ++ d :: c''⟩
                  rw [← hπc]) (by simp) hrQ
    · have hρρ : ρ = ρ₀ := hρ.trans (Path.underBot_of_not hpre)
      subst hρρ
      have hq : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S) := fun e S he =>
        hpre ⟨by rw [he]; rfl, ⟨e :: S, by rw [he]; rfl⟩⟩
      refine hconcl ρ h (fun hv => hnv ((hw.visiblePath_iff ρ hq).mpr hv)) rfl ?_ ?_
      · exact fun hc => hex (Env.InsideFoldedHidingChain.transport (hch α₀')
          (fun b hb => (hw.insideFoldedHiding_iff ρ hq).mpr hb) hc)
      · rintro ⟨π_f, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
        right
        have hqf := hnobelow hvf
        have hrQ₀ : EnvRead Ω π_f (.adt T n false αs τs υs ηs ζ φ) := by
          rcases EnvWrite.read_cases hw hrQ with ⟨-, hr⟩ | ⟨S'', hS'', -⟩ |
              ⟨S'', hπ', hne', -, -, -⟩
          · exact hr
          · cases S'' with
            | nil =>
                rw [Path.append_nil_elems] at hS''
                subst hS''
                exact (hπfold hrQ).elim
            | cons e S'' => exact (hqf e S'' hS'').elim
          · exact (hnoanc hπ' hne' hrQ).elim
        exact ⟨π_f, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ,
          (hw.visiblePathUpToFolded_iff π_f hqf).mp hvf, hrQ₀, hη, hυ, hvυ⟩
  · simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, -, -, -, -⟩ := he
    obtain ⟨hh, hnp⟩ := hatπ (by rw [hρ, Path.underBot_pos])
    exact absurd (hvisprot hmr.toRead hvis hh) hnp
  · exfalso
    have hlen : ρ₀.projs.length < π.projs.length := by
      have h := congrArg (fun q : Path => q.projs.length) hπS
      simp only [Path.append_projs, List.length_append] at h
      cases S with
      | nil => exact absurd rfl hne
      | cons => simp only [List.length_cons] at h; omega
    have hnp : ¬ π.IsPrefix ρ₀ := fun hp => by have := hp.2.length_le; omega
    have hρρ : ρ = ρ₀ := hρ.trans (Path.underBot_of_not hnp)
    subst hρρ
    have hq : ∀ (e : PathElem) (S' : PathElems), ρ ≠ π ++ (e :: S') := fun e S' he => by
      have h := congrArg (fun q : Path => q.projs.length) he
      simp only [Path.append_projs, List.length_append, List.length_cons] at h
      omega
    have hpos : ρ.pos = π.pos := by rw [hπS]; rfl
    have hv₀ : Ω.VisiblePath ρ := by
      refine ⟨x, root₁, by rw [hpos]; exact hget, Value.VisibleAlong.of_append (S := S) ?_⟩
      have hP : π.projs = ρ.projs ++ S := by rw [hπS]; rfl
      rw [← hP]
      exact hvis
    exact hnv ((hw.visiblePath_iff ρ hq).mpr hv₀)

/-- Round m272B: **`fks_view_hid` (F‴ₕ, `Env.FksViewHidUnprot_m112D`) across the forget write**,
    the transport of `forget_fks` at the view: the protected set does not shrink (`hprot`) and the
    newly hidden lifetimes are protected (`hprotH`), so a subject of `Ω'` has its initial lifetime
    hidden and unprotected in `Ω`; read back in `Ω` at the same position or one `⊥` higher, it is
    not visible there (a visible borrow of the rewritten root has a protected initial lifetime,
    `hpin`), and its exemption is transported. So it is a subject of `Ω`, whose F‴ₕ form at the
    view moves along `hle`. No new subject: no row `Env.SimKitOpen.fksVA`. -/
theorem forget_fksVH_m272B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {root₁ : Value} {x : String} {ℓ : LoanId} {β₀ : Lifetime} {a : Option Lifetime}
    {τ_p₀ τ_p : BC.Ty} {v₀ vN : Value} {τ_b : BC.Ty} {H : List Lifetime}
    (hfv₀ : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root₁)) (hl : Ω.lookup π.pos = some root₁)
    (hmr : MutRead root₁ π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hu : root₁.UnfoldedPath π.projs) (hvis : root₁.VisibleAlong π.projs)
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    (hfold : ∀ (R : PathElems) (T : String) (k : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (fs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      Read v₀ R (.adt T k false αs τs fs ηs ζ φ) → Read vN R (.adt T k false αs τs fs ηs ζ φ))
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ H)
    (hprotH : ∀ a ∈ H, a ∈ Env.prot Γ' Ω')
    (hprot : Env.prot Γ₀ Ω ⊆ Env.prot Γ' Ω')
    (hpin : ∀ a ∈ Ω.hidden, a ∈ root₁.initLfts → a ∈ Env.prot Γ₀ Ω)
    (hvisBC : ∀ a ∈ root₁.toBC.lifetimes, a ∉ Ω.hidden)
    (hch : ∀ a, ∀ η ∈ Env.chain Ω a, η ∈ Env.chain Ω' a)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω) (Env.hctx Γ' Ω')) :
    Env.FksViewHidUnprot_m112D D Δ Γ' Ω' := by
  intro ρ ℓ' α₀' a' τ₀' τ' c hx hnv hne hnp
  have hold : EnvRead Ω π (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀) := .base hl hmr.toRead
  have hbot := hw.read_written
  -- a visible borrow of the root cannot satisfy either disjunct
  have hnotvis_root : ∀ {P : PathElems} {c' : Value},
      Read root₁ P (.mutBorrow ℓ' α₀' (some a') τ₀' τ' c') →
      root₁.VisibleAlong P → False := by
    intro P c' hrd hv
    rcases hnp with ⟨hh, hnp', -⟩ | ⟨hh, hnp', -⟩
    · rcases (hmemH α₀').mp (List.mem_toFinset.mp hh) with h | h
      · exact hnp' (hprot (hpin α₀' h (Read.initLfts_of_visible hrd hv)))
      · exact hnp' (hprotH α₀' h)
    · rcases (hmemH a').mp (List.mem_toFinset.mp hh) with h | h
      · exact hvisBC a' (Read.toBC_lifetimes_subset hrd hv
          (by simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) h
      · exact hnp' (hprotH a' h)
  -- the form of a borrow kept from `Ω`
  have hconcl : ∀ ρ₀ : Path, EnvRead Ω ρ₀ (.mutBorrow ℓ' α₀' (some a') τ₀' τ' c) →
      ¬ Ω.VisiblePath ρ₀ →
      (∀ b, Ω.InsideFoldedHiding ρ₀ b → Ω'.InsideFoldedHiding ρ b) →
      HasType D Δ ((Env.hctx Γ' Ω').killOpt (some a')) ∅ c τ' := by
    intro ρ₀ hr₀ hnv₀ hT
    have hnp₀ : (α₀' ∈ Ω.hidden.toFinset ∧ α₀' ∉ Env.prot Γ₀ Ω ∧ ¬ Ω.InsideFoldedHidingChain ρ₀ α₀') ∨
        (a' ∈ Ω.hidden.toFinset ∧ a' ∉ Env.prot Γ₀ Ω ∧ ¬ Ω.InsideFoldedHidingChain ρ₀ a') :=
      hnp.imp
        (fun ⟨hh, hnp', hex⟩ =>
          ⟨by rcases (hmemH α₀').mp (List.mem_toFinset.mp hh) with h' | h'
              · exact List.mem_toFinset.mpr h'
              · exact absurd (hprotH _ h') hnp',
           fun hp => hnp' (hprot hp),
           fun hc => hex (Env.InsideFoldedHidingChain.transport (hch α₀') hT hc)⟩)
        (fun ⟨hh, hnp', hex⟩ =>
          ⟨by rcases (hmemH a').mp (List.mem_toFinset.mp hh) with h' | h'
              · exact List.mem_toFinset.mpr h'
              · exact absurd (hprotH _ h') hnp',
           fun hp => hnp' (hprot hp),
           fun hc => hex (Env.InsideFoldedHidingChain.transport (hch a') hT hc)⟩)
    exact (hfv₀ ρ₀ ℓ' α₀' a' τ₀' τ' c hr₀ hnv₀ hne hnp₀).mono (hle.kill _)
  rcases EnvWrite.forget_read_back hold hw hrel hx trivial with ⟨-, he⟩ |
      ⟨ρ₀, hρ, h | ⟨rfl, he⟩ | ⟨S, hπS, hne', -, -, -⟩⟩
  · cases he
  · by_cases hpre : π.IsPrefix ρ₀
    · obtain ⟨hp, S, hS⟩ := hpre
      obtain ⟨p₀, P₀⟩ := ρ₀
      simp only at hp hS
      subst hp hS
      have hρ' : ρ = π ++ (PathElem.bot :: S) := hρ.trans (Path.underBot_append π S)
      have hrd : Read root₁ (π.projs ++ S) (.mutBorrow ℓ' α₀' (some a') τ₀' τ' c) := by
        cases h with
        | base hl' hrd =>
            rw [hl] at hl'
            cases hl'
            exact hrd
      by_cases hv₀ : root₁.VisibleAlong (π.projs ++ S)
      · exact (hnotvis_root hrd hv₀).elim
      have hT : ∀ b, Ω.InsideFoldedHiding ⟨π.pos, π.projs ++ S⟩ b →
          Ω'.InsideFoldedHiding ρ b := by
        rintro b ⟨⟨pf, Q⟩, e, S', T, k, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩
        simp only at hpos hQ
        subst hpos
        have hrQ : Read root₁ Q (.adt T k false αs τs υs ηs ζ φ) := by
          cases hr with
          | base hl' hrd' =>
              rw [hl] at hl'
              cases hl'
              exact hrd'
        rcases List.append_eq_append_iff.mp hQ with ⟨a'', hQa, hSa⟩ | ⟨c', hπc, -⟩
        · cases a'' with
          | nil =>
              rw [List.append_nil] at hQa
              subst hQa
              cases Read.det hrQ hmr.toRead
          | cons d a₂ =>
              subst hQa
              obtain ⟨mid, hmid, hrest⟩ := Read.split hrQ
              cases Read.det hmid hmr.toRead
              obtain ⟨cc, hcc, hccR⟩ := Read.cons_iff.mp hrest
              cases d with
              | deref =>
                  simp only [Value.childAt, Option.some.injEq] at hcc
                  subst hcc
                  have hR := hfold _ _ _ _ _ _ _ _ _ hccR
                  refine ⟨⟨π.pos, π.projs ++ PathElem.bot :: PathElem.deref :: a₂⟩, e, S', T, k,
                    αs, τs, υs, ηs, ζ, φ, by rw [hρ']; rfl, ?_, ?_, hη⟩
                  · rw [hρ', hSa]
                    simp
                  · exact hbot.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hR⟩⟩)
              | _ => simp [Value.childAt] at hcc
        · cases c' with
          | nil =>
              rw [List.append_nil] at hπc
              rw [← hπc] at hrQ
              cases Read.det hrQ hmr.toRead
          | cons d c'' =>
              rw [hπc] at hu
              exact (Value.UnfoldedPath.not_folded hu hrQ).elim
      refine hconcl _ h ?_ hT
      rintro ⟨x', v', hg, hva⟩
      change Ω.bindings[π.pos]? = _ at hg
      rw [hget] at hg
      cases hg
      exact hv₀ hva
    · have hρρ : ρ = ρ₀ := hρ.trans (Path.underBot_of_not hpre)
      subst hρρ
      have hq : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S) := fun e S he =>
        hpre ⟨by rw [he]; rfl, ⟨e :: S, by rw [he]; rfl⟩⟩
      exact hconcl ρ h (fun hv => hnv ((hw.visiblePath_iff ρ hq).mpr hv))
        (fun b hb => (hw.insideFoldedHiding_iff ρ hq).mpr hb)
  · simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := he
    exact (hnotvis_root hmr.toRead hvis).elim
  · exfalso
    have hlen : ρ₀.projs.length < π.projs.length := by
      have h := congrArg (fun q : Path => q.projs.length) hπS
      simp only [Path.append_projs, List.length_append] at h
      cases S with
      | nil => exact absurd rfl hne'
      | cons => simp only [List.length_cons] at h; omega
    have hnp' : ¬ π.IsPrefix ρ₀ := fun hp => by have := hp.2.length_le; omega
    have hρρ : ρ = ρ₀ := hρ.trans (Path.underBot_of_not hnp')
    subst hρρ
    have hq : ∀ (e : PathElem) (S' : PathElems), ρ ≠ π ++ (e :: S') := fun e S' he => by
      have h := congrArg (fun q : Path => q.projs.length) he
      simp only [Path.append_projs, List.length_append, List.length_cons] at h
      omega
    have hpos : ρ.pos = π.pos := by rw [hπS]; rfl
    have hv₀ : Ω.VisiblePath ρ := by
      refine ⟨x, root₁, by rw [hpos]; exact hget, Value.VisibleAlong.of_append (S := S) ?_⟩
      have hP : π.projs = ρ.projs ++ S := by rw [hπS]; rfl
      rw [← hP]
      exact hvis
    exact hnv ((hw.visiblePath_iff ρ hq).mpr hv₀)

/-- **The FKS v2 deltas across Reorg-Forget-MutableBorrow** (`Env.FrozenKillStepsV2.of_v1`'s
    `hR` and `hO`), from the source's FKS v2: a revealable borrow is not below the new `⊥`
    (`Env.not_revealablePath_below_bot`) nor a strict ancestor of the forgotten borrow (visible),
    so it is the source's at the same path; an outer borrow is in another binding than the
    forgotten one (current frame). -/
theorem forget_fks2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ' : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {root₁ : Value} {x : String} {ℓ : LoanId} {β₀ : Lifetime} {a : Option Lifetime}
    {τ_p₀ τ_p : BC.Ty} {vN : Value} {τ_b : BC.Ty} {H : List Lifetime}
    (hfks2₀ : Env.FrozenKillStepsV2 D Δ Γ₀ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root₁))
    (hvis : root₁.VisibleAlong π.projs)
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hlt : π.pos < Ω.curFrame.bindings.length)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ H)
    (hprotH : ∀ a ∈ H, a ∈ Env.prot Γ' Ω')
    (hprot : Env.prot Γ₀ Ω ⊆ Env.prot Γ' Ω')
    (hfr : Γ₀.frozen ⊆ Γ'.frozen)
    (hch : ∀ a, ∀ η ∈ Env.chain Ω a, η ∈ Env.chain Ω' a)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω) (Env.hctx Γ' Ω')) :
    (∀ (π_b : Path) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p' : BC.Ty) (w : Value),
      EnvRead Ω' π_b (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) → ¬ Ω'.VisiblePath π_b →
      α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ' Ω' → ¬ Ω'.InsideFoldedHidingChain π_b α₀ →
      Ω'.RevealablePath π_b → HasType D Δ (Env.hctx Γ' Ω') ∅ w τ_p') ∧
    (∀ (π_b : Path) (ℓ' : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p' : BC.Ty) (w : Value),
      EnvRead Ω' π_b (.mutBorrow ℓ' α₀ (some α) τ_p_0 τ_p' w) ∧ ¬ Ω'.VisiblePath π_b ∧
      Ω'.OutsideCurFrame π_b ∧ α₀ ∉ Ω'.hidden.toFinset ∧ α ∉ Ω'.hidden.toFinset ∧
      (α ∉ Γ'.frozen ∨ α₀ ∉ Γ'.frozen) →
      HasType D Δ ((Env.hctx Γ' Ω').killOpt (some α)) ∅ w τ_p') := by
  have hbot := hw.read_written
  have hqd : ∀ {ρ : Path}, ¬ π.IsPrefix ρ → ∀ (e : PathElem) (S : PathElems),
      ρ ≠ π ++ (e :: S) := fun hd e S he => hd (by subst he; exact ⟨rfl, List.prefix_append _ _⟩)
  refine ⟨fun ρ ℓ' α₀' α' τ₀' τ' c hx hnv hsub hex hrev => ?_,
    fun ρ ℓ' α₀' α' τ₀' τ' c ⟨hx, hnv, hout, hnh, hnhα, hfz⟩ => ?_⟩
  · obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hsub
    have hsub₀ : α₀' ∈ Ω.hidden.toFinset \ Env.prot Γ₀ Ω := by
      rcases (hmemH α₀').mp (List.mem_toFinset.mp hh) with h' | h'
      · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h', fun hp => hnp (hprot hp)⟩
      · exact absurd (hprotH _ h') hnp
    rcases EnvWrite.read_cases hw hx with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ |
      ⟨S, hπS, hne, -, -, -⟩
    · have hq := hqd hd.1
      have h2 := (hfks2₀.1 ρ ℓ' α₀' α' τ₀' τ' c ⟨hr₀,
        fun hv => hnv ((hw.visiblePath_iff ρ hq).mpr hv), .inl hsub₀,
        fun hc => hex (Env.InsideFoldedHidingChain.transport (hch α₀')
          (fun b hb => (hw.insideFoldedHiding_iff ρ hq).mpr hb) hc)⟩).1
        (.inr (.inr ⟨(Finset.mem_sdiff.mp hsub₀).1, (EnvWrite.revealablePath_iff hw ρ hq).mp hrev⟩))
      exact h2.mono hle
    · cases S with
      | nil => cases Read.det hS (.base rfl rfl)
      | cons e S => exact absurd hrev (Env.not_revealablePath_below_bot hbot e S)
    · exfalso
      have hlen : ρ.projs.length < π.projs.length := by
        have h := congrArg (fun q : Path => q.projs.length) hπS
        simp only [Path.append_projs, List.length_append] at h
        cases S with
        | nil => exact absurd rfl hne
        | cons => simp only [List.length_cons] at h; omega
      have hq : ∀ (e : PathElem) (S' : PathElems), ρ ≠ π ++ (e :: S') := fun e S' he => by
        have h := congrArg (fun q : Path => q.projs.length) he
        simp only [Path.append_projs, List.length_append, List.length_cons] at h
        omega
      have hpos : ρ.pos = π.pos := by rw [hπS]; rfl
      have hv₀ : Ω.VisiblePath ρ := by
        refine ⟨x, root₁, by rw [hpos]; exact hget, Value.VisibleAlong.of_append (S := S) ?_⟩
        have hP : π.projs = ρ.projs ++ S := by rw [hπS]; rfl
        rw [← hP]
        exact hvis
      exact hnv ((hw.visiblePath_iff ρ hq).mpr hv₀)
  · have hout₀ : Ω.OutsideCurFrame ρ := by
      unfold Env.OutsideCurFrame at hout ⊢
      rw [hcur] at hout
      exact hout
    have hne : ρ.pos ≠ π.pos := by
      unfold Env.OutsideCurFrame at hout₀
      omega
    rcases EnvWrite.read_cases hw hx with ⟨hd, hr₀⟩ | ⟨S, rfl, -⟩ | ⟨S, hπS, -, -, -, -⟩
    · have hq := hqd hd.1
      have h := hfks2₀.2 ρ ℓ' α₀' α' τ₀' τ' c ⟨hr₀,
        fun hv => hnv ((hw.visiblePath_iff ρ hq).mpr hv), hout₀,
        fun hm => hnh (List.mem_toFinset.mpr ((hmemH _).mpr (.inl (List.mem_toFinset.mp hm)))),
        fun hm => hnhα (List.mem_toFinset.mpr ((hmemH _).mpr (.inl (List.mem_toFinset.mp hm)))),
        hfz.imp (fun h hf => h (hfr hf)) (fun h hf => h (hfr hf))⟩
      exact h.mono (hle.kill _)
    · exact absurd rfl hne
    · exact absurd (by rw [hπS]; rfl) hne

/-- **A BC mutable path crosses no pinned or cyclic mutable borrow**: every node read at a strict
    prefix of a `MutRead` path is a box, a mutable borrow, a loan, a virtual `⊥`, a tuple or an ADT
    (R-FMB-E2). -/
theorem MutRead.not_pinned_strictPrefix_fmbE2 {v x : Value} {P : PathElems} (h : MutRead v P x) :
    ∀ {P₁ : PathElems} {e : PathElem} {S : PathElems} {u : Value}, P = P₁ ++ e :: S →
      Read v P₁ u → ¬ u.PinnedOrCyclicNode := by
  induction h with
  | base hP _ =>
      intro P₁ e S u hPS
      subst hP
      simp at hPS
  | derefBox hv hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hQ hrc
  | derefMutBorrow hv hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hQ hrc
  | fakeMutLoan hv hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hQ hrc
  | resLoan hv hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hQ hrc
  | virtualBottom hv hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hQ hrc
  | fieldTuple hv hg hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hg] at hc
          cases hc
          exact ih hQ hrc
  | fieldAdt hv hg hP _ ih =>
      intro P₁ e S u hPS hr
      subst hv hP
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.PinnedOrCyclicNode]
      | cons e' P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hPS
          obtain ⟨rfl, hQ⟩ := hPS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hg] at hc
          cases hc
          exact ih hQ hrc

/-- **An unfolded path crosses no folded value** (R-FMB-E2): a node read at a strict prefix of an
    unfolded path is not a folded ADT value. -/
theorem Value.UnfoldedPath.not_folded_fmbE2 {Tau : String} {n : Nat} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    ∀ {v x : Value} {P T : PathElems} {e : PathElem}, Value.UnfoldedPath v (P ++ e :: T) →
      Read v (P ++ e :: T) x → Read v P (.adt Tau n false αs τs υs ηs ζ φ) → False := by
  intro v x P
  induction P generalizing v with
  | nil =>
      intro T e hu hr hf
      cases Read.det hf (.base rfl rfl)
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases hu with
      | nil h => simp at h
      | step hPi _ hcons _ =>
          simp only [List.nil_append, List.cons.injEq] at hPi
          obtain ⟨rfl, rfl⟩ := hPi
          cases e with
          | field f => exact absurd (hcons rfl rfl) (by simp)
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | cons e₀ P ih =>
      intro T e hu hr hf
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hfc⟩ := Read.cons_iff.mp hf
      rw [hc] at hc'
      cases hc'
      exact ih (hu.tail hc) hrc hfc

/-- A write strictly below a node keeps a pinned or cyclic mutable borrow node (R-FMB-E2). -/
theorem Write.pinned_target_inv_fmbE2 {old nv u : Value} {S : PathElems}
    (h : Write old S nv u) (hS : S ≠ []) (hu : u.PinnedOrCyclicNode) : old.PinnedOrCyclicNode := by
  cases h with
  | base hp _ => exact absurd hp hS
  | pinnedMutBorrow hv _ _ _ =>
      subst hv
      exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
  | cyclicMutBorrow hv _ _ _ =>
      subst hv
      exact .inr ⟨_, _, _, _, _, _, _, _, rfl⟩
  | _ => simp_all [Value.PinnedOrCyclicNode]

/-- Updating a binding of the current frame leaves the outer frames alone (a private copy of
    `Env.outFrames_update_of_lt`, `EndLifetimes/Core/KillStepsOuter.lean`, which this file does not
    import). -/
private theorem Env.outFrames_update_of_lt_cur :
    ∀ (Ω : Env) (i : Nat) (v : Value), i < Ω.curFrame.bindings.length →
      (Ω.update i v).outFrames = Ω.outFrames
  | ⟨[], _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.frame :: _, _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.binding b w :: rest, _⟩, 0, v, _ => rfl
  | ⟨.binding b w :: rest, U⟩, i + 1, v, h => by
      have hrest : i < (Env.mk rest U).curFrame.bindings.length := by
        simpa [Env.curFrame, Env.bindings] using h
      exact Env.outFrames_update_of_lt_cur ⟨rest, U⟩ i v hrest

/-! ### Initial lifetimes after Reorg-Forget-MutableBorrow (round m57, worker D)

The second residue of the former `Env.SimKitOpen.forgetMutBorrow`: after the forget step, no
initial lifetime BC sees in the current frame is in `H`. As for Reorg-Fold
(`Env.initLfts_avoid`), a visible node's initial lifetime in `H` is tied by its
well-formedness to a lifetime its BC view shows, except at a visible dead mutable borrow, which
policy P pins first (`Env.DeadVisiblePinned`). Unlike the fold, the forget step adds the anchor
pairs `(β, γ)`, `γ ∈ H`, so the target's hidden extension orders `β` below `γ`: the argument is
made in the *source*'s context, at the nodes the write leaves (or keeps as ancestors). -/

/-- Round m57 (worker D): the order facts of `Env.initLfts_avoid` in the hidden extension of an
    environment `Ω` itself: every `γ ∈ γ⃗`, live with no incoming non-reflexive constraints in `Γ'`,
    has only itself below it among live non-`H` lifetimes of `Env.hctx Γ' Ω`, only itself or a
    member of `H` above it, and `H` is upward-closed. -/
theorem Env.hctx_isolated_m57D {Γ' : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live)
    (hc : ∀ c ∈ Γ'.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ'.live) (hup : Env.UpWf Γ' Ω) :
    let H : Lifetime → Prop := fun y =>
      y ∈ Ω.hidden ∨
        ∃ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ' γs, BC.LftLe Γ' (some c.longer) (some y)
    (∀ γ ∈ γs, ∀ y ∈ (Env.hctx Γ' Ω).live, ¬ H y →
      BC.LftLe (Env.hctx Γ' Ω) (some y) (some γ) → y = γ) ∧
    (∀ γ ∈ γs, ∀ b, BC.LftLe (Env.hctx Γ' Ω) (some γ) b →
      b = some γ ∨ ∃ η, H η ∧ b = some η) ∧
    (∀ η, H η → ∀ b, BC.LftLe (Env.hctx Γ' Ω) (some η) b →
      ∃ η', H η' ∧ b = some η') := by
  obtain ⟨hleΓ, hgeΓ⟩ := BC.LftCtx.bounds_of_noIn hγl hc
  have hc_live : ∀ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ' γs, c.longer ∈ Γ'.live := by
    intro c hcu
    rcases Finset.mem_union.mp hcu with hΩ | hU
    · exact (hup.1 c hΩ).2
    · exact (Γ'.liveValid c (Finset.mem_filter.mp hU).1).2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ y hy hny h
    have hyΓ : y ∈ Γ'.live :=
      ((Env.hctx_live_mem_iff Γ' Ω y).mp hy).resolve_right (fun hyh => hny (.inl hyh))
    rcases Env.hctx_lftLe_reflect hX hup h y rfl hyΓ with ⟨z, hz, hzm⟩ | h'
    · cases hz
      exact absurd (hγl γ hγ) (hX γ hzm)
    · exact hleΓ γ hγ y hyΓ h'
  · intro γ hγ b h
    rcases Env.hctx_lftLe_reflect hX hup h γ rfl (hγl γ hγ) with ⟨y, hy, hym⟩ | h'
    · exact .inr ⟨y, .inl hym, hy⟩
    · rcases hgeΓ γ hγ b h' with hγb | ⟨y, hy, c, hcu, hcy⟩
      · exact .inl hγb
      · exact .inr ⟨y, .inr ⟨c, Finset.mem_union_right _ hcu, hcy⟩, hy⟩
  · rintro η (hη | ⟨c, hcu, hcy⟩) b h
    · rcases Env.hctx_lftLe_hidden hX hup h η rfl hη with ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
      · exact ⟨y, .inl hym, hy⟩
      · exact ⟨y, .inr ⟨c, Finset.mem_union_left _ hcu, hcy⟩, hy⟩
    · have hηl : η ∈ Γ'.live := hcy.live (hc_live c hcu)
      rcases Env.hctx_lftLe_reflect hX hup h η rfl hηl with ⟨y, hy, hym⟩ | h'
      · exact ⟨y, .inl hym, hy⟩
      · obtain ⟨y, hy, -⟩ := h'.live_right η rfl hηl
        rw [hy] at h'
        exact ⟨y, .inr ⟨c, hcu, .trans hcy h'⟩, hy⟩

/-- Round m57 (worker D): **`Value.ownInitLfts_avoid` at an ancestor of a write.** The node `N`
    is the node `N₀` with a descendant rewritten (`Write N₀ (e :: S) new N`), so it keeps `N₀`'s
    own lifetimes: the well-formedness and validity of `N₀` and the view of `N` (which shows
    those own lifetimes) exclude an own initial lifetime of `N` in `γ⃗`, unless `N` is a dead
    mutable borrow. -/
theorem Value.ownInitLfts_avoid_anc_m57D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx}
    {γs : List Lifetime} {H : Lifetime → Prop}
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live) (hHl : ∀ η, H η → η ∈ Γ'.live)
    (hle : ∀ γ ∈ γs, ∀ x ∈ Γ'.live, ¬ H x → BC.LftLe Γ' (some x) (some γ) → x = γ)
    (hge : ∀ γ ∈ γs, ∀ b, BC.LftLe Γ' (some γ) b → b = some γ ∨ ∃ η, H η ∧ b = some η)
    (hHup : ∀ η, H η → ∀ b, BC.LftLe Γ' (some η) b → ∃ η', H η' ∧ b = some η')
    {N₀ N new : Value} {e : PathElem} {S : PathElems} (hW : Write N₀ (e :: S) new N)
    {Α : BC.LftSet} {ad : Bool} (hwf : N₀.WellFormed D Δ Γ' Α ad)
    (hval : N₀.AllValidLifetimes Γ') (hview : ∀ b ∈ N.toBC.lifetimes, b ∉ γs ∧ ¬ H b)
    (hdead : ∀ ℓ α₀ τ_p_0 τ_p v, N = .mutBorrow ℓ α₀ none τ_p_0 τ_p v → α₀ ∉ γs)
    {a : Lifetime} (ha : a ∈ N.ownInitLfts) : a ∉ γs := by
  have hup : ∀ {γ b : Lifetime}, γ ∈ γs → BC.LftLe Γ' (some γ) (some b) →
      b ∉ γs ∧ ¬ H b → False := by
    intro γ b hγ h hb
    rcases hge γ hγ _ h with he | ⟨η, hη, he⟩
    · cases he
      exact hb.1 hγ
    · cases he
      exact hb.2 hη
  have hdeadc : ∀ {b : Lifetime}, BC.LftDead Γ' (some b) → b ∉ γs ∧ ¬ H b := fun hd =>
    ⟨fun h => BC.LftDead.not_live hd (hγl _ h), fun h => BC.LftDead.not_live hd (hHl _ h)⟩
  intro hγ
  cases hW with
  | base hP _ => cases hP
  | @derefMutBorrow v v_n out ℓ α₀ α τ_p_0 τ_p v_cur v'_cur projs Pi hv hP hout hinner =>
      subst hv hout
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      cases α with
      | none => exact hdead _ _ _ _ _ rfl hγ
      | some b =>
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := BC.LftValid_some.mp hval.2.1
          have hbv := hview b (by simp [Value.toBC, BC.Ty.lifetimes])
          have := hle _ hγ _ hb hbv.2 hlb
          subst this
          exact hbv.1 hγ
  | @virtualMutLoan v v_n out v_inner out' α₀ α τ_f τ_seq projs Pi hv hP hout hinner =>
      subst hv hout
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨-, hla, -⟩ := hwf
      exact hup hγ hla (hview α (by simp [Value.toBC, BC.Ty.lifetimes]))
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout hinner =>
      subst hv hout
      obtain ⟨-, hlβ, hlαβ, -, -, -, -, -, hvis, -⟩ := hwf
      have hβ : ∀ b, β = some b → b ∉ γs ∧ ¬ H b := by
        intro b hb
        subst hb
        cases res with
        | true => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
        | false =>
            cases vis with
            | true => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
            | false => exact hdeadc (hvis rfl)
      have hβ₀H : ¬ H β₀ := fun h => by
        obtain ⟨η, hη, he⟩ := hHup _ h _ hlβ
        exact (hβ η he).2 hη
      have hβ₀γ : β₀ ∉ γs := fun h => by
        rcases hge _ h _ hlβ with he | ⟨η, hη, he⟩
        · exact (hβ β₀ he).1 h
        · exact (hβ η he).2 hη
      simp only [Value.ownInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rcases hge _ hγ _ hlαβ with he | ⟨η, hη, he⟩
        · cases he
          exact hβ₀γ hγ
        · cases he
          exact hβ₀H hη
      · exact hβ₀γ hγ
  | @cyclicResLoan v v_n out v_c v'_c vis ℓ Α_c β₀ β τ_f τs projs Pi hv hP hout hinner =>
      subst hv hout
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hlb, hvis, -⟩ := hwf
      cases vis with
      | true => exact hup hγ hlb (hview β (by simp [Value.toBC, BC.Ty.lifetimes]))
      | false => exact hup hγ hlb (hdeadc (hvis rfl))
  | var _ _ hout _ | derefBox _ _ hout _ | cyclicMutBorrow _ _ hout _
  | pinnedMutBorrow _ _ hout _ | fakeMutLoan _ _ hout _ | bot _ _ hout _
  | deadMutBorrow _ _ hout _ | deadShrBorrow _ _ hout _ | shrLoan _ _ hout _
  | activatedResBorrow _ _ hout _ | activatedResLoan _ _ hout _ | fieldTuple _ _ _ hout _
  | fieldAdt _ _ _ hout _ | fieldVariants _ _ _ hout _ | ifThenElse _ _ hout _ =>
      subst hout
      simp [Value.ownInitLfts] at ha

/-- Round m57 (worker D): **no current-frame initial lifetime in `γ⃗` after a write of an opaque
    node** (the bottom Reorg-Forget-MutableBorrow writes). In the source `Ω`, well formed in `Γ'`
    where every `γ ∈ γ⃗` is live and only reflexively constrained and the hidden lifetimes are
    unknown to `Γ'`, a write at `π` of a value `nv` with no visible child and no own initial
    lifetime gives `Ω'`; if the current-frame BC views of `Ω'` avoid `γ⃗` and the hidden lifetimes
    of `Ω`, and the visible dead mutable borrows of the current frame of `Ω'` are pinned, no
    current-frame initial lifetime of `Ω'` is in `γ⃗`. The well-formedness is read in the source
    (the nodes the write leaves, and the ancestors it rewrites below themselves), so no anchor
    pair the step adds enters the argument. -/
theorem Env.initLfts_avoid_write_m57D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {nv : Value} {γs : List Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ' Ω)
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live)
    (hc : ∀ c ∈ Γ'.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ'.live) (hup : Env.UpWf Γ' Ω)
    (hw : EnvWrite Ω π nv Ω') (hnv : ∀ e, nv.visibleChildAt e = none)
    (hnvI : nv.ownInitLfts = ∅)
    (hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs ∧ a ∉ Ω.hidden)
    (hviews_up : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ b ∈ w.toBC.lifetimes, ∀ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ' γs,
        ¬ BC.LftLe Γ' (some c.longer) (some b))
    (hdvp : Env.DeadVisiblePinned γs Ω') :
    ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings → ∀ a ∈ w.initLfts, a ∉ γs := by
  intro x w hm a ha
  let H : Lifetime → Prop := fun y =>
    y ∈ Ω.hidden ∨
      ∃ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ' γs, BC.LftLe Γ' (some c.longer) (some y)
  have hc_live : ∀ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ' γs, c.longer ∈ Γ'.live := by
    intro c hcu
    rcases Finset.mem_union.mp hcu with hΩ | hU
    · exact (hup.1 c hΩ).2
    · exact (Γ'.liveValid c (Finset.mem_filter.mp hU).1).2
  obtain ⟨hle', hge, hHup⟩ := Env.hctx_isolated_m57D hγl hc hX hup
  have hγl' : ∀ γ ∈ γs, γ ∈ (Env.hctx Γ' Ω).live :=
    fun γ hγ => (Env.hctx_live_mem_iff Γ' Ω γ).mpr (.inl (hγl γ hγ))
  have hHl : ∀ η, H η → η ∈ (Env.hctx Γ' Ω).live := by
    rintro η (hη | ⟨c, hcu, hcy⟩)
    · exact (Env.hctx_live_mem_iff Γ' Ω η).mpr (.inr hη)
    · exact (Env.hctx_live_mem_iff Γ' Ω η).mpr (.inl (hcy.live (hc_live c hcu)))
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hget' : Ω'.bindings[i]? = some (BC.Binder.named x, w) := by
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      hget]
  have hlook : Ω'.lookup i = some w := by simp [Env.lookup, hget']
  obtain ⟨P, N, hr, hvis, hN⟩ := Value.mem_initLfts_visible w ha
  have hrd : EnvRead Ω' ⟨i, P⟩ N := .base hlook hr
  have hvp : Ω'.VisiblePath ⟨i, P⟩ := ⟨x, w, hget', hvis⟩
  have hview : ∀ b ∈ N.toBC.lifetimes, b ∉ γs ∧ ¬ H b := fun b hb =>
    let hbw := Read.toBC_lifetimes_subset hr hvis hb
    ⟨(hviews x w hm b hbw).1, fun hHb => by
      rcases hHb with hbh | ⟨c, hcu, hcb⟩
      · exact (hviews x w hm b hbw).2 hbh
      · exact hviews_up x w hm b hbw c hcu hcb⟩
  have hdead : ∀ ℓ α₀ τ_p_0 τ_p v, N = .mutBorrow ℓ α₀ none τ_p_0 τ_p v → α₀ ∉ γs := by
    intro ℓ α₀ τ_p_0 τ_p v he
    subst he
    exact hdvp _ ℓ α₀ τ_p_0 τ_p v hrd hvp (by
      unfold Env.OutsideCurFrame
      simpa using hi)
  rcases EnvWrite.read_cases hw hrd with ⟨-, hr₀⟩ | ⟨S, hq, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · obtain ⟨Α', hNwf⟩ := hwf.wellFormed_of_envRead_hctx hr₀
    exact Value.ownInitLfts_avoid_pred hγl' hHl hle' hge hHup hNwf
      (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_read hr₀)) hview hdead hN
  · cases S with
    | nil =>
        have he := Read.det hS (.base rfl rfl)
        subst he
        rw [hnvI] at hN
        exact absurd hN (Finset.notMem_empty a)
    | cons e S' =>
        have hvp' : Ω'.VisiblePath (π ++ e :: S') := hq ▸ hvp
        obtain ⟨c, hc', -⟩ := Value.visibleAlong_cons.mp ((hw.visiblePath_append (e :: S')).mp hvp').2
        rw [hnv e] at hc'
        cases hc'
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S' =>
        obtain ⟨Α', hwf₀⟩ := hwf.wellFormed_of_envRead_hctx hold
        exact Value.ownInitLfts_avoid_anc_m57D hγl' hHl hle' hge hHup hW hwf₀
          (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_read hold)) hview hdead hN

/-- Round m418B (`reports/bc3-wB-m418.md`): **every reserved borrow after Reorg-Forget-MB's write
    is one of the source**, with the same initial lifetimes, read at the same path below the
    borrow (the fold sequence keeps every non-constructor node, `ForgetSteps.read_iff`). -/
theorem EnvWrite.forget_rbBack_m418B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {β : Lifetime} {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {β₀ : Lifetime} {β' : Option Lifetime}
    {τ_p₀ τ_p₁ τ_p₂ τ_p₃ τb : BC.Ty} {v₀ vN : Value} {n : Nat} {Pis : List PathElems}
    {γss : List (List Lifetime)} {vs us us' : List Value}
    (hseq : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    (hold : EnvRead Ω π (.mutBorrow ℓ β₀ β' τ_p₀ τ_p₁ v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ β' τ_p₂ τ_p₃ vN)) τb) Ω')
    (π' : Path) (res' : Bool) (ℓ' : LoanId) (a₀ α' : Lifetime) (τ_p' : BC.Ty)
    (τs' : List BC.Ty) (b₀ : Lifetime) (β'' : Option Lifetime) (g' f' : BC.Ty)
    (hr : EnvRead Ω' π' (.resBorrow res' ℓ' a₀ α' τ_p' τs' b₀ β'' g' f')) :
    ∃ (q : Path) (res : Bool) (ℓ₁ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β₁ : Option Lifetime) (g f : BC.Ty),
      EnvRead Ω q (.resBorrow res ℓ₁ a₀ α τ_p τs b₀ β₁ g f) := by
  rcases EnvWrite.read_cases hw hr with ⟨-, h⟩ | ⟨S, -, hR⟩ | ⟨S, -, hne, o, -, hW⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, h⟩
  · cases S with
    | nil => cases Read.det hR (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hR
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil => cases Read.det hcS (.base rfl rfl)
            | cons e' S' =>
                obtain ⟨c', hc', hcS'⟩ := Read.cons_iff.mp hcS
                cases e' with
                | deref =>
                    simp only [Value.childAt, Option.some.injEq] at hc'
                    subst hc'
                    have h₀ := (hseq.read_iff (x := .resBorrow res' ℓ' a₀ α' τ_p' τs' b₀ β'' g' f')
                      trivial).mp hcS'
                    exact ⟨_, _, _, _, _, _, _, _, _,
                      hold.append ((Read.cons_iff (e := .deref)).mpr ⟨v₀, rfl, h₀⟩)⟩
                | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  · cases hW with
    | base hp _ => exact absurd hp hne
    | _ => simp_all

/-- **BC Reorg-Forget-MutableBorrow hiding `H ≠ ∅`, from `Γ₀ = hideBase(Γ, H)`** (lemma 14), in
    the namespace `η`: LLBCα Reorg-Forget-MutableBorrow reaches `kill(Γ, H)` and keeps `sim_inv`;
    its result is a BC Reorg-Subtype (of the new bottom's annotation, Subtype-Bot) away from BC's
    result pulled back to the LLBCα namespace. It also exports its write: the forgotten borrow is
    replaced by a bottom at a place `π` of the current frame (so the outer frames are kept), with
    no `var` on its path and keeping the frozenness of the variable payloads (for any reference
    context), the hidden lifetimes grow by `H` and the anchor pairs are kept. The visible dead
    mutable borrows of the current frame with an initial lifetime in `H` are pinned first
    (`hdvp`, policy P's pins, `fold_hide_pins`; round m57), as for Reorg-Fold. -/
private theorem forget_envRead_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {π : Path} {v : Value} : EnvRead (Ω.withUp U') π v ↔ EnvRead Ω π v :=
  ⟨fun h => by cases h with | base hl hrd => exact .base hl hrd,
   fun h => by cases h with | base hl hrd => exact .base hl hrd⟩

private theorem forget_insideFoldedHidingChain_withUp_iff {Ω : Env}
    {U' : Finset BC.LftConstraint} {π : Path} {a : Lifetime} :
    (Ω.withUp U').InsideFoldedHidingChain π a ↔ Ω.InsideFoldedHidingChain π a := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, hrf, hm⟩
    exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, forget_envRead_withUp_iff.mp hrf, hm⟩
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, hrf, hm⟩
    exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, forget_envRead_withUp_iff.mpr hrf, hm⟩

private theorem forget_insideFoldedNotHiding_withUp_iff {Ω : Env}
    {U' : Finset BC.LftConstraint} {π : Path} {a : Lifetime} :
    (Ω.withUp U').InsideFoldedNotHiding π a ↔ Ω.InsideFoldedNotHiding π a := by
  constructor
  · rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv, hrf, hna, hk, hvs⟩
    exact ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv,
      forget_envRead_withUp_iff.mp hrf, hna, hk, hvs⟩
  · rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv, hrf, hna, hk, hvs⟩
    exact ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv,
      forget_envRead_withUp_iff.mpr hrf, hna, hk, hvs⟩

private theorem forget_borrowDep_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {a b : LoanId} {k : Nat} : BorrowDep (Ω.withUp U') a b k → BorrowDep Ω a b k := by
  intro h
  induction h with
  | single hd =>
      cases hd with
      | borrow hr hb hread hmb hn =>
          exact .single (.borrow (forget_envRead_withUp_iff.mp hr) hb hread hmb hn)
      | loan hr hb hread hml hn =>
          exact .single (.loan (forget_envRead_withUp_iff.mp hr) hb hread hml hn)
  | trans hn _ _ ih₁ ih₂ => exact .trans hn ih₁ ih₂

private theorem forget_wf_withUp_of_hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {U' : Finset BC.LftConstraint}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hctx : Env.hctx Γ (Ω.withUp U') = Env.hctx Γ Ω) :
    Env.WellFormedAndLive D Δ Γ (Ω.withUp U') where
  declsWf := hwf.declsWf
  tyVarsWf := hwf.tyVarsWf
  bindingsWf := fun q hq => by rw [hctx]; exact hwf.bindingsWf q hq
  mlToMbH := fun hx => by
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel⟩ := hwf.mlToMbH (forget_envRead_withUp_iff.mp hx)
    refine ⟨π_b, b₀, b, p₀, p, c, ?_, by rw [hctx]; exact hrel⟩
    rcases hb with hb | ⟨τ_c, hb⟩
    · exact .inl (forget_envRead_withUp_iff.mpr hb)
    · exact .inr ⟨τ_c, forget_envRead_withUp_iff.mpr hb⟩
  mbToMlH := fun hx => by
    obtain ⟨π_l, vis, b₀, b, f, fs, hl, hrel⟩ := hwf.mbToMlH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, b₀, b, f, fs, forget_envRead_withUp_iff.mpr hl, by rw [hctx]; exact hrel⟩
  cmlToCmbH := fun hx => by
    obtain ⟨π_b, b, p₀, p, c₀, c, v, hb, hty⟩ := hwf.cmlToCmbH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_b, b, p₀, p, c₀, c, v, forget_envRead_withUp_iff.mpr hb, by rw [hctx]; exact hty⟩
  cmbToCmlH := fun hx => by
    obtain ⟨π_l, vis, a, f, fs, hl, hty⟩ := hwf.cmbToCmlH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, a, f, fs, forget_envRead_withUp_iff.mpr hl, by rw [hctx]; exact hty⟩
  rlToRbH := fun hx => by
    obtain ⟨π_b, res', a', b', p', f₀', f', fs', hb, hp, hf⟩ :=
      hwf.rlToRbH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_b, res', a', b', p', f₀', f', fs', forget_envRead_withUp_iff.mpr hb,
      by rw [hctx]; exact hp, by rw [hctx]; exact hf⟩
  rbToRlH := fun hx => by
    obtain ⟨π_l, res', vis, a', b', p', f', fs', c, hl, hp, hf⟩ :=
      hwf.rbToRlH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_l, res', vis, a', b', p', f', fs', c, forget_envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hp, by rw [hctx]; exact hf⟩
  crlToCrbH := fun hx => by
    obtain ⟨π_b, b', f₀', f', p, fs', hb, hty, hf⟩ :=
      hwf.crlToCrbH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_b, b', f₀', f', p, fs', forget_envRead_withUp_iff.mpr hb,
      by rw [hctx]; exact hty, by rw [hctx]; exact hf⟩
  crbToCrlH := fun hx => by
    obtain ⟨π_l, vis, b', f', fs', c, hl, hty, hf⟩ :=
      hwf.crbToCrlH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, b', f', fs', c, forget_envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hty, by rw [hctx]; exact hf⟩
  loanUnique := fun hx hx' hi hi' =>
    hwf.loanUnique (forget_envRead_withUp_iff.mp hx) (forget_envRead_withUp_iff.mp hx') hi hi'
  borrowUnique := fun hx hx' hi hi' =>
    hwf.borrowUnique (forget_envRead_withUp_iff.mp hx) (forget_envRead_withUp_iff.mp hx') hi hi'
  sbToSlH := fun hx => by
    obtain ⟨π_l, vis, β, v_l, hl, hle, hsub⟩ := hwf.sbToSlH (forget_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, β, v_l, forget_envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hle, by rw [hctx]; exact hsub⟩
  symbolicAgreement := fun hx hx' =>
    hwf.symbolicAgreement (forget_envRead_withUp_iff.mp hx) (forget_envRead_withUp_iff.mp hx')
  symbolicConditionalAgreement := fun hx hx' =>
    hwf.symbolicConditionalAgreement (forget_envRead_withUp_iff.mp hx)
      (forget_envRead_withUp_iff.mp hx')
  conditionalAgreement := fun hx hx' =>
    hwf.conditionalAgreement (forget_envRead_withUp_iff.mp hx) (forget_envRead_withUp_iff.mp hx')
  allLive := fun q hq => by rw [hctx]; exact hwf.allLive q hq

theorem reorganization_forget_hide_core_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env} {p : BC.Place} {π_r : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Ty}
    {n : Nat} {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Ty}
    (η : Equiv.Perm SymbolicId) (hh : HideCtx Γ γss.flatten)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γss.flatten) [] Ω)
    (hdvp : Env.DeadVisiblePinned γss.flatten Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut (.mutBorrow (some β) τ_p τ_c) π_r)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n) (h0 : τs[0] = τ_c)
    (hsteps : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath τs[k] Pis[k] ∧
      BC.Ty.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ.toBC (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hfolds : ∀ k (hk : k < υs'.length), υs'[k].ValidLifetimes Γ)
    (hnd : γss.flatten.Nodup) (hβ : β ∉ γss.flatten.toFinset)
    (hkill : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅ τs[n] τ_p)
    (hforg : BC.Forgettable D Δ.toBC (Γ.extendConstraints (γss.flatten.toFinset.image
      (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) π_r (.bot (.mutBorrow (some β) τ_p τ_c)) Ω_r')
    (hvalid : BC.Env.ValidLifetimes (Γ.kill γss.flatten.toFinset) Ω_r')
    (hupγ : ∀ c ∈ Ω.upConstraints, c.longer ∉ γss.flatten.toFinset)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γss.flatten, ∀ α,
      BC.LftLe (hideBase Γ γss.flatten) (some c.longer) (some α) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → α ∉ v.toBC.lifetimes) :
    let U := HideCtx.upOut Γ γss.flatten
    let Γ_f := (Γ.kill γss.flatten.toFinset).extendConstraints
      (U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint)))
    ∃ Ω_f, Reorg D Δ (hideBase Γ γss.flatten) Ω Γ_f Ω_f ∧
      Env.SimInvariant D Δ Γ_f [] Ω_f ∧
      BC.Env.Subtype D Δ.toBC Γ_f Ω_f.toBC (Ω_r'.substSymbolicIds η.symm) ∧
      (∃ (π : Path) (v : Value) (Ω_w : Env),
        Ω_f = Ω_w.withUp (Ω.upConstraints ∪ U) ∧ EnvWrite Ω π v Ω_w ∧
        π.pos < Ω.curFrame.bindings.length ∧ PathElem.var ∉ π.projs ∧
        ∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ Ω → Env.VarPayloadsFrozen Γ₀ Ω_f) ∧
      Ω_f.outFrames = Ω.outFrames ∧ (∀ q ∈ Ω.anchors, q ∈ Ω_f.anchors) ∧
      (∀ a, a ∈ Ω_f.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γss.flatten) ∧
      (∀ q ∈ Ω_f.anchors, q ∈ Ω.anchors ∨ (q.1 = β ∧ q.2 ∈ γss.flatten)) ∧
      Ω_f.upConstraints = Ω.upConstraints ∪ U := by
  intro U Γ_f
  obtain ⟨π, ℓ, β₀, τ_p₀, τ_p', v₀, n', Pis', γss', vs, us, us', vN, Ω', hpl, hm, hu, hn, hseq,
    hfl, hsubN, hw, hsub, hlftB, hhdr, hforgv, hmbBC⟩ :=
    forget_transfer η hh hinv hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hsteps hkill hforg hwrite
  obtain ⟨hlenPi', hlenγ', hlenv', hlenu', hlenu'', h0', hN', hsteps', hne'⟩ := hseq.indexed
  have h₀ := hh.base_hide
  have hH : γss.flatten.toFinset = γss'.flatten.toFinset := by rw [hfl]
  have hwN : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vs[n']))
      (.mutBorrow (some β) τ_p' v₀.toBC)) Ω' := by
    rw [hN']
    exact hw
  let Ω_f := Ω'.withUp (Ω.upConstraints ∪ U)
  let Ω_u := Ω.withUp (Ω.upConstraints ∪ U)
  have hreorg : Reorg D Δ (hideBase Γ γss.flatten) Ω Γ_f Ω_f :=
    .single (.forgetMutBorrow hpl hlenPi' hlenγ' hH hlenv' hlenu' hlenu'' h0' hsteps' hne'
      (hfl ▸ hnd) h₀.live h₀.notFrozen hβ h₀.noIn hupγ hwN hh.upOut_base.symm rfl
      (by simp only [Γ_f, U, hh.base_kill]))
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γss.flatten) Ω :=
    hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.hiddenWf
  have hup₀ : Env.UpWf (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.upWf
  -- `β` is live in `Γ₀`, hence not hidden
  have hβlive : β ∈ (hideBase Γ γss.flatten).live := by
    obtain ⟨i_r, Pi⟩ := π_r
    have hacc₀ : BC.Env.PlaceProj (hideBase Γ γss.flatten) (Ω.toBCWithSymbolicIds η) p .mut
        (.mutBorrow (some β) τ_p τ_c) ⟨i_r, Pi⟩ :=
      bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm)
        (fun _ _ hab => (BC.Ctx.Le.of_lftCtxLe hh.le_base hh.base_le).lftLe hab) hacc
    have hv := BC.Ty.ValidLifetimes_mutBorrow.mp
      (access_toBCWithSymbolicIds_valid η hwf hhw hacc₀)
    have h := (BC.LftValidV_ofOpt (a := some β)).mp hv.1
    exact BC.LftValid_some.mp h
  have hβh : β ∉ Ω.hidden := by
    intro hb
    have hm : β ∈ Ω.hidden.toFinset ∩ (hideBase Γ γss.flatten).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, BC.LftCtx.live_sub_lifetimes _ β hβlive⟩
    rw [hhw.2.1] at hm
    exact Finset.notMem_empty β hm
  -- `Γ_f` keeps the live and frozen lifetimes of `kill(Γ, H)` and only adds the shortcut constraints
  have hβK : β ∈ (Γ.kill γss.flatten.toFinset).live :=
    hh.mem_kill_live.mpr ⟨hh.base_live.mp hβlive, fun h => hβ (List.mem_toFinset.mpr h)⟩
  have hCl : ∀ c ∈ U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint)),
      c.shorter ∈ (Γ.kill γss.flatten.toFinset).live ∧
      c.longer ∈ (Γ.kill γss.flatten.toFinset).live := by
    intro c hc
    obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨hβK, (hh.upOut_valid d hdU).2⟩
  have hΓf_live : Γ_f.live = (Γ.kill γss.flatten.toFinset).live :=
    BC.LftCtx.extendConstraints_live hCl
  have hΓf_frz : Γ_f.frozen = (Γ.kill γss.flatten.toFinset).frozen := by
    unfold Γ_f BC.LftCtx.extendConstraints
    rw [BC.LftCtx.extend_eq_killSet]
    have hpre : ((Γ.kill γss.flatten.toFinset).extendPre []
        ((U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint))).toList.map
          fun c => ⟨some c.shorter, some c.longer⟩)).live = (Γ.kill γss.flatten.toFinset).live := by
      ext x; simp [BC.LftCtx.mem_extendPre_live]
    have hk : (Γ.kill γss.flatten.toFinset).extendKilled []
        ((U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint))).toList.map
          fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
      obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp hc'
      exact BC.LftDead.not_live hd (by
        change d.longer ∈ _
        rw [hpre]
        exact (hCl d (Finset.mem_toList.mp hdC)).2)
    rw [hk, BC.LftCtx.killSet_empty]
    rfl
  have hΓf_subC : (Γ.kill γss.flatten.toFinset).constraints ⊆ Γ_f.constraints :=
    fun d hd => (BC.LftCtx.mem_extendConstraints hCl).mpr (.inl hd)
  have hK_le_Γf : BC.Ctx.Le (Γ.kill γss.flatten.toFinset) Γ_f :=
    ⟨fun c hc => .assum (hΓf_subC hc),
      fun x hx => .dead rfl fun hl => hx (by change x ∈ _; rwa [← hΓf_live])⟩
  have hX_Γ : ∀ a ∈ Ω.hidden, a ∉ Γ.live := fun a ha hl =>
    hhw.not_live a ha (hh.base_live.mpr hl)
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
  have haa : Env.AnchorsAcyclic Ω_f := by
    refine (show Env.AnchorsAcyclic Ω from hinv.anchorsAcyclic.real).addSource (β := β)
      (fun q hq => ((hmemA q).mp hq).imp_right fun h => h.1) fun q hq he => ?_
    have hq2 := Env.mem_hidden_of_mem_anchors (show (q.1, q.2) ∈ Ω'.anchors from hq)
    rw [he] at hq2
    rcases (hmemH β).mp hq2 with h | h
    · exact hβh h
    · exact hβ (List.mem_toFinset.mpr h)
  -- `Env.hctx (hideBase Γ H) Ω_u = Env.hctx (hideBase Γ H) Ω` (outgoing `U` start in `H`, not `Ω.hidden`)
  have hctx_u : Env.hctx (hideBase Γ γss.flatten) Ω_u = Env.hctx (hideBase Γ γss.flatten) Ω := by
    apply BC.LftCtx.ext
    · rfl
    · rfl
    · ext c
      rw [Env.mem_hctx_constraints, Env.mem_hctx_constraints]
      constructor
      · rintro (hc | hc | ⟨hcu, hsh, hlg, hnh⟩)
        · exact .inl hc
        · exact .inr (.inl hc)
        · rcases Finset.mem_union.mp hcu with hΩ | hU
          · exact .inr (.inr ⟨hΩ, hsh, hlg, hnh⟩)
          · exact absurd (hh.live (Finset.mem_filter.mp hU).2.1) (hX_Γ _ hsh)
      · rintro (hc | hc | ⟨hcu, hsh, hlg, hnh⟩)
        · exact .inl hc
        · exact .inr (.inl hc)
        · exact .inr (.inr ⟨Finset.mem_union_left _ hcu, hsh, hlg, hnh⟩)
  -- `Γ₀^Ω ≤ Γ_f^Ω_f`: `H` stays live as hidden, anchor pairs and upward constraints are kept,
  -- and `Γ_f` only adds shortcut constraints on top of `kill(Γ, H)`
  have hle₀ : BC.Ctx.Le (Env.hctx (hideBase Γ γss.flatten) Ω) (Env.hctx Γ_f Ω_f) := by
    have h1 := Env.hctx_fold_le (Ω' := Ω_f) hh hX_Γ hmemH (fun q hq => (hmemA q).mpr (.inl hq))
      Finset.subset_union_left Finset.subset_union_right
      (fun c hc hm => hupγ c hc (List.mem_toFinset.mpr hm))
    have h2 : BC.Ctx.Le (Env.hctx (Γ.kill γss.flatten.toFinset) Ω_f) (Env.hctx Γ_f Ω_f) := by
      refine ⟨fun c hc => .assum ?_, fun x hx => .dead rfl fun hl => hx ?_⟩
      · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hpa, hs⟩ | ⟨hcu, hsh, hlg, hnh⟩
        · exact Env.mem_hctx_constraints.mpr (.inl (hΓf_subC hc))
        · exact Env.mem_hctx_constraints.mpr (.inr (.inl ⟨hpa, hs.imp_left (hΓf_live ▸ ·)⟩))
        · exact Env.mem_hctx_constraints.mpr (.inr (.inr ⟨hcu, hsh, hΓf_live ▸ hlg, hnh⟩))
      · change x ∈ (Env.hctx (Γ.kill γss.flatten.toFinset) Ω_f).live
        rw [Env.hctx_live_mem_iff] at hl ⊢
        rwa [hΓf_live] at hl
    exact h1.trans h2
  have hle₀_u : BC.Ctx.Le (Env.hctx (hideBase Γ γss.flatten) Ω_u) (Env.hctx Γ_f Ω_f) :=
    hctx_u.symm ▸ hle₀
  -- lemma 15: `anchors_contained` of the new bottom (its anchor `β ≤ β₀` is dead in `kill(β₀)`)
  have hac' : Env.AnchorsContained Γ_f Ω_f := by
    have hac : Env.AnchorsContained (hideBase Γ γss.flatten) Ω :=
      hcons Ω ▸ hinv.anchorsContained
    obtain ⟨root, hlook, -⟩ : ∃ root, Ω.lookup π.pos = some root ∧
        Read root π.projs (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) := by
      cases hold with
      | base hl hrd => exact ⟨_, hl, hrd⟩
    obtain ⟨b₀, hmem₀⟩ := Env.mem_bindings_of_lookup hlook
    have hmbwf := (hwf.bindingsWf (b₀, root) hmem₀).mutRead (hm root hlook)
    have hβd : BC.LftDead ((Env.hctx (hideBase Γ γss.flatten) Ω).killOpt (some β₀)) (some β) :=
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
  -- the written root
  have hcc : Ω.ClosedCycles := hcons Ω ▸ hinv.closedCycles
  have hpos := hpl.findVarPos_of_closed hcc
  obtain ⟨root₀, hl, hrd⟩ : ∃ root, Ω.lookup π.pos = some root ∧
      Read root π.projs (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) := by
    cases hold with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, root₁⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change root₁ = root₀ at he
  subst he
  have hb : b = .named p.var := Env.binder_of_findVarPos hpos hget
  subst hb
  obtain ⟨root', hwr, hΩ'⟩ : ∃ root', Write root₁ π.projs
      (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN)) (.mutBorrow (some β) τ_p' v₀.toBC))
        root' ∧ Ω' = Ω.update π.pos root' := by
    cases hw with
    | base hl' hwr hΩ' =>
        rw [hl] at hl'
        cases hl'
        exact ⟨_, hwr, hΩ'⟩
  have hw_f : EnvWrite Ω_u π
      (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN)) (.mutBorrow (some β) τ_p' v₀.toBC))
      Ω_f := .base (show Ω_u.lookup π.pos = some root₁ from hl) hwr (by
        change Ω'.withUp _ = (Ω.withUp _).update π.pos root'
        rw [hΩ']
        cases Ω
        rfl)
  have hmr := hm root₁ hl
  have hlt : π.pos < Ω.curFrame.bindings.length := Env.lt_curFrame_length_of_findVarPos hpos
  have hbind : Ω'.bindings = Ω.bindings.set π.pos (.named p.var, root') := by
    rw [hΩ']
    exact Env.bindings_update Ω π.pos root' hget
  have hmemb {b : BC.Binder} {w : Value} (h : (b, w) ∈ Ω'.bindings) :
      (b, w) ∈ Ω.bindings ∨ (b = .named p.var ∧ w = root') := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hfrK : (hideBase Γ γss.flatten).frozen ⊆ Γ_f.frozen := by
    rw [hΓf_frz, hh.kill_frozen, hh.base_frozen]
  -- the lifetimes `H` are live in `Γ₀`, hence not hidden in `Ω`
  have hHnh : ∀ a ∈ γss.flatten, a ∉ Ω.hidden := by
    intro a ha hah
    have hm' : a ∈ Ω.hidden.toFinset ∩ (hideBase Γ γss.flatten).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, BC.LftCtx.live_sub_lifetimes _ a
        (h₀.live (List.mem_toFinset.mpr ha))⟩
    rw [hhw.2.1] at hm'
    exact Finset.notMem_empty a hm'
  -- lemma 13: protection only grows, and covers `H`
  have hprot : Env.prot (hideBase Γ γss.flatten) Ω ∪ γss.flatten.toFinset ⊆
      Env.prot Γ_f Ω_f := by
    refine Env.prot_forget_superset (fun x hx hxH => ?_) ?_ (fun q hq => (hmemA q).mpr (.inl hq))
      fun h hH => (hmemA _).mpr (.inr ⟨rfl, List.mem_toFinset.mp hH⟩)
    · rw [hΓf_live]
      exact hh.mem_kill_live.mpr ⟨hh.base_live.mp hx, fun h => hxH (List.mem_toFinset.mpr h)⟩
    · rw [hΓf_live]
      exact hβK
  have horc : Env.OuterRevealedCovered D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    exact Env.OuterRevealedCovered.of_outFrames (Ω := Ω) (hcons Ω ▸ hinv.outerRevealedCovered)
      (fun q hq => by
        change q ∈ Ω'.outFrames.bindings at hq
        rwa [hΩ', Env.outFrames_bindings_update_of_lt Ω π.pos root' hlt] at hq)
      hfrK (fun a ha => .inl ((hmemH a).mpr (.inl ha))) hle₀
  have hvf' : Env.VarPayloadsFrozen Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hvf : Env.VarPayloadsFrozen (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.varFrozen
    refine (hvf.write hw hmr.var_not_mem fun w hw' => hvf.read hold w ?_).mono hfrK
    simpa [Call.varPayloads, hseq.varPayloads] using hw'
  have hpinK : Env.HiddenPinned Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hpin₀ : Ω.HiddenPinned (hideBase Γ γss.flatten) := hcons Ω ▸ hinv.hiddenPinned
    intro x w hm' a ha
    obtain ⟨haH, haI⟩ := Finset.mem_inter.mp ha
    rcases (hmemH a).mp (List.mem_toFinset.mp haH) with hah | haγ
    · obtain ⟨w₀, hm₀, haI₀⟩ : ∃ w₀, (BC.Binder.named x, w₀) ∈ Ω.bindings ∧ a ∈ w₀.initLfts := by
        rcases hmemb hm' with hm' | ⟨hx, rfl⟩
        · exact ⟨w, hm', haI⟩
        · injection hx with hx
          subst hx
          refine ⟨root₁, List.mem_of_getElem? hget, ?_⟩
          have h := hwr.initLfts_subset_new haI
          simpa [Value.initLfts] using h
      exact hprot (Finset.mem_union_left _
        (hpin₀ x w₀ hm₀ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, haI₀⟩)))
    · exact hprot (Finset.mem_union_right _ (List.mem_toFinset.mpr haγ))
  have hhidΓ₀ : ∀ a ∈ Ω.hidden, a ∉ (hideBase Γ γss.flatten).live := by
    intro a ha hl'
    have : a ∈ Ω.hidden.toFinset ∩ (hideBase Γ γss.flatten).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, BC.LftCtx.live_sub_lifetimes _ a hl'⟩
    rw [hhw.2.1] at this
    simp at this
  have hKΓ₀ : ∀ a, a ∈ Γ_f.live → a ∈ (hideBase Γ γss.flatten).live :=
    fun a ha => hh.base_live.mpr (hh.mem_kill_live.mp (hΓf_live ▸ ha)).1
  have hframe {x : String} {w : Value} (h : (BC.Binder.named x, w) ∈ Ω'.bindings) :
      (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings ∨
        (BC.Binder.named x, w) ∈ Ω.outFrames.bindings := by
    rw [Env.bindings_eq_curFrame_append, List.mem_append] at h
    rcases h with h | h
    · exact .inl h
    · right
      rw [hΩ'] at h
      rw [← Env.outFrames_bindings_update_of_lt Ω π.pos root' hlt, Env.outFrames_bindings]
      exact h
  have hfrz₀ : Env.OuterFramesFrozen (Env.hctx (hideBase Γ γss.flatten) Ω) Ω :=
    (hcons Ω ▸ hinv.core.outerFrozen).stored
  have hγfrz : ∀ a ∈ γss.flatten, a ∉ (Env.hctx (hideBase Γ γss.flatten) Ω).frozen := by
    intro a ha hf
    rcases Finset.mem_union.mp hf with hf | hf
    · have : a ∈ γss.flatten.toFinset ∩ (hideBase Γ γss.flatten).frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hf⟩
      rw [h₀.notFrozen] at this
      simp at this
    · exact hHnh a ha (List.mem_toFinset.mp (Env.frz_subset_hidden _ Ω hf))
  -- the lifetimes BC sees in the named bindings of `Ω'` avoid `H`: BC's result, whose bindings
  -- have the same lifetimes, is valid in `kill(Γ, H)`
  have hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γss.flatten := by
    intro x w hm' a ha hγ
    have hmem : (x, w.toBC) ∈ Ω'.toBC.bindings := by
      simp only [Env.toBC, bindingsToBC]
      exact List.mem_filterMap.mpr ⟨(BC.Binder.named x, w), hm', rfl⟩
    obtain ⟨τ', hτ', hlt⟩ := hlftB x _ hmem
    obtain ⟨q', hq', hq⟩ := List.mem_map.mp hτ'
    have hv := (allValidLifetimes_substSymbolicIds η.symm _ q'.2).mpr (hvalid q'.1 q'.2 hq')
    obtain ⟨y, τ₀⟩ := q'
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact hh.not_live_kill hγ (BC.Ty.lifetimes_allLive hv a (hlt ▸ ha))
  have hhw'' : Env.HiddenWf Γ_f Ω_f := by
    refine ⟨hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨hhw.1, hnd, ?_⟩), ?_, ?_, ?_⟩
    · intro a ha b hb hab
      subst hab
      exact hHnh a hb ha
    · apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haH, haK⟩ := Finset.mem_inter.mp ha
      have haK' := BC.LftCtx.lifetimes_sub_live _ a haK
      rcases (hmemH a).mp (List.mem_toFinset.mp haH) with hah | haγ
      · exact hhidΓ₀ a hah (hKΓ₀ a haK')
      · exact hh.not_live_kill haγ (hΓf_live ▸ haK')
    · intro x w hm'
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haH, haL⟩ := Finset.mem_inter.mp ha
      rcases (hmemH a).mp (List.mem_toFinset.mp haH) with hah | haγ
      · rcases hmemb hm' with hm' | ⟨_, rfl⟩
        · exact hhw.not_mem_named hm' a haL hah
        · rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset haL) with ha | ha
          · exact hhw.not_mem_named (List.mem_of_getElem? hget) a ha hah
          · simp [Value.toBC, BC.Ty.lifetimes] at ha
      · rcases hframe hm' with hm' | hm'
        · exact hviews x w hm' a haL haγ
        · exact hγfrz a haγ (hfrz₀ x w hm' (Finset.mem_union_left _ haL))
    · intro b w hm'
      rcases hmemb hm' with hm' | ⟨_, rfl⟩
      · exact hhw.2.2.2 b w hm'
      · exact hwr.anchorsHidden trivial (hhw.2.2.2 _ _ (List.mem_of_getElem? hget))
  have hcc'' : Ω_f.ClosedCycles := by
    have hroot := hcc.root hl
    have hmbcc := hroot.read_without_cycle hmr.toRead hmr.cycleFreePath
    have hv₀cc : v₀.ClosedCycles := hmbcc.child trivial (e := .deref) rfl
    have hnew : (Value.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
        (.mutBorrow (some β) τ_p' v₀.toBC)).ClosedCycles :=
      .bot fun v hv => by
        cases hv
        exact .mutBorrow (hseq.closedCycles hv₀cc)
    have hroot' := hroot.write hnew hwr hmr.cycleFreePath
    apply Env.ClosedCycles.of_roots
    intro i v hlv
    have hlv' : (Ω.update π.pos root').lookup i = some v := by
      rw [← hΩ']; exact hlv
    by_cases hi : i = π.pos
    · subst hi
      rw [Env.lookup_update_self hl] at hlv'
      cases hlv'
      exact hroot'
    · rw [Env.lookup_update_ne (Ne.symm hi)] at hlv'
      exact hcc.root hlv'
  have hcc' : Env.ClosedCycles (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    exact hcc''
  have hbd : (Env.consAnonList [] Ω_f).BorrowDepAcyclic := by
    rw [hcons]
    have hbound : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Env.borrowBound_self Ω
    have hmbB : (Value.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀).BorrowBound
        (fun a b => BorrowDep Ω a b 0) := Env.BorrowBound.read hbound hold
    obtain ⟨hz₀, hb₀⟩ := hmbB
    obtain ⟨hzN, hbN⟩ := hseq.borrowBound hb₀
    have hnewb : (Value.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
        (.mutBorrow (some β) τ_p' v₀.toBC)).BorrowBound (fun a b => BorrowDep Ω a b 0) :=
      ⟨hzN ℓ hz₀, hbN⟩
    have hzero : ∀ ℓ', (Value.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀).ZeroBound
        (fun a b => BorrowDep Ω a b 0) ℓ' →
        (Value.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
          (.mutBorrow (some β) τ_p' v₀.toBC)).ZeroBound (fun a b => BorrowDep Ω a b 0) ℓ' := by
      intro ℓ' _
      simp [Value.ZeroBound, Value.zeroLoans]
    intro ℓ' k hd
    exact Env.BorrowBound.acyclic_of_origin (Env.BorrowBound.write hbound hw hold hzero hnewb)
      (hcons Ω ▸ hinv.borrowDepAcyclic) (forget_borrowDep_withUp_iff hd)
  have hhw' : Env.HiddenWf Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    exact hhw''
  -- L7.2: protection only grows (lemma 13); a pinnable borrow of `Ω_f` is a pinnable borrow of
  -- `Ω` (the forgotten borrow is now below a bottom, which blocks pinning)
  have hp2 : Env.HiddenPinned2 Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hp2₀ : Env.HiddenPinned2 (hideBase Γ γss.flatten) Ω :=
      hcons Ω ▸ hinv.hiddenPinned2.real
    have hanch : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors := fun q hq => (hmemA q).mpr (.inl hq)
    intro π_b ℓ' α₀ α τ0 τp w hrb_f hpin hα₀
    have hrb := forget_envRead_withUp_iff.mp hrb_f
    rcases (hmemH α₀).mp hα₀ with hah | hγ
    · refine hprot (Finset.mem_union_left _ ?_)
      obtain ⟨x, rt, hrt, hal⟩ := hpin
      change Ω'.bindings[π_b.pos]? = some (BC.Binder.named x, rt) at hrt
      have hrt' : Ω'.lookup π_b.pos = some rt := by simp [Env.lookup, hrt]
      obtain ⟨rt₀, hrt₀⟩ : ∃ rt₀, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, rt₀) := by
        by_cases hk : π_b.pos = π.pos
        · rw [hk] at hrt ⊢
          rw [hbind, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hrt
          simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hrt
          obtain ⟨rfl, -⟩ := hrt
          exact ⟨root₁, hget⟩
        · rw [hbind, List.getElem?_set_ne (Ne.symm hk)] at hrt
          exact ⟨rt, hrt⟩
      have hrt₀' : Ω.lookup π_b.pos = some rt₀ := by simp [Env.lookup, hrt₀]
      obtain ⟨rd, hrdb⟩ : ∃ r, Read rt π_b.projs r := by
        cases hrb with
        | base hl' hrd' =>
            rw [hrt'] at hl'
            cases hl'
            exact ⟨_, hrd'⟩
      have hback : ∀ (w₀ : Value), EnvRead Ω π_b (.mutBorrow ℓ' α₀ α τ0 τp w₀) →
          (∀ S : PathElems, π_b.pos = π.pos → π_b.projs = π.projs ++ S → False) →
          α₀ ∈ Env.prot (hideBase Γ γss.flatten) Ω := by
        intro w₀ hr₀ hoff
        have hal₀ := EnvWrite.pinnableAlong_off (a := π.pos) (Q := π.projs) hw hrt' hrt₀'
          (fun S hk hP => hoff S hk hP) hrdb hal
        refine hp2₀ π_b ℓ' α₀ α τ0 τp w₀ hr₀ ⟨x, rt₀, hrt₀, fun P₁ e P₂ u hP hu hblk => ?_⟩ hah
        exact hal₀ P₁ e P₂ u hP hu (hblk.of_imp fun η hη => hη.imp_right fun hc =>
          Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz)) hanch α₀ hc)
      rcases EnvWrite.read_cases hw hrb with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ |
          ⟨S, hπ, hne, old, hold', hW⟩
      · refine hback w hr₀ fun S hk hP => hd.1 ⟨hk.symm, ?_⟩
        rw [hP]
        exact List.prefix_append _ _
      · cases S with
        | nil => cases Read.det hRS (.base rfl rfl)
        | cons e S' =>
            exfalso
            subst hS
            have hrw : Read rt π.projs (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
                (.mutBorrow (some β) τ_p' v₀.toBC)) := by
              have hrt'' : Ω'.lookup π.pos = some rt := hrt'
              cases hw.read_written with
              | base hl' hrd' =>
                  rw [hrt''] at hl'
                  cases hl'
                  exact hrd'
            exact hal π.projs e S' _ rfl hrw trivial
      · cases S with
        | nil => exact absurd rfl hne
        | cons e S' =>
            obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hW
            refine hback w₀ hold' fun S hk hP => ?_
            have h1 := congrArg Path.projs hπ
            simp only [Path.append_projs] at h1
            have h2 := congrArg List.length h1
            have h3 := congrArg List.length hP
            simp only [List.length_append, List.length_cons] at h2 h3
            omega
    · exact hprot (Finset.mem_union_right _ (List.mem_toFinset.mpr hγ))
  have hp2V : Env.CurHiddenPinned2V Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hp2V₀ : Env.CurHiddenPinned2V (hideBase Γ γss.flatten) Ω :=
      hcons Ω ▸ hinv.curHiddenPinned2V
    have hanch : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors := fun q hq => (hmemA q).mpr (.inl hq)
    have hcurlenV : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
      rw [hΩ']
      exact Env.curFrame_bindings_length_update _ _ _
    intro π_b ℓ' α₀ a' τ0 τp w hrb_f hnotcur hpin ha'
    have hrb := forget_envRead_withUp_iff.mp hrb_f
    rcases (hmemH a').mp ha' with hah | hγ
    · refine hprot (Finset.mem_union_left _ ?_)
      obtain ⟨x, rt, hrt, hal⟩ := hpin
      change Ω'.bindings[π_b.pos]? = some (BC.Binder.named x, rt) at hrt
      have hrt' : Ω'.lookup π_b.pos = some rt := by simp [Env.lookup, hrt]
      obtain ⟨rt₀, hrt₀⟩ : ∃ rt₀, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, rt₀) := by
        by_cases hk : π_b.pos = π.pos
        · rw [hk] at hrt ⊢
          rw [hbind, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hrt
          simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hrt
          obtain ⟨rfl, -⟩ := hrt
          exact ⟨root₁, hget⟩
        · rw [hbind, List.getElem?_set_ne (Ne.symm hk)] at hrt
          exact ⟨rt, hrt⟩
      have hrt₀' : Ω.lookup π_b.pos = some rt₀ := by simp [Env.lookup, hrt₀]
      obtain ⟨rd, hrdb⟩ : ∃ r, Read rt π_b.projs r := by
        cases hrb with
        | base hl' hrd' =>
            rw [hrt'] at hl'
            cases hl'
            exact ⟨_, hrd'⟩
      have hnotcur₀ : ¬ Ω.OutsideCurFrame π_b := by
        unfold Env.OutsideCurFrame at hnotcur ⊢
        rwa [← hcurlenV]
      have hback : ∀ (w₀ : Value), EnvRead Ω π_b (.mutBorrow ℓ' α₀ (some a') τ0 τp w₀) →
          (∀ S : PathElems, π_b.pos = π.pos → π_b.projs = π.projs ++ S → False) →
          a' ∈ Env.prot (hideBase Γ γss.flatten) Ω := by
        intro w₀ hr₀ hoff
        have hal₀ := EnvWrite.pinnableAlong_off (a := π.pos) (Q := π.projs) hw hrt' hrt₀'
          (fun S hk hP => hoff S hk hP) hrdb hal
        refine hp2V₀ π_b ℓ' α₀ a' τ0 τp w₀ hr₀ hnotcur₀ ⟨x, rt₀, hrt₀, fun P₁ e P₂ u hP hu hblk => ?_⟩ hah
        exact hal₀ P₁ e P₂ u hP hu (hblk.of_imp fun η hη => hη.imp_right fun hc =>
          Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz)) hanch a' hc)
      rcases EnvWrite.read_cases hw hrb with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ |
          ⟨S, hπ, hne, old, hold', hW⟩
      · refine hback w hr₀ fun S hk hP => hd.1 ⟨hk.symm, ?_⟩
        rw [hP]
        exact List.prefix_append _ _
      · cases S with
        | nil => cases Read.det hRS (.base rfl rfl)
        | cons e S' =>
            exfalso
            subst hS
            have hrw : Read rt π.projs (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
                (.mutBorrow (some β) τ_p' v₀.toBC)) := by
              have hrt'' : Ω'.lookup π.pos = some rt := hrt'
              cases hw.read_written with
              | base hl' hrd' =>
                  rw [hrt''] at hl'
                  cases hl'
                  exact hrd'
            exact hal π.projs e S' _ rfl hrw trivial
      · cases S with
        | nil => exact absurd rfl hne
        | cons e S' =>
            obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hW
            refine hback w₀ hold' fun S hk hP => ?_
            have h1 := congrArg Path.projs hπ
            simp only [Path.append_projs] at h1
            have h2 := congrArg List.length h1
            have h3 := congrArg List.length hP
            simp only [List.length_append, List.length_cons] at h2 h3
            omega
    · exact hprot (Finset.mem_union_right _ (List.mem_toFinset.mpr hγ))
  -- the BC views below `π` avoid the hidden lifetimes (also needed for shortcut-avoidance in `hup'`)
  obtain ⟨xv, rv, hgetv, hvis⟩ := Env.visiblePath_of_mutable hpos hm hu hn
  rw [hget] at hgetv
  cases hgetv
  have hβ_root : β ∈ root₁.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hmr.toRead hvis
      (by simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have hup' : Env.UpWf Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hno_short : ∀ {a b : Option Lifetime}, BC.LftLe Γ_f a b →
        ∀ u, a = some u → u ∈ (Γ.kill γss.flatten.toFinset).live →
        ¬ BC.LftLe (hideBase Γ γss.flatten) (some u) (some β) →
        BC.LftLe (hideBase Γ γss.flatten) a b := by
      intro a b hle
      induction hle with
      | refl heq => exact fun _ _ _ _ => .reflOld heq
      | @assum x₁ x₂ hm =>
          intro u hu _ hnu
          cases hu
          rcases (BC.LftCtx.mem_extendConstraints hCl).mp hm with hK | hC
          · exact .assum (hh.mem_base_constraints.mpr
              ⟨(hh.mem_kill_constraints.mp hK).1, (hh.mem_kill_constraints.mp hK).2.2⟩)
          · obtain ⟨d, -, hde⟩ := Finset.mem_image.mp hC
            have hx₁ : x₁ = β := (BC.LftConstraint.mk.inj hde).1.symm
            exact absurd (hx₁ ▸ .reflOld rfl) hnu
      | trans h₁ _ ih₁ ih₂ =>
          intro u hu hul hnu
          have h₁' := ih₁ u hu hul hnu
          obtain ⟨m, hm, hml⟩ := h₁.live_right u hu (by change u ∈ _; rw [hΓf_live]; exact hul)
          have hnm : ¬ BC.LftLe (hideBase Γ γss.flatten) (some m) (some β) :=
            fun h => hnu (.trans (hu ▸ hm ▸ h₁') h)
          exact .trans h₁' (ih₂ m hm (hΓf_live ▸ hml) hnm)
      | deadLe hd =>
          intro u hu hul _
          subst hu
          exact absurd (by change u ∈ _; rw [hΓf_live]; exact hul) (BC.LftDead.not_live hd)
    have hf_up := Env.UpWf.forgetMutBorrow (Ω_w := Ω') (β := β) (H := γss.flatten.toFinset)
      hup₀ hhidΓ₀ h₀.live hβlive hβ h₀.noIn hupγ
      (fun x hx => (hmemH x).mpr (.inl hx))
      (fun x hx => (hmemH x).mpr (.inr (List.mem_toFinset.mp hx)))
      (fun q hq => ((hmemA q).mp hq).imp_right fun ⟨h1, h2⟩ => ⟨h1, List.mem_toFinset.mpr h2⟩) ?_
    · have hU_eq : (hideBase Γ γss.flatten).constraints.filter
          (fun c => c.shorter ∈ γss.flatten.toFinset ∧ c.longer ≠ c.shorter) = U := hh.upOut_base
      rw [hU_eq, hh.base_kill] at hf_up
      exact hf_up
    · intro c hc α hle x w hm' hα
      have hU_eq : (hideBase Γ γss.flatten).constraints.filter
          (fun c => c.shorter ∈ γss.flatten.toFinset ∧ c.longer ≠ c.shorter) = U := hh.upOut_base
      rw [hU_eq] at hc
      rw [hU_eq, hh.base_kill] at hle
      have hclK : c.longer ∈ (Γ.kill γss.flatten.toFinset).live := by
        rcases Finset.mem_union.mp hc with hΩ | hU
        · exact hh.mem_kill_live.mpr ⟨hh.base_live.mp (hup₀.1 c hΩ).2,
            fun hm => hupγ c hΩ (List.mem_toFinset.mpr hm)⟩
        · exact (hh.upOut_valid c hU).2
      have hnoβ : ¬ BC.LftLe (hideBase Γ γss.flatten) (some c.longer) (some β) := by
        intro hleβ
        rcases Finset.mem_union.mp hc with hΩ | hU
        · exact hup₀.2.1 c hΩ β hleβ p.var root₁ (List.mem_of_getElem? hget) hβ_root
        · exact hU_vis c hU β hleβ p.var root₁ (List.mem_of_getElem? hget) hβ_root
      have hle₀' : BC.LftLe (hideBase Γ γss.flatten) (some c.longer) (some α) :=
        hno_short hle c.longer rfl hclK hnoβ
      rcases hmemb hm' with hm' | ⟨-, rfl⟩
      · rcases Finset.mem_union.mp hc with hΩ | hU
        · exact hup₀.2.1 c hΩ α hle₀' x w hm' hα
        · exact hU_vis c hU α hle₀' x w hm' hα
      · rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset hα) with ha | ha
        · rcases Finset.mem_union.mp hc with hΩ | hU
          · exact hup₀.2.1 c hΩ α hle₀' p.var root₁ (List.mem_of_getElem? hget) ha
          · exact hU_vis c hU α hle₀' p.var root₁ (List.mem_of_getElem? hget) ha
        · simp [Value.toBC, BC.Ty.lifetimes] at ha
  have hliveK : ∀ a, a ∈ Γ_f.live ∨ a ∈ Ω_f.hidden ↔
      a ∈ (hideBase Γ γss.flatten).live ∨ a ∈ Ω.hidden := fun a => by
    rw [hΓf_live]
    have h := congrArg (fun S => a ∈ S) (hh.kill_extend_live hmemH)
    simp only [BC.LftCtx.extend_nil_live] at h
    exact iff_of_eq h
  have hdrop : Env.AnonDroppable D Δ (Env.hctx Γ_f (Env.consAnonList [] Ω_f)) Ω_f := by
    rw [hcons]
    intro b w hw' hb
    rcases hmemb hw' with hw' | ⟨rfl, _⟩
    · exact (hinv.core.anonDroppable hw' hb).mono hle₀ fun η _ h => by
        rw [Env.hctx_live_mem_iff] at h ⊢
        exact (hliveK η).mpr h
    · cases hb
  have hout : Env.OuterFrozen Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    exact (Env.OuterFramesFrozen.write_place hfrz₀ hpl hcc hw).toOuterFrozen
      (Env.hctx_frozen_mono_of_sub hfrK (fun a ha => (hmemH a).mpr (.inl ha))
        (fun q hq => (hmemA q).mpr (.inl hq)))
  have houtA : Env.OuterAnchStoredP_m155I Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    exact (Env.OuterAnchAtP_m160A.write_place (hcons Ω ▸ hinv.core.outerAnch).stored hpl hcc hw).toStored
      (Env.hctx_frozen_mono_of_sub hfrK (fun a ha => (hmemH a).mpr (.inl ha))
        (fun q hq => (hmemA q).mpr (.inl hq)))
  have hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x) :=
    fun _ _ hx => hseq.read_iff hx
  have hlinks' : Env.PinnedLinks D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hlinks_u : Env.PinnedLinks D Δ (hideBase Γ γss.flatten) Ω_u := by
      intro π_b ℓ' a₀ β_c p₀ p' t c hx
      obtain ⟨π_l, vis, a_l, f, fs, hml, hle, hty₀⟩ :=
        (hcons Ω ▸ hinv.pinnedLinks) π_b ℓ' a₀ β_c p₀ p' t c (forget_envRead_withUp_iff.mp hx)
      exact ⟨π_l, vis, a_l, f, fs, forget_envRead_withUp_iff.mpr hml, by rw [hctx_u]; exact hle,
        by rw [hctx_u]; exact hty₀⟩
    exact EnvWrite.forget_pinnedLinks (show Ω_u.lookup π.pos = some root₁ from hl) hmr hw_f
      hrel hle₀_u hlinks_u
  have htyK : TyVarCtx.WellFormed D Δ Γ_f := by
    have hty_kill : TyVarCtx.WellFormed D Δ (Γ.kill γss.flatten.toFinset) :=
      hh.tyVarCtx_kill hwf.tyVarsWf
    have hfo_le : BC.Ctx.Le (Γ.kill γss.flatten.toFinset).frozenOnly Γ_f.frozenOnly := by
      refine ⟨fun c hc => .assum ?_, fun x hx => .dead rfl fun hl => hx (by
        change x ∈ _
        simpa [BC.LftCtx.frozenOnly, hΓf_frz] using hl)⟩
      have hc' := BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hΓf_frz.symm ▸ hc'.1, hΓf_frz.symm ▸ hc'.2.1, hK_le_Γf.lftLe hc'.2.2⟩
    refine hty_kill.withLifetimes
      (fun ht => BC.Ty.AllFrozen.mono (by rw [hΓf_frz]) (hty_kill.frozen ht)) (fun hc => ?_)
    obtain ⟨τ, ht, hf⟩ := hty_kill.forget hc
    exact ⟨τ, ht, hf.mono hfo_le⟩
  have hD : D.WellFormed := hwf.declsWf
  -- the contexts `Γ₀^Ω` and `Γ_f^Ω_f` have the same live lifetimes
  have hliveW : ∀ a, a ∈ (Env.hctx Γ_f Ω_f).live ↔
      a ∈ (Env.hctx (hideBase Γ γss.flatten) Ω).live := fun a => by
    rw [Env.hctx_live_mem_iff, Env.hctx_live_mem_iff]
    exact hliveK a
  have hdeadW : ∀ α : Option Lifetime, BC.LftDead (Env.hctx Γ_f Ω_f) α →
      BC.LftDead (Env.hctx (hideBase Γ γss.flatten) Ω) α := by
    intro α hd
    cases hd with
    | dead he hn => exact .dead he fun h => hn ((hliveW _).mpr h)
    | emptyDead he => exact .emptyDead he
  have hfrW : (Env.hctx (hideBase Γ γss.flatten) Ω).frozen ⊆
      (Env.hctx Γ_f Ω_f).frozen :=
    Env.hctx_frozen_mono_of_sub hfrK (fun a ha => (hmemH a).mpr (.inl ha))
      (fun q hq => (hmemA q).mpr (.inl hq))
  have hmono : ∀ {w : Value}, w.WellFormed D Δ (Env.hctx (hideBase Γ γss.flatten) Ω) ∅ →
      w.WellFormed D Δ (Env.hctx Γ_f Ω_f) ∅ := fun h =>
    h.mono hD hle₀ hfrW (fun _ => hdeadW) fun η _ hη => (hliveW η).mpr hη
  -- the forgotten borrow, well formed in `Γ₀^Ω`
  have hmbwf := (hwf.bindingsWf (.named p.var, root₁) (List.mem_of_getElem? hget)).mutRead hmr
  obtain ⟨hβle, hcomp₀, hsubp, hv₀wf, hτp'wf⟩ := hmbwf
  rw [BC.LftSet.filterLe_empty] at hv₀wf
  have hmbX : ∀ a ∈ (Value.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀).toBC.lifetimes,
      a ∉ Ω.hidden := fun a ha hah =>
    hhw.not_mem_named (List.mem_of_getElem? hget) a (Read.toBC_lifetimes_subset hmr.toRead hvis ha)
      hah
  have hv₀X : ∀ a ∈ v₀.toBC.lifetimes, a ∉ Ω.hidden := fun a ha =>
    hmbX a (by
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact Finset.mem_union_right _ ha)
  have hτX : ∀ a ∈ τ_p'.lifetimes, a ∉ Ω.hidden := fun a ha =>
    hmbX a (by
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  -- the folded headers are BC's, valid in `Γ`
  have hhd : ∀ u' ∈ us', u'.toBC.ValidLifetimes (hideBase Γ γss.flatten) := by
    intro u' hu'
    obtain ⟨υ, hυ, he⟩ := hhdr u' hu'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    rw [he]
    exact BC.Ty.ValidLifetimes.monoLive (fun a ha => hh.base_live.mpr ha)
      ((allValidLifetimes_substSymbolicIds η.symm _ _).mpr (hfolds k hk))
  have hγ' : ∀ a ∈ γss'.flatten, a ∈ (hideBase Γ γss.flatten).live := fun a ha =>
    h₀.live (List.mem_toFinset.mpr (hfl ▸ ha))
  have hγf : ∀ a ∈ γss'.flatten, a ∈ (Env.hctx Γ_f Ω_f).live :=
    fun a ha => (Env.hctx_live_mem_iff _ _ a).mpr (.inr ((hmemH a).mpr (.inr (hfl ▸ ha))))
  -- the field typings move from `kill(Γ₀, β)` to `kill(Γ₀^Ω, β)`
  have hlift : ∀ τ₀ τ₁ : BC.Ty, (∀ a ∈ τ₀.lifetimes, a ∉ Ω.hidden) →
      (∀ a ∈ τ₁.lifetimes, a ∉ Ω.hidden) → τ₀.WellFormedL D Δ.toBC → τ₀.Closed → τ₁.Closed →
      BC.Subtype D Δ.toBC ((hideBase Γ γss.flatten).killOpt (some β)) ∅ τ₀ τ₁ →
      BC.Subtype D Δ.toBC ((Env.hctx (hideBase Γ γss.flatten) Ω).killOpt (some β)) ∅ τ₀ τ₁ :=
    fun τ₀ τ₁ h₀ h₁ hw hc₀ hc₁ hs =>
      (BC.Subtype.hctx_of_not_mem hD (fun x hx ha => h₀ x ha hx) (fun x hx ha => h₁ x ha hx) hw
        hc₀ hc₁ hs).mono (Env.hctx_kill_le hhidΓ₀ hup₀ hβh fun c hc => by
          classical
          exact Finset.mem_filter.mpr ⟨(hup₀.1 c hc).2, fun ⟨γ, hγ, hle⟩ =>
            hup₀.2.1 c hc β (Finset.mem_singleton.mp hγ ▸ hle) p.var root₁
              (List.mem_of_getElem? hget) hβ_root⟩)
  -- BC's forgettability of the borrowed value, in `Γ_f^Ω_f`
  have hCle : BC.Ctx.Le ((Γ.extendConstraints (γss.flatten.toFinset.image
      (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))).extend Ω.hidden [])
      (Env.hctx Γ_f Ω_f) := by
    have hC : ∀ c ∈ γss.flatten.toFinset.image (fun γ => (⟨β, γ⟩ : BC.LftConstraint)),
        c.longer ∈ Γ.live := by
      intro c hc
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hc
      exact hh.live hγ
    rw [BC.LftCtx.extendConstraints_eq_extendPre_of_live hC]
    refine ⟨fun ⟨u, v⟩ hc => ?_, fun x hx => .dead rfl fun hxl => hx ?_⟩
    · rw [BC.LftCtx.mem_extend_nil_constraints] at hc
      rcases BC.LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hc, hs, hl⟩, -, -⟩
      · by_cases huv : u = v
        · exact .reflOld (congrArg some huv)
        · have hv : v ∉ γss.flatten := fun hm => hh.noIn ⟨u, v⟩ hc huv (List.mem_toFinset.mpr hm)
          by_cases hu : u ∈ γss.flatten
          · have hUuv : (⟨u, v⟩ : BC.LftConstraint) ∈ U :=
              Finset.mem_filter.mpr ⟨hc, List.mem_toFinset.mpr hu, Ne.symm huv⟩
            have hv_live : v ∈ Γ.live := (Γ.liveValid ⟨u, v⟩ hc).2
            refine .assum (Env.mem_hctx_constraints.mpr (.inr (.inr
              ⟨Finset.mem_union_right _ hUuv, (hmemH u).mpr (.inr hu),
                hΓf_live.symm ▸ hh.mem_kill_live.mpr ⟨hv_live, hv⟩, fun hm => ?_⟩)))
            rcases (hmemH v).mp hm with hm | hm
            · exact hX_Γ v hm hv_live
            · exact hv hm
          · exact .assum (Env.mem_hctx_constraints.mpr (.inl (hΓf_subC
              (hh.mem_kill_constraints.mpr ⟨hc, hu, hv⟩))))
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hd)
        simp only [Option.some.injEq] at hs hl
        subst hs hl
        exact .assum (Env.mem_hctx_constraints.mpr (.inr (.inl ⟨(hmemA _).mpr
          (.inr ⟨rfl, List.mem_toFinset.mp hγ⟩), .inl (hΓf_live.symm ▸ hβK)⟩)))
    · rw [BC.LftLive, BC.LftCtx.extend_nil_live, BC.LftCtx.mem_extendPre_live]
      rcases (hliveK x).mp ((Env.hctx_live_mem_iff _ _ x).mp hxl) with h | h
      · exact .inl (.inl (hh.base_live.mp h))
      · exact .inr h
  have hr₀ : EnvRead Ω (π ++ [PathElem.deref]) v₀ :=
    hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
  have hF₀ : Forgettable D Δ (Env.hctx Γ_f Ω_f) ∅ true v₀ :=
    Forgettable.of_toBC hD (hmono hv₀wf) (hwf.allLive_read_hctx hr₀) rfl
      ((BC.Forgettable.extend_nil_of_not_mem hD (fun x hx ha => hv₀X x ha hx)
        (hv₀wf.weak hD).toBC (hv₀wf.weak hD).toBC_closed hforgv).mono hCle)
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).mpr
        (.inr ((hmemH η).mpr (.inl (hr₀.hidden_subset η hη)))))
      (hr₀.anchorsDead_of_hiddenWf hhw (by simpa using hn))
  -- the fold sequence
  obtain ⟨hvNW, hvNX, hvNF⟩ := hseq.wellFormed hD hv₀wf hv₀X (fun a ha hah => hhidΓ₀ a hah ha)
    hγ' hhd hlift hF₀ hγf
  have hτcl : τ_p'.Closed := hτp'wf.toV.closed
  have hsubN' : BC.Subtype D Δ.toBC ((Env.hctx Γ_f Ω_f).killOpt (some β))
      ∅ vN.toBC τ_p' :=
    (hlift _ _ hvNX hτX (hvNW.weak hD).toBC (hvNW.weak hD).toBC_closed hτcl
      (hsubN.mono (hh.ctxLe_base.kill (some β)))).mono (hle₀.kill (some β))
  have hcompN : CompatType D vN τ_p' := BC.SubtypeM.toCompat hD hsubN' (hvNW.weak hD).toBCWF
  -- the new bottom
  have hbotW : (Value.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
      (.mutBorrow (some β) τ_p' v₀.toBC)).WellFormed D Δ
        (Env.hctx Γ_f Ω_f) ∅ := by
    refine ⟨.mutBorrow rfl hsubN' ?_, ?_, ⟨hle₀.lftLe hβle, hcompN, hsubp.mono hle₀, ?_, hτp'wf⟩,
      hmbBC⟩
    · rw [BC.LftSet.filterLe_empty]
      exact hvNF
    · have h : BC.Compat D vN.toBC v₀.toBC := .trans hcompN (.symm hcomp₀)
      exact BC.Compat.mutBorrow (α := some β) (β := some β) (by simp [Value.toBC]) rfl (.reflOld rfl) h
    · rw [BC.LftSet.filterLe_empty]
      exact hmono hvNW
  have hbindWf : ∀ q ∈ Ω_f.bindings, q.2.WellFormed D Δ (Env.hctx Γ_f Ω_f) ∅ := by
    rintro ⟨b, w⟩ hq
    rcases hmemb hq with hq | ⟨-, rfl⟩
    · exact hmono (hwf.bindingsWf _ hq)
    · exact (hmono (hwf.bindingsWf _ (List.mem_of_getElem? hget))).write_pres hwr hmr hbotW
        (by simp [Value.toBC, BC.Ty.shape]) hn (hu _ hl) hD
  have hallLive : Env.AllValidLifetimes Γ_f Ω_f := by
    have hliveE : ∀ a, BC.LftLive ((hideBase Γ γss.flatten).extend Ω.hidden []) a →
        BC.LftLive (Γ_f.extend Ω_f.hidden []) a := fun a h =>
      (BC.LftCtx.extend_nil_live _ _ a).mpr
        ((hliveK a).mpr ((BC.LftCtx.extend_nil_live _ _ a).mp h))
    have hval : ∀ q ∈ Ω.bindings,
        Value.AllValidLifetimes ((hideBase Γ γss.flatten).extend Ω.hidden []) q.2 :=
      fun q hq => Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive q hq)
    have hΓv : ∀ a, BC.LftLive (hideBase Γ γss.flatten) a →
        BC.LftLive ((hideBase Γ γss.flatten).extend Ω.hidden []) a := fun a h =>
      (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl h)
    have hroot := hval _ (List.mem_of_getElem? hget)
    obtain ⟨hβ₀v, hβv, hτ₀v, hτv, hv₀v⟩ := hroot.read hmr.toRead
    have hvNv := hseq.allValid hv₀v (hΓv β hβlive)
      fun u' hu' => BC.Ty.ValidLifetimes.monoLive hΓv (hhd u' hu')
    have hroot' := hroot.write hwr ⟨hβ₀v, hβv, hτ₀v, hτv, hvNv⟩
    unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rintro ⟨b, w⟩ hq
    rcases hmemb hq with hq | ⟨-, rfl⟩
    · exact Value.AllValidLifetimes.monoLive hliveE (hval _ hq)
    · exact Value.AllValidLifetimes.monoLive hliveE hroot'
  have hfks : Env.FrozenKillStepsHeld D Δ Γ_f 0 (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    refine Env.frozenKillStepsHeld_zero.mpr ?_
    have hfks₀ : Env.FrozenKillStepsV1 D Δ (hideBase Γ γss.flatten) Ω := by
      have h := hinv.frozenKillSteps
      rw [hcons] at h
      exact Env.frozenKillStepsHeld_zero.mp h
    have hfks_u : Env.FrozenKillStepsV1 D Δ (hideBase Γ γss.flatten) Ω_u := by
      rintro π_b ℓ' α₀ α τ_p_0 τ_p w ⟨hr', hnv', hcond', hfold'⟩
      obtain ⟨h1, h2⟩ := hfks₀ π_b ℓ' α₀ α τ_p_0 τ_p w
        ⟨forget_envRead_withUp_iff.mp hr', hnv', hcond',
          fun hi => hfold' (forget_insideFoldedHidingChain_withUp_iff.mpr hi)⟩
      exact ⟨fun hα => by rw [hctx_u]; exact h1 (hα.imp_right forget_insideFoldedNotHiding_withUp_iff.mp),
        fun hα => by rw [hctx_u]; exact h2 hα⟩
    have hpin₀ : Ω_u.HiddenPinned (hideBase Γ γss.flatten) := fun x v hv =>
      (hcons Ω ▸ hinv.hiddenPinned) x v hv
    have hcur : Ω_f.curFrame.bindings.length = Ω_u.curFrame.bindings.length := by
      change Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
      rw [hΩ']
      exact Env.curFrame_bindings_length_update _ _ _
    exact forget_fks hfks_u hget hl hmr (hu _ hl) hvis hlt hw_f hrel
      (fun _ _ _ _ _ _ _ _ _ h => hseq.read_folded h) hcur hmemH
      (fun a ha => hprot (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
      (fun a ha => hprot (Finset.mem_union_left _ ha))
      (fun a ha hi => hpin₀ p.var root₁ (List.mem_of_getElem? hget)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hi⟩)) hfrK
      (fun a _ h => Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz))
        (fun q hq => (hmemA q).mpr (.inl hq)) a h) hle₀_u
  have hfks2 : Env.FrozenKillStepsHeld2 D Δ Γ_f 0 Ω_f := by
    have hv1 : Env.FrozenKillStepsV1 D Δ Γ_f Ω_f := by
      have h := hfks
      rw [hcons] at h
      exact Env.frozenKillStepsHeld_zero.mp h
    have hv2₀ : Env.FrozenKillStepsV2 D Δ (hideBase Γ γss.flatten) Ω := by
      have h := hinv.frozenKillSteps2.real
      rw [hcons] at h
      exact h.1
    have hv2_u : Env.FrozenKillStepsV2 D Δ (hideBase Γ γss.flatten) Ω_u := by
      refine ⟨?_, ?_⟩
      · rintro π_b ℓ' α₀ α τ_p_0 τ_p w ⟨hr', hnv', hcond', hfold'⟩
        obtain ⟨h1, h2⟩ := hv2₀.1 π_b ℓ' α₀ α τ_p_0 τ_p w
          ⟨forget_envRead_withUp_iff.mp hr', hnv', hcond',
            fun hi => hfold' (forget_insideFoldedHidingChain_withUp_iff.mpr hi)⟩
        exact ⟨fun hα => by
            rw [hctx_u]
            exact h1 (hα.imp_right fun h => h.imp_left forget_insideFoldedNotHiding_withUp_iff.mp),
          fun hα => by rw [hctx_u]; exact h2 hα⟩
      · rintro π_b ℓ' α₀ a τ_p_0 τ_p w ⟨hr', hnv', ho', hα, ha, hfr⟩
        rw [hctx_u]
        exact hv2₀.2 π_b ℓ' α₀ a τ_p_0 τ_p w
          ⟨forget_envRead_withUp_iff.mp hr', hnv', ho', hα, ha, hfr⟩
    have hcur : Ω_f.curFrame.bindings.length = Ω_u.curFrame.bindings.length := by
      change Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
      rw [hΩ']
      exact Env.curFrame_bindings_length_update _ _ _
    obtain ⟨hR, hO⟩ := forget_fks2 hv2_u hget hvis hw_f hcur hlt hmemH
      (fun a ha => hprot (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
      (fun a ha => hprot (Finset.mem_union_left _ ha)) hfrK
      (fun a _ h => Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz))
        (fun q hq => (hmemA q).mpr (.inl hq)) a h) hle₀_u
    refine ⟨Env.FrozenKillStepsV2.of_v1 hv1 hR hO, fun π_b _ _ _ _ _ _ _ _ _ hi => ?_⟩
    rcases hi with hi | ⟨-, ⟨_, hlt', -⟩⟩
    · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
    · exact absurd hlt' (Nat.not_lt_zero _)
  have hwf' : Env.WellFormedAndLive D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hwf_u := forget_wf_withUp_of_hctx_eq hwf hctx_u
    exact hwf_u.forget hl hmr hw_f hrel hle₀_u htyK hbindWf hallLive
  -- the invariant kit of the target
  have hk₀ : Env.SimKitB D Δ (hideBase Γ γss.flatten) Ω := hinv.kitB
  have hk : Env.SimKitB D Δ Γ_f Ω_f := by
    have hpfe_w : Env.PhiFoldExists Ω' := Env.PhiFoldExists.envWrite hk₀.phiFoldExists hw
      (Value.PhiOk.phiFoldExists
        (show Value.PhiOk (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN)) _) from
          (hseq.phiFoldExists ((Env.PhiFoldExists.envRead hk₀.phiFoldExists hold).read
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))).phiOk))
    have hpmb_w := hk₀.pmbAnchorsHidden.forgetMutBorrow hold hseq
      (fun x hx => h₀.live (by rw [hH]; exact hx)) hw
    rw [← hH, hh.base_kill] at hpmb_w
    refine ⟨fun π_b ℓ' α₀ β' τ_p_0 τ_p τ_c v_c hr' hnd => ?_,
      fun hr' => hpfe_w (forget_envRead_withUp_iff.mp hr')⟩
    have hdead_iff : ∀ a : Option Lifetime,
        BC.LftDead (Env.hctx Γ_f Ω_f) a ↔
        BC.LftDead (Env.hctx (Γ.kill γss.flatten.toFinset) Ω') a := fun a => by
      cases a with
      | none => exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
      | some x =>
          constructor
          · intro hd; exact .dead rfl fun hl => BC.LftDead.not_live hd (by
              show x ∈ (Env.hctx Γ_f Ω_f).live
              rw [Env.hctx_live_mem_iff, hΓf_live]
              exact (Env.hctx_live_mem_iff _ _ _).mp hl)
          · intro hd; exact .dead rfl fun hl => BC.LftDead.not_live hd (by
              show x ∈ (Env.hctx (Γ.kill γss.flatten.toFinset) Ω').live
              rw [Env.hctx_live_mem_iff, ← hΓf_live]
              exact (Env.hctx_live_mem_iff _ _ _).mp hl)
    have had := hpmb_w π_b ℓ' α₀ β' τ_p_0 τ_p τ_c v_c (forget_envRead_withUp_iff.mp hr')
      (fun hd => hnd ((hdead_iff _).mpr hd))
    exact had.mono fun a ha => (hdead_iff a).mpr ha
  have hpre : Env.SimInvariant.PreFlip D Δ Γ_f [] Ω_f :=
    ⟨⟨hwf', hdrop, hout, houtA⟩, hcc', hbd, hhw', hpinK,
      hlinks', hfks, horc, hac', Env.HiddenPinned2W.ofReal hp2,
      Env.AnchorsAcyclicW.ofReal ((hcons Ω_f).symm ▸ haa),
      Env.FrozenKillSteps2W.ofReal ((hcons Ω_f).symm ▸ hfks2), hup'⟩
  -- `dead_forms_outer`: the write is in the current frame, so the outer subjects are kept
  have hdfo' : Env.DeadFormsOuter D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hdfo₀ : Env.DeadFormsOuter D Δ (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.deadFormsOuter
    have hhidS : ∀ a ∈ Ω.hidden, a ∈ Ω_f.hidden := fun a ha => (hmemH a).mpr (.inl ha)
    have hancS : ∀ q ∈ Ω.anchors, q ∈ Ω_f.anchors := fun q hq => (hmemA q).mpr (.inl hq)
    have hcurlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
      change Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
      rw [hΩ']
      exact Env.curFrame_bindings_length_update _ _ _
    have hback : ∀ {q : Path} {u : Value}, q.pos ≠ π.pos → EnvRead Ω_f q u → EnvRead Ω q u := by
      intro q u hq hr
      cases forget_envRead_withUp_iff.mp hr with
      | base hl' hr' =>
          rw [hΩ', Env.lookup_update_ne (Ne.symm hq)] at hl'
          exact .base hl' hr'
    have hfwd : ∀ {q : Path} {u : Value}, q.pos ≠ π.pos → EnvRead Ω q u → EnvRead Ω_f q u := by
      intro q u hq hr
      cases hr with
      | base hl' hr' =>
          refine forget_envRead_withUp_iff.mpr (.base ?_ hr')
          rw [hΩ', Env.lookup_update_ne (Ne.symm hq)]
          exact hl'
    refine Env.DeadFormsOuter.of_outerKept hdfo₀ ?_ (fun w τ hf => HasType.mono hle₀ hf) ?_
    · intro π' ℓ' α₀ τ_p_0 τ_p w hr hnifhc ho
      unfold Env.OutsideCurFrame at ho
      have hne : π'.pos ≠ π.pos := fun h => by omega
      refine ⟨π', ℓ', τ_p_0, hback hne hr, fun hi => hnifhc ?_, by
        unfold Env.OutsideCurFrame
        omega⟩
      obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrf, hmem⟩ := hi
      exact ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hfwd (hpos ▸ hne) hrf,
        hmem.imp_right fun ⟨η, hη, hc⟩ => ⟨η, hη, Env.chain_mono hhidS hancS α₀ hc⟩⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact Finset.mem_union_left _ (hfrK h)
      · exact Finset.mem_union_right _ (Env.frz_mono_of_anchors hfrK hancS h)
  have houtF : Ω_f.outFrames = Ω.outFrames := by
    change Ω'.outFrames = Ω.outFrames
    rw [hΩ']
    exact Env.outFrames_update_of_lt_cur Ω π.pos root' hlt
  /- F-OUT2 (the live half of `outer_prot_forms`; design R27.37 §5, source "Forget-MB with a new
     anchor"): an outer subject is a source subject (the write is in the current frame). If its
     `α₀` was hidden, its protection pulls back (a protecting chain through a new anchor `(β, γ)`
     restarts at `γ ∈ H`, live in `Γ₀`); if `α₀ ∈ H` is newly hidden, `frozen_kill_steps`' second
     conjunct gives the kill-step at the view, hence at `α₀` (view ≤ initial lifetime). -/
  have hopk : Env.OuterProtKillForms D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hk₀' : Env.OuterProtKillForms D Δ (hideBase Γ γss.flatten) Ω :=
      hcons Ω ▸ hinv.outerProtKillForms
    have hO₀ : Env.FksOuter D Δ (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.fks2.outer
    have hhidS : ∀ a ∈ Ω.hidden, a ∈ Ω_f.hidden := fun a ha => (hmemH a).mpr (.inl ha)
    have hancS : ∀ q ∈ Ω.anchors, q ∈ Ω_f.anchors := fun q hq => (hmemA q).mpr (.inl hq)
    have hcurlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
      change Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
      rw [hΩ']
      exact Env.curFrame_bindings_length_update _ _ _
    have hback : ∀ {q : Path} {u : Value}, q.pos ≠ π.pos → EnvRead Ω_f q u → EnvRead Ω q u := by
      intro q u hq hr
      cases forget_envRead_withUp_iff.mp hr with
      | base hl' hr' =>
          rw [hΩ', Env.lookup_update_ne (Ne.symm hq)] at hl'
          exact .base hl' hr'
    have hfwd : ∀ {q : Path} {u : Value}, q.pos ≠ π.pos → EnvRead Ω q u → EnvRead Ω_f q u := by
      intro q u hq hr
      cases hr with
      | base hl' hr' =>
          refine forget_envRead_withUp_iff.mpr (.base ?_ hr')
          rw [hΩ', Env.lookup_update_ne (Ne.symm hq)]
          exact hl'
    intro π_b ℓ' α₀ a τ_p_0 τ_p w hr hnifhc ho hnv hh hp hnf
    unfold Env.OutsideCurFrame at ho
    have hne : π_b.pos ≠ π.pos := fun h => by omega
    have hr₀ := hback hne hr
    have ho₀ : Ω.OutsideCurFrame π_b := by
      unfold Env.OutsideCurFrame
      omega
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun ⟨x, u, hu, hv⟩ =>
      hnv ⟨x, u, by change Ω'.bindings[π_b.pos]? = _; rw [hbind, List.getElem?_set_ne (Ne.symm hne)]; exact hu, hv⟩
    have hnf₀ : α₀ ∉ (hideBase Γ γss.flatten).frozen ∪ Env.frz (hideBase Γ γss.flatten) Ω :=
      fun hm => hnf (by
        rcases Finset.mem_union.mp hm with h | h
        · exact Finset.mem_union_left _ (hfrK h)
        · exact Finset.mem_union_right _ (Env.frz_mono_of_anchors hfrK hancS h))
    rcases (hmemH α₀).mp (List.mem_toFinset.mp hh) with hα | hα
    · have hp₀ : α₀ ∈ Env.prot (hideBase Γ γss.flatten) Ω := by
        obtain ⟨s₀, hs, ht⟩ := Env.mem_reach.mp hp
        have key : ∀ t, Relation.TransGen (Env.AnchorStep Ω_f) s₀ t → t ∈ γss.flatten ∨
            ∃ ζ ∈ (hideBase Γ γss.flatten).live, Relation.TransGen (Env.AnchorStep Ω) ζ t := by
          intro t ht
          induction ht with
          | single hst =>
              rcases (hmemA _).mp (Env.anchorStep_iff.mp hst) with hq | ⟨-, hq⟩
              · exact .inr ⟨s₀, hKΓ₀ s₀ hs, .single (Env.anchorStep_iff.mpr hq)⟩
              · exact .inl hq
          | tail _ hst ih =>
              rcases (hmemA _).mp (Env.anchorStep_iff.mp hst) with hq | ⟨-, hq⟩
              · rcases ih with hm | ⟨ζ, hζ, hr'⟩
                · exact .inr ⟨_, h₀.live (List.mem_toFinset.mpr hm),
                    .single (Env.anchorStep_iff.mpr hq)⟩
                · exact .inr ⟨ζ, hζ, hr'.tail (Env.anchorStep_iff.mpr hq)⟩
              · exact .inl hq
        rcases key _ ht with h | ⟨ζ, hζ, hr'⟩
        · exact absurd hα (hHnh α₀ h)
        · exact Env.mem_reach.mpr ⟨ζ, hζ, hr'⟩
      refine HasType.mono (hle₀.kill _) (hk₀' π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ (fun hi => hnifhc ?_)
        ho₀ hnv₀ (List.mem_toFinset.mpr hα) hp₀ hnf₀)
      obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrf, hmem⟩ := hi
      exact ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hfwd (hpos ▸ hne) hrf,
        hmem.imp_right fun ⟨η, hη, hc⟩ => ⟨η, hη, Env.chain_mono hhidS hancS α₀ hc⟩⟩
    · have hfz : α₀ ∉ (hideBase Γ γss.flatten).frozen := fun h => hnf₀ (Finset.mem_union_left _ h)
      have haeq : a = α₀ := hN1_source_m287A hwf hHnh
        (fun γ hγ => h₀.noIn_mem hγ)
        (fun γ hγ c hc he => hupγ c hc (he ▸ List.mem_toFinset.mpr hγ)) hr₀ hα
      have ht := hO₀ π_b ℓ' α₀ a τ_p_0 τ_p w
        ⟨hr₀, hnv₀, ho₀, fun hm => hHnh α₀ hα (List.mem_toFinset.mp hm),
         haeq ▸ fun hm => hHnh α₀ hα (List.mem_toFinset.mp hm), .inr hfz⟩
      have hle := hwf.toWellFormed.view_le_init hr₀
      unfold HasType at ht ⊢
      exact (ht.mono (BC.Ctx.Le.kill_le hle)).mono (hle₀.kill _)
  /- P2-K (`reports/bc3-inv-fmbp2.md`): a newly hidden `α₀ ∈ H` has `frozen_kill_steps`' second
     conjunct at the view; an already hidden one has P2-K at the source (P2-K-W since round
     m278B: no protection gate to pull back). -/
  have hpk : Env.FksViewKillProt D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hv₀ : Env.FksViewKillProt D Δ (hideBase Γ γss.flatten) Ω :=
      hcons Ω ▸ hinv.fksViewKillProt
    have hO₀ : Env.FksOuter D Δ (hideBase Γ γss.flatten) Ω := hcons Ω ▸ hinv.fks2.outer
    have hcurlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
      change Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
      rw [hΩ']
      exact Env.curFrame_bindings_length_update _ _ _
    intro π_b ℓ' α₀ a τ_p_0 τ_p w hr hnv ho hhα ha hfa
    unfold Env.OutsideCurFrame at ho
    have hne : π_b.pos ≠ π.pos := fun h => by omega
    have hr₀ : EnvRead Ω π_b (.mutBorrow ℓ' α₀ (some a) τ_p_0 τ_p w) := by
      cases forget_envRead_withUp_iff.mp hr with
      | base hl' hr' =>
          rw [hΩ', Env.lookup_update_ne (Ne.symm hne)] at hl'
          exact .base hl' hr'
    have ho₀ : Ω.OutsideCurFrame π_b := by
      unfold Env.OutsideCurFrame
      omega
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun ⟨x, u, hu, hv⟩ =>
      hnv ⟨x, u, by change Ω'.bindings[π_b.pos]? = _; rw [hbind, List.getElem?_set_ne (Ne.symm hne)]; exact hu, hv⟩
    have ha' : a ∉ Ω_f.hidden := fun h => ha (List.mem_toFinset.mpr h)
    rcases (hmemH α₀).mp (List.mem_toFinset.mp hhα) with hα | hα
    · exact HasType.mono (hle₀.kill _) (hv₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀
        (List.mem_toFinset.mpr hα)
        (fun h => ha' ((hmemH a).mpr (.inl (List.mem_toFinset.mp h))))
        (fun h => hfa (hfrK h)))
    · have hfz : α₀ ∉ (hideBase Γ γss.flatten).frozen := fun h => by
        have : α₀ ∈ γss.flatten.toFinset ∩ (hideBase Γ γss.flatten).frozen :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hα, h⟩
        rw [h₀.notFrozen] at this
        simp at this
      exact HasType.mono (hle₀.kill _) (hO₀ π_b ℓ' α₀ a τ_p_0 τ_p w
        ⟨hr₀, hnv₀, ho₀, fun hm => hHnh α₀ hα (List.mem_toFinset.mp hm),
         fun hm => ha' ((hmemH a).mpr (.inl (List.mem_toFinset.mp hm))), .inr hfz⟩)
  /- round m57: the initial lifetimes BC sees in the current frame of `Ω'` avoid `H`
     (`Env.initLfts_avoid_write_m57D`, in the source's context, from the pins `hdvp`) -/
  have hinitC : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.initLfts, a ∉ γss.flatten := by
    have hnvc : ∀ e, (Value.bot (some (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' vN))
        (.mutBorrow (some β) τ_p' v₀.toBC)).visibleChildAt e = none := fun e => by
      cases e with
      | _ => rfl
    have hdvp' : Env.DeadVisiblePinned γss.flatten Ω' :=
      hdvp.write_opaque hw hnvc (fun _ _ _ _ _ _ he => by cases he)
    exact Env.initLfts_avoid_write_m57D hwf (fun a ha => h₀.live (List.mem_toFinset.mpr ha))
      h₀.noIn hhidΓ₀ hup₀ hw hnvc rfl
      (fun x w hm a ha => ⟨hviews x w hm a ha, fun hah =>
        hhw''.not_mem_named (Env.mem_bindings_of_mem_curFrame hm) a ha
          ((hmemH a).mpr (.inl hah))⟩)
      (fun x w hm b hb c hc hle => by
        rw [hh.upOut_base] at hc
        rcases hmemb (Env.mem_bindings_of_mem_curFrame hm) with hm' | ⟨-, rfl⟩
        · rcases Finset.mem_union.mp hc with hΩ | hU
          · exact hup₀.2.1 c hΩ b hle x w hm' hb
          · exact hU_vis c hU b hle x w hm' hb
        · rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset hb) with hb' | hb'
          · rcases Finset.mem_union.mp hc with hΩ | hU
            · exact hup₀.2.1 c hΩ b hle p.var root₁ (List.mem_of_getElem? hget) hb'
            · exact hU_vis c hU b hle p.var root₁ (List.mem_of_getElem? hget) hb'
          · simp [Value.toBC, BC.Ty.lifetimes] at hb') hdvp'
  have hlenO : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    change Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
    rw [hΩ']
    exact Env.curFrame_bindings_length_update Ω π.pos root'
  have houtO : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω_f.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => by change Ω'.bindings[j]? = Ω.bindings[j]?; rw [hbind, List.getElem?_set_ne (by omega)]
  have hγfrO : ∀ a ∈ γss.flatten, a ∉ (hideBase Γ γss.flatten).frozen := fun a ha hf => by
    rw [hh.base_frozen] at hf
    exact (Finset.eq_empty_iff_forall_notMem.mp hh.notFrozen a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hf⟩)
  have hfrO : ∀ a, a ∉ Γ_f.frozen →
      a ∉ (hideBase Γ γss.flatten).frozen := fun a h h' => h (hfrK h')
  have hCO : ∀ a, Env.chain Ω a ⊆ Env.chain Ω_f a :=
    Env.chain_mono (fun a ha => (hmemH a).mpr (.inl ha)) (fun q hq => (hmemA q).mpr (.inl hq))
  have hloF : Env.LoansLandedOuter D Γ_f Ω_f := by
    have hlo₀ : Env.LoansLandedOuter D (hideBase Γ γss.flatten) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
    exact hlo₀.of_outer_m90I hlenO houtO (fun a ha => by
        rcases (hmemH a).mp ha with h' | h'
        · exact .inl h'
        · exact .inr (hγfrO a h'))
      hfrO hCO
  have hploF : Env.PromiseLandedOuter D Γ_f Ω_f := by
    have hplo₀ : Env.PromiseLandedOuter D (hideBase Γ γss.flatten) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter
    exact hplo₀.of_outer_m90I hlenO houtO (fun a ha => by
        rcases (hmemH a).mp ha with h' | h'
        · exact .inl h'
        · exact .inr ⟨h₀.live (List.mem_toFinset.mpr h'), hγfrO a h'⟩)
      hfrO hKΓ₀ hCO
  have hpkH : Env.OuterProtKillFormsH_m281I D Δ Γ_f (Env.consAnonList [] Ω_f) := by
    rw [hcons]
    have hancS : ∀ q ∈ Ω.anchors, q ∈ Ω_f.anchors := fun q hq => (hmemA q).mpr (.inl hq)
    have hcurlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := hlenO
    have hpb : ∀ α₀, α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ_f Ω_f →
        α₀ ∈ Env.prot (hideBase Γ γss.flatten) Ω := by
      intro α₀ hα hp
      obtain ⟨s₀, hs, ht⟩ := Env.mem_reach.mp hp
      have key : ∀ t, Relation.TransGen (Env.AnchorStep Ω_f) s₀ t → t ∈ γss.flatten ∨
          ∃ ζ ∈ (hideBase Γ γss.flatten).live, Relation.TransGen (Env.AnchorStep Ω) ζ t := by
        intro t ht
        induction ht with
        | single hst =>
            rcases (hmemA _).mp (Env.anchorStep_iff.mp hst) with hq | ⟨-, hq⟩
            · exact .inr ⟨s₀, hKΓ₀ s₀ hs, .single (Env.anchorStep_iff.mpr hq)⟩
            · exact .inl hq
        | tail _ hst ih =>
            rcases (hmemA _).mp (Env.anchorStep_iff.mp hst) with hq | ⟨-, hq⟩
            · rcases ih with hm | ⟨ζ, hζ, hr'⟩
              · exact .inr ⟨_, h₀.live (List.mem_toFinset.mpr hm),
                  .single (Env.anchorStep_iff.mpr hq)⟩
              · exact .inr ⟨ζ, hζ, hr'.tail (Env.anchorStep_iff.mpr hq)⟩
            · exact .inl hq
      rcases key _ ht with h | ⟨ζ, hζ, hr'⟩
      · exact absurd hα (hHnh α₀ h)
      · exact Env.mem_reach.mpr ⟨ζ, hζ, hr'⟩
    have hrb : ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
        {τ_p_0 τ_p : BC.Ty} {w : Value}, Ω_f.OutsideCurFrame π_b →
        EnvRead Ω_f π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω_f.VisiblePath π_b →
        EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Ω.OutsideCurFrame π_b ∧
          ¬ Ω.VisiblePath π_b := by
      intro π_b ℓ' α₀ α τ_p_0 τ_p w ho hr hnv
      unfold Env.OutsideCurFrame at ho
      have hne : π_b.pos ≠ π.pos := fun h => by omega
      refine ⟨?_, by unfold Env.OutsideCurFrame; omega, fun ⟨x, u, hu, hv⟩ =>
        hnv ⟨x, u, by change Ω'.bindings[π_b.pos]? = _; rw [hbind, List.getElem?_set_ne (Ne.symm hne)]; exact hu, hv⟩⟩
      cases forget_envRead_withUp_iff.mp hr with
      | base hl' hr' =>
          rw [hΩ', Env.lookup_update_ne (Ne.symm hne)] at hl'
          exact .base hl' hr'
    exact hide_outerProtKillFormsH_m287A hle₀ hmemH hHnh hγfrO
      (Env.frz_mono_of_anchors hfrK hancS)
      hpb hrb (hcons Ω ▸ hinv.fks2.outer) (hcons Ω ▸ hinv.fksViewKillProt)
      (hcons Ω ▸ hinv.outerProtKillFormsH)
  have hinv' : Env.SimInvariant D Δ Γ_f [] Ω_f :=
    hpre.toSimHO_m90I hvf' ⟨hk.pmbAnchorsHidden, hk.phiFoldExists, .of_deadFormsOuter hdfo'⟩
      (by simpa only [Env.consAnonList_nil] using hloF)
      (by simpa only [Env.consAnonList_nil] using hploF) (hks := ⟨hopk, hpk, hpkH⟩)
      (hfva := by
        rw [hcons]
        have hfva_u : Env.FksViewHidUnprot_m112D D Δ (hideBase Γ γss.flatten) Ω_u := by
          intro π_b ℓ' α₀ a τ_p_0 τ_p w hr' hnv' hne' hcase
          rw [hctx_u]
          refine (show Env.FksViewHidUnprot_m112D D Δ (hideBase Γ γss.flatten) Ω by
              simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot)
            π_b ℓ' α₀ a τ_p_0 τ_p w (forget_envRead_withUp_iff.mp hr') hnv' hne' ?_
          rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact .inl ⟨h1, h2, fun hi => h3 (forget_insideFoldedHidingChain_withUp_iff.mpr hi)⟩
          · exact .inr ⟨h1, h2, fun hi => h3 (forget_insideFoldedHidingChain_withUp_iff.mpr hi)⟩
        exact forget_fksVH_m272B hfva_u hget hl hmr (hu _ hl) hvis hw_f hrel
          (fun _ _ _ _ _ _ _ _ _ h => hseq.read_folded h) hmemH
          (fun a ha => hprot (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
          (fun a ha => hprot (Finset.mem_union_left _ ha))
          (fun a ha hi => (hcons Ω ▸ hinv.hiddenPinned :
              Ω.HiddenPinned (hideBase Γ γss.flatten)) p.var root₁ (List.mem_of_getElem? hget)
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hi⟩))
          (fun a ha => hhw.not_mem_named (List.mem_of_getElem? hget) a ha)
          (fun a _ h => Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz))
            (fun q hq => (hmemA q).mpr (.inl hq)) a h) hle₀_u)
      (hou := by
        simpa only [Env.consAnonList_nil] using
          (show Env.MembersUnexposed_m210C D (hideBase Γ γss.flatten) Ω by
            simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).of_outFrames_m244B houtF
            (Env.memLfts_m210C_subset_hide_m248B hKΓ₀ hfrK hmemA
              fun γ hγ => h₀.live (List.mem_toFinset.mpr hγ)))
      (hnf := by
        simpa only [Env.consAnonList_nil] using
          (show Env.OuterNFSyn_m349I (hideBase Γ γss.flatten) Ω by
            simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).of_outFrames_m354A
            (congrArg Env.bindings houtF) hfrK
            (Env.frz_mono_of_anchors hfrK fun q hq => (hmemA q).mpr (.inl hq))
            (Env.chain_sub_m354A (fun z hz => (hmemH z).mpr (.inl hz))
              (fun q hq => (hmemA q).mpr (.inl hq))))
      (hrb := by
        rw [Env.consAnonList_nil]
        have hrb_w := hinv.rbNil_m418B.hide hwf hhw h₀.live h₀.noIn hupγ
          (EnvWrite.forget_rbBack_m418B hseq hold hw) fun y hy =>
            ((hmemH y).mp hy).imp_right List.mem_toFinset.mpr
        intro π_b res ℓ' α₀ α τ_p τs' β₀ β' τ_f_0 τ_f hr' hβ'
        exact hrb_w π_b res ℓ' α₀ α τ_p τs' β₀ β' τ_f_0 τ_f (forget_envRead_withUp_iff.mp hr') hβ')
      (hmb := by
        simpa only [Env.consAnonList_nil] using
          (show Env.OuterMbSyn_m353I (hideBase Γ γss.flatten) Ω by
            simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).of_outFramesSub_m367B
            (congrArg Env.bindings houtF) hfrK (fun z hz => (hmemH z).mpr (.inl hz))
            (fun q hq => (hmemA q).mpr (.inl hq)))
      (hpin2V := hp2V)
  have hvfΓ₀ : ∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ Ω → Env.VarPayloadsFrozen Γ₀ Ω_f :=
    fun Γ₀ hvf => show Env.VarPayloadsFrozen Γ₀ Ω' from
      hvf.write hw hmr.var_not_mem fun w hw' => hvf.read hold w (by
        simpa [Call.varPayloads, hseq.varPayloads] using hw')
  have hsub_f : BC.Env.Subtype D Δ.toBC Γ_f Ω_f.toBC (Ω_r'.substSymbolicIds η.symm) := by
    rw [BC.Env.Subtype.iff_forall₂]
    exact ((BC.Env.Subtype.iff_forall₂.mp (hsub (Γ.kill γss.flatten.toFinset))).imp
      fun _ _ hp => ⟨hp.1, hp.2.mono hK_le_Γf⟩)
  exact ⟨Ω_f, hreorg, hinv', hsub_f, ⟨π, _, Ω', rfl, hw, hlt, hmr.var_not_mem, hvfΓ₀⟩, houtF,
    fun q hq => (hmemA q).mpr (.inl hq), hmemH,
    fun q hq => (hmemA q).mp hq, rfl⟩

/-- **BC Reorg-Forget-MutableBorrow hiding `H ≠ ∅`** (lemma 14): `reorganization_forget_hide_core_write`
    without its write (after policy P's pins `hdvp`). -/
theorem reorganization_forget_hide_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env} {p : BC.Place} {π_r : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Ty}
    {n : Nat} {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Ty}
    (η : Equiv.Perm SymbolicId) (hh : HideCtx Γ γss.flatten)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γss.flatten) [] Ω)
    (hdvp : Env.DeadVisiblePinned γss.flatten Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut (.mutBorrow (some β) τ_p τ_c) π_r)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n) (h0 : τs[0] = τ_c)
    (hsteps : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath τs[k] Pis[k] ∧
      BC.Ty.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ.toBC (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hfolds : ∀ k (hk : k < υs'.length), υs'[k].ValidLifetimes Γ)
    (hnd : γss.flatten.Nodup) (hβ : β ∉ γss.flatten.toFinset)
    (hkill : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅ τs[n] τ_p)
    (hforg : BC.Forgettable D Δ.toBC (Γ.extendConstraints (γss.flatten.toFinset.image
      (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) π_r (.bot (.mutBorrow (some β) τ_p τ_c)) Ω_r')
    (hvalid : BC.Env.ValidLifetimes (Γ.kill γss.flatten.toFinset) Ω_r')
    (hupγ : ∀ c ∈ Ω.upConstraints, c.longer ∉ γss.flatten.toFinset)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γss.flatten, ∀ α,
      BC.LftLe (hideBase Γ γss.flatten) (some c.longer) (some α) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → α ∉ v.toBC.lifetimes) :
    let U := HideCtx.upOut Γ γss.flatten
    let Γ_f := (Γ.kill γss.flatten.toFinset).extendConstraints
      (U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint)))
    ∃ Ω_f, Reorg D Δ (hideBase Γ γss.flatten) Ω Γ_f Ω_f ∧
      Env.SimInvariant D Δ Γ_f [] Ω_f ∧
      BC.Env.Subtype D Δ.toBC Γ_f Ω_f.toBC (Ω_r'.substSymbolicIds η.symm) ∧
      (∀ a, a ∈ Ω_f.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γss.flatten) ∧
      (∀ q ∈ Ω_f.anchors, q ∈ Ω.anchors ∨ (q.1 = β ∧ q.2 ∈ γss.flatten)) ∧
      Ω_f.upConstraints = Ω.upConstraints ∪ U := by
  obtain ⟨Ω_f, hr, hinv', hsub, -, -, -, hmemH, hmemA, hup_f⟩ :=
    reorganization_forget_hide_core_write η hh hinv hdvp hacc
      hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hsteps hfolds hnd hβ hkill hforg hwrite hvalid hupγ hU_vis
  exact ⟨Ω_f, hr, hinv', hsub, hmemH, hmemA, hup_f⟩

end BorrowCheck.LLBCA

end
