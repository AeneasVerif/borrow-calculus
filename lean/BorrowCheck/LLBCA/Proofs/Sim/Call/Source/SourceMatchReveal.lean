/-
  The simulation of BC's `Eval-Match-Adt` on a constructor with existential lifetimes
  (`doc/BC/14-statements.typ`), at the level of the namespace-renamed BC views: BC picks
  fresh lifetimes `γ⃗_c` for the existentials, LLBCα reveals the hidden list `η⃗` of the matched
  value (`revealPlace_sim`); the BC branch is moved from `γ⃗_c` to `η⃗` by a BC
  Reorg-SubstLifetimes swapping the two lists, up to layout.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementBranches
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.RevealPlace
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedReorganization

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- BC writes commute with lifetime renaming. -/
theorem bcWrite_substLifetimes {v new out : BC.Value} {P : BC.PathElems}
    (h : BC.Write v P new out) (σ : Lifetime → Lifetime) :
    BC.Write (v.substLifetimes σ) P (new.substLifetimes σ) (out.substLifetimes σ) := by
  induction h with
  | base hp ho => subst ho; exact .base hp rfl
  | derefBox hv hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes]
      exact .derefBox rfl hp rfl ih
  | derefMutBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
      exact .derefMutBorrow rfl hp rfl ih
  | derefShrBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
      exact .derefShrBorrow rfl hp rfl ih
  | mutLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
      exact .mutLoan rfl hp rfl ih
  | shrLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
      exact .shrLoan rfl hp rfl ih
  | resLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
      exact .resLoan rfl hp rfl ih
  | fieldTuple hv hg hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, List.map_set]
      exact .fieldTuple rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp rfl ih
  | fieldCons hv hg hp ho hi ih =>
      subst hv; subst ho
      simp only [BC.Value.substLifetimes, List.map_set]
      exact .fieldCons rfl
        (by simp only [List.getElem?_map, hg, Option.map_some]) hp rfl ih

theorem bcEnv_lookup_substLifetimes (Ω : BC.Env) (σ : Lifetime → Lifetime) (i : Nat) :
    (Ω.substLifetimes σ).lookup i = (Ω.lookup i).map (BC.Value.substLifetimes σ) := by
  simp [BC.Env.lookup, BC.Env.substLifetimes, List.getElem?_map, Option.map_map,
    Function.comp_def]

theorem bcEnv_update_substLifetimes (Ω : BC.Env) (σ : Lifetime → Lifetime) (i : Nat)
    (v : BC.Value) :
    (Ω.update i v).substLifetimes σ = (Ω.substLifetimes σ).update i (v.substLifetimes σ) := by
  cases h : Ω.bindings[i]? with
  | none => simp [BC.Env.update, BC.Env.substLifetimes, List.getElem?_map, h]
  | some p => simp [BC.Env.update, BC.Env.substLifetimes, List.getElem?_map, h, List.map_set]

/-- BC environment writes commute with lifetime renaming. -/
theorem bcEnvWrite_substLifetimes {Ω Ω' : BC.Env} {π : BC.Path} {v : BC.Value}
    (h : BC.EnvWrite Ω π v Ω') (σ : Lifetime → Lifetime) :
    BC.EnvWrite (Ω.substLifetimes σ) π (v.substLifetimes σ) (Ω'.substLifetimes σ) := by
  cases h with
  | base hl hw he =>
      subst Ω'
      exact .base (by simp only [bcEnv_lookup_substLifetimes, hl, Option.map_some])
        (bcWrite_substLifetimes hw σ) (bcEnv_update_substLifetimes _ _ _ _)

/-- The existence of a BC write only depends on the path. -/
theorem bcWrite_exists {v new out : BC.Value} {P : BC.PathElems}
    (h : BC.Write v P new out) (new' : BC.Value) : ∃ out', BC.Write v P new' out' := by
  induction h with
  | base hp _ => exact ⟨_, .base hp rfl⟩
  | derefBox hv hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .derefBox hv hp rfl h⟩
  | derefMutBorrow hv hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .derefMutBorrow hv hp rfl h⟩
  | derefShrBorrow hv hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .derefShrBorrow hv hp rfl h⟩
  | mutLoan hv hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .mutLoan hv hp rfl h⟩
  | shrLoan hv hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .shrLoan hv hp rfl h⟩
  | resLoan hv hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .resLoan hv hp rfl h⟩
  | fieldTuple hv hg hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .fieldTuple hv hg hp rfl h⟩
  | fieldCons hv hg hp _ _ ih =>
      obtain ⟨o, h⟩ := ih
      exact ⟨_, .fieldCons hv hg hp rfl h⟩

theorem bcEnvWrite_exists {Ω Ω' : BC.Env} {π : BC.Path} {v : BC.Value}
    (h : BC.EnvWrite Ω π v Ω') (v' : BC.Value) : ∃ Ω'', BC.EnvWrite Ω π v' Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o, hw'⟩ := bcWrite_exists hw v'
      exact ⟨_, .base hl hw' rfl⟩

/-- Layout-equivalent environments are subtypes of each other, in any context; the target keeps
    valid lifetimes. -/
theorem bcEnvSubtype_of_layout {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω_r : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ ∧ p.2.AllValidLifetimes Γ)
    (hl : BC.Env.LayoutEquivalent D Ω Ω_r)
    (hwr : ∀ q ∈ Ω_r.bindings, q.2.WellFormedV D Δ) :
    BC.EnvSubtype D Δ Γ Ω Ω_r ∧ BC.Env.AllValidLifetimes Γ Ω_r := by
  unfold BC.Env.LayoutEquivalent at hl
  unfold BC.EnvSubtype BC.Env.AllValidLifetimes
  generalize Ω.bindings = ps at *
  generalize Ω_r.bindings = qs at *
  induction hl with
  | nil => exact ⟨.nil, fun p hp => (List.not_mem_nil hp).elim⟩
  | @cons p q ps qs hp hs ih =>
      obtain ⟨hw₀, hv₀⟩ := hw p (List.mem_cons_self ..)
      have hw₁ := hwr q (List.mem_cons_self ..)
      obtain ⟨ht, hv⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun q hq => hwr q (List.mem_cons_of_mem _ hq))
      refine ⟨.cons ⟨hp.1, (hp.2.subtypeV hD Δ Γ ∅ hw₀ hw₁).1⟩ ht, ?_⟩
      intro p hm
      rcases List.mem_cons.mp hm with he | hm
      · subst p
        exact (hp.2.allValidLifetimes Γ).mp hv₀
      · exact hv p hm

/-- A BC block evaluated after a reorganization is evaluated before it. -/
theorem bcEvalBlock_of_reorg {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (hr : BC.Reorg D Δ Γ Ω Γ' Ω') (hb : BC.EvalBlock D Δ Γ' Ω' b Out) :
    BC.EvalBlock D Δ Γ Ω b Out := by
  cases hb with
  | empty he hreorg ho => exact .empty he (hr.trans hreorg) ho
  | seq he hreorg hh ht hx ho => exact .seq he (hr.trans hreorg) hh ht hx ho

/-- `Γ ∪ {β⃗, ∅}`: the extension by lifetimes without constraints adds them to the live set. -/
theorem bcLftCtx_extend_nil_eq (Ξ : BC.LftCtx) (βs : List Lifetime) :
    (Ξ.extend βs []).live = Ξ.live ∪ βs.toFinset ∧ (Ξ.extend βs []).frozen = Ξ.frozen ∧
      (Ξ.extend βs []).constraints = Ξ.constraints := by
  simp [BC.LftCtx.extend, BC.LftCtx.killSet]

/-- Renaming the revealed hidden list `η⃗` onto `γ⃗` (fresh for `toBC(Γ)`) maps the BC view of
    the revealed context to `toBC(Γ) ∪ {γ⃗}`. -/
theorem revealSet_toBC_substLifetimes {Γ : LftCtx} {ηs γs : List Lifetime}
    {σ : Lifetime → Lifetime}
    (hctx : Γ.HiddenCtxWf) (hctx₁ : (Γ.revealSet ηs.toFinset).HiddenCtxWf)
    (hηH : ηs.toFinset ⊆ Γ.hidden) (hmap : ηs.map σ = γs)
    (hfix : ∀ x ∈ Γ.toBC.lifetimes, σ x = x) :
    BC.LftCtx.substLifetimes σ (Γ.revealSet ηs.toFinset).toBC = Γ.toBC.extend γs [] := by
  obtain ⟨hl, hf, hc⟩ := bcLftCtx_extend_nil_eq Γ.toBC γs
  have hlive : Γ.toBC.live = Γ.live \ Γ.hidden := hctx.toBC_live
  have hfixL : ∀ x ∈ Γ.toBC.live, σ x = x := fun x hx =>
    hfix x (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx))
  have hfixF : ∀ x ∈ Γ.frozen, σ x = x := fun x hx =>
    hfix x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (hctx.toBC_frozen ▸ hx)))
  have hfixC : ∀ c ∈ Γ.constraints, BC.LftConstraint.substLifetimes σ c = c := by
    intro c hc'
    have hc₂ : c ∈ Γ.toBC.constraints := hctx.toBC_constraints ▸ hc'
    have h₁ := hfix c.shorter (by
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inl ⟨c, hc₂, rfl⟩))
    have h₂ := hfix c.longer (by
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact Or.inr (Or.inr ⟨c, hc₂, rfl⟩))
    simp only [BC.LftConstraint.substLifetimes, h₁, h₂]
  apply bcLftCtx_ext
  · rw [hl]
    change (Γ.revealSet ηs.toFinset).toBC.live.image σ = _
    rw [hctx₁.toBC_live]
    ext y
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨hx, hxh⟩, rfl⟩
      by_cases hxη : x ∈ ηs
      · exact Or.inr (hmap ▸ List.mem_map_of_mem hxη)
      · have hxH : x ∉ Γ.hidden := fun h => hxh (by
          simp only [LftCtx.revealSet, Finset.mem_sdiff, List.mem_toFinset]
          exact ⟨h, hxη⟩)
        have hxv : x ∈ Γ.toBC.live := hlive ▸ Finset.mem_sdiff.mpr ⟨hx, hxH⟩
        rw [hfixL x hxv]
        exact Or.inl hxv
    · rintro (hy | hy)
      · refine ⟨y, ⟨?_, ?_⟩, hfixL y hy⟩
        · exact (Finset.mem_sdiff.mp (hlive ▸ hy)).1
        · intro hyh
          simp only [LftCtx.revealSet, Finset.mem_sdiff] at hyh
          exact (Finset.mem_sdiff.mp (hlive ▸ hy)).2 hyh.1
      · rw [← hmap] at hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        refine ⟨x, ⟨hctx.1 (hηH (List.mem_toFinset.mpr hx)), ?_⟩, rfl⟩
        simp only [LftCtx.revealSet, Finset.mem_sdiff, List.mem_toFinset, not_and, not_not]
        exact fun _ => hx
  · rw [hf, hctx.toBC_frozen]
    change (Γ.revealSet ηs.toFinset).toBC.frozen.image σ = _
    rw [hctx₁.toBC_frozen]
    change Γ.frozen.image σ = Γ.frozen
    conv_rhs => rw [← Finset.image_id (s := Γ.frozen)]
    exact Finset.image_congr (fun x hx => hfixF x hx)
  · rw [hc, hctx.toBC_constraints]
    change (Γ.revealSet ηs.toFinset).toBC.constraints.image _ = _
    rw [hctx₁.toBC_constraints]
    change Γ.constraints.image (BC.LftConstraint.substLifetimes σ) = Γ.constraints
    conv_rhs => rw [← Finset.image_id (s := Γ.constraints)]
    exact Finset.image_congr (fun c hc' => hfixC c hc')

/-- The bindings of a namespace-renamed BC view have valid lifetimes in `toBC(Γ)`. -/
theorem image_allValid_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols ν).bindings, q.2.AllValidLifetimes Γ.toBC := by
  intro p hp
  refine hi.hiddenCtxWf.allValid_toBC ?_ (hi.toBC_avoids ν p hp)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hw := hi.core.wellFormedAndLive.bindingsWf (b, v) hmem
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (allValidLifetimes_substSymbols ν Γ v.toBC).mpr
        (toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl)

/-- **BC's Eval-Match-Adt on a constructor with existential lifetimes, simulated.** BC
    writes the constructor view at its fresh lifetimes `γ⃗` and runs the branch in
    `toBC(Γ) ∪ {γ⃗}`. LLBCα reveals the hidden list `η⃗` of the matched value and unfolds it
    (`revealPlace_sim`); the branch of BC moves to the revealed context by a BC
    Reorg-SubstLifetimes exchanging `η⃗` and `γ⃗` (both fresh for `toBC(Γ)`), up to layout. -/
theorem source_match_reveal
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {c : Nat} {cons : Bool}
    {αs' : Option (List (Option Lifetime))} {τs' : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {π_v : Path}
    {γs : List Lifetime} {Ω_r : BC.Env}
    (S : Finset SymbolId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c ≠ [])
    (hpl : Place Γ E p .immut (.adt T c cons αs' τs' vs ηs τ_h_0?) π_v)
    (hns : BC.EnvNoShared (E.toBCWithSymbols ν) π)
    (hfresh : BC.Fresh (T_d.ctorExists c).length γs Γ.toBC.lifetimes)
    (hw : BC.EnvWrite (E.toBCWithSymbols ν) π
      (.cons T c τs (T_d.fieldTypes c αs τs (γs.map some))) Ω_r) :
    ∃ (E' : Env) (η : SymbolId → SymbolId),
      Reorg D Δ Γ E (Γ.revealSet ηs.toFinset) E ∧
      Place (Γ.revealSet ηs.toFinset) E p .immut (.adt T c cons αs' τs' vs ηs τ_h_0?) π_v ∧
      RawRefine D Δ (Γ.revealSet ηs.toFinset) E E' ∧
      Env.SimInvariant D Δ (Γ.revealSet ηs.toFinset) [] E' ∧
      Function.Injective η ∧ NamespaceAgrees S ν η ∧
      ∀ (b : BC.Block) (Out : Set BC.Outcome),
        BC.EvalBlock D Δ.toBC (Γ.toBC.extend γs []) Ω_r b Out →
        BC.EvalBlock D Δ.toBC (Γ.revealSet ηs.toFinset).toBC (E'.toBCWithSymbols η) b Out := by
  have hwfE : Env.WellFormedAndLive D Δ Γ E := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  have hctx := hi.hiddenCtxWf
  -- well-formedness of BC's branch environment
  have hwΩ : ∀ q ∈ (E.toBCWithSymbols ν).bindings, q.2.WellFormedV D Δ.toBC := fun q hq =>
    ⟨(hwfE.toBCWithSymbols_wellFormedL ν q hq).2, (hwfE.toBCWithSymbols_wellFormedL ν q hq).1⟩
  have hwroot := envAccess_wellFormed hwΩ ha
  have hwr : ∀ q ∈ Ω_r.bindings, q.2.WellFormedV D Δ.toBC :=
    envWrite_wellFormed hD hw (envAccess_read ha) hwΩ (unfold_cons_compat_at hD hd hc hwroot)
  -- the identity namespace
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha hns hw
  have ha₀ := ha.substSymbols η.symm
  simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] at ha₀
  have hco : (do let a ← αs; pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
    clear ha ha₀ hwroot hw hwr
    induction αs with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, ← ih]
        rfl
  rw [← hco] at ha₀
  have hns₀ : BC.EnvNoShared E.toBC π := by
    have h := bcEnvNoShared_substSymbols hns η.symm
    rwa [toBCWithSymbols_perm_pullback] at h
  have hw₀ := hw.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hw₀
  have hnew := unfold_cons_rename_layout_at (γs := γs.map some) η.symm hD hd hc hwroot.2 hwroot.1
  obtain ⟨W₀, hW₀, hlayW⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  obtain ⟨Ω_c, hwc⟩ := bcEnvWrite_exists hW₀
    (.cons T c (τs.map (BC.Value.substSymbols η.symm))
      (T_d.fieldTypes c αs (τs.map (BC.Value.substSymbols η.symm)) (ηs.map some)))
  obtain ⟨E', hreorg, hplace, hrefine, hi', hbc, hηnd, hηH, hηlen, -, -⟩ :=
    revealPlace_sim hD hi ha₀ hd hpl hns₀ hwc
  -- the renaming exchanging `η⃗` and `γ⃗`
  have hlivesub : ∀ x ∈ Γ.toBC.lifetimes, x ∈ Γ.live ∧ x ∉ Γ.hidden := fun x hx =>
    hctx.toBC_live_iff.mp (BC.LftCtx.lifetimes_sub_live _ x hx)
  have hfreshη : BC.Fresh (T_d.ctorExists c).length ηs Γ.toBC.lifetimes := by
    refine ⟨hηlen hex, hηnd, Finset.eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    exact (hlivesub x hx₂).2 (hηH hx₁)
  obtain ⟨σ, hmap, hfixσ⟩ := BC.Fresh.exists_perm hfreshη hfresh
  have hfixσs : ∀ x ∈ Γ.toBC.lifetimes, σ.symm x = x := fun x hx =>
    (Equiv.symm_apply_eq σ).mpr (hfixσ x hx).symm
  have hmaps : γs.map σ.symm = ηs := by
    rw [← hmap, List.map_map]
    conv_rhs => rw [← List.map_id ηs]
    exact List.map_congr_left (fun x _ => σ.symm_apply_apply x)
  -- the lifetimes of the BC view of `E` are visible
  have hwE₀ : ∀ q ∈ E.toBC.bindings, q.2.WellFormedL D Δ.toBC ∧ q.2.Closed := fun q hq =>
    ⟨hwfE.toBC_wellFormedL q hq, hwfE.toBC_closed q hq⟩
  have hallE : ∀ q ∈ E.toBC.bindings, ∀ x ∈ q.2.lifetimes, x ∈ Γ.toBC.lifetimes := by
    intro q hq x hx
    have hq' : q ∈ (E.toBCWithSymbols id).bindings := by rwa [Env.toBCWithSymbols_id]
    have hlv := BC.Value.AllValidLifetimes.live_of_mem q.2 (image_allValid_toBC hi id q hq') hx
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hlv)
  have hR1 : BC.Env.LayoutEquivalent D E.toBC (E.toBC.substLifetimes σ.symm) :=
    bcEnv_layout_substLifetimes hD hwE₀ (fun q hq x hx => hfixσs x (hallE q hq x hx))
  -- the accessed header has visible lifetimes
  have hhead : ∀ x ∈ (BC.Value.adt T (αs.map BC.LftVar.ofOpt)
      (τs.map (BC.Value.substSymbols η.symm))).lifetimes, x ∈ Γ.toBC.lifetimes := by
    rw [hco] at ha₀
    cases ha₀ with
    | base hf hl hacc hπ =>
        obtain ⟨⟨y, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
        simp only at he
        subst he
        intro x hx
        exact hallE _ (List.mem_of_getElem? hget) x (BC.Access.lifetimes_subset hacc hx)
  have hwhead : (BC.Value.adt T (αs.map BC.LftVar.ofOpt)
      (τs.map (BC.Value.substSymbols η.symm))).WellFormedV D Δ.toBC := by
    rw [hco] at ha₀
    exact envAccess_wellFormed (fun q hq => ⟨(hwE₀ q hq).2, (hwE₀ q hq).1⟩) ha₀
  -- the constructor views at `η⃗` and at `γ⃗` agree up to the renaming, up to layout
  obtain ⟨⟨U_d, hu, hαlen, hτlen⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp hwhead
  have hU := hd.unique hu
  subst U_d
  set τs₀ := τs.map (BC.Value.substSymbols η.symm) with hτs₀
  have hαfix : αs.map (Option.map σ.symm) = αs := by
    conv_rhs => rw [← List.map_id αs]
    refine List.map_congr_left fun a ha => ?_
    cases a with
    | none => rfl
    | some x =>
        have hx : x ∈ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs₀).lifetimes := by
          simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset,
            List.mem_flatMap, List.mem_map]
          exact Or.inl ⟨_, ⟨some x, ha, rfl⟩, by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩
        simp only [Option.map_some, id_eq, hfixσs x (hhead x hx)]
  have hτfix : ∀ τ ∈ τs₀, ∀ x ∈ τ.lifetimes, σ.symm x = x := by
    intro τ hτ x hx
    refine hfixσs x (hhead x ?_)
    simp only [BC.Value.lifetimes, Finset.mem_union, BC.Values.mem_foldl_lifetimes_iff,
      Finset.notMem_empty, false_or]
    exact Or.inr ⟨τ, hτ, hx⟩
  have hR2 : BC.Value.LayoutEquivalent D
      (.cons T c τs₀ (T_d.fieldTypes c αs τs₀ (ηs.map some)))
      ((BC.Value.cons T c τs₀ (T_d.fieldTypes c αs τs₀ (γs.map some))).substLifetimes σ.symm) := by
    have hft := BC.TypeDecl.fieldTypes_substLifetimes (σ := σ.symm)
      (rfl : T_d.fieldTypes c αs τs₀ (γs.map some) = _)
    have hγ : (γs.map some).map (Option.map σ.symm) = ηs.map some := by
      rw [List.map_map, ← hmaps, List.map_map]
      rfl
    rw [hαfix, hγ] at hft
    simp only [BC.Value.substLifetimes]
    rw [← hft]
    refine unfold_cons_layout_at hD hd hwhead ?_ (by simp) ?_
    · refine BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hαlen, by simpa using hτlen⟩, ?_⟩
      intro τ hτ
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact BC.Value.WellFormedL.substLifetimes σ.symm (hargs τ₀ hτ₀).2
    · intro i hi
      have hmem : τs₀[i] ∈ τs₀ := List.getElem_mem hi
      simp only [List.getElem_map]
      rw [BC.Value.substLifetimes_eq_mapOpt]
      exact BC.Value.layoutEquivalent_mapOptLifetimes hD rfl _ (hargs _ hmem).2
        (hargs _ hmem).1 (fun x hx => by simp [hτfix _ hmem x hx])
  -- the write of the LLBCα view is the renamed write of BC's view, up to layout
  have hWσ := bcEnvWrite_substLifetimes hW₀ σ.symm
  obtain ⟨Ω_c', hwc', hlayC⟩ := hR1.write hR2 hWσ
  have hcc : Ω_c' = Ω_c := BC.EnvWrite.det hwc' hwc
  subst hcc
  have hlay6 : BC.Env.LayoutEquivalent D (Ω_c'.substLifetimes σ) W₀ := by
    have h := bcEnv_layout_substLifetimes_both hlayC σ
    rwa [bcEnv_substLifetimes_perm_symm] at h
  have hlay8 : BC.Env.LayoutEquivalent D ((Ω_c'.substLifetimes σ).substSymbols η) Ω_r := by
    have h := env_layout_substSymbols (hlay6.trans hlayW) η
    rwa [env_substSymbols_perm_symm] at h
  have hV : (Ω_c'.substLifetimes σ).substSymbols η = (E'.toBCWithSymbols η).substLifetimes σ := by
    rw [env_substSymbols_substLifetimes, Env.toBCWithSymbols, hbc]
  rw [hV] at hlay8
  refine ⟨E', η, hreorg, hplace, hrefine, hi', η.injective, hagree, ?_⟩
  intro b Out hb
  have hctx₁ := hi'.hiddenCtxWf
  have hΓeq := revealSet_toBC_substLifetimes hctx hctx₁ hηH hmap hfixσ
  have hwfE' : Env.WellFormedAndLive D Δ (Γ.revealSet ηs.toFinset) E' := by
    simpa only [Env.consAnonList_nil] using hi'.core.wellFormedAndLive
  have hwσ : ∀ q ∈ ((E'.toBCWithSymbols η).substLifetimes σ).bindings,
      q.2.WellFormedV D Δ.toBC ∧ q.2.AllValidLifetimes (Γ.toBC.extend γs []) := by
    intro q hq
    obtain ⟨⟨x, τ⟩, hq', rfl⟩ := List.mem_map.mp hq
    have hwq := hwfE'.toBCWithSymbols_wellFormedL η (x, τ) hq'
    refine ⟨⟨BC.Value.ClosedIn.substLifetimes σ τ hwq.2,
      BC.Value.WellFormedL.substLifetimes σ hwq.1⟩, ?_⟩
    rw [← hΓeq]
    exact BorrowCheck.BC.Value.AllValidLifetimes.substLifetimes σ τ
      (image_allValid_toBC hi' η (x, τ) hq')
  have hsub := bcEnvSubtype_of_layout hD hwσ hlay8 hwr
  have hstep₁ : BC.DirectReorg D Δ.toBC (Γ.revealSet ηs.toFinset).toBC (E'.toBCWithSymbols η)
      (Γ.toBC.extend γs []) ((E'.toBCWithSymbols η).substLifetimes σ) := by
    refine .substLifetimes σ.injective (fun α hα => hfixσ α ?_) hΓeq rfl
    rw [hctx₁.toBC_frozen] at hα
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (hctx.toBC_frozen ▸ hα))
  have hstep₂ : BC.DirectReorg D Δ.toBC (Γ.toBC.extend γs [])
      ((E'.toBCWithSymbols η).substLifetimes σ) (Γ.toBC.extend γs []) Ω_r :=
    .subtype rfl hsub.1 hsub.2
  have hr : BC.Reorg D Δ.toBC (Γ.revealSet ηs.toFinset).toBC (E'.toBCWithSymbols η)
      (Γ.toBC.extend γs []) Ω_r :=
    Relation.ReflTransGen.tail
      (b := (Γ.toBC.extend γs [], (E'.toBCWithSymbols η).substLifetimes σ))
      (Relation.ReflTransGen.single hstep₁) hstep₂
  exact bcEvalBlock_of_reorg hr hb

end BorrowCheck.LLBCA.Call

end
