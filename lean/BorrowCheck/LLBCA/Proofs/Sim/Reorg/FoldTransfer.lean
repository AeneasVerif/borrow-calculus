module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fold
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldSubtype
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **BC Fold-Cons, transferred to LLBCα Fold-Value**, at any fold anchor `ζ`: the LLBCα
    constructor application whose fields convert (in the namespace `η`) to BC's fields folds into
    the LLBCα folded value (the type arguments pulled back along `η`), its fields being typed in
    `kill(Γ_L, ζ)`, above BC's context. Used by Reorg-Fold (`ζ = ∅`) and by
    Reorg-Forget-MutableBorrow (`ζ = β`). -/
theorem FoldValue.of_bcFold {D : BC.DeclCtx} {Δ : TyVarCtx} {Γb ΓL : BC.LftCtx}
    {ζ : Option Lifetime} {γs : List Lifetime} (η : Equiv.Perm SymbolId) (hD : D.WellFormed)
    {T : String} {n : Nat} {τs fields τs' : List BC.Value} {αs' : List (Option Lifetime)}
    {υs : List Value}
    (hfold : BC.Fold D Δ.toBC Γb γs (.cons T n τs fields)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hτwf : (BC.Value.cons T n τs fields).WellFormed D Δ.toBC)
    (hlenυs : υs.length = fields.length)
    (hυk : ∀ k (hk : k < υs.length), υs[k].toBC =
      BC.Value.substSymbols η.symm (fields[k]'(hlenυs ▸ hk)))
    (hle : BC.Ctx.Le Γb (ΓL.kill ζ)) :
    FoldValue D Δ ΓL ζ γs (.adt T n true none τs υs [] none false)
      (.adt T n false
        (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) (τs'.map (BC.Value.substSymbols η.symm))))
        (τs'.map (BC.Value.substSymbols η.symm)) υs γs ζ ζ.isSome) := by
  cases hfold with
  | @cons T₀ T_d n₀ αsF τs₀ τsF fields₀ τf hv₀ hv₁ hT hn hlenα hlenτ hcompat hlenγ hnd hτf
      hlenυ hsubk =>
  cases hv₀
  injection hv₁ with _ hα hτ'
  subst hτ'
  have hαs : αs' = αsF := by
    have h := congrArg (List.map BC.LftVar.toFree?) hα
    simpa [List.map_map, Function.comp_def] using h
  subst hαs
  obtain ⟨hτswf, ⟨T_d', hT', hlenτd, -⟩, hfieldswf⟩ := BC.Value.WellFormed.cons_iff.mp hτwf
  obtain rfl := hT.unique hT'
  have hτs'wf : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ.toBC := by
    intro j hj
    have hj' : j < τs.length := hlenτ ▸ hj
    have hw := hτswf _ (List.getElem_mem hj')
    have hc := hcompat j hj'
    exact BC.Value.WellFormed.iff_closed_L.mpr
      ⟨(hc.closed_iff hD).mp (hw.closed _), (hc.wellFormedL_iff hD (hw.closed _)).mp hw.toL⟩
  have hτs'wf' : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC := by
    intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact hτs'wf j hj
  set τs'L := τs'.map (BC.Value.substSymbols η.symm) with hτs'L
  have hlenτ'd : T_d.typeVars.length = τs'.length := hlenτd.trans hlenτ
  have hok : BC.SubstWfOk D T_d Δ.toBC τs' τs'L := by
    refine ⟨hD, hlenτ'd, by simpa [hτs'L] using hlenτ'd, fun τ hτ => (hτs'wf' τ hτ).toL,
      ?_, ?_, fun τ hτ => (hτs'wf' τ hτ).closed _, ?_⟩
    · intro τ hτ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
      exact ((hτs'wf' u hu).substSymbols _).toL
    · rw [hτs'L, List.map_map]
      apply List.map_congr_left
      intro u hu
      exact ((hτs'wf' u hu).compat_substSymbols _).toShape
    · intro τ hτ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
      exact ((hτs'wf' u hu).substSymbols _).closed _
  refine .value rfl rfl hT hn hlenα (by simp [hτs'L, hlenτ]) (fun j hj => ?_) hlenγ hnd rfl
    ?_ (fun k hk hk' => ?_) (by cases ζ with
      | none => simp
      | some => simp)
  · have hj' : j < τs'.length := hlenτ ▸ hj
    simpa [hτs'L] using (hcompat j hj).substSymbols_right (hτs'wf j hj') η.symm
  · rw [hlenυs, hlenυ, ← hτf, BC.TypeDecl.length_fieldTypes]
    simp [BC.Constructor.types]
  · have hkf : k < fields.length := hlenυs ▸ hk
    have hkτ : k < τf.length := hlenυ ▸ hkf
    have hkτ' : k < (T_d.fieldTypes n αs' τs' (List.map some γs)).length := hτf ▸ hkτ
    have hs₀ : BC.Subtype D Δ.toBC (ΓL.kill ζ) ∅ fields[k]
        (T_d.fieldTypes n αs' τs' (List.map some γs))[k] := by
      have h := (hsubk k hkf).mono hle
      simp only [← hτf] at h
      exact h
    have hfw := hfieldswf _ (List.getElem_mem hkf)
    have hτfw := BC.TypeDecl.fieldTypes_wellFormed_of_args (n := n) (αs := αs')
      (γs := List.map some γs) hD hT hlenτ'd hτs'wf' k hkτ'
    have hτfLw := BC.TypeDecl.fieldTypes_wellFormed_of_args (n := n) (αs := αs')
      (γs := List.map some γs) hD hT hok.len'
      (fun τ hτ => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
        exact (hτs'wf' u hu).substSymbols _) k hk'
    have hs₁ := hs₀.substSymbols_of_compatRec hD
      (fun hw hl => hw.compat_substSymbols hl (η.symm : SymbolId → SymbolId))
      hfw.toL (hfw.closed _) (hτfw.closed _)
    have hlay := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
      (αs := αs') (γs := List.map some γs) (η.symm : SymbolId → SymbolId) hok hT hn k hkτ'
    have hs₂ := (hlay.subtype hD Δ.toBC (ΓL.kill ζ) ∅ (hτfw.substSymbols _) hτfLw).1
    unfold HasType
    rw [hυk k hk]
    exact hs₁.trans hs₂

/-- **BC Reorg-Fold hiding `γ⃗`, transferred to LLBCα.** In the namespace `η` of the simulation,
    BC's place, fold and write at `Γ` give the LLBCα place of an unfolded constructor at
    `Γ₀ = hideBase Γ γ⃗`, its Fold-Value (with the type arguments pulled back along `η`), the
    LLBCα write, the validity facts that `fold_hide_sim` needs, and the BC result. -/
theorem fold_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {p : BC.Place} {π_r : BC.Path} {τ τ' : BC.Value} {γs : List Lifetime}
    (η : Equiv.Perm SymbolId) (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut τ π_r)
    (hfold : BC.Fold D Δ.toBC Γ γs τ τ')
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols η) π_r τ' Ω_r')
    (hvalid : BC.Env.AllValidLifetimes (Γ.killSet γs.toFinset) Ω_r') :
    ∃ (π : Path) (T : String) (n : Nat) (τs τs' : List BC.Value)
      (αs' : List (Option Lifetime)) (υs : List Value) (Ω' : Env),
      Place (hideBase Γ γs) Ω p .mut (.adt T n true none τs υs [] none false) π ∧
      Ω.MutablePath π (.adt T n true none τs υs [] none false) ∧
      Ω.UnfoldedPath π ∧ PathElem.bot ∉ π.projs ∧
      FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
        (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) ∧
      EnvWrite Ω π (.adt T n false
        (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) Ω' ∧
      (∀ k (hk : k < υs.length), υs[k].toBC.AllValidLifetimes Γ) ∧
      (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').AllValidLifetimes
        (Γ.killSet γs.toFinset) ∧
      (∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ) ∧
      Ω'.toBCWithSymbols η = Ω_r' := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons Ω ▸ hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hcons Ω ▸ hinv.closedCycles
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i_r, Pi⟩ := π_r
  have hacc₀ : BC.EnvAccess (hideBase Γ γs) (Ω.toBCWithSymbols η) p .mut τ ⟨i_r, Pi⟩ :=
    bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm) hh.le_base.2.2 hacc
  obtain ⟨v, i_l, hpl, hto, -, hu, hm⟩ :=
    access_toBC_mut_supported_of_namespace η.injective hwf hhw hcc hacc₀
  cases hfold with
  | cons hv₀ hv₁ hT hn hlenα hlenτ hcompat hlenγ hnd hτf hlenυ hsubk =>
  rename_i T T_d n αs' τs τs' fields τf
  subst hv₀ hv₁
  have htoBC : v.toBC = BC.Value.cons T n τs
      (fields.map (BC.Value.substSymbols η.symm)) := by
    have h := congrArg (BC.Value.substSymbols η.symm) hto
    rw [Value.toBCWithSymbols] at h
    have hb := substSymbols_perm_symm η.symm v.toBC
    rw [Equiv.symm_symm] at hb
    rw [hb] at h
    rw [h]
    simp only [BC.Value.substSymbols]
  have hr := place_envRead hpl
  obtain ⟨root, hlook, hrr⟩ : ∃ root, Ω.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) v := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
  have hvwf := (hwf.bindingsWf (b, root) hmem).mutRead (hm root hlook)
  obtain ⟨υs, rfl, hυs⟩ := cons_of_mutable_image hvwf (hwf.allLive_read_wfCtx hr) hcc
    (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr htoBC
  -- the BC constructor is well formed, hence so are its type arguments and the new ones
  have hτwf : (BC.Value.cons T n τs fields).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.iff_closed_L.mpr ⟨access_toBCWithSymbols_closed η hwf hacc₀,
      access_toBCWithSymbols_wellFormed η hwf hacc₀⟩
  obtain ⟨hτswf, ⟨T_d', hT', hlenτd, -⟩, hfieldswf⟩ := BC.Value.WellFormed.cons_iff.mp hτwf
  obtain rfl := hT.unique hT'
  have hτs'wf : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ.toBC := by
    intro j hj
    have hj' : j < τs.length := hlenτ ▸ hj
    have hw := hτswf _ (List.getElem_mem hj')
    have hc := hcompat j hj'
    exact BC.Value.WellFormed.iff_closed_L.mpr
      ⟨(hc.closed_iff hD).mp (hw.closed _), (hc.wellFormedL_iff hD (hw.closed _)).mp hw.toL⟩
  have hτs'wf' : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC := by
    intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact hτs'wf j hj
  set τs'L := τs'.map (BC.Value.substSymbols η.symm) with hτs'L
  have hlenυs : υs.length = fields.length := by
    simpa using congrArg List.length hυs
  have hυk : ∀ k (hk : k < υs.length), υs[k].toBC =
      BC.Value.substSymbols η.symm (fields[k]'(hlenυs ▸ hk)) := by
    intro k hk
    have h := congrArg (fun l => l[k]?) hυs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hlenυs ▸ hk), Option.map_some, Option.some.injEq] at h
    exact h
  have hfold : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs'L)) τs'L υs γs none false) :=
    FoldValue.of_bcFold η hD
      (.cons rfl rfl hT hn hlenα hlenτ hcompat hlenγ hnd hτf hlenυ hsubk) hτwf hlenυs hυk
      hh.ctxLe_base
  obtain ⟨Ω', hw⟩ := writeExists_of_place hpl (.adt T n false
    (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs'L)) τs'L υs γs none false)
  have hfv : (BC.Value.cons T n τs fields).AllValidLifetimes (hideBase Γ γs) :=
    access_toBCWithSymbols_valid η hwf hhw hacc₀
  have hfv' := BC.Value.AllValidLifetimes_cons.mp hfv
  have hnewv := BC.Value.AllValidLifetimes_adt.mp (bcEnvWrite_new_allValid hwrite hvalid)
  refine ⟨⟨i_l, BC.PathElems.toLLBCA Pi⟩, T, n, τs, τs'L, αs', υs, Ω', hpl, hm, hu,
    BC.PathElems.bot_not_mem_toLLBCA Pi, hfold, hw, fun k hk => ?_, ?_,
    fun τ hτ => ?_, ?_⟩
  · rw [hυk k hk, allValidLifetimes_substSymbols]
    exact BC.Value.AllValidLifetimes.monoLive (fun a ha => hh.base_live.mp ha)
      (hfv' _ (List.getElem_mem _))
  · refine BC.Value.AllValidLifetimes_adt.mpr ⟨hnewv.1, fun τ hτ => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact (allValidLifetimes_substSymbols _ _ _).mpr (hnewv.2 u hu)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact (hτs'wf' u hu).substSymbols _
  · refine envWrite_toBC_of_namespace η.injective hpl hacc₀ hw hwrite ?_ hcc hm hu
    simp only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols, hτs'L, List.map_map]
    have hid : (BC.Value.substSymbols η ∘ BC.Value.substSymbols η.symm) = id :=
      funext (substSymbols_perm_symm η)
    rw [hid, List.map_id]
    exact congrArg (fun l => BC.Value.adt T l τs') (bind_pure_ofOpt αs')

end BorrowCheck.LLBCA
