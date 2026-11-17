module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.OldKitOperand106

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem wellFormed_of_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν) (hw : (v.substSymbolicIds ν).WellFormed D Δ) :
    v.WellFormed D Δ := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  simpa only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] using
    hw.substSymbolicIds ρ

theorem subtype_of_namespaceRec
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v w : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hD : D.WellFormed) (hinj : Function.Injective ν) (hw : v.WellFormedL D Δ)
    (hcv : v.Closed) (hcw : w.Closed)
    (hs : BC.Subtype D Δ Γ Α (v.substSymbolicIds ν) (w.substSymbolicIds ν)) :
    BC.Subtype D Δ Γ Α v w := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hs' := hs.substSymbolicIds_of_compatRec hD
    (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw.substSymbolicIds hcv.toLCv ν)
    (BC.Ty.ClosedIn.substSymbolicIds ν hcv) (BC.Ty.ClosedIn.substSymbolicIds ν hcw)
  simpa only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] using hs'


theorem subtype_of_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v w : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hD : D.WellFormed) (hinj : Function.Injective ν) (hw : v.WellFormed D Δ)
    (hcw : w.Closed)
    (hs : BC.Subtype D Δ Γ Α (v.substSymbolicIds ν) (w.substSymbolicIds ν)) :
    BC.Subtype D Δ Γ Α v w :=
  subtype_of_namespaceRec hD hinj hw.toL (BC.Ty.WellFormed.closed _ hw) hcw hs

theorem endable_of_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hD : D.WellFormed) (hinj : Function.Injective ν) (hw : v.WellFormed D Δ)
    (he : (v.substSymbolicIds ν).Endable D Δ Γ) : v.Endable D Δ Γ := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  simpa only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] using
    he.substSymbolicIds hD (hw.substSymbolicIds ν) ρ

theorem forgettable_of_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {v : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hD : D.WellFormed) (hinj : Function.Injective ν) (hw : v.WellFormed D Δ)
    (he : BC.Forgettable D Δ Γ Α inside (v.substSymbolicIds ν)) :
    BC.Forgettable D Δ Γ Α inside v := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have he' := he.substSymbolicIds_of_compat hD
    (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw.substSymbolicIds ν)
  simpa only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] using he'


theorem hasType_of_namespace_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {v : Value} {τ τ' : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hw : v.WellFormed D Δ Γw ∅) (hwτ : τ.WellFormed D Δ.toBC)
    (hl : BC.Ty.LayoutEquivalent D τ' (τ.substSymbolicIds ν))
    (hs : BC.Subtype D Δ.toBC Γ ∅ (v.toBCWithSymbolicIds ν) τ') :
    HasType D Δ Γ ∅ v τ := by
  have hcv := (hw.weak hD).toBC_closed
  have hws := hw.toBC.substSymbolicIds hcv.toLCv ν
  have hcs := BC.Ty.ClosedIn.substSymbolicIds ν hcv
  have hwt := (hs.wellFormedL_iff hD hcs).mp hws
  have hwτν := hwτ.substSymbolicIds ν
  exact subtype_of_namespaceRec hD hinj hw.toBC hcv (BC.Ty.WellFormed.closed _ hwτ)
    (.trans hs (hl.symm.subtypeRecCS hD .regular Δ.toBC Γ ∅
      (BC.Ty.WellFormed.closed _ hwτν) ((hs.closed_iff hD).mp hcs) hwτν.toL hwt).2)

theorem held_value_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : Env} {held : List Value} {v : Value}
    (hi : Env.SimInvariant D Δ Γ held E) (hv : v ∈ held) :
    v.WellFormed D Δ (Env.hctx Γ (Env.consAnonList held E)) ∅ := by
  apply hi.core.wellFormedAndLive.bindingsWf (.anon, v)
  rw [Env.bindings_consAnonList]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem held_value_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : Env} {held : List Value} {v : Value}
    (hi : Env.SimInvariant D Δ Γ held E) (hv : v ∈ held) :
    v.toBC.Closed :=
  ((held_value_wellFormed hi hv).weak hi.core.wellFormedAndLive.declsWf).toBC_closed

theorem callee_env_namespace
    {D : BC.DeclCtx} {f_d : BC.FunDecl} (hwf : f_d.WellFormed D)
    (σ : BC.RenSubst) (ν : SymbolicId → SymbolicId) :
    (substEnv σ f_d.env).substSymbolicIds ν = instantiateEnvWithSymbolicIds ν σ f_d.env := by
  simp only [substEnv, BC.Env.substSymbolicIds, instantiateEnvWithSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hs : p.2.symbolicIds = ∅ := by
    obtain ⟨-, -, -, -, -, -, -, hinputs, -⟩ := hwf
    simp only [BC.FunDecl.env, List.mem_append, List.mem_map,
      List.mem_reverse, List.mem_singleton] at hp
    rcases hp with (⟨q, hq, rfl⟩ | hp) | rfl
    · simp only [BC.Ty.symbolicIds]
    · exact hinputs p.2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    · simp only [BC.Ty.symbolicIds]
  exact congrArg (Prod.mk p.1)
    (instantiate_source_value_namespace σ ν ν (fun _ _ => rfl) p.2
      (funDecl_env_wellFormed hwf p hp).toL hs).symm

private theorem arguments_prefix_update {A : Type*} (f : Nat → A) (i k : Nat) (v : A)
    (hk : k ≤ i) :
    (List.range k).map (fun j => if j = i then v else f j) = (List.range k).map f := by
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := by
    have := List.mem_range.mp hj
    omega
  simp [hji]

/-- A single input namespace is retained throughout the actual held argument
    chain, including all prior argument values and caller-frame provenance.
    Round m106I (plan item C): the last conjunct carries the old landing kits
    (`Env.OldKits_m106I`) from the start of the chain to every stage, for the call entry. -/
theorem arguments_sim_framed_namespace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {ops : List BC.Operand} {Ωr : Nat → BC.Env} {υr : Nat → BC.Ty}
    {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hstart : Ωr 0 = Ω.toBCWithSymbolicIds ν)
    (hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
      BC.EvalOp D Δ.toBC Γ (Ωr k) (operandWithSymbolicIds ν op) (υr k) (Ωr (k + 1)))
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ (Ωs : Nat → Env) (υs : Nat → Value),
      Ωs 0 = Ω ∧
      (∀ k < ops.length, ∀ op, ops[k]? = some op →
        EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) ∧
      (∀ k ≤ ops.length,
        (Ωs k).toBCWithSymbolicIds ν = Ωr k ∧
        Env.SimInvariant D Δ Γ ((List.range k).map υs).reverse (Ωs k) ∧
        (Ωs k).outFrames = Ω.outFrames ∧
        ∀ b ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).bindings,
          ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ k < ops.length, (υs k).toBCWithSymbolicIds ν = υr k) ∧
      (∀ k ≤ ops.length, Env.HeldPinned Γ ((List.range k).map υs).reverse (Ωs k) ∧
        Env.HeldPinned2 Γ ((List.range k).map υs).reverse (Ωs k)) ∧
      (Env.OldKits_m106I D Γ [] Ω → ∀ k ≤ ops.length,
        Env.OldKits_m106I D Γ ((List.range k).map υs).reverse (Ωs k)) := by
  have build : ∀ i ≤ ops.length, ∃ (Ωs : Nat → Env) (υs : Nat → Value),
      Ωs 0 = Ω ∧
      (∀ k < i, ∀ op, ops[k]? = some op →
        EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) ∧
      (∀ k ≤ i,
        (Ωs k).toBCWithSymbolicIds ν = Ωr k ∧
        Env.SimInvariant D Δ Γ ((List.range k).map υs).reverse (Ωs k) ∧
        (Ωs k).outFrames = Ω.outFrames ∧
        ∀ b ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).bindings,
          ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ k < i, (υs k).toBCWithSymbolicIds ν = υr k) ∧
      (∀ k ≤ i, Env.HeldPinned Γ ((List.range k).map υs).reverse (Ωs k) ∧
        Env.HeldPinned2 Γ ((List.range k).map υs).reverse (Ωs k)) ∧
      (Env.OldKits_m106I D Γ [] Ω → ∀ k ≤ i,
        Env.OldKits_m106I D Γ ((List.range k).map υs).reverse (Ωs k)) := by
    intro i hi
    induction i with
    | zero =>
        refine ⟨fun _ => Ω, fun _ => .lit none ⟨false, .bool false⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          omega
        · intro k hk
          have hk0 : k = 0 := by omega
          subst k
          exact ⟨hstart.symm, hinv, rfl, hvars⟩
        · intro k hk
          omega
        · intro k hk
          have hk0 : k = 0 := by omega
          subst k
          exact ⟨fun v hv => by simp at hv, fun v hv => by simp at hv⟩
        · intro hK k hk
          have hk0 : k = 0 := by omega
          subst k
          exact hK
    | succ i ih =>
        obtain ⟨Ωs, υs, hzero, hchain, hstage, htypes, hheldS, hkitS⟩ := ih (by omega)
        obtain ⟨himage, hinv_i, hframe_i, hvars_i⟩ := hstage i (by omega)
        have hi' : i < ops.length := by omega
        have hbc := hsteps i hi' ops[i] (List.getElem?_eq_getElem hi')
        rw [← himage] at hbc
        obtain ⟨next, value, heval, hinv_next, himage_next, hto, hout, hv, hheld_next,
            hheld2_next, hkit_next⟩ :=
          operand_sim_held_framed_kit_m106I hinj hf hcs hty hbc hinv_i hvars_i
            (hheldS i (by omega)).1 (hheldS i (by omega)).2
        let Ωs' := fun k => if k = i + 1 then next else Ωs k
        let υs' := fun k => if k = i then value else υs k
        have hprefix : ∀ k ≤ i, (List.range k).map υs' = (List.range k).map υs :=
          fun k hk => arguments_prefix_update υs i k value hk
        have hlast : ((List.range (i + 1)).map υs').reverse =
            value :: ((List.range i).map υs).reverse := by
          simp [List.range_succ, hprefix i (by omega), υs']
        refine ⟨Ωs', υs', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [Ωs'] using hzero
        · intro k hk op hget
          by_cases hki : k < i
          · have hne : k ≠ i := by omega
            have hne' : k ≠ i + 1 := by omega
            have hsucc : k + 1 ≠ i + 1 := by omega
            simpa [Ωs', υs', hprefix k (by omega), hne, hne', hsucc] using
              hchain k hki op hget
          · have hki' : k = i := by omega
            subst k
            have hop : op = ops[i] := by
              simpa [List.getElem?_eq_getElem hi'] using hget.symm
            subst op
            simpa [Ωs', υs', hprefix i (by omega)] using heval
        · intro k hk
          by_cases hki : k ≤ i
          · have hne : k ≠ i + 1 := by omega
            simpa [Ωs', hne, hprefix k hki] using hstage k hki
          · have hk' : k = i + 1 := by omega
            subst k
            simp only [Ωs', if_pos rfl, hlast]
            exact ⟨himage_next, hinv_next, hout.trans hframe_i, hv⟩
        · intro k hk
          by_cases hki : k < i
          · have hne : k ≠ i := by omega
            simpa [υs', hne] using htypes k hki
          · have hk' : k = i := by omega
            subst k
            simpa [υs'] using hto
        · intro k hk
          by_cases hki : k ≤ i
          · have hne : k ≠ i + 1 := by omega
            simpa [Ωs', hne, hprefix k hki] using hheldS k hki
          · have hk' : k = i + 1 := by omega
            subst k
            simp only [Ωs', if_pos rfl, hlast]
            exact ⟨hheld_next, hheld2_next⟩
        · intro hK k hk
          by_cases hki : k ≤ i
          · have hne : k ≠ i + 1 := by omega
            simpa [Ωs', hne, hprefix k hki] using hkitS hK k hki
          · have hk' : k = i + 1 := by omega
            subst k
            simp only [Ωs', if_pos rfl, hlast]
            exact hkit_next (hkitS hK i (by omega))
  exact build ops.length (by omega)

/-- The BC image of an environment satisfying the invariant has valid lifetimes. -/
theorem Env.SimInvariant.image_allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolicId → SymbolicId) :
    BC.Env.ValidLifetimes Γ (Ω.toBCWithSymbolicIds ν) := by
  intro y τ hp
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hw := hi.core.wellFormedAndLive.bindingsWf (b, v) hmem
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      simp only [Prod.mk.injEq] at hqe
      obtain ⟨rfl, rfl⟩ := hqe
      have hσ := toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl
      have hnh : ∀ a ∈ v.toBC.lifetimes, a ∉ Ω.hidden := hi.hiddenWf.not_mem_named hmem
      exact (allValidLifetimes_substSymbolicIds ν Γ v.toBC).mpr
        (hσ.mono_on fun a ha hlive =>
          ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1
            (BC.LftLive.hctx_iff.mp hlive)).resolve_right (hnh a ha))

end BorrowCheck.LLBCA.Call
