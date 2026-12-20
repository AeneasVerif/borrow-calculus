module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespaceContracts


@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-- Both public outcome interfaces share the injective result-namespace contract. -/
theorem Outcome.Sim.withSymbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out : Set BC.Outcome} {out : Outcome} (h : out.Sim D Δ Out) :
    out.SimWithSymbolicIds D Δ Out := h

/-- Enlarging the allowed BC outcomes does not change either namespace or invariant. -/
theorem Outcome.SimWithSymbolicIds.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : out.SimWithSymbolicIds D Δ Out) (hOut : Out ⊆ Out') :
    out.SimWithSymbolicIds D Δ Out' := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Γ'_l Ω' =>
      obtain ⟨hinv, Γ'_bc, σ', hcons, hfrz, hup, hval, hinj, hmem⟩ := h
      exact ⟨hinv, Γ'_bc, σ', hcons, hfrz, hup, hval, hinj, hOut hmem⟩

/-- Enlarging the allowed BC outcomes preserves `Outcome.SimFrom`. -/
theorem Outcome.SimFrom.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : out.SimFrom D Δ Γ_bc Γ_l Out) (hOut : Out ⊆ Out') :
    out.SimFrom D Δ Γ_bc Γ_l Out' := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Γ'_l Ω' =>
      obtain ⟨hinv, Γ'_bc, σ', hcons, hfep, hup, hval, hinj, hmem⟩ := h
      exact ⟨hinv, Γ'_bc, σ', hcons, hfep, hup, hval, hinj, hOut hmem⟩

/-- When `Γ_l.frozen = Γ_bc.frozen`, `Outcome.Sim` implies `Outcome.SimFrom`
    (since `Γ_l.frozen \ Γ_bc.live = ∅`, `FrozenElimPreserved` holds vacuously). -/
theorem Outcome.Sim.toSimFrom_of_frozen_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} {Out : Set BC.Outcome} {out : Outcome}
    (hfrz : Γ_l.frozen = Γ_bc.frozen) (h : out.Sim D Δ Out) :
    out.SimFrom D Δ Γ_bc Γ_l Out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Γ'_l Ω' =>
      obtain ⟨hinv, Γ'_bc, σ', hcons, -, hup, hval, hinj, hmem⟩ := h
      refine ⟨hinv, Γ'_bc, σ', hcons, ?_, hup, hval, hinj, hmem⟩
      intro F _ hF _ _ α hα
      have hm := Finset.mem_sdiff.mp (hF hα)
      rw [hfrz] at hm
      exact absurd (Γ_bc.frozenLive hm.1) hm.2

/-- Specialize the universally quantified input namespace to identity. -/
theorem StmtSim.withSymbolicIds_id {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx}
    {n : Nat} {Ω : Env} {s : Statement} (h : StmtSim D Δ Γ_bc Γ_l n Ω s) :
    StmtSimWithSymbolicIds D Δ Γ_bc Γ_l n id Ω s := h id

/-- Specialize the universally quantified input namespace to identity. -/
theorem BlockSim.withSymbolicIds_id {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx}
    {n : Nat} {Ω : Env} {b : Block} (h : BlockSim D Δ Γ_bc Γ_l n Ω b) :
    BlockSimWithSymbolicIds D Δ Γ_bc Γ_l n id Ω b := h id

/-- An existing exact reorganization witness supplies the identity result map.
    No new operational step or invariant is inferred by this bridge. -/
theorem ReorgSimWithSymbolicIds.of_identity {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (h : ∃ Ω' : Env, Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r') :
    ReorgSimWithSymbolicIds D Δ Γ Ω Γ' Ω_r' := by
  obtain ⟨Ω', hreorg, hinv, he⟩ := h
  refine ⟨Ω', hreorg, hinv, id, Function.injective_id, ?_⟩
  simpa only [Env.toBCWithSymbolicIds_id] using he

private theorem toBCWithSymbolicIds_named (σ : SymbolicId → SymbolicId) (x : String)
    (v : Value) (Ω : Env) :
    (Env.mk (.binding (.named x) v :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ =
      ⟨(x, v.toBCWithSymbolicIds σ) :: (Ω.toBCWithSymbolicIds σ).bindings⟩ := by
  cases Ω
  simp [Env.toBCWithSymbolicIds, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    BC.Env.substSymbolicIds, Value.toBCWithSymbolicIds]

/-- A real FreshSymbolic step at a leading named literal binding, with arbitrary
    hidden tail. Only BC-visible freshness is required of the external name;
    the new internal name is fresh in the entire source. This proves an exact
    operational update, not invariant preservation or general-place simulation. -/
theorem DirectReorg.freshSymbolic_headWithSymbolicIds
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (x : String) (v_lit : Literal) (Ω : Env) {σ : SymbolicId → SymbolicId}
    (hinj : Function.Injective σ) {s : SymbolicId}
    (hs : s ∉
      ((Env.mk (.binding (.named x) (.lit none v_lit) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ).symbolicIds) :
    ∃ (t : SymbolicId) (σ' : SymbolicId → SymbolicId),
      t ∉ (Env.mk (.binding (.named x) (.lit none v_lit) :: Ω.elems) Ω.upConstraints).symbolicIds ∧
      Function.Injective σ' ∧ σ' t = s ∧
      (Env.mk (.binding (.named x) (.lit none v_lit) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ' =
        (Env.mk (.binding (.named x) (.lit none v_lit) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ ∧
      DirectReorg D Δ Γ
        ⟨.binding (.named x) (.lit none v_lit) :: Ω.elems, Ω.upConstraints⟩ Γ
        ⟨.binding (.named x) (.lit (some (t, true)) v_lit) :: Ω.elems, Ω.upConstraints⟩ ∧
      (Env.mk (.binding (.named x) (.lit (some (t, true)) v_lit) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ' =
        ((Env.mk (.binding (.named x) (.lit none v_lit) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ).update
          0 (.symbolic s v_lit.toBC) := by
  let source : Env := ⟨.binding (.named x) (.lit none v_lit) :: Ω.elems, Ω.upConstraints⟩
  obtain ⟨t, σ', ht, hi, he, hfix, hsource⟩ :=
    source.fresh_toBCWithSymbolicIds hinj (Finset.Subset.refl _) hs
  have hplace : Place Γ source ⟨x, []⟩ .mut (.lit none v_lit) ⟨0, []⟩ := by
    refine .base ?_ rfl (.base rfl rfl)
    simp [source, Env.findVarPos, List.findIdx?_eq_some_iff_getElem]
  have hwrite : EnvWrite source ⟨0, []⟩ (.lit (some (t, true)) v_lit)
      ⟨.binding (.named x) (.lit (some (t, true)) v_lit) :: Ω.elems, Ω.upConstraints⟩ :=
    .base rfl (.base rfl rfl) rfl
  refine ⟨t, σ', ht, hi, he, hsource,
    .freshSymbolic ht hplace (Or.inl rfl) hwrite rfl, ?_⟩
  rw [← hsource]
  simp only [source, toBCWithSymbolicIds_named, Value.toBCWithSymbolicIds,
    Value.toBC, BC.Ty.substSymbolicIds, he, BC.Env.update,
    List.getElem?_cons_zero, List.set_cons_zero]

end BorrowCheck.LLBCA

end
