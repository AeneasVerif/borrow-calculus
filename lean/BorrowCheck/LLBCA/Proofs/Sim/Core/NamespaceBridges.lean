module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespaceContracts

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-- An exact identity outcome supplies an injective identity result namespace. -/
theorem Outcome.Sim.withSymbols {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out : Set BC.Outcome} {out : Outcome} (h : out.Sim D Δ Out) :
    out.SimWithSymbols D Δ Out := by
  cases out with
  | outOfFuel => trivial
  | abort => exact h
  | state r Γ' Ω' =>
      refine ⟨h.1, id, Function.injective_id, ?_⟩
      simpa only [Env.toBCWithSymbols_id] using h.2

/-- Enlarging the allowed BC outcomes does not change either namespace or invariant. -/
theorem Outcome.SimWithSymbols.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : out.SimWithSymbols D Δ Out) (hOut : Out ⊆ Out') :
    out.SimWithSymbols D Δ Out' := by
  cases out with
  | outOfFuel => trivial
  | abort => exact hOut h
  | state r Γ' Ω' =>
      obtain ⟨hinv, σ', hinj, hmem⟩ := h
      exact ⟨hinv, σ', hinj, hOut hmem⟩

/-- Identity-only statement simulation gives only the identity-source target. -/
theorem StmtSim.withSymbols_id {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {Ω : Env} {s : Statement} (h : StmtSim D Δ Γ n Ω s) :
    StmtSimWithSymbols D Δ Γ n id Ω s := by
  intro hinj hinv Out heval
  have heval' : BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out := by
    simpa only [Env.toBCWithSymbols_id] using heval
  obtain ⟨out, hrun, hout⟩ := h hinv Out heval'
  exact ⟨out, hrun, hout.withSymbols⟩

/-- Identity-only block simulation gives only the identity-source target. -/
theorem BlockSim.withSymbols_id {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {Ω : Env} {b : Block} (h : BlockSim D Δ Γ n Ω b) :
    BlockSimWithSymbols D Δ Γ n id Ω b := by
  intro hinj hinv Out heval
  have heval' : BC.EvalBlock D Δ.toBC Γ Ω.toBC b Out := by
    simpa only [Env.toBCWithSymbols_id] using heval
  obtain ⟨out, hrun, hout⟩ := h hinv Out heval'
  exact ⟨out, hrun, hout.withSymbols⟩

/-- An existing exact reorganization witness supplies the identity result map.
    No new operational step or invariant is inferred by this bridge. -/
theorem ReorgSimWithSymbols.of_identity {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (h : ∃ Ω' : Env, Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r') :
    ReorgSimWithSymbols D Δ Γ Ω Γ' Ω_r' := by
  obtain ⟨Ω', hreorg, hinv, he⟩ := h
  refine ⟨Ω', hreorg, hinv, id, Function.injective_id, ?_⟩
  simpa only [Env.toBCWithSymbols_id] using he

private theorem toBCWithSymbols_named (σ : SymbolId → SymbolId) (x : String)
    (v : Value) (Ω : Env) :
    (Env.mk (.binding (.named x) v :: Ω.elems)).toBCWithSymbols σ =
      ⟨(x, v.toBCWithSymbols σ) :: (Ω.toBCWithSymbols σ).bindings⟩ := by
  simp [Env.toBCWithSymbols, Env.toBC, bindingsToBC, BC.Env.substSymbols,
    Value.toBCWithSymbols]

/-- A real FreshSymbolic step at a leading named literal binding, with arbitrary
    hidden tail. Only BC-visible freshness is required of the external name;
    the new internal name is fresh in the entire source. This proves an exact
    operational update, not invariant preservation or general-place simulation. -/
theorem DirectReorg.freshSymbolic_headWithSymbols
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (x : String) (v_lit : Literal) (Ω : Env) {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {s : SymbolId}
    (hs : s ∉
      ((Env.mk (.binding (.named x) (.lit v_lit) :: Ω.elems)).toBCWithSymbols σ).symbols) :
    ∃ (t : SymbolId) (σ' : SymbolId → SymbolId),
      t ∉ (Env.mk (.binding (.named x) (.lit v_lit) :: Ω.elems)).symbols ∧
      Function.Injective σ' ∧ σ' t = s ∧
      (Env.mk (.binding (.named x) (.lit v_lit) :: Ω.elems)).toBCWithSymbols σ' =
        (Env.mk (.binding (.named x) (.lit v_lit) :: Ω.elems)).toBCWithSymbols σ ∧
      DirectReorg D Δ Γ
        ⟨.binding (.named x) (.lit v_lit) :: Ω.elems⟩ Γ
        ⟨.binding (.named x) (.symbolic t v_lit) :: Ω.elems⟩ ∧
      (Env.mk (.binding (.named x) (.symbolic t v_lit) :: Ω.elems)).toBCWithSymbols σ' =
        ((Env.mk (.binding (.named x) (.lit v_lit) :: Ω.elems)).toBCWithSymbols σ).update
          0 (.symbolic s v_lit.toBC) := by
  let source : Env := ⟨.binding (.named x) (.lit v_lit) :: Ω.elems⟩
  obtain ⟨t, σ', ht, hi, he, hfix, hsource⟩ :=
    source.fresh_toBCWithSymbols hinj (Finset.Subset.refl _) hs
  have hplace : Place Γ source ⟨x, []⟩ .mut (.lit v_lit) ⟨0, []⟩ := by
    refine .base ?_ rfl (.base rfl rfl)
    simp [source, Env.findVarPos, List.findIdx?_eq_some_iff_getElem]
  have hwrite : EnvWrite source ⟨0, []⟩ (.symbolic t v_lit)
      ⟨.binding (.named x) (.symbolic t v_lit) :: Ω.elems⟩ :=
    .base rfl (.base rfl rfl) rfl
  refine ⟨t, σ', ht, hi, he, hsource,
    .freshSymbolic ht hplace hwrite rfl, ?_⟩
  rw [← hsource]
  simp only [source, toBCWithSymbols_named, Value.toBCWithSymbols,
    Value.toBC, BC.Value.substSymbols, he, BC.Env.update,
    List.getElem?_cons_zero, List.set_cons_zero]

end BorrowCheck.LLBCA

end
