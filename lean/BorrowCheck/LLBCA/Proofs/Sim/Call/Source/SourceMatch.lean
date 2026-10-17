module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The bindings of the BC image of a simulated environment are well formed
    outside their layout annotations (their lifetimes are valid). -/
theorem actual_source_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ [] E)
    (ν : SymbolId → SymbolId) :
    ∀ p ∈ (E.toBCWithSymbols ν).bindings, p.2.WellFormedV D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := (hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC_V hi.core.wellFormedAndLive.declsWf
    (hi.core.wellFormedAndLive.allLive (b, v) (Env.mem_bindings_of_mem_curFrame hm))
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols ν

/-- A list of locally closed optional lifetimes consists of free lifetimes. -/
theorem lftVars_ofOpt_of_LC {αs : List (Option BC.LftVar)}
    (h : ∀ α ∈ αs, BC.LftVar.ClosedIn [] α) :
    ∃ αs₀ : List (Option Lifetime), αs = αs₀.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => exact ⟨[], rfl⟩
  | cons α αs ih =>
      obtain ⟨a, ha⟩ := BC.LftVar.LC_nil_exists (h α List.mem_cons_self)
      obtain ⟨αs₀, hαs⟩ := ih (fun β hβ => h β (List.mem_cons_of_mem _ hβ))
      exact ⟨a :: αs₀, by rw [ha, hαs, List.map_cons]⟩

/-- The type accessed in the namespace-renamed image of a well-formed environment
    is closed. -/
private theorem access_toBCWithSymbols_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η : Equiv.Perm SymbolId) (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ π) : τ.Closed := by
  have ha₀ : BC.EnvAccess Γ Ω.toBC p k (τ.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using ha.substSymbols η.symm
  have hc : (τ.substSymbols η.symm).Closed := by
    cases ha₀ with
    | base hf hl hacc hp =>
        obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
        have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
        rw [he] at hv
        exact hacc.closed (hto ▸ (hv.weak hw.declsWf).toBC_closed)
  have := BC.Value.ClosedIn.substSymbols η hc
  rw [substSymbols_perm_symm] at this
  exact this

/-- Observe a folded constructor on the original physical input and refine
    its checked branch under a namespace agreeing on the caller support. -/
theorem source_match_folded
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (S : Finset SymbolId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (cons : Bool) (αs' : Option (List (Option Lifetime)))
      (τs' : List BC.Value) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ E p .immut (.adt T c cons αs' τs' vs) π_v ∧
      ∀ Ω_r, BC.EnvWrite (E.toBCWithSymbols ν) π
        (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_r →
        ∃ E' η, Refine D Δ Γ E E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
          Function.Injective η ∧ NamespaceAgrees S ν η ∧
          BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r ∧
          (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
          FrameTransport E.outFrames E'.outFrames := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha
  have ha₀ := ha.substSymbols η.symm
  simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] at ha₀
  have hco : (do let a ← αs; pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
    clear ha ha₀
    induction αs with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, ← ih]
        rfl
  rw [← hco] at ha₀
  obtain ⟨c, cons, αs', τs', vs, π_v, hc, hp⟩ := matchPlace_adt hi ha₀ hd
  refine ⟨c, cons, αs', τs', vs, π_v, hc, hp, ?_⟩
  intro Ω_r hw
  rw [← hinput] at hw
  have hw₀ := hw.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hw₀
  have hnew := unfold_cons_rename_layout η.symm hD hd hc
    (access_toBCWithSymbols_wellFormed η hi.core.wellFormedAndLive ha)
    (access_toBCWithSymbols_closed η hi.core.wellFormedAndLive ha)
  obtain ⟨Ω_c, hwrite, hlayout⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  obtain ⟨E', href, hi', hb', hv', hf'⟩ :=
    refinePlace_frameTransport hD hi hv ha₀ hd hp hwrite
  have hout := env_layout_substSymbols hlayout η
  rw [env_substSymbols_perm_symm] at hout
  refine ⟨E', η, href, hi', η.injective, hagree, ?_, hv', hf'⟩
  simpa only [Env.toBCWithSymbols, hb'] using hout

end BorrowCheck.LLBCA.Call
