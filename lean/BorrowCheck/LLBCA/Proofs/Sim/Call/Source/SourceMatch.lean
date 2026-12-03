module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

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
private theorem access_toBCWithSymbolicIds_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η : Equiv.Perm SymbolicId) (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p k τ π) : τ.Closed := by
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p k (τ.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using ha.substSymbolicIds η.symm
  have hc : (τ.substSymbolicIds η.symm).Closed := by
    cases ha₀ with
    | base hf hl hacc hp =>
        obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
        have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
        rw [he] at hv
        exact hacc.closed (hto ▸ (hv.weak hw.declsWf).toBC_closed)
  have := BC.Ty.ClosedIn.substSymbolicIds η hc
  rw [substSymbolicIds_perm_symm] at this
  exact this

/-- Observe a folded constructor on the original physical input and refine
    its checked branch under a namespace agreeing on the caller support. -/
theorem source_match_folded
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (S : Finset SymbolicId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (v : Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ E p .immut v π_v ∧
      ((∃ (cons : Bool) (αs' : Option (List (Option Lifetime))) (τs' : List BC.Ty)
          (vs : List Value), v = .adt T c cons αs' τs' vs) ∨
        ∃ (τs' : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))),
          v = .variants T c τs' vs V) ∧
      ∀ Ω_r, BC.Env.Write (E.toBCWithSymbolicIds ν) π
        (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_r →
        ∃ E' η, Refine D Δ Γ E E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
          Function.Injective η ∧ NamespaceAgrees S ν η ∧
          BC.Env.LayoutEquivalent D (E'.toBCWithSymbolicIds η) Ω_r ∧
          (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
          FrameTransport E.outFrames E'.outFrames := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha
  have ha₀ := ha.substSymbolicIds η.symm
  simp only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] at ha₀
  have hco : (do let a ← αs; pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
    clear ha ha₀
    induction αs with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, ← ih]
        rfl
  rw [← hco] at ha₀
  have hplace := matchPlace_adt hi ha₀ hd
  have hc : ∃ c v π_v, c < T_d.constructors.length ∧ Place Γ E p .immut v π_v ∧
      ((∃ cons αs' τs' vs, v = .adt T c cons αs' τs' vs) ∨
        ∃ τs' vs V, v = .variants T c τs' vs V) := by
    rcases hplace with ⟨c, cons, αs', τs', vs, π_v, hc, hp⟩ | ⟨c, τs', vs, V, π_v, hc, hp, -⟩
    · exact ⟨c, _, π_v, hc, hp, Or.inl ⟨cons, αs', τs', vs, rfl⟩⟩
    · exact ⟨c, _, π_v, hc, hp, Or.inr ⟨τs', vs, V, rfl⟩⟩
  obtain ⟨c, v, π_v, hc, hp, hshape⟩ := hc
  refine ⟨c, v, π_v, hc, hp, hshape, ?_⟩
  intro Ω_r hw
  rw [← hinput] at hw
  have hw₀ := hw.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hw₀
  have hnew := unfold_cons_rename_layout η.symm hD hd hc
    (access_toBCWithSymbolicIds_wellFormed η hi.core.wellFormedAndLive ha)
    (access_toBCWithSymbolicIds_closed η hi.core.wellFormedAndLive ha)
  obtain ⟨Ω_c, hwrite, hlayout⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  obtain ⟨E', href, hi', hb', hv', hf'⟩ : ∃ E', Refine D Δ Γ E E' ∧
      Env.SimInvariant D Δ Γ [] E' ∧ E'.toBC = Ω_c ∧
      (∀ b ∈ E'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames := by
    rcases hshape with ⟨cons, αs', τs', vs, rfl⟩ | ⟨τs', vs, V, rfl⟩
    · exact refinePlace_frameTransport hD hi hv ha₀ hd hp hwrite
    · exact refinePlace_frameTransport_variants hD hi hv ha₀ hd hc hp hwrite
  have hout := env_layout_substSymbolicIds hlayout η
  rw [env_substSymbolicIds_perm_symm] at hout
  refine ⟨E', η, href, hi', η.injective, hagree, ?_, hv', hf'⟩
  simpa only [Env.toBCWithSymbolicIds, hb'] using hout

end BorrowCheck.LLBCA.Call
