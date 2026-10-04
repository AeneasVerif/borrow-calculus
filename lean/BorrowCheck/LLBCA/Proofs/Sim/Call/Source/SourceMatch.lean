module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Observe a folded constructor on the original physical input and refine
    its checked branch under a namespace agreeing on the caller support. -/
theorem source_match_folded
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {S : SymbolFacts} (Sfix : Finset SymbolId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ S [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut (.adt T αs τs) π)
    (hd : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (cons : Bool) (αs' : Option (List (Option Lifetime)))
      (τs' : List BC.Value) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ E p .immut (.adt T c cons αs' τs' vs) π_v ∧
      ∀ Ω_r, BC.EnvWrite (E.toBCWithSymbols ν) π
        (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_r →
        ∃ E' η, Refine D Δ Γ S E E' ∧ Env.SimInvariant D Δ Γ S [] E' ∧
          Function.Injective η ∧ NamespaceAgrees Sfix ν η ∧
          BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r ∧
          (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
          FrameTransport E.outFrames E'.outFrames := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj Sfix
  rw [← hinput] at ha
  have ha₀ := ha.substSymbols η.symm
  simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] at ha₀
  obtain ⟨c, cons, αs', τs', vs, π_v, hc, hp⟩ := matchPlace_adt hi ha₀ hd
  refine ⟨c, cons, αs', τs', vs, π_v, hc, hp, ?_⟩
  intro Ω_r hw
  rw [← hinput] at hw
  have hw₀ := hw.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hw₀
  have hnew := unfold_cons_rename_layout η.symm hD hd hc
    (access_toBCWithSymbols_wellFormed η hi.core.wellFormedAndLive ha)
  obtain ⟨Ω_c, hwrite, hlayout⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  obtain ⟨E', href, hi', hb', hv', hf'⟩ :=
    refinePlace_frameTransport hD hi hv ha₀ hd hp hwrite
  have hout := env_layout_substSymbols hlayout η
  rw [env_substSymbols_perm_symm] at hout
  refine ⟨E', η, href, hi', η.injective, hagree, ?_, hv', hf'⟩
  simpa only [Env.toBCWithSymbols, hb'] using hout

end BorrowCheck.LLBCA.Call
