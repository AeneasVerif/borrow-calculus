module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PendingCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InsertBotBack

/-!
# The landing wrap releases the pending live-viewed landed subjects (inv-mbkeep (a), F-a1)

`reports/bc3-inv-mbkeep.md` §2.2 (F-a1): `belowWrite`'s pending predicate is widened to the live-
viewed landed subjects of a give-back inside a folded value not hiding their initial lifetime
(IFNH), whose live form fails during the End run and is repaired by the post-phase walk's outer
landing wrap. The run carries them pending (`Call.Env.KillStepsOutsideP`); this file is the walk
half: a VML inserted at a landing site `π` (the walk's OWRAP-L leaf or WRAP-V) puts every subject
below it inside no folded value not hiding a lifetime, so the live-form clause no longer asks for
its live form, and only the dead-viewed subjects below `π` stay pending (one `loan` down). The
StructAtL ⊥-wrap (`⊥(some c, τ_b)` over the landing node) releases them the same way, one `bot`
down. Both are instances of `Call.Env.KillStepsOutsideP.insertWrite`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The pending kill-steps across a wrapping write** (the shared shape of the landing VML and
    the ⊥-wrap): a node `nv` written at an invisible `π` whose mutable borrows are either below the
    wrapper one `e` down (the source's, IFNH no longer, folded ancestors hiding a lifetime kept) or
    at a position not strictly below `π` (the source's, with the same BC content when crossed,
    `hcross`) keeps `Call.Env.KillStepsOutsideP`, the live-viewed pending subjects below `π`
    released and the dead-viewed ones pending one `e` down. -/
theorem Call.Env.KillStepsOutsideP.insertWrite {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω Ω' : Env} {π : Path} {n nv : Value}
    {e : PathElem} (h : Call.Env.KillStepsOutsideP D Δ Γ F X Pd Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π nv Ω') (hnvπ : ¬ Ω.VisiblePath π)
    (hback : ∀ {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {w' : Value}, EnvRead Ω' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (∃ T', q = π ++ (e :: T') ∧ EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (∀ a, Ω.InsideFoldedHiding (π ++ T') a → Ω'.InsideFoldedHiding q a) ∧
        (∀ a, ¬ Ω'.InsideFoldedNotHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
        ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ nv w')))
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      π = q ++ (PathElem.deref :: P₂) → Write w P₂ nv w' →
      w'.toBC = w.toBC ∨ ¬ (Ω.OutsideCurFrame q ∧ α₀ ∈ F ∧ α₀ ∉ Γ.frozen)) :
    Call.Env.KillStepsOutsideP D Δ Γ F X
      (fun q => (∃ T, q = π ++ (e :: T) ∧ Pd (π ++ T)) ∨ Pd q) Ω' := by
  have hnvb : ∀ T : PathElems, ¬ Ω.VisiblePath (π ++ T) := by
    rintro T ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T) at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hout : ∀ q, Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := by
    intro q hq
    obtain ⟨-, -, hE⟩ := hw
    unfold Env.OutsideCurFrame at hq ⊢
    rw [hE, Env.curFrame_bindings_length_update] at hq
    exact hq
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value} {p : BC.Value}, u.toBC = u₀.toBC →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ p he ht
    unfold HasType at ht ⊢
    rw [he]
    exact ht
  intro q ℓ α₀ α τ_p_0 τ_p w hx hnv ho hF hfr hfold
  rcases hback hx with ⟨T, rfl, hx₀, hIFH, hIFNH⟩ | ⟨hq, w₀, hx₀, hw₀⟩
  · have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding (π ++ T) α₀ :=
      hfold.imp_right fun hn hi => hn (hIFH α₀ hi)
    obtain ⟨h₁, h₂⟩ := h _ ℓ α₀ α τ_p_0 τ_p w hx₀ (hnvb T) (hout _ ho) hF hfr hfold₀
    refine ⟨fun hlp => ?_, h₂⟩
    have hlp₀ : α = none ∨ Ω.InsideFoldedNotHiding (π ++ T) α₀ :=
      hlp.imp_right fun hi => absurd hi (hIFNH α₀)
    exact (h₁ hlp₀).imp_right fun hp => .inl ⟨T, rfl, hp⟩
  · obtain ⟨hpi, hph, hpn, -⟩ := Env.posKept_of_write hw q hq
    have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding q α₀ :=
      hfold.imp_right fun hn hi => hn (hph α₀ hi)
    obtain ⟨h₁, h₂⟩ := h q ℓ α₀ α τ_p_0 τ_p w₀ hx₀ (hpi hnv) (hout q ho) hF hfr hfold₀
    have he : w.toBC = w₀.toBC := by
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · rfl
      · exact (hcross q P₂ ℓ α₀ α τ_p_0 τ_p w₀ w hx₀ hπ hwr).resolve_right
          fun hn => hn ⟨hout q ho, hF, hfr⟩
    exact ⟨fun hlp => ((h₁ (hlp.imp_right (hpn α₀))).imp (hty he) .inr), fun hα => hty he (h₂ hα)⟩

/-- **The pending kill-steps across a landing VML** (inv-mbkeep (a), F-a1's discharge): a VML
    inserted at an invisible `π` keeps `Call.Env.KillStepsOutsideP`; a subject below the VML is
    the source's one `loan` up, IFNH no longer (`EnvWrite.not_insideFoldedNotHiding_insertVml`), so
    a live-viewed one is released and a dead-viewed one stays pending at its new position; a
    subject crossed by `π` keeps its BC content (`hcross`). -/
theorem Call.Env.KillStepsOutsideP.vmlWrite {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω Ω' : Env} {π : Path} {n : Value} {ρ : Lifetime}
    {τ_N : BC.Value} (h : Call.Env.KillStepsOutsideP D Δ Γ F X Pd Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π (.virtualMutLoan ρ ρ n τ_N []) Ω') (hnvπ : ¬ Ω.VisiblePath π)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      π = q ++ (PathElem.deref :: P₂) → Write w P₂ (.virtualMutLoan ρ ρ n τ_N []) w' →
      w'.toBC = w.toBC ∨ ¬ (Ω.OutsideCurFrame q ∧ α₀ ∈ F ∧ α₀ ∉ Γ.frozen)) :
    Call.Env.KillStepsOutsideP D Δ Γ F X
      (fun q => (∃ T, q = π ++ (PathElem.loan :: T) ∧ Pd (π ++ T)) ∨ Pd q) Ω' :=
  h.insertWrite hr hw hnvπ (fun hx => EnvWrite.insertVml_back hr hw hx) hcross

/-- **The pending kill-steps across the landing ⊥-wrap** (F-a1's discharge, StructAtL's ⊥-wrap
    branch): as `Call.Env.KillStepsOutsideP.vmlWrite`, the subjects below the `⊥` being the
    source's one `bot` up, IFNH no longer (`Call.EnvWrite.not_insideFoldedNotHiding_insertBot`). -/
theorem Call.Env.KillStepsOutsideP.botWrite {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω Ω' : Env} {π : Path} {c : Value} {τ_b : BC.Value}
    (h : Call.Env.KillStepsOutsideP D Δ Γ F X Pd Ω) (hr : EnvRead Ω π c)
    (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') (hnvπ : ¬ Ω.VisiblePath π)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      π = q ++ (PathElem.deref :: P₂) → Write w P₂ (.bot (some c) τ_b) w' →
      w'.toBC = w.toBC ∨ ¬ (Ω.OutsideCurFrame q ∧ α₀ ∈ F ∧ α₀ ∉ Γ.frozen)) :
    Call.Env.KillStepsOutsideP D Δ Γ F X
      (fun q => (∃ T, q = π ++ (PathElem.bot :: T) ∧ Pd (π ++ T)) ∨ Pd q) Ω' :=
  h.insertWrite hr hw hnvπ (fun hx => Call.EnvWrite.insertBot_back hr hw hx) hcross

end BorrowCheck.LLBCA
