module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover

/-!
# The pending run carry (G3 item 7's F2 route)

During the cleanup run of a callee's End phase, a mutable borrow given back into a frame below the
current one may lack the live form of `frozen_kill_steps` until the post-phase outer-frame P7d′
repairs it. The pending predicate `Pd` is a parameter: its definition is open
(`reports/bc3-refute-outercov.md` §6: walk-based, folded/ARL/ARB containers only). The run carries the kill-steps with that
live form possibly pending: `Env.KillStepsOutsideP` is w3's `Env.KillStepsOutside` with clause 1
weakened to "live, or pending". Its lowering lemma `Env.KillStepsOutsideP.write_lower` is the twin
of `Env.KillStepsOutside.write_lower`, with the pending positions of the source kept pending in
the target (`hPd`, NCD-pos (b)). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: `Env.KillStepsOutside` with the live form possibly pending at `Pd`. -/
def Env.KillStepsOutsideP (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (Pd : Path → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) →
        HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ Pd π_b) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

theorem Env.KillStepsOutsideP.of_plain {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω : Env} (h : Env.KillStepsOutside D Δ Γ F X Ω) :
    Env.KillStepsOutsideP D Δ Γ F X Pd Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => .inl (h'.1 hc), h'.2⟩

/-- **The release of the pending kill-steps** (round m26, w3; `reports/bc3-w2-m32.md` §2.3): when
    every pending position holding a mutable borrow has a live view and is not inside a folded
    value not hiding its initial lifetime (the walk rewrote it below a VML or a `⊥`), the pending
    kill-steps are the plain ones. -/
theorem Env.KillStepsOutsideP.plain_of_released {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω : Env} (h : Env.KillStepsOutsideP D Δ Γ F X Pd Ω)
    (hrel : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Pd q → EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α ≠ none ∧ ¬ Ω.InsideFoldedNotHiding q α₀) :
    Env.KillStepsOutside D Δ Γ F X Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).resolve_right fun hp => by
      obtain ⟨hne, hn⟩ := hrel π_b ℓ α₀ α τ_p_0 τ_p w hp hr
      rcases hc with hc | hc
      · exact hne hc
      · exact hn hc, h'.2⟩

theorem Env.KillStepsOutsideP.plain {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω : Env} (h : Env.KillStepsOutsideP D Δ Γ F X (fun _ => False) Ω) :
    Env.KillStepsOutside D Δ Γ F X Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).resolve_right id, h'.2⟩

private theorem Path.ne_append_cons'' (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  simp at h'

/-- **The pending kill-steps across a lowering write**: `Env.KillStepsOutside.write_lower` with the
    live form possibly pending, the pending positions of `Ω` being pending in `Ω'` (`hPd`). -/
theorem Env.KillStepsOutsideP.write_lower {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd₀ Pd : Path → Prop} {Ω Ω' : Env}
    (h : Env.KillStepsOutsideP D Δ Γ F X Pd₀ Ω) (hPd : ∀ ρ, Pd₀ ρ → Pd ρ) {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω'.InsideFoldedHiding π α₀) →
      ((α = none ∨ Ω'.InsideFoldedNotHiding π α₀) →
          HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ Pd π) ∧
      (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)) :
    Env.KillStepsOutsideP D Δ Γ F X Pd Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value} {p : BC.Ty},
      (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ p hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hout₀ hfold ⊢
        exact hat ℓ a₀ a p₀ p w (EnvRead.det hw.read_written hx) hnv hout₀ hF hfr hfold
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hx₀ : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ a p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) :=
          fun hv => hnv ((hw.visiblePath_below hr hs e S).mpr hv)
        obtain ⟨h₁, h₂⟩ := h _ ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr
          (hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_below hr hs e S).mpr hi))
        exact ⟨fun ha => (h₁ (ha.imp_right (hw.insideFoldedNotHiding_below hr hs e S))).imp_right
          (hPd _), h₂⟩
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S hh => hbelow ⟨e :: S, hh⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
    have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
      hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_iff _ hρ).mpr hi)
    have hnh : (a = none ∨ Ω'.InsideFoldedNotHiding π_b a₀) →
        a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
      fun hh => hh.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp
    rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · obtain ⟨h₁, h₂⟩ := h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr hfold₀
      exact ⟨fun hα => (h₁ (hnh hα)).imp_right (hPd _), h₂⟩
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le (D := D) hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          obtain ⟨hn₀, hs₀⟩ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hF hfr hfold₀
          exact ⟨fun ha => ((hn₀ (hnh ha)).imp (hty hle) (hPd _)), fun ha => hty
            (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩

end BorrowCheck.LLBCA.Call

end
