module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Unghost
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Replacing the head of an environment by its `unghost`

Op-Move and Op-Copy push `unghost(v)`: the ghost holders around a scalar are dropped. The
environment `consAnon(unghost(v), Ω)` is read inside `consAnon(v, Ω)` along an injective path
map which only lengthens the head paths by the `loan` projections of the dropped holders. -/

/-- Reads of `consAnon(unghost(v), Ω)` are reads of `consAnon(v, Ω)` along an injective,
    append- and prefix-compatible path map; conversely every value read in `consAnon(v, Ω)` but
    the dropped ghost holders is read in `consAnon(unghost(v), Ω)`. -/
theorem consAnon_unghost_reads (v : Value) (Ω : Env) :
    ∃ f : Path → Path, (∀ {π π'}, f π = f π' → π = π') ∧
      (∀ (π : Path) (Q : PathElems), f (π ++ Q) = f π ++ Q) ∧
      (∀ {π π'}, Path.IsPrefix (f π) (f π') ↔ Path.IsPrefix π π') ∧
      (∀ {π r}, EnvRead (Env.consAnon v.unghost Ω) π r → EnvRead (Env.consAnon v Ω) (f π) r) ∧
      (∀ {π r}, EnvRead (Env.consAnon v Ω) π r →
        (∃ w ηs, r = .ghost w ηs) ∨ ∃ ρ, π = f ρ ∧ EnvRead (Env.consAnon v.unghost Ω) ρ r) := by
  obtain ⟨L, hup, hdown⟩ := Value.unghost_readPrefix v
  let f : Path → Path
    | ⟨0, Q⟩ => ⟨0, L ++ Q⟩
    | ⟨i + 1, Q⟩ => ⟨i + 1, Q⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, Q⟩ ⟨i', Q'⟩ h
    cases i with
    | zero =>
        cases i' with
        | zero =>
            simp only [f, Path.mk.injEq, List.append_cancel_left_eq, true_and] at h
            rw [h]
        | succ i' => simp [f] at h
    | succ i =>
        cases i' with
        | zero => simp [f] at h
        | succ i' => exact h
  · rintro ⟨i, Q₀⟩ Q
    cases i with
    | zero =>
        show (⟨0, L ++ (Q₀ ++ Q)⟩ : Path) = ⟨0, L ++ Q₀ ++ Q⟩
        rw [List.append_assoc]
    | succ i => rfl
  · rintro ⟨i, Q⟩ ⟨i', Q'⟩
    cases i with
    | zero =>
        cases i' with
        | zero => simp [f, Path.IsPrefix, List.prefix_append_right_inj]
        | succ i' => simp [f, Path.IsPrefix]
    | succ i =>
        cases i' with
        | zero => simp [f, Path.IsPrefix]
        | succ i' => exact Iff.rfl
  · rintro ⟨i, Q⟩ r hr
    cases i with
    | zero => exact consAnon_envRead_zero.mpr (hup (consAnon_envRead_zero.mp hr))
    | succ i => exact consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)
  · rintro ⟨i, Q⟩ r hr
    cases i with
    | zero =>
        rcases hdown (consAnon_envRead_zero.mp hr) with hg | ⟨Q', hQ, hr'⟩
        · exact .inl hg
        · subst hQ
          exact .inr ⟨⟨0, Q'⟩, rfl, consAnon_envRead_zero.mpr hr'⟩
    | succ i =>
        exact .inr ⟨⟨i + 1, Q⟩, rfl, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩

theorem Env.ClosedCycles.consAnon_unghost {Ω : Env} {v : Value}
    (h : (Env.consAnon v Ω).ClosedCycles) : (Env.consAnon v.unghost Ω).ClosedCycles := by
  obtain ⟨f, -, happ, hpre, up, down⟩ := consAnon_unghost_reads v Ω
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hp⟩ := h.1 (up hr)
    rcases down hb with ⟨w, ηs, he⟩ | ⟨ρ, rfl, hb'⟩
    · cases he
    · rw [← happ] at hp
      exact ⟨ρ, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb', hpre.mp hp⟩
  · obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hp⟩ := h.2 (up hr)
    rcases down hl with ⟨w, ηs, he⟩ | ⟨ρ, rfl, hl'⟩
    · cases he
    · rw [← happ] at hp
      exact ⟨ρ, vis, β, τ_f, τs', v_c, hl', hpre.mp hp⟩

/-- Replacing the head by its `unghost` keeps `shc_closed`: every read of the new environment
    is one of the old. -/
theorem ShcClosed.consAnon_unghost {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : ShcClosed Γ (Env.consAnon v Ω)) : ShcClosed Γ (Env.consAnon v.unghost Ω) := by
  obtain ⟨f, -, -, -, up, -⟩ := consAnon_unghost_reads v Ω
  exact h.of_read_imp (fun hr => ⟨_, up hr⟩)

theorem Value.WeakWellFormed.unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.unghost.WeakWellFormed D Δ :=
  Value.unghost_ghost_rec (P := fun v => v.WeakWellFormed D Δ)
    (fun _ _ hw => by simpa only [Value.WeakWellFormed] using hw) h

theorem Env.WeakWellFormed.consAnon_unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : (Env.consAnon v Ω).WeakWellFormed D Δ Γ) :
    (Env.consAnon v.unghost Ω).WeakWellFormed D Δ Γ := by
  obtain ⟨f, hinj, -, -, up, down⟩ := consAnon_unghost_reads v Ω
  have back : ∀ {π r}, EnvRead (Env.consAnon v Ω) π r → (∀ w ηs, r ≠ .ghost w ηs) →
      ∃ ρ, EnvRead (Env.consAnon v.unghost Ω) ρ r := by
    intro π r hr hn
    rcases down hr with ⟨w, ηs, he⟩ | ⟨ρ, -, hr'⟩
    · exact absurd he (hn w ηs)
    · exact ⟨ρ, hr'⟩
  refine ⟨h.declsWf, h.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (h.bindingsWf (.anon, v) (by simp [Env.bindings_consAnon])).unghost
    · exact h.bindingsWf p (by simp [Env.bindings_consAnon, hp])
  · intro π π' ℓ u u' hr hr' hi hi'
    exact hinj (h.loanUnique (up hr) (up hr') hi hi')
  · intro π π' ℓ u u' hr hr' hi hi'
    exact hinj (h.borrowUnique (up hr) (up hr') hi hi')
  · intro π_l vis ℓ α₀ α τ_f τs hl
    obtain ⟨π_b, β₀, β, τ_p_0, τ_p, v_c, hb, ht⟩ := h.mlToMb (up hl)
    obtain ⟨ρ, hb'⟩ := back hb (fun _ _ he => Value.noConfusion he)
    exact ⟨ρ, β₀, β, τ_p_0, τ_p, v_c, hb', ht⟩
  · intro π_b ℓ α₀ α τ_p_0 τ_p v_c hb
    obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, ht⟩ := h.mbToMl (up hb)
    obtain ⟨ρ, hl'⟩ := back hl (fun _ _ he => Value.noConfusion he)
    exact ⟨ρ, vis, β₀, β, τ_f, τs, hl', ht⟩
  · intro π_l vis ℓ Α_c α τ_f τs hl
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, ht⟩ := h.cmlToCmb (up hl)
    obtain ⟨ρ, hb'⟩ := back hb (fun _ _ he => Value.noConfusion he)
    exact ⟨ρ, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb', ht⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := h.cmbToCml (up hb)
    obtain ⟨ρ, hl'⟩ := back hl (fun _ _ he => Value.noConfusion he)
    exact ⟨ρ, vis, α, τ_f, τs, hl', ht⟩
  · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l τ_p_l τ_p_b τ_f_l
      τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c hl hb
    exact h.rlRbCompat (up hl) (up hb)
  · intro π_l π_b vis ℓ Α_c β_l₀ β_b₀ β_l β_b τ_f_l τ_f_b_0 τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
    exact h.crlCrbCompat (up hl) (up hb)

/-- A place read with any capability also reads `unghost(v)`, below the ghost holders of `v`
    (PlaceProj-Enter-Ghost). -/
theorem Place.unghost {Γ : LftCtx} {Ω : Env} {p : BC.Place} {k : Capa} {v : Value}
    {π : Path} (h : Place Γ Ω p k v π) : ∃ π', Place Γ Ω p k v.unghost π' :=
  Value.unghost_ghost_rec (P := fun v => ∃ π', Place Γ Ω p k v π')
    (fun _ _ ⟨π', hp⟩ => by
      cases hp with
      | base hf hl hpe =>
          exact ⟨_, .base hf hl (hpe.then_empty (.enterGhost rfl (.base rfl rfl)))⟩)
    ⟨π, h⟩

end BorrowCheck.LLBCA

end
