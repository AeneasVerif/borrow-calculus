module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.Lifetime

/-! # Evaluation preserves `valid(Ω)`

`Γ ⊢ valid(Ω)` (`Env.AllValidLifetimes`) is preserved by reorganizations
(`Reorg.allValid`) and by evaluation (operands, rvalues, statements and blocks):
every value written into the environment, and every value produced, has valid
lifetimes in the current lifetime context. Proof-only. -/

@[expose] public section

namespace BorrowCheck.BC

/-- A value reached by a place projection of a valid value is valid. -/
theorem Access.allValid {Γ Γ' : LftCtx} {τ τ' : Value} {ps : List Proj} {k : Capa}
    {Pi : PathElems} (h : Access Γ' τ ps k τ' Pi) (hτ : τ.AllValidLifetimes Γ) :
    τ'.AllValidLifetimes Γ := by
  induction h with
  | base _ he _ => subst he; exact hτ
  | derefBox hv _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_box.mp hτ)
  | derefMutBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_mutBorrow.mp hτ).2.2
  | derefSharedBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_shrBorrow.mp hτ).2
  | enterMutableLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_mutLoan.mp hτ).2
  | enterSharedLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_shrLoan.mp hτ).2
  | enterReservedLoan hv _ _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_resLoan.mp hτ).2.2.2.1
  | fieldTuple hv hg _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_tuple.mp hτ _ (List.mem_of_getElem? hg))
  | fieldCons hv hg _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_cons.mp hτ _ (List.mem_of_getElem? hg))

/-- A binding looked up in a valid environment is valid. -/
theorem Env.AllValidLifetimes.lookup {Γ : LftCtx} {Ω : Env} {i : Nat} {τ : Value}
    (hΩ : Env.AllValidLifetimes Γ Ω) (h : Ω.lookup i = some τ) : τ.AllValidLifetimes Γ := by
  cases hg : Ω.bindings[i]? with
  | none => simp [Env.lookup, hg] at h
  | some pair =>
      have he : pair.2 = τ := by simpa [Env.lookup, hg] using h
      exact he ▸ hΩ pair (List.mem_of_getElem? hg)

/-- A value accessed in a valid environment is valid. -/
theorem EnvAccess.allValid {Γ Γ' : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Value}
    {π : Path} (h : EnvAccess Γ' Ω p k τ π) (hΩ : Env.AllValidLifetimes Γ Ω) :
    τ.AllValidLifetimes Γ := by
  cases h with
  | base _ hl ha _ => exact ha.allValid (hΩ.lookup hl)

private theorem forall_mem_set {α : Type} {P : α → Prop} {xs : List α}
    {y : α} (hy : P y) (hx : ∀ x ∈ xs, P x) (i : Nat) :
    ∀ x ∈ xs.set i y, P x := by
  intro x hx'
  rcases List.mem_or_eq_of_mem_set hx' with h | h
  · exact hx x h
  · exact h ▸ hy

/-- Writing a valid value into a valid value gives a valid value. -/
theorem Write.allValid {Γ : LftCtx} {v new out : Value} {P : PathElems}
    (hw : Write v P new out) (hv : v.AllValidLifetimes Γ) (hn : new.AllValidLifetimes Γ) :
    out.AllValidLifetimes Γ := by
  induction hw with
  | base _ ho => subst ho; exact hn
  | derefBox hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      exact Value.AllValidLifetimes_box.mpr (ih (Value.AllValidLifetimes_box.mp hv) hn)
  | derefMutBorrow hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_mutBorrow.mp hv
      exact Value.AllValidLifetimes_mutBorrow.mpr ⟨hv_u.1, hv_u.2.1, ih hv_u.2.2 hn⟩
  | derefShrBorrow hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_shrBorrow.mp hv
      exact Value.AllValidLifetimes_shrBorrow.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | mutLoan hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_mutLoan.mp hv
      exact Value.AllValidLifetimes_mutLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | shrLoan hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_shrLoan.mp hv
      exact Value.AllValidLifetimes_shrLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | resLoan hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_resLoan.mp hv
      exact Value.AllValidLifetimes_resLoan.mpr
        ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, ih hv_u.2.2.2.1 hn, hv_u.2.2.2.2⟩
  | fieldTuple hv₀ hg _ ho _ ih =>
      subst hv₀; subst ho
      rw [Value.AllValidLifetimes_tuple] at hv ⊢
      exact forall_mem_set (P := fun v => Value.AllValidLifetimes Γ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _
  | fieldCons hv₀ hg _ ho _ ih =>
      subst hv₀; subst ho
      rw [Value.AllValidLifetimes_cons] at hv ⊢
      exact forall_mem_set (P := fun v => Value.AllValidLifetimes Γ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _

/-- Writing a valid value into a valid environment gives a valid environment. -/
theorem EnvWrite.allValid {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hv : Env.AllValidLifetimes Γ Ω)
    (hn : new.AllValidLifetimes Γ) : Env.AllValidLifetimes Γ Ω' := by
  cases hw with
  | @base root out hl hwrite he =>
      subst Ω'
      cases hg : Ω.bindings[π.pos]? with
      | none => simp [Env.lookup, hg] at hl
      | some pair =>
          have hroot : pair.2 = root := by
            simpa [Env.lookup, hg] using hl
          have hout := hwrite.allValid (hroot ▸ hv pair (List.mem_of_getElem? hg)) hn
          simp only [Env.update, hg]
          exact forall_mem_set (P := fun p : String × Value => p.2.AllValidLifetimes Γ)
            (y := (pair.1, out)) hout hv π.pos

/-- `valid(Ω)` is monotone in the live lifetimes. -/
theorem Env.AllValidLifetimes.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ' Ω :=
  fun p hp => (h p hp).mono hmap

/-- `valid(Ω)` survives any lifetime map applied to both the context and the
    environment. -/
theorem Env.AllValidLifetimes.substLifetimes {Γ : LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes (LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω) := by
  intro p hp
  simp only [Env.substLifetimes, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [Value.substLifetimes_eq_mapOpt]
  refine Value.AllValidLifetimes.mapOpt ?_ _ (h q hq)
  rintro (_ | a) ha
  · trivial
  · exact Finset.mem_image_of_mem σ ha

/-- Ending lifetimes gives an environment valid in the target context. -/
theorem Env.EndLifetimes.allValid {D : DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Env.AllValidLifetimes Γ Ω' := by
  cases Ω with
  | mk xs =>
      cases Ω' with
      | mk ys =>
          change List.Forall₂ _ xs ys at h
          change ∀ p ∈ ys, p.2.AllValidLifetimes Γ
          induction h with
          | nil => simp
          | cons hh _ ih =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hh.2.allValid_right
              · exact ih p hp

/-- **A reorganization step preserves `valid(Ω)`.** -/
theorem DirectReorg.allValid {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (he : DirectReorg D Δ Γ Ω Γ' Ω') (hv : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  cases he with
  | endLifetimes _ _ hend hΓ =>
      subst hΓ
      exact hend.allValid
  | equiv hle _ hΩ =>
      subst hΩ
      exact hv.mono hle.1
  | freshLifetime _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact hv.mono fun α h => Finset.mem_insert_of_mem h
  | addConstraint _ _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact Env.AllValidLifetimes.mono (Γ := Γ) (fun α h => h) hv
  | collapseLifetimes _ _ _ _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact hv.substLifetimes _
  | substLifetimes _ _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact hv.substLifetimes _
  | subtype hΓ _ hv' =>
      subst hΓ
      exact hv'
  | subtypeExists _ _ _ _ _ _ _ _ hv' hΓ =>
      subst hΓ
      exact hv'
  | freshSymbolic _ _ hwrite hΓ =>
      subst hΓ
      exact hwrite.allValid hv (.symbolic rfl)
  | addIfThenElseTrue _ ha _ hl _ hwrite hΓ =>
      subst hΓ
      exact hwrite.allValid hv (.ifThenElse rfl (ha.allValid hv) hl)
  | addIfThenElseFalse _ ha _ hl _ hwrite hΓ =>
      subst hΓ
      exact hwrite.allValid hv (.ifThenElse rfl hl (ha.allValid hv))

/-- **A reorganization preserves `valid(Ω)`.** -/
theorem Reorg.allValid {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (he : Reorg D Δ Γ Ω Γ' Ω') (hv : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  have key : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen (fun s t : LftCtx × Env =>
        DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      Env.AllValidLifetimes s.1 s.2 → Env.AllValidLifetimes t.1 t.2 := by
    intro s t h
    induction h with
    | refl => exact id
    | tail _ hstep ih => exact fun hs => hstep.allValid (ih hs)
  exact key he hv

end BorrowCheck.BC
