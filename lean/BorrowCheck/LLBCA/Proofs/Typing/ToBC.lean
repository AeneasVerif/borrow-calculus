import BorrowCheck.LLBCA.Proofs.WellFormed
import BorrowCheck.LLBCA.Proofs.ToBC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem latestFuture_mem (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

/-- A well-formed value admits its deterministic BC conversion as a shared view. -/
theorem Value.WellFormed.shared_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    (hwf : v.WellFormed D Δ Γ) :
    SharedSubtypeVT D Δ Γ v v.toBC := by
  have key : ∀ n, ∀ {v : Value}, v.WellFormed D Δ Γ →
      sizeOf v < n → SharedSubtypeVT D Δ Γ v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v hwf hsize
        omega
    | succ n ih =>
        intro v hwf hsize
        cases v with
        | lit lv => exact .lit rfl (by simp only [Value.toBC])
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            exact .var rfl (by simp only [Value.toBC]) ⟨τ, hlookup⟩
        | tuple vs =>
            exact .tuple (τs := vs.map Value.toBC)
              rfl (by simp only [Value.toBC])
              (by simp) (fun i hi => by
                simpa only [List.getElem_map] using
                  ih (Values.WellFormed.get hwf i hi)
                    (by
                      have hcomponent := Value.getElem_size_lt vs i hi
                      omega))
        | mutLoan ℓ α₀ α τ_f τs =>
            exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
              (BC.SharedSubtype.refl (Δ := Δ.toBC)
                (by simp only [Value.toBC]))
        | mutBorrow ℓ α₀ α τ_p v =>
            exact .mutBorrow rfl (by simp only [Value.toBC])
              hwf.1 BC.Compat.refl
              (ih hwf.2.2 (by simp_all; omega))
        | deadMutBorrow α τ_p τ_c v_inner =>
            exact .deadMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              BC.Compat.refl (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl)
        | virtualMutLoan α₀ α v τ_f τs =>
            exact .virtualMutLoan rfl hwf.2.1
              (latestFuture_mem τ_f τs)
              (BC.SharedSubtype.refl (Δ := Δ.toBC)
                (by simp only [Value.toBC]))
        | fakeMutLoan α v =>
            exact .fakeMutLoan rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (ih hwf (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega))
        | shrLoan ℓ α v =>
            exact .shrLoan (β := α) rfl (by simp only [Value.toBC])
              (ih hwf (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega))
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            exact .shrBorrow rfl (by simp only [Value.toBC]) hwf.1 hwf.2
        | deadShrBorrow α τ v_inner =>
            exact .deadShrBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl)
        | box v =>
            exact .box rfl (by simp only [Value.toBC]) (ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | bot v τ =>
            exact .botBot rfl (by simp only [Value.toBC]) BC.Compat.refl
        | adt T n? cons αs τs βs τs' vs =>
            obtain ⟨⟨T_d, hlookup, _, _, _, hsub, _⟩, hvs⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ vs[k] vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            match hn : n?, hc : cons with
            | some n, true =>
                subst hn
                subst hc
                refine .cons (αs' := βs) (τs'' := τs') (μs := vs.map Value.toBC)
                  rfl (by simp only [Value.toBC]) hsub.toShared
                  (by simp) (fun k hk => ?_)
                simpa only [List.getElem_map] using hfields k hk
            | some n, false =>
                subst hn
                subst hc
                exact .adt rfl (by simp only [Value.toBC]) hsub.toShared
            | none, _ =>
                subst hn
                exact .adt rfl (by simp only [Value.toBC]) hsub.toShared
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA
