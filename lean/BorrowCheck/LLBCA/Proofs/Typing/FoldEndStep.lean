module

public import BorrowCheck.LLBCA.Proofs.Typing.EndPadding
public import BorrowCheck.BC.Proofs.ExtEndLifetimes
public import BorrowCheck.BC.Proofs.SubstDeclMono
public import BorrowCheck.BC.Proofs.Reorganization

@[expose] public section

/-! # The fields of a folded ADT at the endings of its arguments

HasType-Fold types the fields at the field types `σ(field_k)` instantiated with the hidden list
`η⃗` of the value. Ending the folded target `T⟨α⃗'⟩⟨τ⃗'⟩` ends `α⃗'` and `τ⃗'` but not `η⃗`, while an
ending of `σ(field_k)` also ends the dead lifetimes of `η⃗`. The two are related by one
binding-free step from the ending of `σ(field_k)` to the field type at the ended arguments
(`EndPad.fold_field_step`): the latter ends to the former, since an ending is its own ending.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace EndPad

/-- **A field of a folded ADT, from the ending of its field type to the field type at the
    ended arguments.** For a well-formed folded type `T⟨α⃗'⟩⟨τ⃗'⟩` whose type arguments end to
    `τ⃗'_e`, each field type `σ(field_k)` (instantiated with `η⃗`) has an ending `τ_e` with a step
    `τ_e ≤ σ_e(field_k)` to the field type at `endLftArgs(Ξ, α⃗')`, `τ⃗'_e` and the same `η⃗`, in any
    context `Γ` consuming none of the lifetimes of `σ(field_k)`; the latter is then well formed
    and avoids the forbidden lifetimes of `Γ` too. -/
theorem fold_field_step {Δ : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.ExtLftCtx}
    {Ξ : BC.LftCtx} (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ.ctx x) (Α : BC.LftSet)
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs' τs'_e : List BC.Value} {ηs : List Lifetime} (hd : D.HasTypeDecl T T_d)
    (hw : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormed D Δ)
    (hlen : τs'.length = τs'_e.length)
    (hends : ∀ j (hj : j < τs'.length), τs'[j].EndLifetimes D Ξ (τs'_e[j]'(by omega)))
    (k : Nat) (hk : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length)
    (hnf : Γ.NoForbidden (T_d.fieldTypes n αs' τs' (ηs.map some))[k]) :
    ∃ hk' : k < (T_d.fieldTypes n (BC.endLftArgs Ξ αs') τs'_e (ηs.map some)).length,
      ∃ τe, (T_d.fieldTypes n αs' τs' (ηs.map some))[k].EndLifetimes D Ξ τe ∧
        BC.ExtSubtype D Δ Γ Α .regular τe
          (T_d.fieldTypes n (BC.endLftArgs Ξ αs') τs'_e (ηs.map some))[k] ∧
        (T_d.fieldTypes n (BC.endLftArgs Ξ αs') τs'_e (ηs.map some))[k].WellFormed D Δ ∧
        Γ.NoForbidden (T_d.fieldTypes n (BC.endLftArgs Ξ αs') τs'_e (ηs.map some))[k] := by
  obtain ⟨⟨T_d', hd', hlenα, hlenτ⟩, hargs, -⟩ := BC.Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd'
  have hwτ : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ :=
    fun j hj => hargs _ (List.getElem_mem hj)
  have hwτe : ∀ j (hj : j < τs'_e.length), τs'_e[j].WellFormed D Δ :=
    fun j hj => (hends j (by omega)).wf_fwd hD (hwτ j (by omega))
  have hendT : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').EndLifetimes D Ξ
      (.adt T ((BC.endLftArgs Ξ αs').map BC.LftVar.ofOpt) τs'_e) :=
    .adt rfl rfl (by simp [BC.endLftArgs_eq_map])
      (fun i hi => by simp [BC.endLftArgs_eq_map]) hlen hends
  have hwe := hendT.wf_fwd hD hw
  obtain ⟨hlenf, hE⟩ := BC.TypeDecl.fieldTypes_endLifetimes_adt (n := n) (γs := ηs.map some) hD hd
    hw.toL hw.closed hlen hends rfl
  have hk' : k < (T_d.fieldTypes n (BC.endLftArgs Ξ αs') τs'_e (ηs.map some)).length := by
    simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk ⊢
    exact hk
  obtain ⟨_, hEρ⟩ := BC.TypeDecl.fieldTypes_endLifetimes_adt (n := n) (γs := ηs.map some) hD hd
    hwe.toL hwe.closed rfl
    (fun j hj => BC.Value.EndLifetimes.refl_of_noLifetime hD
      ((hends j (by omega)).noLifetimeFor_right) (hwτe j hj)) rfl
  have hidem : BC.endLftArgs Ξ (BC.endLftArgs Ξ αs') = BC.endLftArgs Ξ αs' :=
    BC.endLftArgs_eq_self BC.endLftArgs_valid
  have hρe := hEρ k hk'
  have hτe := hE k hk
  simp only [hidem] at hρe
  have hwρ : (T_d.fieldTypes n (BC.endLftArgs Ξ αs') τs'_e (ηs.map some))[k].WellFormed D Δ :=
    BC.TypeDecl.fieldTypes_wellFormed hD hd hwe k hk'
  have hsub := BC.TypeDecl.fieldTypes_lifetimes_mono (T_d := T_d) (n := n)
    (αs₁ := BC.endLftArgs Ξ αs') (αs₂ := αs') (γs := ηs.map some) (τs₁ := τs'_e) (τs₂ := τs')
    (by simp [BC.endLftArgs_eq_map])
    (fun i h₁ h₂ => by
      simp only [BC.endLftArgs_eq_map, List.getElem_map, BC.LftCtx.endLft]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl)
    ⟨hlen.symm, fun j h₁ h₂ => bcEnd_lifetimes_subset hD (hends j h₂) (hwτ j h₂)⟩ k hk' hk
  have hnfρ := hnf.of_subset fun _ hx => hsub hx
  exact ⟨hk', _, hτe, (extSubtype_endLifetimes_selfC hD hΞ Α .regular hwρ hnfρ hρe).1, hwρ,
    hnfρ⟩

end EndPad

end BorrowCheck.LLBCA

end
