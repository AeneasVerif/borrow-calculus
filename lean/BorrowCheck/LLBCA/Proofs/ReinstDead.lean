module

public import BorrowCheck.LLBCA.Pin
public import BorrowCheck.BC.Proofs.LftRel

@[expose] public section

/-!
# Re-instantiation of the dead lifetimes (`doc/Proofs/llbca.typ`, Definition (re-instantiation
of the dead lifetimes))

List-level facts on the type arguments `τ⃗'_j` of a pin (`ReinstDead`): they have the
well-formedness, the shapes and the symbols of `τ⃗_j`.
-/

namespace BorrowCheck.LLBCA

/-- Every type re-instantiates its own dead lifetimes (no occurrence replaced). -/
theorem ReinstDead.refl (Γ : LftCtx) (τ : BC.Value) : ReinstDead Γ τ τ :=
  BC.Value.LftRel.refl (fun _ => Or.inl rfl) τ

theorem ReinstDead.mem {Γ : LftCtx} {τs τs' : List BC.Value} (hlen : τs'.length = τs.length)
    (h : ∀ j (hj : j < τs.length), ReinstDead Γ τs[j] (τs'[j]'(hlen ▸ hj)))
    {τ' : BC.Value} (hτ' : τ' ∈ τs') : ∃ τ ∈ τs, ReinstDead Γ τ τ' := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
  exact ⟨τs[j]'(hlen ▸ hj), List.getElem_mem _, h j (hlen ▸ hj)⟩

theorem ReinstDead.wellFormed_list {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {τs τs' : List BC.Value} (hlen : τs'.length = τs.length)
    (h : ∀ j (hj : j < τs.length), ReinstDead Γ τs[j] (τs'[j]'(hlen ▸ hj)))
    (hw : ∀ τ ∈ τs, BC.Value.WellFormed D Δ τ) :
    ∀ τ' ∈ τs', BC.Value.WellFormed D Δ τ' := by
  intro τ' hτ'
  obtain ⟨τ, hτ, hr⟩ := ReinstDead.mem hlen h hτ'
  exact BC.Value.LftRel.wellFormed hD hr (hw τ hτ)

theorem ReinstDead.shape_list {Γ : LftCtx} {τs τs' : List BC.Value}
    (hlen : τs'.length = τs.length)
    (h : ∀ j (hj : j < τs.length), ReinstDead Γ τs[j] (τs'[j]'(hlen ▸ hj))) :
    τs'.map BC.Value.shape = τs.map BC.Value.shape :=
  List.ext_getElem (by simp [hlen]) fun j hj _ => by
    simp only [List.getElem_map]
    exact BC.Value.LftRel.shape_eq (h j (by simpa [hlen] using hj))

theorem ReinstDead.symbols_list {Γ : LftCtx} {τs τs' : List BC.Value}
    (hlen : τs'.length = τs.length)
    (h : ∀ j (hj : j < τs.length), ReinstDead Γ τs[j] (τs'[j]'(hlen ▸ hj)))
    (hs : ∀ τ ∈ τs, τ.symbols = ∅) : ∀ τ' ∈ τs', τ'.symbols = ∅ := by
  intro τ' hτ'
  obtain ⟨τ, hτ, hr⟩ := ReinstDead.mem hlen h hτ'
  rw [BC.Value.LftRel.symbols_eq hr]
  exact hs τ hτ

end BorrowCheck.LLBCA

end
