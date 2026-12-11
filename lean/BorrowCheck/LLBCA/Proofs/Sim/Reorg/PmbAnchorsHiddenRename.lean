module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHiddenEnlarge
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtP6
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# `Env.PmbAnchorsHidden` through renamings, substitutions, Unfold and cyclic-set enlargement

Proof-only (`reports/bc3-hcs-design-v17.md` R27.9 §4). Under valid lifetimes the conjunct is the
context-free `Value.PmbContentsHidden` of every binding (`Env.PmbAnchorsHidden.contentsHidden`), and
renamings and substitutions keep that form (anchors `∅` stay `∅`). Reorg-Unfold renames, then
overwrites a fold by a constructor application with the same fields.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

mutual
/-- A renaming keeps the fold anchors hidden. -/
theorem Value.AnchorsHidden.rename (ρ : Lifetime → Lifetime) : ∀ {v : Value},
    v.AnchorsHidden → (v.rename ρ).AnchorsHidden
  | .lit _ _, _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .var _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .tuple vs, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Values.AnchorsHidden.rename ρ (vs := vs) h
  | .mutLoan .., _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .mutBorrow _ _ _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .deadMutBorrow _ _ _ _ _ none, _ | .deadMutBorrow _ _ _ _ _ (some _), _ => by
      simp only [Value.rename, Value.AnchorsHidden]
  | .cyclicMutLoan .., _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .virtualMutLoan _ _ v _ _, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .fakeMutLoan _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .shrLoan _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .shrBorrow .., _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .deadShrBorrow _ _ _ none, _ | .deadShrBorrow _ _ _ (some _), _ => by
      simp only [Value.rename, Value.AnchorsHidden]
  | .resBorrow .., _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .activatedResBorrow _ _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .cyclicResBorrow .., _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .activatedResLoan _ _ _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .box v, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h
  | .adt _ _ true none _ vs _ _ _, ⟨hζ, h⟩ => by
      simp only [Value.rename, Value.AnchorsHidden, hζ, Option.map_none, true_and]
      exact Values.AnchorsHidden.rename ρ (vs := vs) h
  | .adt _ _ true (some _) _ vs _ _ _, ⟨hζ, h⟩ => by
      simp only [Value.rename, Value.AnchorsHidden, hζ, Option.map_none, true_and]
      exact Values.AnchorsHidden.rename ρ (vs := vs) h
  | .adt _ _ false _ _ vs _ _ _, ⟨hζ, h⟩ => by
      simp only [Value.rename, Value.AnchorsHidden, hζ, Option.map_none, true_and]
      exact Values.AnchorsHidden.rename ρ (vs := vs) h
  | .variants _ _ _ vs _, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Values.AnchorsHidden.rename ρ (vs := vs) h
  | .bot none _, _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .bot (some _) _, _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .fnPtr .., _ => by simp only [Value.rename, Value.AnchorsHidden]
  | .ifThenElse _ _ v _ _, h => by
      simp only [Value.rename, Value.AnchorsHidden]
      exact Value.AnchorsHidden.rename ρ (v := v) h

theorem Values.AnchorsHidden.rename (ρ : Lifetime → Lifetime) :
    ∀ {vs : List Value}, Values.AnchorsHidden vs →
      Values.AnchorsHidden (vs.map (Value.rename ρ))
  | [], _ => trivial
  | v :: vs, ⟨h, hs⟩ =>
      ⟨Value.AnchorsHidden.rename ρ (v := v) h,
        Values.AnchorsHidden.rename ρ (vs := vs) hs⟩
end

/-- A renamed value is a pinned mutable borrow only if the value is one, with the renamed
    content. -/
theorem Value.rename_eq_pinnedMutBorrow {ρ : Lifetime → Lifetime} {w : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (h : w.rename ρ = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) :
    ∃ (α₀' : Lifetime) (β' : Option Lifetime) (σ_p_0 σ_p σ_c : BC.Ty) (u₀ : Value),
      w = .pinnedMutBorrow ℓ α₀' β' σ_p_0 σ_p σ_c u₀ ∧ u = u₀.rename ρ := by
  cases w with
  | pinnedMutBorrow ℓ' a b t₀ t t' u₀ =>
      simp only [Value.rename, Value.pinnedMutBorrow.injEq] at h
      obtain ⟨rfl, -, -, -, -, -, rfl⟩ := h
      exact ⟨_, _, _, _, _, _, rfl, rfl⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases αs with
          | none => simp [Value.rename] at h
          | some => simp [Value.rename] at h
      | false => simp [Value.rename] at h
  | bot o τ =>
      cases o with
      | none => simp [Value.rename] at h
      | some => simp [Value.rename] at h
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.rename] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan
    | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.rename] at h

/-- A renaming keeps the context-free form. -/
theorem Value.PmbContentsHidden.rename (ρ : Lifetime → Lifetime) {v : Value}
    (h : v.PmbContentsHidden) : (v.rename ρ).PmbContentsHidden := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr
  obtain ⟨w₀, hw₀, he⟩ := Read.rename_inv ρ Q hr
  obtain ⟨α₀', β', σ_p_0, σ_p, σ_c, u₀, rfl, rfl⟩ := Value.rename_eq_pinnedMutBorrow he
  exact Value.AnchorsHidden.rename ρ (h Q ℓ α₀' β' σ_p_0 σ_p σ_c u₀ hw₀)

/-- **Reorg-RenameHidden keeps `Env.PmbAnchorsHidden`** (in any context), under valid
    lifetimes. -/
theorem Env.PmbAnchorsHidden.rename {Γ Γ' : BC.LftCtx} {Ω : Env} (ρ : Lifetime → Lifetime)
    (h : Env.PmbAnchorsHidden Γ Ω) (hval : Env.AllValidLifetimes Γ Ω) :
    Env.PmbAnchorsHidden Γ' (Ω.rename ρ) := by
  refine Env.PmbAnchorsHidden.of_contentsHidden fun b v hm => ?_
  rw [Env.bindings_rename] at hm
  obtain ⟨⟨b₀, v₀⟩, hm₀, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (h.contentsHidden hval b₀ v₀ hm₀).rename ρ

/-- **Reorg-Unfold keeps `Env.PmbAnchorsHidden`** (in any context), under valid lifetimes: the
    renaming keeps it (`Env.PmbAnchorsHidden.rename`), and the unfolded constructor application
    has the fields of the renamed fold, no anchor, and fewer hidden lifetimes. -/
theorem Env.PmbAnchorsHidden.unfold {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {π : Path} {T : String}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {ρ : Lifetime → Lifetime}
    (h : Env.PmbAnchorsHidden Γ Ω) (hval : Env.AllValidLifetimes Γ Ω)
    (hr : EnvRead Ω π (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hw : EnvWrite (Ω.rename ρ) π
      (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω') :
    Env.PmbAnchorsHidden Γ' Ω' := by
  have hR : Env.PmbAnchorsHidden Γ' (Ω.rename ρ) := h.rename ρ hval
  have hrR := EnvRead.rename ρ hr
  simp only [Value.rename] at hrR
  have hv := hR.envRead hrR
  have hp := hw.hidden_perm hrR
  simp only [Value.hidden] at hp
  have hp' : (Ω'.hidden ++ ηs.map ρ).Perm (Ω.rename ρ).hidden := by
    have h' : ((Ω'.hidden ++ ηs.map ρ) ++ Values.hidden (υs.map (Value.rename ρ))).Perm
        ((Ω.rename ρ).hidden ++ Values.hidden (υs.map (Value.rename ρ))) := by
      simpa only [List.append_nil, List.nil_append, List.append_assoc] using hp
    exact (List.perm_append_right_iff _).mp h'
  refine hR.envWrite (Γ' := Γ') hw hrR ?_ hv.adt_fields
    (fun _ => by simp only [Value.AnchorsDead]; exact fun h => ⟨(.emptyDead rfl), h.2⟩)
  intro x hx
  rw [Env.hctx_live] at hx ⊢
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (hp'.mem_iff.mp (List.mem_append_left _ (List.mem_toFinset.mp hx))))

end BorrowCheck.LLBCA

end
