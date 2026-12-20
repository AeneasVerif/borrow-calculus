module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ShieldBVis554

/-!
# RAISE at a visible parent fold: the node judgement at the nested fold (round m554B)

`reports/bc3-wB-m554.md`; item (3) RAISE of row `candidateT_m206C`'s clause (`reports/bc3-wB-m544.md`):
the trigger's innermost fold `K` has a field type naming a hidden lifetime `η` not shielded for the
trigger's `α₀`. `K`'s existentials are shielded (`Env.shielded_of_spineFold_m536C`), so `η` is a lifetime
of `K`'s HEADER, i.e. of `K`'s BC view `T<αs, τs>`. Let `K₁` be the fold directly enclosing `K`. When `K₁`
sits at a visible position, its field type is `HUC` and its index good (`Env.visCls_m554B`), so the
descent of `K₁`'s own typing to `K`'s node cannot end by Subtype-Refl there (the target would name `η`):
it ends at an absorber (a forgetting rule, RightForget) or by a header subtyping (Subtype-Adt,
Subtype-Adt-Struct, the folded comparison) — the genuine RAISE, whose step is a chain-up. Here:

* `BC.SubtypeTF.NodeAdtCore_m554B` / `BC.SubtypeTF.nodeAdt_m554B`: the node judgement at a folded-ADT
  source, its target-side loan layers peeled (as `BC.SubtypeTF.nodeSL_m554B`);
* `BC.SubtypeTF.nodeAdt_refl_false_m554B`: Subtype-Refl at a source naming a hidden unshielded lifetime is
  impossible against a `HUC` target.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m554B): **the core rule of a node judgement at a folded-ADT source**
    `T<αs, τs> ≤ t₁` (its target-side loan layers already peeled): a forgetting rule (Subtype-Bot,
    a Dead-Right rule: the source forgettable outside, compatible with the target);
    Subtype-MutableLoan-RightForget at a region that is not dead; Subtype-Refl; or a header subtyping —
    Subtype-Adt / the folded comparison (`t₁ = T<αs', τs'>`) or Subtype-Adt-Struct (`t₁` a constructor
    of `T`). -/
def BC.SubtypeTF.NodeAdtCore_m554B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α₁ : BC.LftSet) (σ t₁ : BC.Ty) : Prop :=
  (BC.Forgettable D Δ Γ Α₁ false σ ∧
    ((∃ A, t₁ = .bot A ∧ BC.Compat D A σ ∧ A.WellFormed D Δ) ∨
      (∃ (β : Option Lifetime) (p' c' : BC.Ty), t₁ = .mutBorrow β p' c' ∧ BC.LftDead Γ β ∧
        BC.Compat D p' c' ∧ BC.Compat D σ t₁) ∨
      (∃ (β : Option Lifetime) (τ' : BC.Ty), t₁ = .shrBorrow β τ' ∧ BC.LftDead Γ β ∧
        BC.Compat D σ t₁))) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty), t₁ = .mutLoan ρ τ' ∧ ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α₁ σ τ' ∧ BC.Forgettable D Δ Γ Α₁ true σ) ∨
  t₁ = σ ∨
  BC.SubtypeTF D Δ Γ Α₁ σ t₁ ∧ ((∃ (T : String) (αs' : List (Option BC.LftVar)) (τs' : List BC.Ty),
    t₁ = .adt T αs' τs') ∨ (∃ (T : String) (n : Nat) (τs' υs : List BC.Ty), t₁ = .cons T n τs' υs) ∨
    ∃ (T : String) (τs' : List BC.Ty) (V : List (Option (List BC.Ty))), t₁ = .variants T τs' V)

/- Merge m638: the six Subtype rules on sets of variants make the case split heavier. -/
set_option maxHeartbeats 400000 in
/-- **The node judgement at a folded-ADT source** (round m554B; `BC.SubtypeTF.nodeSL_m554B` at a source
    `T<αs, τs>`): a trans-free `T<αs, τs> ≤ t`, its target-side loan layers peeled, ends at a core rule
    (`BC.SubtypeTF.NodeAdtCore_m554B`); every judgement below the peeled target rebuilds `≤ t`. Induction
    on the target's size. -/
theorem BC.SubtypeTF.nodeAdt_m554B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) (α₀ : Lifetime)
    (ok : Option Lifetime → Prop) {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Ty} :
    ∀ (n : Nat) {t : BC.Ty} {Α : BC.LftSet}, t.size < n →
      BC.SubtypeTF D Δ Γ Α (.adt T αs τs) t →
      ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
        (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
        BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
        (BC.LftSet.Good_m536C Γ Ω α₀ Α → BC.Ty.HUC_m544 Γ Ω α₀ t →
          BC.LftSet.Good_m536C Γ Ω α₀ Α₁ ∧ BC.Ty.HUC_m544 Γ Ω α₀ t₁) ∧
        BC.SubtypeTF.NodeAdtCore_m554B D Δ Γ Α₁ (.adt T αs τs) t₁
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, Α, hn, h => by
      have here : BC.SubtypeTF.NodeAdtCore_m554B D Δ Γ Α (.adt T αs τs) t →
          ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
            (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
            BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
            (BC.LftSet.Good_m536C Γ Ω α₀ Α → BC.Ty.HUC_m544 Γ Ω α₀ t →
              BC.LftSet.Good_m536C Γ Ω α₀ Α₁ ∧ BC.Ty.HUC_m544 Γ Ω α₀ t₁) ∧
            BC.SubtypeTF.NodeAdtCore_m554B D Δ Γ Α₁ (.adt T αs τs) t₁ :=
        fun hc => ⟨t, Α, fun _ hs => hs, .nil, .refl, fun hg hu => ⟨hg, hu⟩, hc⟩
      have h₀ := h
      cases h with
      | refl he => exact here (.inr (.inr (.inl he.symm)))
      | adt _ h1 =>
          subst h1
          exact here (.inr (.inr (.inr ⟨h₀, .inl ⟨_, _, _, rfl⟩⟩)))
      | adtStruct _ _ h1 =>
          subst h1
          exact here (.inr (.inr (.inr ⟨h₀, .inr (.inl ⟨_, _, _, _, rfl⟩)⟩)))
      | adtStructAdt _ _ h1 =>
          subst h1
          exact here (.inr (.inr (.inr ⟨h₀, .inl ⟨_, _, _, rfl⟩⟩)))
      | adtVariants _ h1 =>
          subst h1
          exact here (.inr (.inr (.inr ⟨h₀, .inr (.inr ⟨_, _, _, rfl⟩)⟩)))
      | bot h0 h1 hf hcb hwb =>
          subst h0 h1
          exact here (.inl ⟨hf, .inl ⟨_, rfl, hcb, hwb⟩⟩)
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          subst h1
          exact here (.inl ⟨hf, .inr (.inl ⟨_, _, _, rfl, hd, hpc, hcm⟩)⟩)
      | shrBorrowDeadRight h1 hd hf hcm =>
          subst h1
          exact here (.inl ⟨hf, .inr (.inr ⟨_, _, rfl, hd, hcm⟩)⟩)
      | mutLoanRightForget h0 h1 hk hf =>
          subst h0 h1
          rename_i ρ τ'
          by_cases hd : BC.LftDead Γ ρ
          · rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
              BC.SubtypeTF.nodeAdt_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) hk
            refine ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
              fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_right _ hx
          · exact here (.inr (.inl ⟨_, _, rfl, hd, hk, hf⟩))
      | mutLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeAdt_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
            fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes]
          exact Finset.mem_union_right _ hx
      | shrLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeAdt_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .shrLoanRight rfl rfl (hreb s hs), .shrLoan hgp, .shrLoan htp,
            fun hg hu => hgood (hg.insert_m544 fun x hx => hu x ?_)
              (hu.sub fun x hx => ?_), hcore⟩
          · simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 hx)
          · simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_right _ hx
      | resLoanRight h1 hd hc₁ hc₂ h' hw₁ hw₂ =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeAdt_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .resLoanRight rfl hd hc₁ hc₂ (hreb s hs) hw₁ hw₂, .resLoan hgp,
            .resLoan htp, fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | resBorrowRight h1 h' hw =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeAdt_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .resBorrowRight rfl (hreb s hs) hw, .resBorrow hgp,
            .resBorrow htp, fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | variants h0 => cases h0
      | consVariants h0 => cases h0
      | variantsAdt h0 => cases h0
      | variantsStruct h0 => cases h0
      | variantsCons h0 => cases h0
      | _ => subst_vars; contradiction

/-- **Subtype-Refl is impossible at a source naming a hidden unshielded lifetime** (round m554B): the
    target would be the source, and a `HUC` target's hidden lifetimes are shielded. -/
theorem BC.Ty.HUC_m544.refl_false_m554B {G : BC.LftCtx} {Ω : Env} {α₀ η : Lifetime} {σ : BC.Ty}
    (hu : BC.Ty.HUC_m544 G Ω α₀ σ) (hη : η ∈ σ.lifetimes) (hηh : η ∈ Ω.hidden)
    (hηs : ¬ Env.Shielded_m536C Ω α₀ η) : False :=
  hηs ((hu η hη).1 hηh)

end BorrowCheck.LLBCA

end
