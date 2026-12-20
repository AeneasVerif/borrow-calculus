module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.CrossFree549

/-!
# SHIELD case (B) at a visible enclosing fold: the node judgement at the bad shared loan (round m554B)

`reports/bc3-wB-m554.md`; CT-5 case (B) of row `candidateT_m206C` (`reports/bc3-wC-m536.md` cp. 2,
`reports/bc3-wB-m544.md` item 2). A fold's LLBCα index is not good for the trigger's `α₀` only when
its folded spine crosses a VISIBLE shared loan `SL(true, ℓ, η)` of a hidden `η` that is not shielded
for `α₀` (`Value.alphaAt_good_m536C`). Let `K_s` be the fold directly enclosing that loan. When `K_s`
sits at a visible position of its binding, its field type is hidden-free up to its shielded
existentials and its index has no hidden member (`Env.trigTop1X_of_vis_m549B`), so the descent of
`K_s`'s own typing CANNOT reach the loan by a congruence: Subtype-SharedLoan would put `η` below a
lifetime of the target (hidden, hence shielded, hence equal to `η`), Subtype-SharedLoan-Subsumed below
a member of the (good) index, Subtype-Refl into the target itself, and Subtype-SharedLoan-Dead-Left
needs `η` dead (it is live in `Γ^Ω`). Here:

* `BC.SubtypeTF.NodeSLCore_m554B` / `BC.SubtypeTF.nodeSL_m554B`: the node judgement at a shared-loan
  source, its target-side loan layers peeled (as `BC.SubtypeTF.nodeMB_m544` at a mutable borrow);
* `BC.SubtypeTF.nodeSL_false_m554B`: at a hidden, unshielded `η`, with the index good and the target
  `HUC`, the transparent outcomes (Refl, the congruence, Subsumed, Dead-Left) are impossible; only an
  absorber is left (a forgetting rule or Subtype-MutableLoan-RightForget).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m554B): **the core rule of a node judgement at a shared-loan source**
    `shared_loan a τ ≤ t₁` (its target-side loan layers already peeled): a forgetting rule (Subtype-Bot,
    Subtype-MutableBorrow-Dead-Right, Subtype-SharedBorrow-Dead-Right: the source forgettable outside,
    compatible with the target); Subtype-MutableLoan-RightForget at a region that is not dead;
    Subtype-Refl; the congruence Subtype-SharedLoan (`a ≤ β`); Subtype-SharedLoan-Subsumed (`a ≤ β` for
    a member `β` of the index); Subtype-SharedLoan-Dead-Left (`a` dead). -/
def BC.SubtypeTF.NodeSLCore_m554B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α₁ : BC.LftSet) (a : Option Lifetime) (τ t₁ : BC.Ty) : Prop :=
  (BC.Forgettable D Δ Γ Α₁ false (.shrLoan a τ) ∧
    ((∃ A, t₁ = .bot A ∧ BC.Compat D A (.shrLoan a τ) ∧ A.WellFormed D Δ) ∨
      (∃ (β : Option Lifetime) (p' c' : BC.Ty), t₁ = .mutBorrow β p' c' ∧ BC.LftDead Γ β ∧
        BC.Compat D p' c' ∧ BC.Compat D (.shrLoan a τ) t₁) ∨
      (∃ (β : Option Lifetime) (τ' : BC.Ty), t₁ = .shrBorrow β τ' ∧ BC.LftDead Γ β ∧
        BC.Compat D (.shrLoan a τ) t₁))) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty), t₁ = .mutLoan ρ τ' ∧ ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α₁ (.shrLoan a τ) τ' ∧
    BC.Forgettable D Δ Γ Α₁ true (.shrLoan a τ)) ∨
  t₁ = .shrLoan a τ ∨
  (∃ (β : Option Lifetime) (τ' : BC.Ty), t₁ = .shrLoan β τ' ∧ BC.LftLe Γ a β) ∨
  (∃ β : Option Lifetime, β ∈ Α₁ ∧ BC.LftLe Γ a β) ∨
  BC.LftDead Γ a

/-- **The node judgement at a shared loan** (round m554B; `BC.SubtypeTF.nodeMB_m544` at a shared-loan
    source): a trans-free `shared_loan a τ ≤ t`, its target-side loan layers peeled
    (Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right, -ReservedBorrow-Right, and
    RightForget at a dead region; `BC.Ty.GPath_m256A` steps consuming no path element, the index
    extended by the shared loans' regions), ends at a core rule (`BC.SubtypeTF.NodeSLCore_m554B`);
    every judgement below the peeled target rebuilds `≤ t`. Induction on the target's size. -/
theorem BC.SubtypeTF.nodeSL_m554B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) (α₀ : Lifetime)
    (ok : Option Lifetime → Prop) {a : Option Lifetime} {τ : BC.Ty} :
    ∀ (n : Nat) {t : BC.Ty} {Α : BC.LftSet}, t.size < n →
      BC.SubtypeTF D Δ Γ Α (.shrLoan a τ) t →
      ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
        (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
        BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
        (BC.LftSet.Good_m536C Γ Ω α₀ Α → BC.Ty.HUC_m544 Γ Ω α₀ t →
          BC.LftSet.Good_m536C Γ Ω α₀ Α₁ ∧ BC.Ty.HUC_m544 Γ Ω α₀ t₁) ∧
        BC.SubtypeTF.NodeSLCore_m554B D Δ Γ Α₁ a τ t₁
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, Α, hn, h => by
      have here : BC.SubtypeTF.NodeSLCore_m554B D Δ Γ Α a τ t →
          ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
            (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
            BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
            (BC.LftSet.Good_m536C Γ Ω α₀ Α → BC.Ty.HUC_m544 Γ Ω α₀ t →
              BC.LftSet.Good_m536C Γ Ω α₀ Α₁ ∧ BC.Ty.HUC_m544 Γ Ω α₀ t₁) ∧
            BC.SubtypeTF.NodeSLCore_m554B D Δ Γ Α₁ a τ t₁ :=
        fun hc => ⟨t, Α, fun _ hs => hs, .nil, .refl, fun hg hu => ⟨hg, hu⟩, hc⟩
      cases h with
      | refl he => exact here (.inr (.inr (.inl he.symm)))
      | shrLoan h0 h1 hle _ =>
          subst h1
          injection h0 with e0 e1
          simp only [BC.LftVar.monadLift_inj] at e0
          subst e0 e1
          exact here (.inr (.inr (.inr (.inl ⟨_, _, rfl, hle⟩))))
      | shrLoanSubsumed h0 _ hβ hle _ =>
          injection h0 with e0 e1
          simp only [BC.LftVar.monadLift_inj] at e0
          subst e0 e1
          exact here (.inr (.inr (.inr (.inr (.inl ⟨_, hβ, hle⟩)))))
      | shrLoanDeadLeft h0 _ hd _ =>
          injection h0 with e0 e1
          simp only [BC.LftVar.monadLift_inj] at e0
          subst e0 e1
          exact here (.inr (.inr (.inr (.inr (.inr hd)))))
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
          · /- at a dead region RightForget is the peel Subtype-MutableLoan-Right -/
            rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
              BC.SubtypeTF.nodeSL_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) hk
            refine ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
              fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_right _ hx
          · exact here (.inr (.inl ⟨_, _, rfl, hd, hk, hf⟩))
      | mutLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeSL_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
            fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes]
          exact Finset.mem_union_right _ hx
      | shrLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeSL_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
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
            BC.SubtypeTF.nodeSL_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .resLoanRight rfl hd hc₁ hc₂ (hreb s hs) hw₁ hw₂, .resLoan hgp,
            .resLoan htp, fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | resBorrowRight h1 h' hw =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeSL_m554B Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .resBorrowRight rfl (hreb s hs) hw, .resBorrow hgp,
            .resBorrow htp, fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | _ => subst_vars; contradiction

/-- **A hidden unshielded shared loan has no transparent node judgement** (round m554B): at a shared
    loan of a hidden `η` that is NOT shielded for `α₀`, with the index good and the (peeled) target
    `HUC` for `α₀`, none of Subtype-Refl, Subtype-SharedLoan, Subtype-SharedLoan-Subsumed and
    Subtype-SharedLoan-Dead-Left types it. Refl and the congruence put `η` below a lifetime of the
    target, Subsumed below a member of the index; that lifetime is hidden
    (`Env.hctx_lftLe_hidden`) hence shielded, and a hidden lifetime below a shielded one is that one
    (`Env.eq_of_le_noIn_m536C`); Dead-Left needs `η` dead, but a hidden lifetime is live in `Γ^Ω`. -/
theorem BC.SubtypeTF.nodeSL_false_m554B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ₀.live) (hup : Env.UpWf Γ₀ Ω)
    {α₀ η : Lifetime} (hηh : η ∈ Ω.hidden) (hηs : ¬ Env.Shielded_m536C Ω α₀ η)
    {Α₁ : BC.LftSet} {τ t₁ : BC.Ty} (hg : BC.LftSet.Good_m536C (Env.hctx Γ₀ Ω) Ω α₀ Α₁)
    (hu : BC.Ty.HUC_m544 (Env.hctx Γ₀ Ω) Ω α₀ t₁)
    (h : t₁ = .shrLoan (some η) τ ∨
      (∃ (β : Option Lifetime) (τ' : BC.Ty), t₁ = .shrLoan β τ' ∧
        BC.LftLe (Env.hctx Γ₀ Ω) (some η) β) ∨
      (∃ β : Option Lifetime, β ∈ Α₁ ∧ BC.LftLe (Env.hctx Γ₀ Ω) (some η) β) ∨
      BC.LftDead (Env.hctx Γ₀ Ω) (some η)) : False := by
  /- a hidden `y` above `η` that is good makes `η` shielded -/
  have key : ∀ y : Lifetime, BC.LftLe (Env.hctx Γ₀ Ω) (some η) (some y) →
      Env.LftGood_m536C (Env.hctx Γ₀ Ω) Ω α₀ y → False := fun y hle hyG => by
    rcases Env.hctx_lftLe_hidden hnl hup hle η rfl hηh with ⟨y', hy', hyh⟩ | ⟨cu, hcu, y', hy', hcy⟩
    · cases hy'
      have hsh := hyG.1 hyh
      have := Env.eq_of_le_noIn_m536C hnl hup hηh hyh hle hsh.1
      subst this
      exact hηs hsh
    · cases hy'
      have hyn : y ∉ Ω.hidden := fun hyh => hnl y hyh (hcy.live (hup.1 cu hcu).2)
      exact hyG.2 hyn cu hcu (Env.lftLe_hctx_of_live hcy cu.longer rfl (hup.1 cu hcu).2)
  rcases h with rfl | ⟨β, τ', rfl, hle⟩ | ⟨β, hβ, hle⟩ | hd
  · refine hηs ((hu η ?_).1 hηh)
    simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 rfl)
  · rcases Env.hctx_lftLe_hidden hnl hup hle η rfl hηh with ⟨y, rfl, -⟩ | ⟨_, _, y, rfl, -⟩
    · refine key y hle (hu y ?_)
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 rfl)
    · refine key y hle (hu y ?_)
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 rfl)
  · rcases Env.hctx_lftLe_hidden hnl hup hle η rfl hηh with ⟨y, rfl, -⟩ | ⟨_, _, y, rfl, -⟩
    · exact key y hle (hg y hβ)
    · exact key y hle (hg y hβ)
  · cases hd with
    | dead he hn =>
        cases he
        exact hn ((Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr hηh))
    | emptyDead he => cases he

end BorrowCheck.LLBCA

end
