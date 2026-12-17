module

public import BorrowCheck.BL.Spec.ForgBudgetSound

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `Forgettable-Adt` from budgeted dues. The candidate `DerivPair₁`: the pairs of the regular subtyping derivations
    and the droppability pairs of the forgettability derivations, at interpretations whose forget-marked variables
    are certified (`ForgCert`). Strong induction on the budget gives the bounded judgements at every budget; a
    certificate gives an argument at every budget; `cand_le` concludes, budgets erased. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Pairs
variable (W A : Type) [Worlds W A] (D : DeclCtx)

def SubPair₁ : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) (ι : Interp A) (w : W),
    SubtypeM D Δ Γ Α m τ τ' ∧ m ≠ .shared ∧ τ.WellFormed D Δ ∧ Δ.names.Finite ∧ ReadsOn ι.args ∧
    (∀ a, TyVarForget Δ a → ForgCert D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ (∀ γ ∈ Α, dead v (ι.lft γ)) ∧ x = shareIn ι τ ∧ y = shareIn ι τ'

def DropPair₁ : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ : Ty) (ι : Interp A) (w : W),
    Forgettable D Δ Γ Α false τ ∧ τ.WellFormed D Δ ∧ Δ.names.Finite ∧ ReadsOn ι.args ∧
    (∀ a, TyVarForget Δ a → ForgCert D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ (∀ γ ∈ Α, dead v (ι.lft γ)) ∧ x = shareIn ι τ ∧ y = .empty x.layout

/-- The content of a forgettable mutable borrow below the top of its layout. -/
def TopPair₁ : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (α : Option LftVar) (τ_p τ_c : Ty) (ι : Interp A)
    (w : W), Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c) ∧ (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ ∧
    Δ.names.Finite ∧ ReadsOn ι.args ∧ (∀ a, TyVarForget Δ a → ForgCert D w (ι.args.ty a)) ∧ Models ι.lft Γ w ∧
    w ≤ v ∧ x = shareIn ι τ_c ∧ y = .none x.layout

def DerivPair₁ : Rel W A BCLeaf Shape := fun v x y =>
  SubPair₁ W A D v x y ∨ DropPair₁ W A D v x y ∨ TopPair₁ W A D v x y

end Pairs

section Reduce
variable {W A : Type} [Worlds W A] [Kill W A] {D : DeclCtx}

theorem derivPair₁_mono {w v : W} {x y : Sh A} (hv : w ≤ v) (h : DerivPair₁ W A D w x y) :
    DerivPair₁ W A D v x y := by
  rcases h with ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
    ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
    ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w₀, h1, q1, q2, q3, h2, h3, hw, rfl, rfl⟩
  · exact .inl ⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw.trans hv,
      fun γ hγ => Worlds.dead_mono hv (hΑ γ hγ), rfl, rfl⟩
  · exact .inr (.inl ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw.trans hv,
      fun γ hγ => Worlds.dead_mono hv (hΑ γ hγ), rfl, rfl⟩)
  · exact .inr (.inr ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w₀, h1, q1, q2, q3, h2, h3, hw.trans hv, rfl, rfl⟩)

theorem inGN_derivPair₁ {n : Nat} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') (h0 : m ≠ .shared) (hw : τ.WellFormed D Δ) :
    InGN W A D (DerivPair₁ W A D) n Δ Γ Α τ τ' :=
  fun ι w ha hm v hv hΑ => .inl ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, ha.2.1, ha.2.2, fun a h' => (ha.1 a h').1, hm, hv,
    hΑ, rfl, rfl⟩

theorem topGN_derivPair₁ {n : Nat} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {α : Option LftVar}
    {τ_p τ_c : Ty} (h : Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c)) (hw : (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ) :
    TopGN W A D (DerivPair₁ W A D) n Δ Γ τ_c :=
  fun ι w ha hm v hv => .inr (.inr ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w, h, hw, ha.2.1, ha.2.2,
    fun a h' => (ha.1 a h').1, hm, hv, rfl, rfl⟩)

variable [AdtsDecls D] (hD : D.WellFormed)
include hD

/-- **Forgetting at every budget**, by strong induction on the budget. -/
theorem forgGN_all (n : Nat) : ∀ (Δ : TyVarCtx), Δ.names.Finite → ∀ (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty),
    Forgettable D Δ Γ Α inside τ → τ.WellFormed D Δ → ForgGN W A D (DerivPair₁ W A D) n Δ Γ Α inside τ := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro Δ hfin Γ Α inside τ h hw
    exact forgGN_sound (G := DerivPair₁ W A D) hD (fun _ _ _ _ hv g => derivPair₁_mono hv g)
      (fun h h0 hw => inGN_derivPair₁ h h0 hw) (fun h hw => topGN_derivPair₁ h hw)
      (fun k hk Δ' Γ' φ hφ hwφ ι w ha hm => IH k hk Δ' ha.2.1 Γ' ∅ false φ hφ hwφ ι w ha hm) hfin h hw

/-- **Subtyping at every budget.** -/
theorem subGN_all (n : Nat) {Δ : TyVarCtx} (hfin : Δ.names.Finite) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ τ' : Ty} (h : SubtypeM D Δ Γ Α m τ τ') (h0 : m ≠ .shared) (hw : τ.WellFormed D Δ) :
    SubGN W A D (DerivPair₁ W A D) n Δ Γ Α τ τ' :=
  subGN_sound (G := DerivPair₁ W A D) hD (fun _ _ _ _ hv g => derivPair₁_mono hv g)
    (fun h h0 hw => inGN_derivPair₁ h h0 hw) (fun h hw => topGN_derivPair₁ h hw)
    (fun k _ Δ' Γ' φ hφ hwφ ι w ha hm => forgGN_all hD k Δ' ha.2.1 Γ' ∅ false φ hφ hwφ ι w ha hm) hfin h h0 hw

/-- **A certificate is an argument at every budget**, by induction on the certificate. -/
theorem forgCert_argN {w : W} {x : Sh A} (h : ForgCert D w x) :
    ∀ n, ArgN D (fun v => Upto (CandOf D (DerivPair₁ W A D)) v) n w x := by
  induction h with
  | actual hd =>
    exact fun n => ⟨.actual hd, fun v hv => ⟨complete_of_le (le_mono hd hv) Share.complete_empty,
      payN_of_droppable (le_mono hd hv)⟩⟩
  | future h hv ih => exact fun n => ⟨.future h hv, fun u hu => (ih n).2 u (hv.trans hu)⟩
  | @typed w Δ Γ τ ι hF hw hfin hR hm hA ih =>
    intro n
    have F := forgGN_all hD n Δ hfin Γ ∅ false τ hF hw ι w ⟨fun a ha => ih a ha n, hfin, hR⟩ hm
    exact ⟨.typed hF hw hfin hR hm hA, fun v hv => ⟨F.2 rfl v hv (by simp), F.1 v hv⟩⟩

theorem argsN_of_cert {n : Nat} {Δ : TyVarCtx} {ι : Interp A} {w : W}
    (h : ∀ a, TyVarForget Δ a → ForgCert D w (ι.args.ty a)) (hfin : Δ.names.Finite) (hR : ReadsOn ι.args) :
    ArgsN W A D (DerivPair₁ W A D) n Δ ι w :=
  ⟨fun a ha => forgCert_argN hD (h a ha) n, hfin, hR⟩

/-- **The candidate is in the order.** -/
theorem candOf₁_le {w : W} {x y : Sh A} (h : CandOf D (DerivPair₁ W A D) w x y) : w ⊩ x ≤ y := by
  refine cand_le (G := DerivPair₁ W A D) hD (fun _ _ _ _ hv g => derivPair₁_mono hv g) ?_ ?_ ?_ h
  · rintro w x y (⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, -, -, rfl, rfl⟩ | ⟨Δ, Γ, Α, τ, ι, w₀, -, -, -, -, -, -, -, -, rfl, rfl⟩ |
      ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩)
    · exact layout_eq_of_leR ((subGN_all hD 0 q2 h1 h0 q1 ι w₀ (argsN_of_cert hD h2 q2 q3) h3).1)
    · rfl
    · rfl
  · rintro w x y (⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ | ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw, hΑ, rfl, rfl⟩ |
      ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩)
    · exact ((subGN_all hD 0 q2 h1 h0 q1 ι w₀ (argsN_of_cert hD h2 q2 q3) h3).2.2 w hw hΑ).2.toHeadStep
    · exact (headS_empty_of fun u hu => (forgGN_all hD 0 Δ q2 Γ Α false τ h1 q1 ι w₀ (argsN_of_cert hD h2 q2 q3) h3).2 rfl u
        (hw.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ)).toHeadStep
    · exact fun v _ => ⟨Head.match_none.2 (Share.layout_hd _ _),
        .inl ⟨by simp [Share.hdR, Head.hollow], Share.layout_hdR _ _⟩⟩
  · rintro - w x y (⟨Δ, Γ, Α, m, τ, τ', ι, w₀, h1, h0, q1, q2, q3, h2, h3, hw, -, rfl, rfl⟩ | ⟨Δ, Γ, Α, τ, ι, w₀, h1, q1, q2, q3, h2, h3, hw, -, rfl, rfl⟩ |
      ⟨Δ, Γ, Α, inside, α, τ_p, τ_c, ι, w₀, h1, q1, q2, q3, h2, h3, hw, rfl, rfl⟩)
    · intro v hv o ho
      obtain ⟨k, hk⟩ := Share.DueG.exists_dueGN ho
      exact (((subGN_all hD k q2 h1 h0 q1 ι w₀ (argsN_of_cert hD h2 q2 q3) h3).2.1 k le_rfl v (hw.trans hv)).simN o hk).mono
        fun _ h => by obtain ⟨g', hg, h⟩ := h; exact ⟨g', hg, h.toDueG⟩
    · intro v hv o ho
      obtain ⟨k, hk⟩ := Share.Due.exists_dueN (Share.mem_dues_of_duesG' ho)
      exact .base ((forgGN_all hD k Δ q2 Γ Α false τ h1 q1 ι w₀ (argsN_of_cert hD h2 q2 q3) h3).1 v (hw.trans hv) _ hk)
    · intro v hv o ho
      obtain ⟨k, hk⟩ := Share.Due.exists_dueN (Share.mem_dues_of_duesG' ho)
      have H := (forgGN_all hD k Δ q2 Γ Α inside _ h1 q1 ι w₀ (argsN_of_cert hD h2 q2 q3) h3).1 v (hw.trans hv)
      simp only [shareIn_mutBorrow, toFree?_do] at H
      exact .base (H _ (.ptr (.content hk)))

theorem derivPair₁_le {w : W} {x y : Sh A} (h : DerivPair₁ W A D w x y) : w ⊩ x ≤ y := candOf₁_le hD (.inl h)

/-- **`Forgettable-Adt`** on a well-formed context from the bounded rule lemmas. -/
theorem forg_adt_of_budget {Δ : TyVarCtx} : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}, v = .adt T (αs.map LftVar.ofOpt) τs →
    v.WellFormed D Δ → D.HasTypeDecl T T_d → T_d.lifetimes.length = αs.length → T_d.typeVars.length = τs.length →
    AdtLftForgettable D Γ T αs →
    (∀ j (hj : j < τs.length), T_d.varIsForget j = true → ForgSem W A Δ Γ ∅ false τs[j]) →
    ForgSem W A Δ Γ Α inside v := by
  rintro Γ Α inside v T T_d αs τs rfl hwT hd hlα hlτ hl hs ι w ha hco hm
  have hdrop : ∀ u, w ≤ u → (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).Droppable u := fun u hu => by
    obtain ⟨Δ', Γ', Α', τ, ι', w', hF, hwτ, hfin', hR', ha', hm', hw', hΑ', hx, hy⟩ :=
      instDrop_dropPair hD ⟨ι, w, Γ, T, T_d, αs, τs, hu, ha, hco, hm, hd, hwT, hlα, hlτ, hl, hs, rfl, rfl⟩
    exact derivPair₁_le hD (.inr (.inl ⟨Δ', Γ', Α', τ, ι', w', hF, hwτ, hfin', hR', fun a h' => .actual (ha' a h'), hm',
      hw', hΑ', hx, hy⟩))
  refine ⟨fun u hu o ho => ?_, fun _ u hu _ => hdrop u hu⟩
  have c := le_dues (hdrop u hu) le_rfl ho
  cases c with
  | base r => exact r
  | step _ hm' _ => simp at hm'

end Reduce



end BorrowCheck.BL.Sound
