module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.DeadLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Inverting extended forgettability at the shapes of BC images -/

section Inversions

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
  {Α : BC.LftSet} {inside : Bool}

private theorem xf_var_inv {a : String}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.var a)) : BC.TyVarForget Δ a := by
  cases h with
  | var hv htv => cases hv; exact htv
  | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_box_inv {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.box τ)) : BC.ExtForgettable D Δ Γ μ Α true τ := by
  cases h with
  | box hv hτ => cases hv; exact hτ
  | var hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_tuple_inv {Γ₀ : BC.LftCtx} {τs : List BC.Value}
    (h : BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside (.tuple τs)) :
    ∀ i (hi : i < τs.length), BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside τs[i] := by
  cases h with
  | tuple hv hsplit hlenΓ hfields =>
      cases hv
      intro i hi
      have hP := (BC.ExtLftCtx.Plain.split (Γ := .ext Γ₀) ⟨rfl, rfl⟩ hsplit i (by omega))
      have hk := hfields i hi
      rwa [hP.eq_ext, hsplit.ctx_eq i (by omega)] at hk
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_mutLoan_inv {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ)) :
    BC.ExtForgettable D Δ Γ.seal μ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ.ctx β) := by
  cases h with
  | mutLoan hv _ hτ hor =>
      injection hv with hβ hτ'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hτ'
      exact ⟨hτ, hor⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

theorem xf_mutBorrow_inv {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.ExtSubtype D Δ (Γ.kill β) ∅ .regular τ_c τ_p ∧
      BC.ExtForgettable D Δ Γ β (BC.LftSet.filterLe Γ.ctx β Α) true τ_c := by
  cases h with
  | mutBorrow hv _ hsub hc =>
      injection hv with hβ hp hc'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hp hc'
      exact ⟨hsub, hc⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_shrLoan_inv {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.shrLoan β τ)) :
    BC.ExtForgettable D Δ (Γ.restrict β) μ (insert β Α) inside τ ∧
      (inside = true ∨ BC.LftDead Γ.ctx β ∨
        ∃ γ ∈ Α, Γ.NotForbidden γ ∧ BC.LftLe Γ.ctx β γ) := by
  cases h with
  | shrLoan hv _ hτ hor =>
      injection hv with hβ hτ'
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hτ'
      exact ⟨hτ, hor⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_resLoan_inv {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.resLoan α τ_p τ_c β τ_f)) :
    BC.ExtForgettable D Δ Γ μ Α inside (.mutBorrow α τ_p τ_c) ∧
      BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ_f) := by
  cases h with
  | resLoan hv hb hl =>
      injection hv with hα hp hc hβ hf'
      rw [BC.LftVar.monadLift_inj] at hα hβ
      subst hα hp hc hβ hf'
      exact ⟨hb, hl⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

private theorem xf_ifThenElse_inv {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.ifThenElse s τ₀ τ₁)) :
    BC.ExtForgettable D Δ Γ μ Α inside τ₀ ∧ BC.ExtForgettable D Δ Γ μ Α inside τ₁ := by
  cases h with
  | ifThenElse hv h₀ h₁ => cases hv; exact ⟨h₀, h₁⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv
  | struct hv | symbolic hv => cases hv

/-- The fields of a constructor application forgettable in `ext(Γ₀)` are forgettable in
    `ext(Γ₀)`: ExtForgettable-Cons-Exists binds no lifetime there. -/
private theorem xf_cons_inv {Γ₀ : BC.LftCtx} {T : String} {n : Nat} {τs υs : List BC.Value}
    (h : BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), BC.ExtForgettable D Δ (.ext Γ₀) μ Α inside υs[k] := by
  cases h with
  | cons hv _ _ _ _ hsplit hlenΓ hfields =>
      cases hv
      intro k hk
      have hP := (BC.ExtLftCtx.Plain.split (Γ := .ext Γ₀) ⟨rfl, rfl⟩ hsplit k (by omega))
      have hf := hfields k hk
      rwa [hP.eq_ext, hsplit.ctx_eq k (by omega)] at hf
  | consExists hv _ _ _ _ _ hsub _ hΓ' hsplit hlenΓ hfields =>
      cases hv
      have hγs := List.eq_nil_iff_forall_not_mem.mpr
        (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
      subst hγs hΓ'
      intro k hk
      have hP := (BC.ExtLftCtx.Plain.split
        (Γ := ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists \
          ([] : List Lifetime).toFinset)).extendC (BC.LftOptConstraint.leEach μ []))
        ⟨by simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists,
            BC.ExtLftCtx.ext],
          by simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists,
            BC.ExtLftCtx.ext]⟩ hsplit k (by omega))
      have hf := hfields k hk
      rw [hP.eq_ext, hsplit.ctx_eq k (by omega)] at hf
      have hctx : (((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists \
          ([] : List Lifetime).toFinset)).extendC (BC.LftOptConstraint.leEach μ [])).ctx = Γ₀ :=
        BC.LftCtx.extend_nil_leEach_none Γ₀ []
      rwa [hctx] at hf
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

end Inversions

/-- The extension `Γ ∪ {μ^? ≤ η⃗}` of `Forgettable-Adt` leaves `ext(Γ₀)` unchanged when `μ^?` is
    dead (in particular `∅`) or no lifetime is hidden. -/
private theorem ext_extendC_leEach_trivial {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {ηs : List Lifetime} (h : BC.LftDead Γ₀ μ ∨ ηs = []) :
    (BC.ExtLftCtx.ext Γ₀).extendC (BC.LftOptConstraint.leEach μ ηs) = .ext Γ₀ := by
  rw [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend_ext]
  congr 1
  rcases h with hμ | rfl
  · rw [BC.LftCtx.extend_leEach_dead hμ, BC.LftCtx.extend_nil_leEach_none]
  · exact BC.LftCtx.extend_nil_leEach_none Γ₀ []

/-- A budget covering the hidden lifetimes of a value covers those of a value hiding less. -/
private theorem budget_of_hiddenOf_le {v w : Value} {Y : Multiset Lifetime}
    (hle : w.hiddenOf ≤ v.hiddenOf) (hY : v.hiddenOf ≤ Y) : w.hiddenOf ≤ Y :=
  le_trans hle hY

/-- A leaf premise `chain_forget` holds with the empty chain when the image is extended
    forgettable in `ext(Γ)` (nothing is bound). -/
private theorem chainForget_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ : BC.Value} (h : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    chainForget D Δ (.ext Γ) μ Α Y inside τ :=
  chainForget.of_extForgettable h

/-- `transportForgettableBackward_budget`, by strong induction on the size of the value, with the
    well-formedness index `Αw` retargeted into the forgettability index `Α`
    (`AlphaRetargetHidden Γ S Αw Α`, witnesses outside the set `S`, which covers the budget).
    The retargeting is carried into the contents of mutable borrows and reserved loans by
    `AlphaRetargetHidden.filterLe` (both indices are filtered at the initial lifetime, D-FILT)
    and into shared loans by `AlphaRetargetHidden.insert`. The budget `Y` covers the hidden
    lifetimes of the value, whose hidden lists are pairwise distinct (so that `hidden(v)`
    splits over the components, `Value.HiddenDistinct.hiddenOf_tuple`). -/
private theorem transportForgettableBackward_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {S : Finset Lifetime} (hD : D.WellFormed) (n : Nat) :
    ∀ {v : Value} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
      {inside allowDead : Bool},
      sizeOf v < n → v.WellFormed D Δ Γ Αw allowDead →
      AlphaRetargetHidden Γ S Αw Α → (∀ a ∈ Y, a ∈ S) →
      v.hiddenOf ≤ Y → v.HiddenDistinct →
      BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside v.toBC →
      Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  induction n with
  | zero =>
      intro v _ _ _ _ _ _ hs
      omega
  | succ n ih =>
      intro v μ Α Αw Y inside allowDead hs hwf hret hS hY hdist hf
      have hP : (BC.ExtLftCtx.ext (Γ : BC.LftCtx)).Plain := ⟨rfl, rfl⟩
      have hX : (BC.ExtLftCtx.ext (Γ : BC.LftCtx)).withExists
          ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).exists ∪ ∅) = .ext Γ := by
        simp [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext]
      cases v with
      | lit q lv => exact .lit rfl
      | var name inner =>
          simp only [Value.toBC] at hf
          exact .var rfl (xf_var_inv hf)
      | tuple vs =>
          simp only [Value.toBC] at hf
          refine .tupleY rfl (Ys := vs.map Value.hiddenOf)
            (by simp) (by unfold lftBudgetSum; rw [← hdist.hiddenOf_tuple]; exact hY)
            (fun i hi hi' => by simp only [List.getElem_map]; exact le_refl _) (fun i hi _ => ?_)
          have hiv : i < vs.length := hi
          have hlt : sizeOf vs[i] < n := by
            have := Values.getElem_sizeOf_lt vs i hiv
            simp only [Value.tuple.sizeOf_spec] at hs
            omega
          have hsumY : lftBudgetSum (vs.map Value.hiddenOf) ≤ Y := by
            unfold lftBudgetSum
            rw [← hdist.hiddenOf_tuple]
            exact hY
          have hiS : ∀ a ∈ vs[i].hiddenOf, a ∈ S := fun a ha => by
            refine hS a (Multiset.mem_of_le hsumY (Multiset.mem_of_le
              (lftBudgetSum_ge (i := i) (by simpa using hiv)) ?_))
            simpa only [List.getElem_map] using ha
          have hfi := xf_tuple_inv hf i (by simpa using hiv)
          rw [List.getElem_map] at hfi
          simp only [List.getElem_map]
          exact ih hlt (Values.WellFormed.get hwf i hiv) hret hiS (le_refl _)
            (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))) hfi
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hf
              exact .mutLoan rfl (chainForget_ext hf)
          | false =>
              simp only [Value.toBC] at hf
              exact .mutLoan rfl (chainForget_ext (.mutLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _)
                (by rw [BC.ExtLftCtx.seal_ext]; exact hf) (Or.inr (hwf.2.1 rfl))))
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC] at hf
          obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv hf
          exact .mutBorrow rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub)
            (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
            (ih (by simp only [Value.mutBorrow.sizeOf_spec] at hs; omega) hwf.2.2.2.1
              (hret.filterLe (some α₀)) hS (budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
              (hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hc.change_alpha_inside)
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
          exact .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hf
              exact .cyclicMutLoan rfl (chainForget_ext hf)
          | false =>
              simp only [Value.toBC] at hf
              exact .cyclicMutLoan rfl (chainForget_ext (.mutLoan rfl
                (BC.ExtLftCtx.notForbidden_ext _ _) (by rw [BC.ExtLftCtx.seal_ext]; exact hf)
                (Or.inr (hwf.1 rfl))))
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC] at hf
          obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv hf
          have hdead : BC.LftDead (Γ : BC.LftCtx) β := hwf.2.1
          rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hdead] at hsub
          refine .cyclicMutBorrow rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub) ?_
          /- TODO(exadt-w3): N3 at the CMB content: `fv(ext Γ, β, Α_c, Y, true, inner)` from the
             BC forgettability `hc` of the current type `τ_c` (an empty `chain_forget`) and the
             typing `has_type(inner, τ_c)` at `∅` (`hwf.2.2.1`, a chain from `toBC(inner)`,
             `HasType.toChain`, prefixed to it). Needs the backward transport of `chain_forget`
             (`ChainTransport`, TransportChainForget.lean: proved for every value form except
             tuple / constructor (the funding of the components' binders), folded ADT and the payloads
             stored with a typing (this case, ARB, ARL, `res = false`, VML: N3 itself, with the
             budget of the stored typing split off)), its side conditions (`HiddenBudget`: the
             budget hidden, which `_aux` does not record), and, at `inside = true` borrow
             contents, every budget lifetime above the borrow lifetime. -/
          sorry
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC] at hf
          have hlt : sizeOf inner < n := by
            simp only [Value.virtualMutLoan.sizeOf_spec] at hs
            omega
          refine .virtualMutLoan rfl (chainForget_ext hf) ?_
          have hinY : inner.hiddenOf ≤ Y :=
            budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY
          have hinS : ∀ a ∈ inner.hiddenOf, a ∈ S := fun a ha => hS a (Multiset.mem_of_le hinY ha)
          cases inside with
          | true =>
              by_cases hμ : BC.LftDead (Γ : BC.LftCtx) μ
              · case pos =>
                  exact ((Forgettable.none_mu_dead hμ hwf.2.2.2.2.1).change_alpha_core hret
                    (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hinS hinS).mono_budget hinY
              · case neg =>
                  -- TODO(exadt-w3): `μ^?` live: `inner` forgettable at `μ^?` inside a borrow from
                  -- its stored forgettability `Forgettable₀ (ext Γ) Αw true inner`
                  -- (`hwf.2.2.2.2.1`; the index moves by `change_alpha_core hret`): changing
                  -- `none` into a live `μ^?` strengthens the contexts `Γ ∪ {μ^? ≤ η⃗}` of
                  -- Forgettable-Adt (one-way transport, generalized `MonoLe`). The previous route
                  -- through the BC image (`Forgettable.toBC`) was FALSE.
                  sorry
          | false =>
              -- TODO(exadt-w3): `inner` forgettable at `inside = false` from its stored
              -- forgettability `Forgettable₀ (ext Γ) Αw true inner` (`hwf.2.2.2.2.1`): needs the
              -- `inside = false` loan conditions of `inner` (from `hf`: `α`, hence `α₀`, dead,
              -- and the typing `hwf.2.2.1` in `kill(Γ, α₀) = Γ`) and the `none → μ^?` change of
              -- the `inside = true` case. (The N3 route through the typing alone is FALSE, session
              -- 2026-10-27d.)
              sorry
      | fakeMutLoan α inner =>
          simp only [Value.toBC] at hf
          obtain ⟨hc, hor⟩ := xf_mutLoan_inv hf
          rw [BC.ExtLftCtx.seal_ext] at hc
          exact .fakeMutLoan rfl hor
            (ih (by simp only [Value.fakeMutLoan.sizeOf_spec] at hs; omega) hwf hret hS
              (budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
              (hdist.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hc)
      | shrLoan vis ℓ α inner =>
          have hlt : sizeOf inner < n := by
            simp only [Value.shrLoan.sizeOf_spec] at hs
            omega
          cases vis with
          | false =>
              simp only [Value.toBC] at hf
              refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
              rw [if_neg Bool.false_ne_true]
              exact ih hlt hwf.2 hret hS
                (budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
                (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) hf
          | true =>
              simp only [Value.toBC] at hf
              obtain ⟨hc, hor⟩ := xf_shrLoan_inv hf
              rw [BC.ExtLftCtx.restrict_ext] at hc
              refine .shrLoan rfl (fun _ => ?_) ?_
              · rcases hor with h | h | ⟨γ, hγ, _, hle⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨γ, hγ, hle⟩)
              · rw [if_pos rfl]
                exact ih hlt hwf.2 (hret.insert α) hS
                  (budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
                  (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) hc
      | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          cases res with
          | false =>
              simp only [Value.toBC] at hf
              exact .resBorrow rfl (fun h => by cases h) (fun _ => chainForget_ext hf)
          | true =>
              simp only [Value.toBC] at hf
              have hf' : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside
                  (.resBorrow ((some α : Option Lifetime)) (latestFuture τ_p τs) β τ_f) := hf
              exact .resBorrow rfl (fun _ => chainForget_ext hf') (fun h => by cases h)
      | activatedResBorrow α τ_p β τ_f v_b =>
          simp only [Value.toBC] at hf
          -- TODO(exadt-w3): N3 at the ARB payload: `fv(ext Γ, μ^?, Α, Y, inside, v_b)` from the
          -- typing `has_type(v_b, &β mut τ_f τ_p)` at `Αw` (`hwf.2.2`, retargeted into `Α` by
          -- `hret`, witnesses outside `S ⊇ Y`) prefixed to a `chain_forget` of `&β mut τ_f τ_p`
          -- obtained from the BC forgettability `hf` of the image `resBorrow α τ_p β τ_f`
          -- (`chainForget.mutBorrow_of_resBorrow` needs `α` dead, which the ARB clause of
          -- `Value.WellFormed` does not record; otherwise the chain keeps the reserved borrow
          -- and the mutable-borrow head decomposition must handle ExtSubtype-ReservedBorrow).
          -- Needs the backward transport of `chain_forget` and its mutable-borrow / tuple /
          -- constructor head decompositions (ChainForgetBorrow, D-TUP).
          exact .activatedResBorrow rfl (chainForget_ext hf) sorry
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          simp only [Value.toBC] at hf
          exact .cyclicResBorrow rfl (chainForget_ext hf)
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          have hlt : sizeOf v_c < n := by
            simp only [Value.resLoan.sizeOf_spec] at hs
            omega
          cases res with
          | false =>
              obtain ⟨hd, ht, hfc⟩ := hwf.2.2.2.2.2.2.2.1 rfl
              have hfuture : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside
                  (.mutLoan β (latestFuture τ_f τs)) := by
                cases vis with
                | false =>
                    simp only [Value.toBC] at hf
                    exact .mutLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _)
                      (by rw [BC.ExtLftCtx.seal_ext]; exact hf)
                      (Or.inr (hwf.2.2.2.2.2.2.2.2.1 rfl))
                | true =>
                    simp only [Value.toBC] at hf
                    exact hf
              have hchain : Chain D Δ ((BC.ExtLftCtx.ext Γ).kill α) v_c.hiddenOf ∅ .regular
                  v_c.toBC τ_p := by
                rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hd]
                exact ht.toChain
              have hdead : BC.LftDead (BC.ExtLftCtx.ext (Γ : BC.LftCtx)).ctx α := hd
              have hYc : v_c.hiddenOf ≤ Y :=
                budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY
              exact .resLoan rfl hYc (by simp [BC.ExtLftCtx.ext]) hchain
                (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
                ((Forgettable.none_mu_dead hdead (hfc.change_alpha_core (hret.filterLe (some α₀))
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
                  (fun a ha => hS a (Multiset.mem_of_le hYc ha))
                  (fun a ha => hS a (Multiset.mem_of_le hYc ha)))).mono_budget hYc)
                (chainForget_ext hfuture)
          | true =>
              simp only [Value.toBC] at hf
              obtain ⟨hborrow, hfuture⟩ := xf_resLoan_inv hf
              obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv hborrow
              exact .resLoan rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub)
                (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
                (ih hlt hwf.2.2.2.1 (hret.filterLe (some α₀)) hS (budget_of_hiddenOf_le
                  (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
                  (hdist.read (.resLoan rfl rfl (.base rfl rfl))) hc.change_alpha_inside)
                  (chainForget_ext hfuture)
      | activatedResLoan α τ_p τ_c β τ_f v_l =>
          simp only [Value.toBC] at hf
          obtain ⟨-, hloan⟩ := xf_resLoan_inv hf
          refine .activatedResLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _) (chainForget_ext hloan) ?_
          -- TODO(exadt-w3): N3 at the ARL payload: `fv(ext Γ, μ^?, Α, Y, inside, v_l)` from the
          -- typing `has_type(v_l, mutLoan β τ_f)` at `Αw` (`hwf.2.2.2`, retargeted into `Α` by
          -- `hret`, witnesses outside `S ⊇ Y`) prefixed to the BC forgettability `hloan` of
          -- `mutLoan β τ_f` (an empty `chain_forget`). Needs the backward transport of
          -- `chain_forget` and its mutable-borrow / tuple / constructor head decompositions
          -- (ChainForgetBorrow, D-TUP).
          sorry
      | ghost v_l ηs =>
          simp only [Value.toBC] at hf
          exact .ghost rfl (ih (by simp only [Value.ghost.sizeOf_spec] at hs; omega) hwf hret hS
            (budget_of_hiddenOf_le (by
              simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
              exact Multiset.le_add_right _ _) hY)
            (hdist.read (.ghost rfl rfl (.base rfl rfl))) hf)
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hf
              exact .cyclicResLoan rfl (chainForget_ext hf)
          | false =>
              simp only [Value.toBC] at hf
              exact .cyclicResLoan rfl (chainForget_ext (.mutLoan rfl
                (BC.ExtLftCtx.notForbidden_ext _ _) (by rw [BC.ExtLftCtx.seal_ext]; exact hf)
                (Or.inr (hwf.2.1 rfl))))
      | box inner =>
          simp only [Value.toBC] at hf
          exact .box rfl
            (ih (by simp only [Value.box.sizeOf_spec] at hs; omega) hwf hret hS
              (budget_of_hiddenOf_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
              (hdist.read (.derefBox rfl rfl (.base rfl rfl))) (xf_box_inv hf))
      | adt T m cons αs τs vs ηs =>
          obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hm, _, hrest⟩ := hwf.1
          have hlenvs : vs.length = (T_d.ctor m).fields.length := by
            simpa only [BC.TypeDecl.fieldTypes, List.length_map] using (hrest _ rfl).1
          have hvs : ∀ k (hk : k < vs.length), sizeOf vs[k] < n := fun k hk => by
            have := Values.getElem_sizeOf_lt vs k hk
            simp only [Value.adt.sizeOf_spec] at hs
            omega
          have hwk : ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Αw allowDead :=
            fun k hk => Values.WellFormed.get hwf.2.1 k hk
          by_cases htriv : BC.LftDead (Γ : BC.LftCtx) μ ∨ ηs = []
          · have hΓ' := ext_extendC_leEach_trivial (Γ₀ := Γ) htriv
            cases cons with
            | true =>
                simp only [Value.toBC] at hf
                have hfields := xf_cons_inv hf
                refine .adtY rfl hd hshape hlenτ.symm hm hlenvs (fun h => by cases h) rfl
                  (Ys := vs.map Value.hiddenOf)
                  (by simp) (fun _ => ⟨?_, fun k hk hk' => by
                    simp only [List.getElem_map]; exact le_refl _⟩)
                  (fun h => by cases h) (fun k hk _ => ?_)
                · refine le_trans ?_ hY
                  rw [hdist.hiddenOf_adt]
                  exact Multiset.le_add_left _ _
                have hsumY : lftBudgetSum (vs.map Value.hiddenOf) ≤ Y := by
                  refine le_trans ?_ hY
                  rw [hdist.hiddenOf_adt]
                  exact Multiset.le_add_left _ _
                have hkS : ∀ a ∈ vs[k].hiddenOf, a ∈ S := fun a ha => by
                  refine hS a (Multiset.mem_of_le hsumY (Multiset.mem_of_le
                    (lftBudgetSum_ge (i := k) (by simpa using hk)) ?_))
                  simpa only [List.getElem_map] using ha
                have hfk := hfields k (by simpa using hk)
                rw [List.getElem_map] at hfk
                rw [hΓ']
                simp only [List.getElem_map, ↓reduceIte]
                exact ih (hvs k hk) (hwk k hk) hret hkS (le_refl _)
                  (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))) hfk
            | false =>
                obtain ⟨lfts, rfl⟩ : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                simp only [Option.getD_some] at hrest
                simp only [Value.toBC] at hf
                have hwhole := hf
                refine .adtY rfl hd hshape hlenτ.symm hm hlenvs
                  (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm,
                    chainForget_ext (coeLft_eq_map lfts ▸ hwhole)⟩) rfl
                  (Ys := vs.map Value.hiddenOf) (by simp)
                  (fun h => by cases h) (fun _ k hk hk' => by simp)
                  (fun k hk hk' => ?_)
                rw [hΓ']
                obtain ⟨hlenf, _, htype⟩ := hrest _ rfl
                obtain ⟨_, hlenη, hty⟩ := htype trivial
                cases hf with
                | struct hv hd' _ _ hone hnoex _ _ hfeq hsplit hlenΓ hfields =>
                    obtain ⟨rfl, hl, rfl⟩ := BC.Value.adt.inj hv
                    rw [coeLft_eq_map, BC.LftVar.map_ofOpt_inj] at hl
                    subst hl hfeq
                    obtain rfl := hd.unique hd'
                    have hm0 : m = 0 := by omega
                    subst hm0
                    have hη : ηs = [] := List.eq_nil_of_length_eq_zero (by rw [hlenη, hnoex]; rfl)
                    subst hη
                    have hkf : k < (T_d.fieldTypes 0 lfts τs (List.map some ([] : List Lifetime))).length := by
                      rw [← hlenf]
                      exact hk
                    have hkΓ : k < _ := hlenΓ ▸ (hlenvs ▸ hk)
                    have hPk := hP.split hsplit k hkΓ
                    have hfk := hfields k hkΓ hkf
                    rw [hPk.eq_ext, hsplit.ctx_eq k hkΓ] at hfk
                    -- TODO(exadt-w3): N3 at a field of a folded struct: `vs[k]` forgettable in
                    -- the split context (root budget `hidden(vs[k])`) from its field typing
                    -- `hty k hk hkf` at `Αw` (retargeted into `Α` by `hret`, witnesses outside
                    -- `S ⊇ Y ⊇ hidden(v)`) prefixed to the BC forgettability `hfk` of the
                    -- declared field type (an empty `chain_forget`). Needs the backward transport
                    -- of `chain_forget` and its mutable-borrow / tuple / constructor head
                    -- decompositions (ChainForgetBorrow, D-TUP).
                    sorry
                | adt hv _ _ _ _ _ _ _ =>
                    -- TODO(exadt-w3): field of a folded ADT forgotten by ExtForgettable-Adt: the
                    -- declared field types `T_d.fieldTypes m lfts τs (ηs.map some)` are extended
                    -- forgettable in `ext(Γ)` at `μ^?` from `ExtAdtLftForgettable` and the
                    -- forgettability of the type arguments (the `ExtForgettable` counterpart of
                    -- `TypeDecl.fieldTypes_forgettableLC` for constructors with existential
                    -- lifetimes, not available); then, as in the struct case, N3 with the
                    -- root retargeting `hret`.
                    sorry
                | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv
                | mutLoan hv | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | cons hv
                | consExists hv | symbolic hv | ifThenElse hv => cases hv
          · -- TODO(exadt-w3): `μ^?` live and some lifetime hidden: the fields must be forgotten in
            -- the stronger context `(ext Γ).extendC (leEach μ ηs)`, while their
            -- well-formedness (and typings, for a folded value) hold in `Γ`. Needs the
            -- induction generalized to a context `Γ₁ ≥ Γ`, i.e. the one-way transport of the
            -- typing chains and stored LLBCα forgettability of `Value.WellFormed` from `Γ` to
            -- `Γ ∪ {μ^? ≤ η⃗}` (bindable hidden lifetimes; generalized `MonoLe`).
            sorry
      | bot inner τ => exact .bot rfl
      | fnPtr f τs τ_fn τ_fn_0 => exact .fnPtr rfl
      | ifThenElse s b inner τ_i_0 τ =>
          have hlt : sizeOf inner < n := by
            simp only [Value.ifThenElse.sizeOf_spec] at hs
            omega
          cases b with
          | true =>
              simp only [Value.toBC, ↓reduceIte] at hf
              obtain ⟨h₀, h₁⟩ := xf_ifThenElse_inv hf
              exact .ifThenElse rfl (ih hlt hwf.1 hret hS (budget_of_hiddenOf_le
                (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
                (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) h₀) (chainForget_ext h₁)
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf
              obtain ⟨h₀, h₁⟩ := xf_ifThenElse_inv hf
              exact .ifThenElse rfl (ih hlt hwf.1 hret hS (budget_of_hiddenOf_le
                (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hY)
                (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) h₁) (chainForget_ext h₀)

/-- BC (extended) forgettability of the exact functional image of a well-formed value implies
    LLBCα forgettability, at a budget covering the hidden lifetimes of the value, whose
    hidden lists are pairwise distinct (e.g. any value read from `Ω` under `hidden_wf`,
    `HiddenWf.hiddenDistinct`). -/
theorem transportForgettableBackward_budget {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  subst hto
  exact transportForgettableBackward_aux (S := Y.toFinset) hD (sizeOf v + 1)
    (Nat.lt_succ_self _) hwf (.of_kept fun _ hβ => Or.inr hβ)
    (fun _ ha => Multiset.mem_toFinset.mpr ha) hY hdist hforget

/-- `transportForgettableBackward_budget` with the well-formedness index `Αw` retargeted into
    the forgettability index `Α`: every lifetime of `Αw` is dead, kept in `Α`, or below a
    lifetime of `Α` that the budget does not bind. Without this hypothesis the statement is
    FALSE (D-α, session 2026-10-28w: a folded field typed through a witness of `Αw` hiding a
    shared loan is not forgettable at an index without that witness). -/
theorem transportForgettableBackward_budget_w {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αw allowDead)
    (hret : AlphaRetargetHidden Γ Y.toFinset Αw Α)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  subst hto
  exact transportForgettableBackward_aux hD (sizeOf v + 1) (Nat.lt_succ_self _) hwf hret
    (fun _ ha => Multiset.mem_toFinset.mpr ha) hY hdist hforget

end BorrowCheck.LLBCA

end
