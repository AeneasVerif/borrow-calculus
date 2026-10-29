module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.DeadLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenConeMono
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetHyps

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

/-- The hidden lifetimes of a value hiding less than `v` are in every set containing those of
    `v`. -/
private theorem hidden_of_hiddenOf_le {v w : Value} {H : Finset Lifetime}
    (hle : w.hiddenOf ≤ v.hiddenOf) (h : ∀ a ∈ v.hiddenOf, a ∈ H) : ∀ a ∈ w.hiddenOf, a ∈ H :=
  fun a ha => h a (Multiset.mem_of_le hle ha)

/-- A leaf premise `chain_forget` holds with the empty chain when the image is extended
    forgettable in `ext(Γ)` (nothing is bound). -/
private theorem chainForget_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ : BC.Value} (h : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    chainForget D Δ (.ext Γ) μ Α Y inside τ :=
  chainForget.of_extForgettable h

/-- The cone condition of the backward transport of forgettability: no hidden lifetime of `v` is
    below `μ^?` or below a lifetime seen by BC in the image of `v` (in particular the current
    lifetime of a mutable borrow or reserved loan of `v`, at which its content is forgotten).
    Moving a forgettability of `v` to `μ^?` extends the field contexts of its folded ADTs by
    `μ^? ≤ η⃗`, which gives a hidden lifetime below `μ^?` new upper bounds. It holds when `μ^?` and
    the lifetimes of the image are not hidden (`HiddenCone.of_not_hidden`). Proof-only. -/
def HiddenCone (Γ : LftCtx) (μ : Option Lifetime) (v : Value) : Prop :=
  ∀ x ∈ v.hiddenOf, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ ∧
    ∀ a ∈ v.toBC.lifetimes, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) (some a)

namespace HiddenCone

variable {Γ : LftCtx} {μ : Option Lifetime} {v c : Value}

theorem of_not_hidden (hH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden)
    (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) (hL : ∀ a ∈ v.toBC.lifetimes, a ∉ Γ.hidden) :
    HiddenCone Γ μ v :=
  fun x hx => ⟨LftCtx.not_le_of_hidden (hH x hx) hμ, fun a ha =>
    LftCtx.not_le_of_hidden (hH x hx) (fun y hy => by cases hy; exact hL a ha)⟩

theorem mu (h : HiddenCone Γ μ v) : ∀ x ∈ v.hiddenOf, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ :=
  fun x hx => (h x hx).1

/-- A child hiding less and seeing fewer lifetimes, forgotten at the same `μ^?`. -/
theorem child (h : HiddenCone Γ μ v) (hH : c.hiddenOf ≤ v.hiddenOf)
    (hL : c.toBC.lifetimes ⊆ v.toBC.lifetimes) : HiddenCone Γ μ c :=
  fun x hx => ⟨(h x (Multiset.mem_of_le hH hx)).1,
    fun a ha => (h x (Multiset.mem_of_le hH hx)).2 a (hL ha)⟩

/-- A child forgotten at a lifetime `α^?` seen by BC in the image of `v` (the content of a
    mutable borrow or reserved loan at its current lifetime). -/
theorem child_lft {α : Option Lifetime} (h : HiddenCone Γ μ v)
    (hHH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden) (hH : c.hiddenOf ≤ v.hiddenOf)
    (hL : c.toBC.lifetimes ⊆ v.toBC.lifetimes) (hα : ∀ a, α = some a → a ∈ v.toBC.lifetimes) :
    HiddenCone Γ α c := by
  intro x hx
  have hxv := Multiset.mem_of_le hH hx
  refine ⟨?_, fun a ha => (h x hxv).2 a (hL ha)⟩
  cases α with
  | none => exact LftCtx.not_le_of_hidden (hHH x hxv) (fun y hy => by cases hy)
  | some a => exact (h x hxv).2 a (hα a rfl)

end HiddenCone

private theorem mem_freeLifetimes_coe {a : Lifetime} :
    a ∈ BC.LftVar.freeLifetimes ((some a : Option Lifetime) : Option BC.LftVar) := by
  simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]

/-- `transportForgettableBackward_budget`, by strong induction on the size of the value, with the
    well-formedness index `Αw` retargeted into the forgettability index `Α`
    (`AlphaRetargetHidden Γ S Αw Α`, witnesses outside the set `S`, which covers the budget).
    The retargeting is carried into the contents of mutable borrows and reserved loans by
    `AlphaRetargetHidden.filterLe` (both indices are filtered at the initial lifetime, D-FILT)
    and into shared loans by `AlphaRetargetHidden.insert`. The budget `Y` covers the hidden
    lifetimes of the value, whose hidden lists are pairwise distinct (so that `hidden(v)`
    splits over the components, `Value.HiddenDistinct.hiddenOf_tuple`). The hidden lifetimes of
    the value are hidden in `Γ`, and none of them is below `μ^?` or a lifetime of the image
    (`HiddenCone`; kept below a mutable borrow or reserved loan, whose current lifetime is seen by
    BC). -/
private theorem transportForgettableBackward_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {S : Finset Lifetime} (hD : D.WellFormed) (n : Nat) :
    ∀ {v : Value} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
      {inside allowDead : Bool},
      sizeOf v < n → v.WellFormed D Δ Γ Αw allowDead →
      AlphaRetargetHidden Γ S Αw Α → (∀ a ∈ Y, a ∈ S) →
      v.hiddenOf ≤ Y → v.HiddenDistinct → (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
      HiddenCone Γ μ v →
      BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside v.toBC →
      Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  induction n with
  | zero =>
      intro v _ _ _ _ _ _ _ hs
      omega
  | succ n ih =>
      intro v μ Α Αw Y inside allowDead hs hwf hret hS hY hdist hHH hcone hf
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
          have hiV : vs[i].hiddenOf ≤ (Value.tuple vs).hiddenOf := by
            have hle := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := i) (by simpa using hiv)
            unfold lftBudgetSum at hle
            rw [← hdist.hiddenOf_tuple] at hle
            simpa only [List.getElem_map] using hle
          have hiH : ∀ a ∈ vs[i].hiddenOf, a ∈ Γ.hidden := hidden_of_hiddenOf_le hiV hHH
          have hiL : vs[i].toBC.lifetimes ⊆ (Value.tuple vs).toBC.lifetimes := by
            simp only [Value.toBC, BC.Value.lifetimes]
            exact BC.Values.lifetimes_subset_foldl (List.mem_map.mpr ⟨_, List.getElem_mem hiv, rfl⟩)
          have hfi := xf_tuple_inv hf i (by simpa using hiv)
          rw [List.getElem_map] at hfi
          simp only [List.getElem_map]
          exact ih hlt (Values.WellFormed.get hwf i hiv) hret hiS (le_refl _)
            (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))) hiH
            (hcone.child hiV hiL) hfi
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
          have hle : inner.hiddenOf ≤ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          have hconec : HiddenCone Γ α inner :=
            hcone.child_lft hHH hle
              (by simp only [Value.toBC, BC.Value.lifetimes]; exact Finset.subset_union_right)
              (fun a ha => by
                subst ha
                simp only [Value.toBC, BC.Value.lifetimes]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ mem_freeLifetimes_coe))
          refine .mutBorrow rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub)
            (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) ?_
          exact ih (by simp only [Value.mutBorrow.sizeOf_spec] at hs; omega) hwf.2.2.2.1
            (hret.filterLe (some α₀)) hS (budget_of_hiddenOf_le hle hY)
            (hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
            hconec hc.change_alpha_inside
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
                  -- the stored forgettability `Forgettable₀ (ext Γ) Αw true inner`, retargeted
                  -- into `Α` and moved from `μ^? = ∅` to `μ^?`: no hidden lifetime of `inner` is
                  -- below `μ^?` (`HiddenCone`, `ForgettableU.mono_cone_mu`)
                  have hinV : inner.hiddenOf ≤
                      (Value.virtualMutLoan α₀ α inner τ_f τs).hiddenOf := by
                    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
                  have h₁ := hwf.2.2.2.2.1.change_alpha_core hret
                    (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hinS hinS
                  have h₂ : ForgettableU D Δ (.ext Γ) μ Α inner.hiddenOf inner.hiddenOf true
                      inner :=
                    ForgettableU.mono_cone_mu hD (E := inner.hiddenOf.toFinset) h₁
                      ⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ h => h⟩
                      (Or.inr ⟨.deadLe .empty, fun x hx => hcone.mu x
                        (Multiset.mem_of_le hinV (Multiset.mem_toFinset.mp hx))⟩)
                      (LLBCA.LftSet.Retarget.refl' _) le_rfl
                      (fun x hx => Multiset.mem_toFinset.mpr hx)
                      (fun x hx => Multiset.mem_toFinset.mpr hx) ⟨_, _, _, hwf.1⟩
                  exact h₂.mono_budget hinY hinY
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
          have hle : inner.hiddenOf ≤ (Value.fakeMutLoan α inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          exact .fakeMutLoan rfl hor
            (ih (by simp only [Value.fakeMutLoan.sizeOf_spec] at hs; omega) hwf hret hS
              (budget_of_hiddenOf_le hle hY) (hdist.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
              (hidden_of_hiddenOf_le hle hHH)
                  (hcone.child hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy])) hc)
      | shrLoan vis ℓ α inner =>
          have hlt : sizeOf inner < n := by
            simp only [Value.shrLoan.sizeOf_spec] at hs
            omega
          have hle : inner.hiddenOf ≤ (Value.shrLoan vis ℓ α inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          cases vis with
          | false =>
              simp only [Value.toBC] at hf
              refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
              rw [if_neg Bool.false_ne_true]
              exact ih hlt hwf.2 hret hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                (hcone.child hle (fun y hy => by simp [Value.toBC, hy])) hf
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
                exact ih hlt hwf.2 (hret.insert α) hS (budget_of_hiddenOf_le hle hY)
                  (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                  (hcone.child hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy])) hc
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
          -- (`chainForget.mutBorrow_of_resBorrow_deadNorm` needs `α` dead, which the ARB clause of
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
              have hle : v_c.hiddenOf ≤
                  (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).hiddenOf := by
                simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
              have hconec : HiddenCone Γ α v_c :=
                hcone.child_lft hHH hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy])
                  (fun a ha => by
                    subst ha
                    simp only [Value.toBC, BC.Value.lifetimes]
                    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ mem_freeLifetimes_coe))))
              refine .resLoan rfl (Multiset.zero_le _) (by simp) (Chain.of_ext hsub)
                (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) ?_
                (chainForget_ext hfuture)
              exact ih hlt hwf.2.2.2.1 (hret.filterLe (some α₀)) hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.resLoan rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                hconec hc.change_alpha_inside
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
          have hle : v_l.hiddenOf ≤ (Value.ghost v_l ηs).hiddenOf := by
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
            exact Multiset.le_add_right _ _
          exact .ghost rfl (ih (by simp only [Value.ghost.sizeOf_spec] at hs; omega) hwf hret hS
            (budget_of_hiddenOf_le hle hY) (hdist.read (.ghost rfl rfl (.base rfl rfl)))
            (hidden_of_hiddenOf_le hle hHH)
            (hcone.child hle (fun y hy => by simp [Value.toBC, hy])) hf)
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
          have hle : inner.hiddenOf ≤ (Value.box inner).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          exact .box rfl
            (ih (by simp only [Value.box.sizeOf_spec] at hs; omega) hwf hret hS
              (budget_of_hiddenOf_le hle hY) (hdist.read (.derefBox rfl rfl (.base rfl rfl)))
              (hidden_of_hiddenOf_le hle hHH)
              (hcone.child hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy]))
              (xf_box_inv hf))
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
          have hsum : (vs.map Value.hiddenOf).sum ≤ (Value.adt T m cons αs τs vs ηs).hiddenOf := by
            rw [hdist.hiddenOf_adt]
            exact Multiset.le_add_left _ _
          have hkV : ∀ k (hk : k < vs.length),
              vs[k].hiddenOf ≤ (Value.adt T m cons αs τs vs ηs).hiddenOf := fun k hk => by
            have hle := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := k) (by simpa using hk)
            unfold lftBudgetSum at hle
            simp only [List.getElem_map] at hle
            exact le_trans hle hsum
          -- the fields, forgettable in `ext(Γ)` (with the consumed lifetimes of Forgettable-Adt)
          have hfield : ∀ k (hk : k < vs.length),
              Forgettable D Δ ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).withConsumed
                (if cons then (BC.ExtLftCtx.ext (Γ : BC.LftCtx)).consumed else ∅)) μ Α
                vs[k].hiddenOf inside vs[k] := by
            intro k hk
            have hkS : ∀ a ∈ vs[k].hiddenOf, a ∈ S := fun a ha =>
              hS a (Multiset.mem_of_le hY (Multiset.mem_of_le (hkV k hk) ha))
            cases cons with
            | true =>
                simp only [Value.toBC] at hf
                have hfk := xf_cons_inv hf k (by simpa using hk)
                rw [List.getElem_map] at hfk
                simp only [↓reduceIte]
                exact ih (hvs k hk) (hwk k hk) hret hkS (le_refl _)
                  (hdist.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
                  (hidden_of_hiddenOf_le (hkV k hk) hHH)
                  (hcone.child (hkV k hk) (fun y hy => by
                    simp only [Value.toBC, BC.Value.lifetimes]
                    exact BC.Values.lifetimes_subset_foldl
                      (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩) hy)) hfk
            | false =>
                obtain ⟨lfts, rfl⟩ : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                simp only [Option.getD_some] at hrest
                simp only [Value.toBC] at hf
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
          -- moved into the field context `ext(Γ) ∪ {μ^? ≤ η⃗}` of Forgettable-Adt
          have hlift : ∀ k (hk : k < vs.length),
              Forgettable D Δ
                (((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
                  (BC.LftOptConstraint.leEach μ ηs)).withConsumed
                  (if cons then ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
                    (BC.LftOptConstraint.leEach μ ηs)).consumed else ∅)) μ Α
                vs[k].hiddenOf inside vs[k] := by
            by_cases htriv : BC.LftDead (Γ : BC.LftCtx) μ ∨ ηs = []
            · case pos =>
                rw [ext_extendC_leEach_trivial htriv]
                exact hfield
            · case neg =>
                -- the weakening by `μ^? ≤ η⃗` gives no hidden lifetime of `v` a new upper bound,
                -- since none is below `μ^?` (`HiddenCone`, `ForgettableU.mono_cone_mu`)
                have hηE : ∀ η ∈ ηs,
                    η ∈ (Value.adt T m cons αs τs vs ηs).hiddenOf.toFinset := fun η hη => by
                  rw [Multiset.mem_toFinset, hdist.hiddenOf_adt]
                  exact Multiset.mem_add.mpr (Or.inl (by simpa using hη))
                have hμE : MuChange (Value.adt T m cons αs τs vs ηs).hiddenOf.toFinset
                    (.ext Γ) none μ :=
                  Or.inr ⟨.deadLe .empty, fun x hx => hcone.mu x (Multiset.mem_toFinset.mp hx)⟩
                have hconeE := (MuChange.extendC
                  (⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ h => h⟩ :
                    ExtConeLe (Value.adt T m cons αs τs vs ηs).hiddenOf.toFinset (.ext Γ)
                      (.ext Γ)) hμE hηE).1
                rw [ext_extendC_leEach_trivial (Or.inl .empty)] at hconeE
                intro k hk
                exact ForgettableU.mono_cone_mu hD (hfield k hk) (hconeE.withConsumedAdt cons)
                  (Or.inl rfl) (LLBCA.LftSet.Retarget.refl' _) le_rfl
                  (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk) hx))
                  (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk) hx))
                  ⟨_, _, _, hwk k hk⟩
          cases cons with
          | true =>
              refine .adtY rfl hd hshape hlenτ.symm hm hlenvs (fun h => by cases h) rfl
                (Ys := vs.map Value.hiddenOf)
                (by simp) (fun _ => ⟨le_trans hsum hY, fun k hk hk' => by
                  simp only [List.getElem_map]; exact le_refl _⟩)
                (fun h => by cases h) (fun k hk _ => ?_)
              simp only [List.getElem_map]
              exact hlift k hk
          | false =>
              obtain ⟨lfts, rfl⟩ : ∃ lfts, αs = some lfts := by
                cases αs with
                | none => simp at hshape
                | some lfts => exact ⟨lfts, rfl⟩
              simp only [Value.toBC] at hf
              refine .adtY rfl hd hshape hlenτ.symm hm hlenvs
                (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm,
                  chainForget_ext (coeLft_eq_map lfts ▸ hf)⟩) rfl
                (Ys := vs.map Value.hiddenOf) (by simp)
                (fun h => by cases h) (fun _ k hk hk' => by simp)
                (fun k hk _ => ?_)
              simp only [List.getElem_map]
              exact hlift k hk
      | bot inner τ => exact .bot rfl
      | fnPtr f τs τ_fn τ_fn_0 => exact .fnPtr rfl
      | ifThenElse s b inner τ_i_0 τ =>
          have hlt : sizeOf inner < n := by
            simp only [Value.ifThenElse.sizeOf_spec] at hs
            omega
          have hle : inner.hiddenOf ≤ (Value.ifThenElse s b inner τ_i_0 τ).hiddenOf := by
            simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          cases b with
          | true =>
              simp only [Value.toBC, ↓reduceIte] at hf
              obtain ⟨h₀, h₁⟩ := xf_ifThenElse_inv hf
              exact .ifThenElse rfl (ih hlt hwf.1 hret hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                (hcone.child hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy])) h₀)
                (chainForget_ext h₁)
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf
              obtain ⟨h₀, h₁⟩ := xf_ifThenElse_inv hf
              exact .ifThenElse rfl (ih hlt hwf.1 hret hS (budget_of_hiddenOf_le hle hY)
                (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) (hidden_of_hiddenOf_le hle hHH)
                (hcone.child hle (fun y hy => by simp [Value.toBC, BC.Value.lifetimes, hy])) h₁)
                (chainForget_ext h₀)

/-- `transportForgettableBackward_budget_cone` with the well-formedness index `Αw` retargeted into
    the forgettability index `Α`: every lifetime of `Αw` is dead, kept in `Α`, or below a
    lifetime of `Α` that the budget does not bind. Without this hypothesis the statement is
    FALSE (D-α, session 2026-10-28w: a folded field typed through a witness of `Αw` hiding a
    shared loan is not forgettable at an index without that witness). -/
theorem transportForgettableBackward_budget_cone_w {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αw allowDead)
    (hret : AlphaRetargetHidden Γ Y.toFinset Αw Α)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) (hcone : HiddenCone Γ μ v)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  subst hto
  exact transportForgettableBackward_aux hD (sizeOf v + 1) (Nat.lt_succ_self _) hwf hret
    (fun _ ha => Multiset.mem_toFinset.mpr ha) hY hdist hhid hcone hforget

/-- **The backward transport of forgettability** under the cone condition `HiddenCone Γ μ v` (no
    hidden lifetime of `v` below `μ^?` or below a lifetime of its image; e.g. when neither is
    hidden, `HiddenCone.of_not_hidden`): BC (extended) forgettability of the exact functional
    image of a well-formed value implies LLBCα forgettability, at a budget covering the hidden
    lifetimes of the value, whose hidden lists are pairwise distinct and hidden in `Γ`. -/
theorem transportForgettableBackward_budget_cone {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) (hcone : HiddenCone Γ μ v)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v :=
  transportForgettableBackward_budget_cone_w hD hwf (.of_kept fun _ hβ => Or.inr hβ) hY hdist
    hhid hcone hto hforget

/-- `transportForgettableBackward_budget_cone_w` without the cone condition, for the callers not
    yet migrated: it holds when `μ^?` and the lifetimes of the image are not hidden. -/
theorem transportForgettableBackward_budget_w {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αw allowDead)
    (hret : AlphaRetargetHidden Γ Y.toFinset Αw Α)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  by_cases hcone : HiddenCone Γ μ v
  · case pos =>
      exact transportForgettableBackward_budget_cone_w hD hwf hret hY hdist hhid hcone hto hforget
  · case neg =>
      /- TODO(exadt-w3): FALSE without the cone condition `HiddenCone Γ μ v` (session 28):
         `v` a folded `struct S<∃'e> { f: C<'e> }` hiding `[η]`, with
         `struct C<'a, ∃'c> { f: &'a mut G }`, `struct G<∃'g> { f: &'g u32 }` and the field
           `C{ RB(…, β = η, τ_f = G, current G{&x u32}) } hiding [x]`
         (a reserved borrow, image `&η mut (G | G{&x u32})`), `μ^? = m`, `Γ` with the hidden
         lifetimes `η, x, m` and the hidden constraint `x ≤ m`. BC forgets the image `S` at `m`.
         Forgettable-Adt checks the field in `Γ ∪ {m ≤ η}` at its root budget `[x]`, which the
         constructor application gives to the reserved borrow; its `chain_forget` must bind `x`
         (ExtSubtype-Cons-Adt) in the kill step of ExtForgettable-MutableBorrow,
         `kill(⟨Γ ∪ {m ≤ η}, {x}, ∅⟩, η)`, where `x ≤ m ≤ η` is dead and no longer bindable.
         (At `μ^? = ∅`, or without `x ≤ m`, `x` stays live and the field is forgettable.)
         Callers must supply the cone condition (`transportForgettableBackward_budget_cone_w`):
         at the named bindings from `hidden_wf` (`HiddenCone.of_not_hidden`, `μ^?` not hidden);
         below a borrow at a hidden lifetime (fields of folded ADTs, anonymous bindings) it is
         the property "no hidden lifetime of a borrow's content is below the borrow's lifetime",
         which no invariant records. -/
      sorry

/-- BC (extended) forgettability of the exact functional image of a well-formed value implies
    LLBCα forgettability, at a budget covering the hidden lifetimes of the value, whose
    hidden lists are pairwise distinct (e.g. any value read from `Ω` under `hidden_wf`,
    `HiddenWf.hiddenDistinct`) and hidden in `Γ`. -/
theorem transportForgettableBackward_budget {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hY : v.hiddenOf ≤ Y) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v :=
  transportForgettableBackward_budget_w hD hwf (.of_kept fun _ hβ => Or.inr hβ) hY hdist hhid hto
    hforget

end BorrowCheck.LLBCA

end
