module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.BC.Proofs.ExtModes

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Pointwise initial-view decrease with every runtime annotation and current
    BC view unchanged. This proof relation follows retained data and the actual
    conditional child, fixing its guard, bit and alternative annotation. -/
def InitialViews (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Value → Value → Prop
  | .var x v, .var y w => x = y ∧ InitialViews D Δ Γ v w
  | .tuple vs, .tuple ws => InitialViewsList D Δ Γ vs ws
  | .box v, .box w => InitialViews D Δ Γ v w
  | .mutBorrow ℓ α₀ α τ₀ τ v, .mutBorrow k β₀ β σ₀ σ w =>
      (ℓ, α₀, α, τ₀, τ) = (k, β₀, β, σ₀, σ) ∧ InitialViews D Δ Γ v w
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v, .cyclicMutBorrow k Α_c' β σ_p_0 σ_p σ_c_0 σ_c w =>
      (ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c) = (k, Α_c', β, σ_p_0, σ_p, σ_c_0, σ_c) ∧
        InitialViews D Δ Γ v w
  | .virtualMutLoan α₀ α v τ_f τs, .virtualMutLoan β₀ β w σ_f σs =>
      (α₀, α, τ_f, τs) = (β₀, β, σ_f, σs) ∧ InitialViews D Δ Γ v w
  | .fakeMutLoan α v, .fakeMutLoan β w =>
      α = β ∧ InitialViews D Δ Γ v w
  | .shrLoan vis ℓ α v, .shrLoan vis' k β w =>
      (vis, ℓ, α) = (vis', k, β) ∧ InitialViews D Δ Γ v w
  | .shrBorrow ℓ α₀ τ₀ α τ, .shrBorrow k β₀ σ₀ β σ =>
      (ℓ, α₀, α, τ) = (k, β₀, β, σ) ∧
        BC.SharedSubtype D Δ.toBC Γ σ₀ τ₀
  | .adt T n cons αs τs vs ηs, .adt T' n' cons' βs σs ws ηs' =>
      (T, n, cons, αs, τs, ηs) = (T', n', cons', βs, σs, ηs') ∧
        InitialViewsList D Δ Γ vs ws
  | .bot (some v) τ, .bot (some w) σ =>
      τ = σ ∧ InitialViews D Δ Γ v w
  | .resLoan res ℓ α₀ α p v vis β₀ β f ts, .resLoan res' k γ₀ γ p' w vis' δ₀ δ f' ss =>
      (res, ℓ, α₀, α, p, vis, β₀, β, f, ts) =
        (res', k, γ₀, γ, p', vis', δ₀, δ, f', ss) ∧
        InitialViews D Δ Γ v w
  | .activatedResLoan α p c β f v ηs, .activatedResLoan α' p' c' β' f' w ηs' =>
      (α, p, c, β, f, ηs) = (α', p', c', β', f', ηs') ∧ InitialViews D Δ Γ v w
  | .activatedResBorrow α p β f v, .activatedResBorrow α' p' β' f' w =>
      (α, p, β, f) = (α', p', β', f') ∧ InitialViews D Δ Γ v w
  | .cyclicResLoan vis ℓ Α_c β₀ β f ts v, .cyclicResLoan vis' k Α_c' δ₀ δ f' ss w =>
      (vis, ℓ, Α_c, β₀, β, f, ts) = (vis', k, Α_c', δ₀, δ, f', ss) ∧ InitialViews D Δ Γ v w
  | .ifThenElse s b v τ_i_0 τ, .ifThenElse t c w σ_i_0 σ =>
      (s, b, τ_i_0, τ) = (t, c, σ_i_0, σ) ∧ InitialViews D Δ Γ v w
  | .ghost v ηs, .ghost w ηs' => ηs = ηs' ∧ InitialViews D Δ Γ v w
  | v, w => v = w

def InitialViewsList (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    List Value → List Value → Prop
  | [], [] => True
  | v :: vs, w :: ws => InitialViews D Δ Γ v w ∧ InitialViewsList D Δ Γ vs ws
  | _, _ => False
end

mutual
theorem InitialViews.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (v : Value) : InitialViews D Δ Γ v v := by
  cases v with
  | resBorrow | cyclicResBorrow => rfl
  | resLoan res ℓ α₀ α p v vis β₀ β f ts | activatedResLoan α p c β f v
  | activatedResBorrow α p β f v | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      exact ⟨rfl, InitialViews.refl v⟩
  | ghost v ηs => exact ⟨rfl, InitialViews.refl v⟩
  | lit q l => rfl
  | fnPtr f τs τ_fn => rfl
  | ifThenElse s b v τ_i_0 τ => exact ⟨rfl, InitialViews.refl v⟩
  | mutLoan vis ℓ α₀ α τ_f τs => rfl
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => rfl
  | var x v => exact ⟨rfl, InitialViews.refl v⟩
  | tuple vs => exact InitialViewsList.refl vs
  | box v => exact InitialViews.refl v
  | mutBorrow ℓ α₀ α τ₀ τ v => exact ⟨rfl, InitialViews.refl v⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => exact ⟨rfl, InitialViews.refl v⟩
  | virtualMutLoan α₀ α v τ_f τs => exact ⟨rfl, InitialViews.refl v⟩
  | fakeMutLoan α v => exact ⟨rfl, InitialViews.refl v⟩
  | shrLoan vis ℓ α v => exact ⟨rfl, InitialViews.refl v⟩
  | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨rfl, .refl rfl⟩
  | adt T n cons αs τs vs => exact ⟨rfl, InitialViewsList.refl vs⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => rfl
  | deadShrBorrow α τ₀ τ => rfl
  | bot v τ =>
      cases v with
      | none => rfl
      | some v => exact ⟨rfl, InitialViews.refl v⟩
termination_by sizeOf v

theorem InitialViewsList.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (vs : List Value) : InitialViewsList D Δ Γ vs vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨InitialViews.refl v, InitialViewsList.refl vs⟩
termination_by sizeOf vs
end

theorem InitialViewsList.set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (h : InitialViews D Δ Γ old new) :
    InitialViewsList D Δ Γ vs (vs.set i new) := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst old
          exact ⟨h, InitialViewsList.refl vs⟩
      | succ i =>
          exact ⟨InitialViews.refl v, ih (by simpa using hget)⟩

/-- An arbitrary physical initial-view write induces pointwise view decrease,
    including below opaque and retained-value nodes. -/
theorem InitialViews.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime}
    (hread : Read source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hwrite : Write source Pi (.shrBorrow ℓ α₀ τ'₀ α τ) target) :
    InitialViews D Δ Γ source target := by
  generalize hnew : Value.shrBorrow ℓ α₀ τ'₀ α τ = new at hwrite
  induction hwrite with
  | base hPi hout =>
      subst_vars
      have heq := hread.det (.base rfl rfl)
      rw [← heq]
      exact ⟨rfl, hsub⟩
  | var hv hPi hout hw ih
  | derefMutBorrow hv hPi hout hw ih
  | cyclicMutBorrow hv hPi hout hw ih
  | virtualMutLoan hv hPi hout hw ih
  | fakeMutLoan hv hPi hout hw ih
  | resLoan hv hPi hout hw ih
  | activatedResLoan hv hPi hout hw ih
  | ghost hv hPi hout hw ih
  | activatedResBorrow hv hPi hout hw ih
  | cyclicResLoan hv hPi hout hw ih
  | bot hv hPi hout hw ih
  | ifThenElse hv hPi hout hw ih
  | shrLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨rfl, ih (hread.after_child rfl) rfl⟩
  | derefBox hv hPi hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) rfl
  | fieldTuple hv hget hPi hout hw ih =>
      subst_vars
      exact InitialViewsList.set hget
        (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)
  | fieldAdt hv hget hPi hout hw ih =>
      subst_vars
      exact ⟨rfl, InitialViewsList.set hget
        (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)⟩

/-- Initial-view changes preserve both runtime identifier projections. -/
theorem InitialViews.ids {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    (w.loanId, w.mutBorrowId) = (v.loanId, v.mutBorrowId) := by
  unfold InitialViews at h
  split at h
  case h_1 => rfl
  case h_2 => rfl
  case h_3 => rfl
  case h_4 =>
      have heq := congrArg Prod.fst h.1
      dsimp only at heq
      simp only [Value.loanId, Value.mutBorrowId, heq]
  case h_5 =>
      have heq := congrArg Prod.fst h.1
      dsimp only at heq
      simp only [Value.loanId, Value.mutBorrowId, heq]
  case h_6 => rfl
  case h_7 => rfl
  case h_17 => rfl
  case h_8 =>
      have heq := congrArg (fun p => p.2.1) h.1
      dsimp only at heq
      simp only [Value.loanId, Value.mutBorrowId, heq]
  case h_9 => rfl
  case h_10 => rfl
  case h_11 => rfl
  case h_12 | h_15 =>
      have heq := congrArg (fun p => p.2.1) h.1
      dsimp only at heq
      simp only [Value.loanId, Value.mutBorrowId, heq]
  case h_13 | h_14 => rfl
  case h_16 => rfl
  case h_18 =>
      cases h
      rfl

theorem InitialViewsList.forall₂ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    List.Forall₂ (InitialViews D Δ Γ) vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws => exact .cons h.1 (ih h.2)

theorem InitialViewsList.getElem? {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws)
    (i : Nat) : Option.Rel (InitialViews D Δ Γ) vs[i]? ws[i]? := by
  induction vs generalizing ws i with
  | nil =>
      cases ws with
      | nil => exact .none
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          cases i with
          | zero => exact .some h.1
          | succ i => exact ih h.2 i

/-- Every immediate runtime projection has the same domain and related
    children after an initial-view refinement. -/
theorem InitialViews.childAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) (e : PathElem) :
    Option.Rel (InitialViews D Δ Γ) (v.childAt e) (w.childAt e) := by
  unfold InitialViews at h
  split at h
  case h_1 =>
      cases e with
      | var => exact .some h.2
      | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_2 =>
      cases e with
      | field i => exact h.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_3 =>
      cases e with
      | deref => exact .some h
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_4 =>
      cases e with
      | deref => exact .some h.2
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_5 =>
      cases e with
      | cycle => exact .some h.2
      | var | deref | loan | bot | field | ifThenElse => exact .none
  case h_6 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_7 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_17 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_8 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_9 =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_10 =>
      cases e with
      | field i => exact h.2.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_11 =>
      cases e with
      | bot => exact .some h.2
      | var | deref | loan | cycle | field | ifThenElse => exact .none
  case h_12 | h_13 | h_14 | h_15 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_16 =>
      cases e with
      | ifThenElse => exact .some h.2
      | var | deref | loan | cycle | bot | field => exact .none
  case h_18 =>
      cases h
      cases v.childAt e with
      | none => exact .none
      | some child => exact .some (InitialViews.refl child)

/-- Transport a physical read without changing its path. -/
theorem InitialViews.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w r : Value} {P : PathElems} (h : InitialViews D Δ Γ v w)
    (hr : Read v P r) :
    ∃ s, Read w P s ∧ InitialViews D Δ Γ r s := by
  induction P generalizing v w with
  | nil =>
      have heq := hr.det (.base rfl rfl)
      subst r
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      have hpair := h.childAt e
      rw [hc] at hpair
      cases hd : w.childAt e with
      | none =>
          rw [hd] at hpair
          cases hpair
      | some d =>
          rw [hd] at hpair
          cases hpair with
          | some hrel =>
              obtain ⟨s, hs, hrel⟩ := ih hrel hr
              exact ⟨s, Read.cons_iff.mpr ⟨d, hd, hs⟩, hrel⟩

/-- Every target read has a source at the identical path. -/
theorem InitialViews.read_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w s : Value} {P : PathElems} (h : InitialViews D Δ Γ v w)
    (hs : Read w P s) :
    ∃ r, Read v P r ∧ InitialViews D Δ Γ r s := by
  induction P generalizing v w with
  | nil =>
      have heq := hs.det (.base rfl rfl)
      subst s
      exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨d, hd, hs⟩ := Read.cons_iff.mp hs
      have hpair := h.childAt e
      rw [hd] at hpair
      cases hc : v.childAt e with
      | none =>
          rw [hc] at hpair
          cases hpair
      | some c =>
          rw [hc] at hpair
          cases hpair with
          | some hrel =>
              obtain ⟨r, hr, hrel⟩ := ih hrel hs
              exact ⟨r, Read.cons_iff.mpr ⟨c, hc, hr⟩, hrel⟩

private theorem shrLoan_toBC_congr {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v w : Value} (h : w.toBC = v.toBC) :
    (Value.shrLoan vis ℓ α w).toBC = (Value.shrLoan vis ℓ α v).toBC := by
  cases vis with
  | false => simpa only [Value.toBC] using h
  | true => simp only [Value.toBC, h]

private theorem adt_toBC_congr {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs ws : List Value}
    {ηs : List Lifetime} (h : ws.map Value.toBC = vs.map Value.toBC) :
    (Value.adt T n cons αs τs ws ηs).toBC = (Value.adt T n cons αs τs vs ηs).toBC := by
  cases cons with
  | false =>
      cases αs with
      | none => simp only [Value.toBC]
      | some αs => simp only [Value.toBC]
  | true => simp only [Value.toBC, h]

mutual
/-- All initial-view changes are invisible to BC, including changes to
    physical data retained under named and cyclic wrappers. -/
theorem InitialViews.toBC_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) : w.toBC = v.toBC := by
  unfold InitialViews at h
  split at h
  case h_1 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC]
  case h_2 =>
      simp only [Value.toBC, InitialViewsList.toBC_map h]
  case h_3 =>
      simp only [Value.toBC, InitialViews.toBC_eq h]
  case h_4 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC, InitialViews.toBC_eq hc]
  case h_5 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC]
  case h_6 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC]
  case h_7 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC, InitialViews.toBC_eq hc]
  case h_17 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC, InitialViews.toBC_eq hc]
  case h_8 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      exact shrLoan_toBC_congr (InitialViews.toBC_eq hc)
  case h_9 =>
      rcases h with ⟨hh, hs⟩
      cases hh
      simp only [Value.toBC]
  case h_10 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      exact adt_toBC_congr (InitialViewsList.toBC_map hc)
  case h_11 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC]
  case h_12 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      rename_i res ℓ α₀ α p v vis β₀ β f ts w
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp only [Value.toBC, InitialViews.toBC_eq hc]
  case h_13 | h_14 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      simp only [Value.toBC]
  case h_15 =>
      rcases h with ⟨hh, hc⟩
      cases hh
      rename_i vis ℓ Α_c β₀ β f ts v w
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  case h_16 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.toBC, InitialViews.toBC_eq hc]
  case h_18 =>
      cases h
      rfl
termination_by sizeOf v

theorem InitialViewsList.toBC_map {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    ws.map Value.toBC = vs.map Value.toBC := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [List.map_cons, InitialViews.toBC_eq h.1,
            InitialViewsList.toBC_map h.2]
termination_by sizeOf vs
end

mutual
theorem InitialViews.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {v w : Value} (hΓ : BC.Ctx.Le Γ Γ') (h : InitialViews D Δ Γ v w) :
    InitialViews D Δ Γ' v w := by
  unfold InitialViews at h
  split at h
  case h_1 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_2 => exact InitialViewsList.mono hΓ h
  case h_3 =>
      have hc := InitialViews.mono hΓ h
      exact hc
  case h_4 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_5 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_6 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_7 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_17 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_8 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_9 => exact ⟨h.1, h.2.mono hΓ⟩
  case h_10 => exact ⟨h.1, InitialViewsList.mono hΓ h.2⟩
  case h_11 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_12 | h_13 | h_14 | h_15 | h_16 => exact ⟨h.1, InitialViews.mono hΓ h.2⟩
  case h_18 =>
      cases h
      exact InitialViews.refl _
termination_by sizeOf v

theorem InitialViewsList.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {vs ws : List Value} (hΓ : BC.Ctx.Le Γ Γ') (h : InitialViewsList D Δ Γ vs ws) :
    InitialViewsList D Δ Γ' vs ws := by
  cases vs with
  | nil =>
      cases ws with
      | nil => trivial
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          exact ⟨InitialViews.mono hΓ h.1, InitialViewsList.mono hΓ h.2⟩
termination_by sizeOf vs
end

theorem InitialViews.compatType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ v w)
    (hc : CompatType D v τ) : CompatType D w τ := by
  show BC.Compat D w.toBC τ
  rw [h.toBC_eq]
  exact hc

/-- Initial-view preparation preserves the complete conditional header and
    relates only its actual physical payload. -/
theorem InitialViews.ifThenElse_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : SymbolId} {b : Bool} {v w : Value} {τ_i_0 τ : BC.Value}
    (h : InitialViews D Δ Γ (.ifThenElse s b v τ_i_0 τ) w) :
    ∃ w', w = .ifThenElse s b w' τ_i_0 τ ∧ InitialViews D Δ Γ v w' := by
  cases w with
  | ifThenElse t c w σ_i_0 σ =>
      change (s, b, τ_i_0, τ) = (t, c, σ_i_0, σ) ∧ InitialViews D Δ Γ v w at h
      obtain ⟨he, hc⟩ := h
      cases he
      exact ⟨w, rfl, hc⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | bot | fnPtr | ghost => simp [InitialViews] at h

/-- Shared typing survives simultaneous initial-view decreases throughout a
    well-formed value, including under opaque and retained-value wrappers. -/
theorem InitialViews.sharedSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool} {m : BC.ExtSubtypeMode}
    {v w : Value} {σ : BC.Value}
    (hsh : m.IsShared)
    (hrel : InitialViews D Δ Γ v w)
    (hw : w.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ m v σ) : SharedSubtypeVT D Δ Γ m w σ := by
  induction h generalizing w Γwf Αwf allowDead with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hsh hrel hw)
  | ghost hv hi ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_17 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .ghost rfl (ih hsh hr hw)
      case h_18 =>
          cases hrel
          exact .ghost rfl hi
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13
      | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resBorrowRight ht hi ih =>
      exact .resBorrowRight ht (ih hsh hrel hw)
  | resLoan hv hα hβ hp hc hm hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_12 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .resLoan rfl hα hβ hp (ih hsh.strict_isShared hr hw.2.2.2.1) hm hs
      case h_18 =>
          cases hrel
          exact .resLoan rfl hα hβ hp hc hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resBorrow hv hα hβ hm hf hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .resBorrow rfl hα hβ hm hf hs
  | cyclicResLoan hv hβ hm hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_15 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicResLoan rfl hβ hm hs
      case h_18 =>
          cases hrel
          exact .cyclicResLoan rfl hβ hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_16 =>
          rename_i heq
          cases heq
  | cyclicResBorrow hv hσ hβ hm hf hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .cyclicResBorrow rfl hσ hβ hm hf hc
  | activatedResLoan hv hσ hd hp hc hl ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_13 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResLoan rfl hσ hd hp hc (ih hsh hr hw.2.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResLoan rfl hσ hd hp hc hl
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | activatedResBorrow hv hσ hb ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_14 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResBorrow rfl hσ (ih hsh hr hw.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResBorrow rfl hσ hb
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | activatedResLoanSkip hv hl ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_13 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResLoanSkip rfl (ih hsh hr hw.2.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResLoanSkip rfl hl
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | activatedResBorrowSkip hv hb ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_14 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResBorrowSkip rfl (ih hsh hr hw.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResBorrowSkip rfl hb
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | lit hv hσ hsub =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .lit rfl hσ hsub
  | fnPtr hv hτ hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .fnPtr rfl hτ hs
  | var hv hσ hx =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_1 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hc⟩
          cases hh
          exact .var rfl hσ hx
      case h_18 =>
          cases hrel
          exact .var rfl hσ hx
      case h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | tuple hv hσ hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_2 =>
          rename_i heq
          cases heq
          have hlen' := hrel.forall₂.length_eq
          refine .tuple rfl hσ (hlen'.symm.trans hlen) ?_
          intro i hi
          have hri := hrel.forall₂.get (by omega) hi
          exact ih i (by omega) hsh hri (Values.WellFormed.get hw i hi)
      case h_18 =>
          cases hrel
          exact .tuple rfl hσ hlen hs
      case h_1 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | mutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_4 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hc⟩
          cases hh
          exact .mutBorrow rfl hσ hge hp (ih hsh.strict_isShared hc hw.2.2.2.1)
      case h_18 =>
          cases hrel
          exact .mutBorrow rfl hσ hge hp hs
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cyclicMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_5 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicMutBorrow rfl hσ hge hp hc
      case h_18 =>
          cases hrel
          exact .cyclicMutBorrow rfl hσ hge hp hc
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | deadMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .deadMutBorrow rfl hσ hge hp hc
  | @shrBorrow Γ m v τx ℓ α₀ τ₀ α β τ_b τ' hv hσ hge hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_9 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          refine .shrBorrow rfl hσ hge (BC.ExtSubtype.trans_ext ?_ hs)
          refine BC.ExtSubtype.shrBorrow (α := some α₀) (β := some α₀) rfl rfl
            (BC.LftLe.refl rfl) ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_
          rw [BC.ExtLftCtx.seal_ext]
          exact BC.SharedSubtype.toExt (hsh.share_isShared _) hr
      case h_18 =>
          cases hrel
          exact .shrBorrow rfl hσ hge hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | deadShrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .deadShrBorrow rfl hσ hge hs
  | mutLoan hv hge hmem hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .mutLoan rfl hge hmem hs
  | virtualMutLoan hv hge hmem hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_6 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .virtualMutLoan rfl hge hmem hs
      case h_18 =>
          cases hrel
          exact .virtualMutLoan rfl hge hmem hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cyclicMutLoan hv hmem hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .cyclicMutLoan rfl hmem hs
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_7 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .fakeMutLoan rfl hσ hle (ih hsh.strict_isShared hr hw)
      case h_17 =>
          rename_i heq
          cases heq
      case h_18 =>
          cases hrel
          exact .fakeMutLoan rfl hσ hle hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_6 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .virtualMutLoanSkip rfl (ih hsh hr hw.1)
      case h_18 =>
          cases hrel
          exact .virtualMutLoanSkip rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_7 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .fakeMutLoanSkip rfl (ih hsh hr hw)
      case h_17 =>
          rename_i heq
          cases heq
      case h_18 =>
          cases hrel
          exact .fakeMutLoanSkip rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_8 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .shrLoan rfl hσ (ih hsh hr hw.2)
      case h_18 =>
          cases hrel
          exact .shrLoan rfl hσ hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | box hv hσ hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_3 =>
          rename_i heq
          cases heq
          exact .box rfl hσ (ih hsh hrel hw)
      case h_18 =>
          cases hrel
          exact .box rfl hσ hs
      case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | botBot hv hσ hc =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_11 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .botBot rfl hσ hc
      case h_18 =>
          cases hrel
          exact .botBot rfl hσ hc
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | botEnter hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_11 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .botEnter rfl (ih hsh hr hw.2.2.1)
      case h_18 =>
          cases hrel
          exact .botEnter rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | adt hv hσ hT hlenα hlenτ hc hm hη hηρ hf hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_10 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          have hlen' := hr.forall₂.length_eq
          refine .adt rfl hσ hT hlenα hlenτ hc hm hη hηρ hf (hlen'.symm.trans hlen) ?_
          intro i hi hi'
          have hri := hr.forall₂.get (by omega) hi
          exact ih i (by omega) hi' hsh hri (Values.WellFormed.get hw.2.1 i hi)
      case h_18 =>
          cases hrel
          exact .adt rfl hσ hT hlenα hlenτ hc hm hη hηρ hf hlen hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_10 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          have hlen' := hr.forall₂.length_eq
          refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
          intro i hi
          have hri := hr.forall₂.get (by omega) hi
          exact ih i (by omega) hsh hri (Values.WellFormed.get hw.2.1 i hi)
      case h_18 =>
          cases hrel
          exact .cons rfl hσ hlenτ hc hlen hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resLoanExists hv hmρ hμ hα hβ hp hc hm hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_12 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .resLoanExists rfl hmρ hμ hα hβ hp
            (ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hr hw.2.2.2.1)
            hm hs
      case h_18 =>
          cases hrel
          exact .resLoanExists rfl hmρ hμ hα hβ hp hc hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resBorrowExists hv hmρ hα hβ hm hf hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .resBorrowExists rfl hmρ hα hβ hm hf hs
  | cyclicResLoanExists hv hmρ hβ hm hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_15 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicResLoanExists rfl hmρ hβ hm hs
      case h_18 =>
          cases hrel
          exact .cyclicResLoanExists rfl hmρ hβ hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_16 =>
          rename_i heq
          cases heq
  | cyclicResBorrowExists hv hσ hmρ hβ hm hf hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .cyclicResBorrowExists rfl hσ hmρ hβ hm hf hc
  | mutBorrowExists hv hσ hmρ hγ hge hp hs hb ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_4 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hc⟩
          cases hh
          exact .mutBorrowExists rfl hσ hmρ hγ hge hp (ih (hsh.cross_isShared _ _) hc hw.2.2.2.1) hb
      case h_18 =>
          cases hrel
          exact .mutBorrowExists rfl hσ hmρ hγ hge hp hs hb
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cyclicMutBorrowExists hv hσ hmρ hge hp hc =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_5 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicMutBorrowExists rfl hσ hmρ hge hp hc
      case h_18 =>
          cases hrel
          exact .cyclicMutBorrowExists rfl hσ hmρ hge hp hc
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | deadMutBorrowExists hv hσ hmρ hge hp hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .deadMutBorrowExists rfl hσ hmρ hge hp hc
  | mutLoanExists hv hmρ hge hmem hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .mutLoanExists rfl hmρ hge hmem hs
  | virtualMutLoanExists hv hmρ hge hmem hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_6 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .virtualMutLoanExists rfl hmρ hge hmem hs
      case h_18 =>
          cases hrel
          exact .virtualMutLoanExists rfl hmρ hge hmem hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | fakeMutLoanExists hv hσ hmρ hle hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_7 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .fakeMutLoanExists rfl hσ hmρ hle (ih BC.ExtSubtypeMode.isShared_sharedStrict hr hw)
      case h_17 =>
          rename_i heq
          cases heq
      case h_18 =>
          cases hrel
          exact .fakeMutLoanExists rfl hσ hmρ hle hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | adtView hv hσ hmρ hT hlenα hlenτ hc hm hf hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_10 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          have hlen' := hr.forall₂.length_eq
          refine .adtView rfl hσ hmρ hT hlenα hlenτ hc hm hf (hlen'.symm.trans hlen) ?_
          intro i hi hi'
          have hri := hr.forall₂.get (by omega) hi
          exact ih i (by omega) hi' hsh hri (Values.WellFormed.get hw.2.1 i hi)
      case h_18 =>
          cases hrel
          exact .adtView rfl hσ hmρ hT hlenα hlenτ hc hm hf hlen hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | mutLoanRightExists hσ hmρ hs hb ih =>
      exact .mutLoanRightExists hσ hmρ (ih hsh hrel hw) hb
  | resBorrowRightExists hσ hmρ hs hb ih =>
      exact .resBorrowRightExists hσ hmρ (ih hsh hrel hw) hb
  | lower hmρ hle hs ih =>
      exact .lower hmρ hle (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hrel hw)
  | bot hσ hc => exact .bot hσ (hrel.compatType hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_8 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .shrLoanLeft rfl (ih hsh hr hw.2)
      case h_18 =>
          cases hrel
          exact .shrLoanLeft rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | @mutLoanRight Γ m v σ α τ hσ hs ih =>
      exact .mutLoanRight hσ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (hrel.mono (LftCtx.kill_toLftCtx Γ α ▸ BC.Ctx.Le.kill_self Γ.toLftCtx α)) hw)
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hsh hrel hw)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rw [hv] at hrel
      obtain ⟨w', rfl, hr⟩ := hrel.ifThenElse_inv
      exact .ifThenElseTrue rfl ht (ih hsh hr hw.1) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rw [hv] at hrel
      obtain ⟨w', rfl, hr⟩ := hrel.ifThenElse_inv
      exact .ifThenElseFalse rfl ht hi (ih hsh hr hw.1)

/-- Bounded shared typing survives simultaneous initial-view decreases throughout a
    well-formed value, including under opaque and retained-value wrappers. -/
theorem InitialViews.sharedSubtypeB {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)}
    {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool} {m : BC.ExtSubtypeMode}
    {v w : Value} {σ : BC.Value}
    (hsh : m.IsShared)
    (hrel : InitialViews D Δ Γ v w)
    (hw : w.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVTB D Δ U Γ m v σ) : SharedSubtypeVTB D Δ U Γ m w σ := by
  induction h generalizing w Γwf Αwf allowDead with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hsh hrel hw)
  | ghost hv hi ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_17 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .ghost rfl (ih hsh hr hw)
      case h_18 =>
          cases hrel
          exact .ghost rfl hi
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13
      | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resBorrowRight ht hi ih =>
      exact .resBorrowRight ht (ih hsh hrel hw)
  | resLoan hv hα hβ hp hc hm hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_12 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .resLoan rfl hα hβ hp (ih hsh.strict_isShared hr hw.2.2.2.1) hm hs
      case h_18 =>
          cases hrel
          exact .resLoan rfl hα hβ hp hc hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resBorrow hv hα hβ hm hf hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .resBorrow rfl hα hβ hm hf hs
  | cyclicResLoan hv hβ hm hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_15 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicResLoan rfl hβ hm hs
      case h_18 =>
          cases hrel
          exact .cyclicResLoan rfl hβ hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_16 =>
          rename_i heq
          cases heq
  | cyclicResBorrow hv hσ hβ hm hf hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .cyclicResBorrow rfl hσ hβ hm hf hc
  | activatedResLoan hv hσ hd hp hc hl ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_13 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResLoan rfl hσ hd hp hc (ih hsh hr hw.2.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResLoan rfl hσ hd hp hc hl
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | activatedResBorrow hv hσ hb ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_14 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResBorrow rfl hσ (ih hsh hr hw.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResBorrow rfl hσ hb
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | activatedResLoanSkip hv hl ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_13 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResLoanSkip rfl (ih hsh hr hw.2.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResLoanSkip rfl hl
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | activatedResBorrowSkip hv hb ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_14 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .activatedResBorrowSkip rfl (ih hsh hr hw.2.1)
      case h_18 =>
          cases hrel
          exact .activatedResBorrowSkip rfl hb
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | lit hv hσ hsub =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .lit rfl hσ hsub
  | fnPtr hv hτ hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .fnPtr rfl hτ hs
  | var hv hσ hx =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_1 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hc⟩
          cases hh
          exact .var rfl hσ hx
      case h_18 =>
          cases hrel
          exact .var rfl hσ hx
      case h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | tuple hv hσ hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_2 =>
          rename_i heq
          cases heq
          have hlen' := hrel.forall₂.length_eq
          refine .tuple rfl hσ (hlen'.symm.trans hlen) ?_
          intro i hi
          have hri := hrel.forall₂.get (by omega) hi
          exact ih i (by omega) hsh hri (Values.WellFormed.get hw i hi)
      case h_18 =>
          cases hrel
          exact .tuple rfl hσ hlen hs
      case h_1 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | mutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_4 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hc⟩
          cases hh
          exact .mutBorrow rfl hσ hge hp (ih hsh.strict_isShared hc hw.2.2.2.1)
      case h_18 =>
          cases hrel
          exact .mutBorrow rfl hσ hge hp hs
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cyclicMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_5 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicMutBorrow rfl hσ hge hp hc
      case h_18 =>
          cases hrel
          exact .cyclicMutBorrow rfl hσ hge hp hc
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | deadMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .deadMutBorrow rfl hσ hge hp hc
  | @shrBorrow U Γ m v τx ℓ α₀ τ₀ α β τ_b τ' hv hσ hge hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_9 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          refine .shrBorrow rfl hσ hge (BC.ExtSubtype.trans_ext ?_ hs)
          refine BC.ExtSubtype.shrBorrow (α := some α₀) (β := some α₀) rfl rfl
            (BC.LftLe.refl rfl)
            ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_
          rw [BC.ExtLftCtx.seal_ext]
          exact BC.SharedSubtype.toExt (hsh.share_isShared _) hr
      case h_18 =>
          cases hrel
          exact .shrBorrow rfl hσ hge hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | deadShrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .deadShrBorrow rfl hσ hge hs
  | mutLoan hv hge hmem hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .mutLoan rfl hge hmem hs
  | virtualMutLoan hv hge hmem hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_6 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .virtualMutLoan rfl hge hmem hs
      case h_18 =>
          cases hrel
          exact .virtualMutLoan rfl hge hmem hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cyclicMutLoan hv hmem hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .cyclicMutLoan rfl hmem hs
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_7 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .fakeMutLoan rfl hσ hle (ih hsh.strict_isShared hr hw)
      case h_17 =>
          rename_i heq
          cases heq
      case h_18 =>
          cases hrel
          exact .fakeMutLoan rfl hσ hle hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_6 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .virtualMutLoanSkip rfl (ih hsh hr hw.1)
      case h_18 =>
          cases hrel
          exact .virtualMutLoanSkip rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_7 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .fakeMutLoanSkip rfl (ih hsh hr hw)
      case h_17 =>
          rename_i heq
          cases heq
      case h_18 =>
          cases hrel
          exact .fakeMutLoanSkip rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_8 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .shrLoan rfl hσ (ih hsh hr hw.2)
      case h_18 =>
          cases hrel
          exact .shrLoan rfl hσ hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | box hv hσ hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_3 =>
          rename_i heq
          cases heq
          exact .box rfl hσ (ih hsh hrel hw)
      case h_18 =>
          cases hrel
          exact .box rfl hσ hs
      case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | botBot hv hσ hc =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_11 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .botBot rfl hσ hc
      case h_18 =>
          cases hrel
          exact .botBot rfl hσ hc
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | botEnter hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_11 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .botEnter rfl (ih hsh hr hw.2.2.1)
      case h_18 =>
          cases hrel
          exact .botEnter rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | adt hv hσ hT hlenα hlenτ hc hm hη hηρ hf hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_10 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          have hlen' := hr.forall₂.length_eq
          refine .adt rfl hσ hT hlenα hlenτ hc hm hη hηρ hf (hlen'.symm.trans hlen) ?_
          intro i hi hi'
          have hri := hr.forall₂.get (by omega) hi
          exact ih i (by omega) hi' hsh hri (Values.WellFormed.get hw.2.1 i hi)
      case h_18 =>
          cases hrel
          exact .adt rfl hσ hT hlenα hlenτ hc hm hη hηρ hf hlen hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_10 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          have hlen' := hr.forall₂.length_eq
          refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
          intro i hi
          have hri := hr.forall₂.get (by omega) hi
          exact ih i (by omega) hsh hri (Values.WellFormed.get hw.2.1 i hi)
      case h_18 =>
          cases hrel
          exact .cons rfl hσ hlenτ hc hlen hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resLoanExists hv hmρ hμ hμU hα hβ hp hc hm hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_12 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .resLoanExists rfl hmρ hμ hμU hα hβ hp
            (ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hr hw.2.2.2.1)
            hm hs
      case h_18 =>
          cases hrel
          exact .resLoanExists rfl hmρ hμ hμU hα hβ hp hc hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | resBorrowExists hv hmρ hα hβ hm hf hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .resBorrowExists rfl hmρ hα hβ hm hf hs
  | cyclicResLoanExists hv hmρ hβ hm hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_15 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicResLoanExists rfl hmρ hβ hm hs
      case h_18 =>
          cases hrel
          exact .cyclicResLoanExists rfl hmρ hβ hm hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_16 =>
          rename_i heq
          cases heq
  | cyclicResBorrowExists hv hσ hmρ hβ hm hf hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .cyclicResBorrowExists rfl hσ hmρ hβ hm hf hc
  | mutBorrowExists hv hσ hmρ hγ hge hp hs hb ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_4 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hc⟩
          cases hh
          exact .mutBorrowExists rfl hσ hmρ hγ hge hp (ih (hsh.cross_isShared _ _) hc hw.2.2.2.1) hb
      case h_18 =>
          cases hrel
          exact .mutBorrowExists rfl hσ hmρ hγ hge hp hs hb
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | cyclicMutBorrowExists hv hσ hmρ hge hp hc =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_5 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .cyclicMutBorrowExists rfl hσ hmρ hge hp hc
      case h_18 =>
          cases hrel
          exact .cyclicMutBorrowExists rfl hσ hmρ hge hp hc
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | deadMutBorrowExists hv hσ hmρ hge hp hc =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .deadMutBorrowExists rfl hσ hmρ hge hp hc
  | mutLoanExists hv hmρ hge hmem hs =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .mutLoanExists rfl hmρ hge hmem hs
  | virtualMutLoanExists hv hmρ hge hmem hs =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_6 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .virtualMutLoanExists rfl hmρ hge hmem hs
      case h_18 =>
          cases hrel
          exact .virtualMutLoanExists rfl hmρ hge hmem hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_17 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | fakeMutLoanExists hv hσ hmρ hle hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_7 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .fakeMutLoanExists rfl hσ hmρ hle (ih BC.ExtSubtypeMode.isShared_sharedStrict hr hw)
      case h_17 =>
          rename_i heq
          cases heq
      case h_18 =>
          cases hrel
          exact .fakeMutLoanExists rfl hσ hmρ hle hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_8
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | adtView hv hσ hmρ hT hlenα hlenτ hc hm hf hlen hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_10 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          have hlen' := hr.forall₂.length_eq
          refine .adtView rfl hσ hmρ hT hlenα hlenτ hc hm hf (hlen'.symm.trans hlen) ?_
          intro i hi hi'
          have hri := hr.forall₂.get (by omega) hi
          exact ih i (by omega) hi' hsh hri (Values.WellFormed.get hw.2.1 i hi)
      case h_18 =>
          cases hrel
          exact .adtView rfl hσ hmρ hT hlenα hlenτ hc hm hf hlen hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | mutLoanRightExists hσ hmρ hs hb ih =>
      exact .mutLoanRightExists hσ hmρ (ih hsh hrel hw) hb
  | resBorrowRightExists hσ hmρ hs hb ih =>
      exact .resBorrowRightExists hσ hmρ (ih hsh hrel hw) hb
  | lower hmρ hle hU hs ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hrel hw)
  | bot hσ hc => exact .bot hσ (hrel.compatType hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel
      unfold InitialViews at hrel
      split at hrel
      case h_8 =>
          rename_i heq
          cases heq
          rcases hrel with ⟨hh, hr⟩
          cases hh
          exact .shrLoanLeft rfl (ih hsh hr hw.2)
      case h_18 =>
          cases hrel
          exact .shrLoanLeft rfl hs
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17
      | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
          rename_i heq
          cases heq
  | @mutLoanRight U Γ m v σ α τ hσ hs ih =>
      exact .mutLoanRight hσ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (hrel.mono (LftCtx.kill_toLftCtx Γ α ▸ BC.Ctx.Le.kill_self Γ.toLftCtx α)) hw)
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hsh hrel hw)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      change _ = w at hrel
      rw [← hrel]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rw [hv] at hrel
      obtain ⟨w', rfl, hr⟩ := hrel.ifThenElse_inv
      exact .ifThenElseTrue rfl ht (ih hsh hr hw.1) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rw [hv] at hrel
      obtain ⟨w', rfl, hr⟩ := hrel.ifThenElse_inv
      exact .ifThenElseFalse rfl ht hi (ih hsh hr hw.1)

/-- Symbolic initial-view preparation preserves identity and the entire
    concrete literal, including its transparency bit. -/
theorem InitialViews.symbolic_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s t : SymbolId} {lv lw : Literal} :
    InitialViews D Δ Γ (.lit (some (s, true)) lv) (.lit (some (t, true)) lw) ↔
      s = t ∧ lv = lw := by
  simp only [InitialViews, Value.lit.injEq, Option.some.injEq, Prod.mk.injEq,
    and_true]

/-- A strict initial shared-type decrease below the physical conditional edge
    changes the retained value while preserving the whole current BC view. -/
theorem InitialViews.conditional_write_regression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) :
    let source := Value.ifThenElse ⟨4⟩ false
      (.shrBorrow ⟨0⟩ ⟨"a"⟩ (.lit .bool) (some ⟨"a"⟩) (.lit .bool))
      (.shrBorrow (some (.free ⟨"a"⟩)) (.lit .bool)) (.shrBorrow (some (.free ⟨"a"⟩)) (.lit .bool))
    let target := Value.ifThenElse ⟨4⟩ false
      (.shrBorrow ⟨0⟩ ⟨"a"⟩ (.lit (.val (.bool true))) (some ⟨"a"⟩) (.lit .bool))
      (.shrBorrow (some (.free ⟨"a"⟩)) (.lit .bool)) (.shrBorrow (some (.free ⟨"a"⟩)) (.lit .bool))
    InitialViews D Δ Γ source target ∧ source ≠ target ∧ target.toBC = source.toBC := by
  dsimp only
  have hread : Read (.ifThenElse ⟨4⟩ false
      (.shrBorrow ⟨0⟩ ⟨"a"⟩ (.lit .bool) (some ⟨"a"⟩) (.lit .bool))
      (.shrBorrow (some (.free ⟨"a"⟩)) (.lit .bool)) (.shrBorrow (some (.free ⟨"a"⟩)) (.lit .bool))) [.ifThenElse]
      (.shrBorrow ⟨0⟩ ⟨"a"⟩ (.lit .bool) (some ⟨"a"⟩) (.lit .bool)) :=
    .ifThenElse rfl rfl (.base rfl rfl)
  have hsub : BC.SharedSubtype D Δ.toBC Γ (.lit (.val (.bool true))) (.lit .bool) :=
    .literalValue rfl rfl
  have h := InitialViews.of_write hread hsub (.ifThenElse rfl rfl rfl (.base rfl rfl))
  exact ⟨h, by simp, h.toBC_eq⟩

end BorrowCheck.LLBCA

end
