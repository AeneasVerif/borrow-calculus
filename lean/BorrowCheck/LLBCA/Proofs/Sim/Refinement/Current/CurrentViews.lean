module

public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViews
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Current views may change compatibly along the permitted physical spine.
    The spine context is fixed, independently of the context of a transported
    typing derivation. Initial views and opaque/retained values stay fixed. -/
def CurrentViews (D : BC.DeclCtx) (Γ_s : BC.LftCtx) : Value → Value → Prop
  | .tuple vs, .tuple ws => CurrentViewsList D Γ_s vs ws
  | .box v, .box w => CurrentViews D Γ_s v w
  | .mutBorrow ℓ α₀ α τ₀ τ v, .mutBorrow k β₀ β σ₀ σ w =>
      (ℓ, α₀, α, τ₀, τ) = (k, β₀, β, σ₀, σ) ∧ CurrentViews D Γ_s v w
  | .fakeMutLoan α v, .fakeMutLoan β w =>
      α = β ∧ ((BC.LftDead Γ_s α ∧ CurrentViews D Γ_s v w) ∨ v = w)
  | .shrLoan vis ℓ α v, .shrLoan vis' k β w =>
      (vis, ℓ, α) = (vis', k, β) ∧ CurrentViews D Γ_s v w
  | .shrBorrow ℓ α₀ τ₀ α τ, .shrBorrow k β₀ σ₀ β σ =>
      (ℓ, α₀, τ₀, α) = (k, β₀, σ₀, β) ∧ BC.Compat D σ τ
  | .adt T n true αs τs vs _ _ _, .adt T' n' true βs σs ws _ _ _ =>
      (T, n, αs, τs) = (T', n', βs, σs) ∧ CurrentViewsList D Γ_s vs ws
  | v, w => v = w

def CurrentViewsList (D : BC.DeclCtx) (Γ_s : BC.LftCtx) :
    List Value → List Value → Prop
  | [], [] => True
  | v :: vs, w :: ws => CurrentViews D Γ_s v w ∧ CurrentViewsList D Γ_s vs ws
  | _, _ => False
end

mutual
theorem CurrentViews.refl {D : BC.DeclCtx} {Γ_s : BC.LftCtx} (v : Value) :
    CurrentViews D Γ_s v v := by
  cases v with
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow => rfl
  | tuple vs => exact CurrentViewsList.refl vs
  | box v => exact CurrentViews.refl v
  | mutBorrow ℓ α₀ α τ₀ τ v | shrLoan vis ℓ α v =>
      exact ⟨rfl, CurrentViews.refl v⟩
  | fakeMutLoan α v => exact ⟨rfl, Or.inr rfl⟩
  | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨rfl, .refl⟩
  | adt T n cons αs τs vs =>
      cases cons with
      | false => rfl
      | true => exact ⟨rfl, CurrentViewsList.refl vs⟩
  | lit q l | var x v | mutLoan vis ℓ α₀ α τ_f τs
  | deadMutBorrow α τ_p τ_c v | cyclicMutLoan vis ℓ Α_c α τ_f τs
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v
  | pinnedMutBorrow ℓ α₀ _ τ_p_0 τ_p τ_c v | virtualMutLoan α₀ α v τ_f τs
  | deadShrBorrow α τ v | bot v τ | ifThenElse s b v τ | fnPtr f τs τ_fn
  | variants T n τs vs V => rfl
termination_by sizeOf v

theorem CurrentViewsList.refl {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    (vs : List Value) : CurrentViewsList D Γ_s vs vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨CurrentViews.refl v, CurrentViewsList.refl vs⟩
termination_by sizeOf vs
end

mutual
theorem CurrentViews.symm {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) : CurrentViews D Γ_s w v := by
  unfold CurrentViews at h
  split at h
  case h_1 => exact CurrentViewsList.symm h
  case h_2 =>
      have hc := CurrentViews.symm h
      exact hc
  case h_3 | h_5 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨rfl, CurrentViews.symm hc⟩
  case h_4 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      rcases hc with ⟨hd, hc⟩ | heq
      · exact ⟨rfl, Or.inl ⟨hd, CurrentViews.symm hc⟩⟩
      · exact ⟨rfl, Or.inr heq.symm⟩
  case h_6 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨rfl, .symm hc⟩
  case h_7 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨rfl, CurrentViewsList.symm hc⟩
  case h_8 =>
      cases h
      exact CurrentViews.refl v
termination_by sizeOf v

theorem CurrentViewsList.symm {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {vs ws : List Value} (h : CurrentViewsList D Γ_s vs ws) :
    CurrentViewsList D Γ_s ws vs := by
  cases vs with
  | nil =>
      cases ws with
      | nil => trivial
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws => exact ⟨CurrentViews.symm h.1, CurrentViewsList.symm h.2⟩
termination_by sizeOf vs
end

theorem CurrentViewsList.set {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (h : CurrentViews D Γ_s old new) :
    CurrentViewsList D Γ_s vs (vs.set i new) := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst old
          exact ⟨h, CurrentViewsList.refl vs⟩
      | succ i => exact ⟨CurrentViews.refl v, ih (by simpa using hget)⟩

theorem CurrentViews.of_write {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {source target : Value} {Pi : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hspine : CurrentViewSpine Γ source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hc : BC.Compat D τ' τ)
    (hwrite : Write source Pi (.shrBorrow ℓ α₀ τ₀ α τ') target) :
    CurrentViews D Γ source target := by
  generalize hnew : Value.shrBorrow ℓ α₀ τ₀ α τ' = new at hwrite
  induction hwrite with
  | resLoan hv hp ho hi ih | activatedResLoan hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih | cyclicResLoan hv hp ho hi ih
  | pinnedMutBorrow hv hp ho hi ih =>
      subst_vars
      cases hspine
  | base hPi hout =>
      subst_vars
      exact ⟨rfl, hc⟩
  | derefBox hv hPi hout hw ih =>
      subst_vars
      exact ih hspine rfl
  | derefMutBorrow hv hPi hout hw ih | shrLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨rfl, ih hspine rfl⟩
  | fakeMutLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨rfl, Or.inl ⟨hspine.1, ih hspine.2 rfl⟩⟩
  | @fieldTuple source new target inner inner' vs i Pi Q hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, hs⟩ := hspine
      have heq : vs[i] = inner :=
        Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
      rw [heq] at hs
      exact CurrentViewsList.set hget (ih hs rfl)
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i Pi Q
      hv hget hPi hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hspine
      | true =>
          obtain ⟨hi, hs⟩ := hspine
          have heq : vs[i] = inner :=
            Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
          rw [heq] at hs
          exact ⟨rfl, CurrentViewsList.set hget (ih hs rfl)⟩
  | var hv hPi hout hw ih
  | cyclicMutBorrow hv hPi hout hw ih
  | virtualMutLoan hv hPi hout hw ih | bot hv hPi hout hw ih | deadMutBorrow hv hPi hout hw ih
      | deadShrBorrow hv hPi hout hw ih | ifThenElse hv hPi hout hw ih
  | fieldVariants hv _ hPi hout hw ih =>
      subst_vars
      cases hspine

theorem CurrentViewsList.forall₂ {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {vs ws : List Value} (h : CurrentViewsList D Γ_s vs ws) :
    List.Forall₂ (CurrentViews D Γ_s) vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws => exact .cons h.1 (ih h.2)

theorem CurrentViewsList.getElem? {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {vs ws : List Value} (h : CurrentViewsList D Γ_s vs ws) (i : Nat) :
    Option.Rel (CurrentViews D Γ_s) vs[i]? ws[i]? := by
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

theorem CurrentViews.ids {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) :
    (w.loanId, w.mutBorrowId) = (v.loanId, v.mutBorrowId) := by
  unfold CurrentViews at h
  split at h
  case h_3 | h_5 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      rfl
  case h_1 | h_2 | h_4 | h_6 | h_7 => rfl
  case h_8 =>
      cases h
      rfl

theorem CurrentViews.childAt {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) (e : PathElem) :
    Option.Rel (CurrentViews D Γ_s) (v.childAt e) (w.childAt e) := by
  unfold CurrentViews at h
  split at h
  case h_1 =>
      cases e with
      | field i => exact h.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_2 | h_3 =>
      cases e with
      | deref =>
          first
          | exact .some h
          | exact .some h.2
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_4 =>
      cases e with
      | loan =>
          rcases h.2 with ⟨hd, hc⟩ | heq
          · exact .some hc
          · cases heq
            exact .some (CurrentViews.refl _)
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_5 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_6 =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
  case h_7 =>
      cases e with
      | field i => exact h.2.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_8 =>
      cases h
      cases v.childAt e with
      | none => exact .none
      | some c => exact .some (CurrentViews.refl c)

theorem CurrentViews.read {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w r : Value} {P : PathElems} (h : CurrentViews D Γ_s v w)
    (hr : Read v P r) : ∃ s, Read w P s ∧ CurrentViews D Γ_s r s := by
  induction P generalizing v w with
  | nil =>
      have heq := hr.det (.base rfl rfl)
      subst r
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      have hp := h.childAt e
      rw [hc] at hp
      cases hd : w.childAt e with
      | none =>
          rw [hd] at hp
          cases hp
      | some d =>
          rw [hd] at hp
          cases hp with
          | some hrel =>
              obtain ⟨s, hs, hrel⟩ := ih hrel hr
              exact ⟨s, Read.cons_iff.mpr ⟨d, hd, hs⟩, hrel⟩

theorem CurrentViews.read_back {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w s : Value} {P : PathElems} (h : CurrentViews D Γ_s v w)
    (hs : Read w P s) : ∃ r, Read v P r ∧ CurrentViews D Γ_s r s := by
  obtain ⟨r, hr, hrel⟩ := h.symm.read hs
  exact ⟨r, hr, hrel.symm⟩

theorem CurrentViews.invert {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) :
    match v with
    | .tuple cs => ∃ ds, w = .tuple ds ∧ CurrentViewsList D Γ_s cs ds
    | .box c => ∃ d, w = .box d ∧ CurrentViews D Γ_s c d
    | .mutBorrow ℓ α₀ α τ₀ τ c =>
        ∃ d, w = .mutBorrow ℓ α₀ α τ₀ τ d ∧ CurrentViews D Γ_s c d
    | .fakeMutLoan α c =>
        ∃ d, w = .fakeMutLoan α d ∧ CurrentViews D Γ_s c d
    | .shrLoan vis ℓ α c =>
        ∃ d, w = .shrLoan vis ℓ α d ∧ CurrentViews D Γ_s c d
    | .shrBorrow ℓ α₀ τ₀ α τ =>
        ∃ σ, w = .shrBorrow ℓ α₀ τ₀ α σ ∧ BC.Compat D σ τ
    | .adt T n true αs τs cs _ _ _ =>
        ∃ ds ηs ζ φ, w = .adt T n true αs τs ds ηs ζ φ ∧ CurrentViewsList D Γ_s cs ds
    | _ => w = v := by
  unfold CurrentViews at h
  split at h
  case h_1 | h_2 => exact ⟨_, rfl, h⟩
  case h_3 | h_5 | h_6 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨_, rfl, hc⟩
  case h_7 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨_, _, _, _, rfl, hc⟩
  case h_4 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      rcases hc with ⟨hd, hc⟩ | heq
      · exact ⟨_, rfl, hc⟩
      · cases heq
        exact ⟨_, rfl, CurrentViews.refl _⟩
  case h_8 =>
      cases h
      cases v with
      | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow => rfl
      | tuple vs => exact ⟨_, rfl, CurrentViewsList.refl vs⟩
      | box v | mutBorrow ℓ α₀ α τ₀ τ v | fakeMutLoan α v | shrLoan vis ℓ α v =>
          exact ⟨_, rfl, CurrentViews.refl v⟩
      | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨_, rfl, .refl⟩
      | adt T n cons αs τs vs =>
          cases cons with
          | false => rfl
          | true => exact ⟨_, _, _, _, rfl, CurrentViewsList.refl vs⟩
      | lit q l | var x v | mutLoan vis ℓ α₀ α τ_f τs
      | deadMutBorrow α τ_p τ_c v | cyclicMutLoan vis ℓ Α_c α τ_f τs
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v
      | pinnedMutBorrow ℓ α₀ _ τ_p_0 τ_p τ_c v | virtualMutLoan α₀ α v τ_f τs
      | deadShrBorrow α τ v | bot v τ | ifThenElse s b v τ | fnPtr f τs τ_fn
      | variants T n τs vs V => rfl

theorem CurrentViews.adt {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {w : Value}
    (h : CurrentViews D Γ_s (.adt T n cons αs τs vs ηs ζ φ) w) :
    ∃ ws ηs' ζ' φ', w = .adt T n cons αs τs ws ηs' ζ' φ' ∧ CurrentViewsList D Γ_s vs ws ∧
      (cons = false → ηs' = ηs ∧ ζ' = ζ ∧ φ' = φ) := by
  cases cons with
  | false =>
      have heq := h.invert
      rw [heq]
      exact ⟨vs, _, _, _, rfl, CurrentViewsList.refl vs, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | true =>
      obtain ⟨ws, ηs', ζ', φ', hw, hr⟩ := h.invert
      exact ⟨ws, ηs', ζ', φ', hw, hr, fun h => by cases h⟩

private theorem shrLoan_toBC_shape (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false | true => simp only [Value.toBC, BC.Ty.shape]

private theorem adt_toBC_shape (T : String) (n : Nat) (cons : Bool)
    (αs : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) :
    (Value.adt T n cons αs τs vs ηs ζ φ).toBC.shape = .adt T (τs.map BC.Ty.shape) := by
  cases cons with
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          simp only [Value.toBC, BC.Ty.shape]
  | true => simp only [Value.toBC, BC.Ty.shape]

mutual
theorem CurrentViews.toBC_shape {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) : w.toBC.shape = v.toBC.shape := by
  unfold CurrentViews at h
  split at h
  case h_1 =>
      simp only [Value.toBC, BC.Ty.shape, List.map_map, Function.comp_def,
        CurrentViewsList.toBC_shape h]
  case h_2 =>
      have hc := CurrentViews.toBC_shape h
      simp only [Value.toBC, BC.Ty.shape, hc]
  case h_3 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      simp only [Value.toBC, BC.Ty.shape, CurrentViews.toBC_shape hc]
  case h_4 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      rcases hc with ⟨hd, hc⟩ | heq
      · simp only [Value.toBC, BC.Ty.shape, CurrentViews.toBC_shape hc]
      · cases heq
        rfl
  case h_5 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      simp only [shrLoan_toBC_shape, CurrentViews.toBC_shape hc]
  case h_6 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      simp only [Value.toBC, BC.Ty.shape, hc.toShape]
  case h_7 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      simp only [adt_toBC_shape]
  case h_8 =>
      cases h
      rfl
termination_by sizeOf v

theorem CurrentViewsList.toBC_shape {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {vs ws : List Value} (h : CurrentViewsList D Γ_s vs ws) :
    ws.map (fun v => v.toBC.shape) = vs.map (fun v => v.toBC.shape) := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [List.map_cons, CurrentViews.toBC_shape h.1, CurrentViewsList.toBC_shape h.2]
termination_by sizeOf vs
end

end BorrowCheck.LLBCA

end
