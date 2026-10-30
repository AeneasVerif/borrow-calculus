/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ViewSatHwrap — the hidden constraints justified inside a
  value are those justified inside the value with a hidden shared loan wrapped below it
  (Lean-only).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapWalk
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat

@[expose] public section

namespace BorrowCheck.LLBCA

variable {cur : Value} {ℓ' : LoanId} {βw : Option Lifetime} {vw : Bool}

private theorem Write.hwrap_adt_source {w' : Value} {S : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime}
    (hw : Write (.adt T n cons αs? τs vs ηs) S (.shrLoan vw ℓ' βw cur) w') (hS : S ≠ []) :
    ∃ vs', w' = .adt T n cons αs? τs vs' ηs := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | fieldAdt hv hget hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | _ => simp_all

private theorem Write.hwrap_var_target {w : Value} {S : PathElems} {a : String} {c' : Value}
    (hw : Write w S (.shrLoan vw ℓ' βw cur) (.var a c')) (hS : S ≠ []) :
    ∃ c, w = .var a c := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | var hv hp hout hi =>
      cases hout
      exact ⟨_, hv⟩
  | _ => simp_all

private theorem Write.hwrap_shcOpaque {w x : Value} {S : PathElems}
    (hw : Write w S (.shrLoan false ℓ' βw cur) x) (hr : Read w S cur) (hS : S ≠ [])
    (hx : x.ShcOpaque) : w.ShcOpaque := by
  rcases hx.cases with ⟨a, c', rfl⟩ | ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, c', rfl⟩ |
    ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, c', rfl⟩
  · obtain ⟨c, rfl⟩ := hw.hwrap_var_target hS
    trivial
  · obtain ⟨c, rfl, -⟩ := hw.hwrap_cyclicMutBorrow_target hr hS
    trivial
  · obtain ⟨c, rfl, -⟩ := hw.hwrap_cyclicResLoan_target hr hS
    trivial

/-- The hidden constraints justified inside a value below a lifetime are those justified inside
    the value with a hidden shared loan wrapped below it: the wrap inserts a single `loan` edge,
    through a shared loan, which `shared_hidden_constraints` visits and which sets no path
    condition. -/
theorem Value.PlainSatBelow.of_hwrap {Γ' : LftCtx} {ρ : Lifetime} {v v' : Value}
    {S : PathElems} (hcur : Read v S cur)
    (hwrite : Write v S (.shrLoan false ℓ' βw cur) v') (h : Value.PlainSatBelow Γ' ρ v') :
    Value.PlainSatBelow Γ' ρ v := by
  intro lam η P hlam hadt hP hE
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := hadt
  obtain ⟨R, w', hR, hreadR, hw'⟩ := Write.hwrap_forward hcur hwrite hr
  have hadt' : ∃ vs', w' = .adt T n cons αs? τs vs' ηs := by
    rcases hw' with rfl | ⟨S', hS', -, hW'⟩
    case inl => exact ⟨vs, rfl⟩
    case inr => exact hW'.hwrap_adt_source hS'
  obtain ⟨vs', rfl⟩ := hadt'
  obtain ⟨hcmb, hcrl, hmb, hrl⟩ := hP
  refine h lam η R hlam ⟨T, n, cons, αs?, τs, vs', ηs, hreadR, hη⟩
    ⟨?_, ?_, ?_, ?_⟩ ?_
  case refine_1 =>
    intro P₁ P₂ ℓ'' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hPe hb
    rcases Write.hwrap_origin hcur hwrite hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
    case inl => cases hx
    case inr =>
      have hb₀' : ∃ v_c₀, Read v Q₁ (.cyclicMutBorrow ℓ'' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c₀) := by
        rcases hrel with rfl | ⟨S', hS', -, hW'⟩
        case inl => exact ⟨v_c, hb₀⟩
        case inr =>
          obtain ⟨c₀, rfl⟩ := hW'.hwrap_cyclicMutBorrow_target_eq hS'
          exact ⟨c₀, hb₀⟩
      obtain ⟨v_c₀, hb₀⟩ := hb₀'
      obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hPe
      exact hcmb Q₁ P₂' ℓ'' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c₀ hP' hb₀
  case refine_2 =>
    intro P₁ P₂ vis' ℓ'' Α_c β₀ β τ_f τs' v_c hPe hb
    rcases Write.hwrap_origin hcur hwrite hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
    case inl => cases hx
    case inr =>
      have hb₀' : ∃ v_c₀, Read v Q₁ (.cyclicResLoan vis' ℓ'' Α_c β₀ β τ_f τs' v_c₀) := by
        rcases hrel with rfl | ⟨S', hS', -, hW'⟩
        case inl => exact ⟨v_c, hb₀⟩
        case inr =>
          obtain ⟨c₀, rfl⟩ := hW'.hwrap_cyclicResLoan_target_eq hS'
          exact ⟨c₀, hb₀⟩
      obtain ⟨v_c₀, hb₀⟩ := hb₀'
      obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hPe
      exact hcrl Q₁ P₂' vis' ℓ'' Α_c β₀ β τ_f τs' v_c₀ hP' hb₀
  case refine_3 =>
    intro P₁ P₂ ℓ'' α₀' α τ_p_0 τ_p v_c hPe hb
    rcases Write.hwrap_origin hcur hwrite hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
    case inl => cases hx
    case inr =>
      have hb₀' : ∃ v_c₀, Read v Q₁ (.mutBorrow ℓ'' α₀' α τ_p_0 τ_p v_c₀) := by
        rcases hrel with rfl | ⟨S', hS', -, hW'⟩
        case inl => exact ⟨v_c, hb₀⟩
        case inr =>
          obtain ⟨c₀, rfl⟩ := hW'.hwrap_mutBorrow_target hS'
          exact ⟨c₀, hb₀⟩
      obtain ⟨v_c₀, hb₀⟩ := hb₀'
      obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hPe
      exact hmb Q₁ P₂' ℓ'' α₀' α τ_p_0 τ_p v_c₀ hP' hb₀
  case refine_4 =>
    intro P₁ P₂ res ℓ'' α₀' α τ_p v_c vis' β₀ β τ_f τs' hPe hb
    rcases Write.hwrap_origin hcur hwrite hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
    case inl => cases hx
    case inr =>
      have hb₀' : ∃ v_c₀, Read v Q₁ (.resLoan res ℓ'' α₀' α τ_p v_c₀ vis' β₀ β τ_f τs') := by
        rcases hrel with rfl | ⟨S', hS', -, hW'⟩
        case inl => exact ⟨v_c, hb₀⟩
        case inr =>
          obtain ⟨c₀, rfl⟩ := hW'.hwrap_resLoan_target hS'
          exact ⟨c₀, hb₀⟩
      obtain ⟨v_c₀, hb₀⟩ := hb₀'
      obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hPe
      exact hrl Q₁ P₂' res ℓ'' α₀' α τ_p v_c₀ vis' β₀ β τ_f τs' hP' hb₀
  case refine_5 =>
    intro P₁ e P₂ x hPe hx hop
    rcases Write.hwrap_origin hcur hwrite hx with ⟨-, rfl⟩ | ⟨Q₁, w₀, hQ₁, hx₀, hrel⟩
    case inl => exact (hop : False).elim
    case inr =>
      have hop₀ : w₀.ShcOpaque := by
        rcases hrel with rfl | ⟨S', hS', hrS', hW'⟩
        case inl => exact hop
        case inr => exact hW'.hwrap_shcOpaque hrS' hS' hop
      obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hPe
      exact hE Q₁ e P₂' w₀ hP' hx₀ hop₀

/-- `Value.PlainSatBelow.of_hwrap` below the mode. -/
theorem Value.SatBelow.of_hwrap {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}
    {v v' : Value} {S : PathElems} (hcur : Read v S cur)
    (hwrite : Write v S (.shrLoan false ℓ' βw cur) v') (h : Value.SatBelow Γ' H m v') :
    Value.SatBelow Γ' H m v :=
  fun α₀ ρ hm hρ hle => (h α₀ ρ hm hρ hle).of_hwrap hcur hwrite

/-- `Value.PlainSatBelow.of_hwrap` below the bounds. -/
theorem Value.SatBelowBound.of_hwrap {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v v' : Value} {S : PathElems} (hcur : Read v S cur)
    (hwrite : Write v S (.shrLoan false ℓ' βw cur) v') (h : Value.SatBelowBound Γ' H U v') :
    Value.SatBelowBound Γ' H U v :=
  fun ρ hρ hρU => (h ρ hρ hρU).of_hwrap hcur hwrite

end BorrowCheck.LLBCA

end
