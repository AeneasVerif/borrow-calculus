/-
  BorrowCheck.LLBCA.Proofs.Sim.WriteCongr — Write congruence for `HasType` along a `.mut` access.

  The parallel writes of the move/mutable-borrow/assignment cases replace the sub-value at the
  accessed path on both the LLBC^α value side and the BC type side. This file proves that if the
  old binding value subtypes the old binding type, then after writing *related* new values at the
  accessed `.mut` path the results are still related.

  Why induct on the BC `.mut` `Access` (not on generic `HasType`/`Write`): a path element `deref`
  does not record the pointer *kind*, and `Subtype-MutableToSharedBorrow` lets a mutable borrow
  subtype a shared borrow — so a generic write congruence is false (the two writes would descend
  through different pointer kinds). The `.mut` access pins each dereference to a box or a mutable
  borrow (never a shared borrow / shared loan), which keeps the two sides structurally aligned.
-/
import BorrowCheck.LLBCA.Proofs.Sim.AccessSim
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-- Strengthened mutable-borrow inversion: under liveness, a value of mutable-borrow type is a
    mutable borrow, and — crucially — the promise/lifetime part of the subtyping is preserved, so
    replacing the current value with any well-typed value yields a value of the corresponding
    mutable-borrow type (with a possibly different current type). -/
theorem hasType_mutBorrow_inv_full {Γ : LftCtx} {v : Value} {ρ : Lifetime} {τ_p τ_c : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (h : HasType Γ v (.mutBorrow ρ τ_p τ_c)) :
    ∃ ℓ β σ_p v_cur, v = .mutBorrow ℓ β σ_p v_cur ∧ Value.AllLive Γ v_cur ∧
      HasType Γ v_cur τ_c ∧
      ∀ {v_cur' : Value} {τ_c' : BC.Value}, HasType Γ v_cur' τ_c' →
        HasType Γ (.mutBorrow ℓ β σ_p v_cur') (.mutBorrow ρ τ_p τ_c') := by
  obtain ⟨δ, hto, hsub⟩ := h
  cases hsub with
  | refl heq =>
      subst heq
      obtain ⟨ℓ, v_cur, hveq, htoc⟩ := toBC_mutBorrow_inv hto
      subst hveq
      exact ⟨ℓ, ρ, τ_p, v_cur, rfl, hal.2.2, ⟨τ_c, htoc, BC.Subtype.refl rfl⟩,
        fun {v_cur' τ_c'} h' =>
          let ⟨σ_c', htoc', hsc'⟩ := h'
          ⟨.mutBorrow ρ τ_p σ_c', ToBC.mutBorrow rfl htoc' rfl,
            BC.Subtype.mutBorrow rfl rfl (BC.LftLe.refl rfl) (BC.Subtype.refl rfl) hsc'⟩⟩
  | @mutBorrow _ _ _ α β σp τp' σc τc' he0 he1 hle hpromise hcur =>
      injection he1 with hβ hp hc; subst hβ; subst hp; subst hc; subst he0
      obtain ⟨ℓ, v_cur, hveq, htoc⟩ := toBC_mutBorrow_inv hto
      subst hveq
      exact ⟨ℓ, α, σp, v_cur, rfl, hal.2.2, ⟨σc, htoc, hcur⟩,
        fun {v_cur' τ_c'} h' =>
          let ⟨σ_c', htoc', hsc'⟩ := h'
          ⟨.mutBorrow α σp σ_c', ToBC.mutBorrow rfl htoc' rfl,
            BC.Subtype.mutBorrow rfl rfl hle hpromise hsc'⟩⟩
  | mutBorrowBot _ he1 _ _ _ => simp at he1
  | mutLoanRight _ he1 _ => simp at he1
  | shrLoanRight _ he1 _ => simp at he1
  | botBot _ he1 _ => simp at he1
  | shrBorrow _ he1 _ _ => simp at he1
  | mutLoan _ he1 _ _ => simp at he1
  | shrLoan _ he1 _ _ => simp at he1
  | box _ he1 _ => simp at he1
  | pair _ he1 _ _ => simp at he1
  | boxBot _ he1 _ _ => simp at he1
  | pairBot _ he1 _ _ _ => simp at he1
  | litBot _ he1 _ => simp at he1
  | shrBorrowBot _ he1 _ => simp at he1
  | mutLoanDeadLeft he0 _ hdead _ =>
      subst he0
      rcases toBC_mutLoan_inv hto with ⟨_, hveq⟩ | ⟨_, hveq⟩
      · subst hveq; exact absurd hal.1 (lftDead_not_live hwf hdead)
      · subst hveq; exact absurd hal.1 (lftDead_not_live hwf hdead)
  | shrLoanDeadLeft he0 _ hdead _ =>
      subst he0
      obtain ⟨ℓ, vi, hveq, _⟩ := toBC_shrLoan_inv hto
      subst hveq; exact absurd hal.1 (lftDead_not_live hwf hdead)

/-- Write congruence for `HasType` along a `.mut` place access. -/
theorem write_congr_along_access {Γ : LftCtx} (hwf : LftCtxWellFormed Γ)
    {nv : Value} {nt : BC.Value} (hnt : HasType Γ nv nt) :
    ∀ {σ τ : BC.Value} {P : List BC.Proj} {Pi : PathElems} {k : BC.Capa},
      BC.Access σ P k τ Pi → k = .mut →
      ∀ {old_l new_l : Value} {new_r : BC.Value},
        HasType Γ old_l σ → Value.AllLive Γ old_l →
        Write old_l Pi nv new_l → BC.Write σ Pi nt new_r →
        HasType Γ new_l new_r := by
  intro σ τ P Pi k hacc
  induction hacc with
  | base _ _ hpi =>
      intro _ old_l new_l new_r _ _ hwl hwr
      subst hpi
      cases hwl with
      | base _ hol =>
          cases hwr with
          | base _ hor => subst hol; subst hor; exact hnt
          | derefBox _ hp _ _ => simp at hp
          | derefMutBorrow _ hp _ _ => simp at hp
          | derefShrBorrow _ hp _ _ => simp at hp
          | mutLoan _ hp _ _ => simp at hp
          | shrLoan _ hp _ _ => simp at hp
          | fieldFst _ hp _ _ => simp at hp
          | fieldSnd _ hp _ _ => simp at hp
      | derefBox _ hp _ _ => simp at hp
      | derefMutBorrow _ hp _ _ => simp at hp
      | virtualMutLoan _ hp _ _ => simp at hp
      | bot _ hp _ _ => simp at hp
      | shrLoan _ hp _ _ => simp at hp
      | fieldFst _ hp _ _ => simp at hp
      | fieldSnd _ hp _ _ => simp at hp
  | derefBox hv _ hpi _ ih =>
      intro hk old_l new_l new_r hty hal hwl hwr
      subst hv; subst hpi
      obtain ⟨c, hceq, htyc, halc⟩ := hasType_box_inv hwf hal hty
      subst hceq
      cases hwl with
      | derefBox hv' hp' hout' hw' =>
          injection hv' with hcc; subst hcc
          injection hp' with _ hpp; subst hpp; subst hout'
          cases hwr with
          | derefBox hvr hpr houtr hwr' =>
              injection hvr with hti; subst hti
              injection hpr with _ hpp2; subst hpp2; subst houtr
              obtain ⟨σc, htoc, hsc⟩ := ih hk htyc halc hw' hwr'
              exact ⟨.box σc, ToBC.box rfl htoc rfl, BC.Subtype.box rfl rfl hsc⟩
          | base hpr _ => simp at hpr
          | derefMutBorrow hvr _ _ _ => simp at hvr
          | derefShrBorrow hvr _ _ _ => simp at hvr
          | mutLoan hvr _ _ _ => simp at hvr
          | shrLoan hvr _ _ _ => simp at hvr
          | fieldFst hvr _ _ _ => simp at hvr
          | fieldSnd hvr _ _ _ => simp at hvr
      | base hp' _ => simp at hp'
      | derefMutBorrow hv' _ _ _ => simp at hv'
      | virtualMutLoan hv' _ _ _ => simp at hv'
      | bot hv' _ _ _ => simp at hv'
      | shrLoan hv' _ _ _ => simp at hv'
      | fieldFst hv' _ _ _ => simp at hv'
      | fieldSnd hv' _ _ _ => simp at hv'
  | derefMutBorrow hv _ hpi _ ih =>
      intro hk old_l new_l new_r hty hal hwl hwr
      subst hv; subst hpi
      obtain ⟨ℓ, β, σ_p, v_cur, hveq, halc, htyc, swap⟩ := hasType_mutBorrow_inv_full hwf hal hty
      subst hveq
      cases hwl with
      | derefMutBorrow hv' hp' hout' hw' =>
          injection hv' with hl ha htp hvc; subst hl; subst ha; subst htp; subst hvc
          injection hp' with _ hpp; subst hpp; subst hout'
          cases hwr with
          | derefMutBorrow hvr hpr houtr hwr' =>
              injection hvr with hrr hrp htc; subst hrr; subst hrp; subst htc
              injection hpr with _ hpp2; subst hpp2; subst houtr
              exact swap (ih hk htyc halc hw' hwr')
          | base hpr _ => simp at hpr
          | derefBox hvr _ _ _ => simp at hvr
          | derefShrBorrow hvr _ _ _ => simp at hvr
          | mutLoan hvr _ _ _ => simp at hvr
          | shrLoan hvr _ _ _ => simp at hvr
          | fieldFst hvr _ _ _ => simp at hvr
          | fieldSnd hvr _ _ _ => simp at hvr
      | base hp' _ => simp at hp'
      | derefBox hv' _ _ _ => simp at hv'
      | virtualMutLoan hv' _ _ _ => simp at hv'
      | bot hv' _ _ _ => simp at hv'
      | shrLoan hv' _ _ _ => simp at hv'
      | fieldFst hv' _ _ _ => simp at hv'
      | fieldSnd hv' _ _ _ => simp at hv'
  | derefSharedBorrow _ _ _ _ _ =>
      intro hk
      simp at hk
  | enterSharedLoan _ hkne _ _ _ _ => intro hk; exact absurd hk hkne
  | fieldFst hv _ hpi _ ih =>
      intro hk old_l new_l new_r hty hal hwl hwr
      subst hv; subst hpi
      obtain ⟨p1, p2, hpeq, hty1, hty2, hal1, hal2⟩ := hasType_pair_inv hwf hal hty
      subst hpeq
      cases hwl with
      | fieldFst hv' hp' hout' hw' =>
          injection hv' with h1 h2; subst h1; subst h2
          injection hp' with _ hpp; subst hpp; subst hout'
          cases hwr with
          | fieldFst hvr hpr houtr hwr' =>
              injection hvr with hr1 hr2; subst hr1; subst hr2
              injection hpr with _ hpp2; subst hpp2; subst houtr
              obtain ⟨σ1, hto1, hs1⟩ := ih hk hty1 hal1 hw' hwr'
              obtain ⟨σ2, hto2, hs2⟩ := hty2
              exact ⟨.pair σ1 σ2, ToBC.pair rfl rfl hto1 hto2, BC.Subtype.pair rfl rfl hs1 hs2⟩
          | base hpr _ => simp at hpr
          | derefBox hvr _ _ _ => simp at hvr
          | derefMutBorrow hvr _ _ _ => simp at hvr
          | derefShrBorrow hvr _ _ _ => simp at hvr
          | mutLoan hvr _ _ _ => simp at hvr
          | shrLoan hvr _ _ _ => simp at hvr
          | fieldSnd _ hpr _ _ => simp at hpr
      | base hp' _ => simp at hp'
      | derefBox hv' _ _ _ => simp at hv'
      | derefMutBorrow hv' _ _ _ => simp at hv'
      | virtualMutLoan hv' _ _ _ => simp at hv'
      | bot hv' _ _ _ => simp at hv'
      | shrLoan hv' _ _ _ => simp at hv'
      | fieldSnd _ hp' _ _ => simp at hp'
  | fieldSnd hv _ hpi _ ih =>
      intro hk old_l new_l new_r hty hal hwl hwr
      subst hv; subst hpi
      obtain ⟨p1, p2, hpeq, hty1, hty2, hal1, hal2⟩ := hasType_pair_inv hwf hal hty
      subst hpeq
      cases hwl with
      | fieldSnd hv' hp' hout' hw' =>
          injection hv' with h1 h2; subst h1; subst h2
          injection hp' with _ hpp; subst hpp; subst hout'
          cases hwr with
          | fieldSnd hvr hpr houtr hwr' =>
              injection hvr with hr1 hr2; subst hr1; subst hr2
              injection hpr with _ hpp2; subst hpp2; subst houtr
              obtain ⟨σ1, hto1, hs1⟩ := hty1
              obtain ⟨σ2, hto2, hs2⟩ := ih hk hty2 hal2 hw' hwr'
              exact ⟨.pair σ1 σ2, ToBC.pair rfl rfl hto1 hto2, BC.Subtype.pair rfl rfl hs1 hs2⟩
          | base hpr _ => simp at hpr
          | derefBox hvr _ _ _ => simp at hvr
          | derefMutBorrow hvr _ _ _ => simp at hvr
          | derefShrBorrow hvr _ _ _ => simp at hvr
          | mutLoan hvr _ _ _ => simp at hvr
          | shrLoan hvr _ _ _ => simp at hvr
          | fieldFst _ hpr _ _ => simp at hpr
      | base hp' _ => simp at hp'
      | derefBox hv' _ _ _ => simp at hv'
      | derefMutBorrow hv' _ _ _ => simp at hv'
      | virtualMutLoan hv' _ _ _ => simp at hv'
      | bot hv' _ _ _ => simp at hv'
      | shrLoan hv' _ _ _ => simp at hv'
      | fieldFst _ hp' _ _ => simp at hp'

/-- Updating the binding of variable `x` on both sides with related values preserves the
    binding-list subtyping. The `findIdx?` premises pin `i_l`/`i_r` to the corresponding named
    binding (the alignment used by `bindingsSubtype_resolve`). -/
theorem bindingsSubtype_update {Γ : LftCtx} {new_l : Value} {new_r : BC.Value}
    (hnt : HasType Γ new_l new_r) {bl : List (TypedBinder × Value)}
    {br : List (String × BC.Value)} {x : String} (hsub : BindingsSubtype Γ bl br) :
    ∀ {i_l i_r : Nat} {b_l : TypedBinder} {v_old : Value} {τ_old : BC.Value},
      bl.findIdx? (fun p => p.1.binder == .named x) = some i_l →
      bl[i_l]? = some (b_l, v_old) →
      br.findIdx? (fun p => p.1 == x) = some i_r →
      br[i_r]? = some (x, τ_old) →
      BindingsSubtype Γ (bl.set i_l (b_l, new_l)) (br.set i_r (x, new_r)) := by
  induction hsub with
  | nil hbl _ => intro i_l i_r _ _ _ hfl _ _ _; subst hbl; simp at hfl
  | @anon bl br b v rest τ hbl hban hdrop _ ihrest =>
      intro i_l i_r b_l v_old τ_old hfl hbil hfr hbir
      subst hbl
      have hhead : (b.binder == BC.Binder.named x) = false := by rw [hban]; simp
      simp only [List.findIdx?_cons, hhead] at hfl
      obtain ⟨i_l', hfl', hile⟩ := Option.map_eq_some_iff.mp hfl
      subst hile
      simp only [List.getElem?_cons_succ] at hbil
      exact BindingsSubtype.anon rfl hban hdrop (ihrest hfl' hbil hfr hbir)
  | @named bl br b nm v τ_h rest restBC hbl hbr hbind hvty hrest ihrest =>
      intro i_l i_r b_l v_old τ_old hfl hbil hfr hbir
      subst hbl; subst hbr
      by_cases hxy : nm = x
      · subst hxy
        have hbtrue : (b.binder == BC.Binder.named nm) = true := by rw [hbind]; simp
        simp only [List.findIdx?_cons, hbtrue, if_true, Option.some.injEq] at hfl
        simp only [List.findIdx?_cons, beq_self_eq_true, if_true, Option.some.injEq] at hfr
        subst hfl; subst hfr
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbil
        obtain ⟨hb, _⟩ := hbil; subst hb
        exact BindingsSubtype.named rfl rfl hbind hnt hrest
      · have hne : (nm == x) = false := by simpa using hxy
        have hbne : (b.binder == BC.Binder.named x) = false := by
          rw [hbind]; simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; exact hxy (by injection h)
        simp only [List.findIdx?_cons, hbne] at hfl
        simp only [List.findIdx?_cons, hne] at hfr
        obtain ⟨i_l', hfl', hile⟩ := Option.map_eq_some_iff.mp hfl
        obtain ⟨i_r', hfr', hire⟩ := Option.map_eq_some_iff.mp hfr
        subst hile; subst hire
        simp only [List.getElem?_cons_succ] at hbil hbir
        exact BindingsSubtype.named rfl rfl hbind hvty (ihrest hfl' hbil hfr' hbir)

end BorrowCheck.LLBCA
