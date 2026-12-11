module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.NestedReadRelocation

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Wrapping a value in place in a shared loan

The shared-reborrow rules replace the value `cur` stored at a path `P` by
`.shrLoan vis ℓ α cur`: physically, a single `.loan` edge is inserted at `P`.
Cycle closure is preserved because path prefixes are preserved by this
insertion. -/

theorem Write.notCycleTarget_of_nonempty {source new out : Value} {S : PathElems}
    (hw : Write source S new out) (hS : S ≠ []) : out.notCycleTarget := by
  cases hw with
  | base hS' hout => exact (hS hS').elim
  | var hv hp hout hi | derefBox hv hp hout hi | derefMutBorrow hv hp hout hi | pinnedMutBorrow hv hp hout hi
  | cyclicMutBorrow hv hp hout hi
  | virtualMutLoan hv hp hout hi
  | fakeMutLoan hv hp hout hi | bot hv hp hout hi | shrLoan hv hp hout hi
  | deadMutBorrow hv hp hout hi | deadShrBorrow hv hp hout hi
  | activatedResBorrow hv hp hout hi | resLoan hv hp hout hi
  | activatedResLoan hv hp hout hi | cyclicResLoan hv hp hout hi =>
      subst hout
      trivial
  | fieldTuple hv hg hp hout hi | fieldAdt hv hg hp hout hi | fieldVariants hv hg hp hout hi =>
      subst hout
      trivial
  | ifThenElse hv hp hout hi =>
      subst hout
      trivial

theorem Write.cyclicMutBorrow_source {new : Value} {S : PathElems}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c out : Value}
    (hS : S ≠ []) (hw : Write (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) S new out) :
    ∃ v_c', out = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c' := by
  cases hw with
  | base hS' hout => exact (hS hS').elim
  | cyclicMutBorrow hv hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv | activatedResBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | resLoan hv | activatedResLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv
  | ifThenElse hv => cases hv

theorem Write.cyclicResLoan_source {new : Value} {S : PathElems}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c out : Value}
    (hS : S ≠ []) (hw : Write (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) S new out) :
    ∃ v_c', out = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c' := by
  cases hw with
  | base hS' hout => exact (hS hS').elim
  | cyclicResLoan hv hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv | activatedResBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | resLoan hv | activatedResLoan hv | cyclicMutBorrow hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv
  | ifThenElse hv => cases hv

/-- Inserting the `.loan` edge at `cut` preserves a strict prefix ending in `e`. -/
theorem NestedPath.snoc_prefix {cut A A' B B' : PathElems} {e : PathElem}
    (hA : NestedPath cut A A') (hB : NestedPath cut B B') (hp : A ++ [e] <+: B) :
    A' ++ [e] <+: B' := by
  cases hA with
  | inside hA hA' =>
      rename_i Q
      subst hA hA'
      cases hB with
      | outside hn hB' =>
          exact (hn ((List.prefix_append cut Q).trans
            ((List.prefix_append _ _).trans hp))).elim
      | inside hB hB' =>
          rename_i R
          subst hB hB'
          obtain ⟨T, hT⟩ := hp
          have hR : R = Q ++ [e] ++ T := by
            have := hT
            simp only [List.append_assoc] at this ⊢
            exact (List.append_cancel_left this).symm
          subst hR
          exact ⟨T, by simp⟩
  | outside hn hA' =>
      subst hA'
      cases hB with
      | outside hn' hB' =>
          subst hB'
          exact hp
      | inside hB hB' =>
          rename_i R
          subst hB hB'
          -- `A ++ [e]` and `cut` are both prefixes of `cut ++ R`.
          have hcut : cut <+: cut ++ R := List.prefix_append cut R
          rcases List.prefix_or_prefix_of_prefix hp hcut with h | h
          · exact h.trans (List.prefix_append _ _)
          · rcases List.prefix_concat_iff.mp h with h | h
            · rw [h]
              exact List.prefix_append _ _
            · exact (hn h).elim

/-- Forward transport of a read through the wrap: the value at a nested path is
    the original value, possibly with the wrap applied strictly below it. -/
theorem Write.wrap_forward {root out cur new w : Value} {P Q : PathElems}
    (hcur : Read root P cur) (hwrite : Write root P new out)
    (hchild : new.childAt .loan = some cur) (hr : Read root Q w) :
    ∃ R w', NestedPath P Q R ∧ Read out R w' ∧
      (w' = w ∨ ∃ S, S ≠ [] ∧ Write w S new w') := by
  classical
  by_cases hp : P <+: Q
  · obtain ⟨S, rfl⟩ := hp
    obtain ⟨mid, hleft, hright⟩ := hr.split
    have he := hleft.det hcur
    subst mid
    exact ⟨P ++ (.loan :: S), w, .inside rfl rfl,
      hwrite.readback.append (Read.cons_iff.mpr ⟨cur, hchild, hright⟩), Or.inl rfl⟩
  · by_cases hq : Q <+: P
    · obtain ⟨S, rfl⟩ := hq
      have hS : S ≠ [] := by
        rintro rfl
        exact hp (by simp)
      obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ := Write.split hwrite
      have he := hreadMid.det hr
      subst mid
      exact ⟨Q, mid', .outside hp rfl, hwriteOuter.readback, Or.inr ⟨S, hS, hwriteMid⟩⟩
    · exact ⟨Q, w, .outside hp rfl, (hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hr,
        Or.inl rfl⟩

/-- Backward transport of a read of a cycle target through the wrap. -/
theorem Write.wrap_origin {root out cur w : Value} {P R : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hcur : Read root P cur) (hwrite : Write root P (.shrLoan vis ℓ α cur) out)
    (htarget : ¬ w.notCycleTarget) (hr : Read out R w) :
    ∃ Q, NestedPath P Q R ∧ Read root Q w := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact ⟨R, .outside hdisj.1 rfl, hold⟩
  · cases S with
    | nil =>
        have he := hnew.det (.base rfl rfl)
        subst he
        exact (htarget trivial).elim
    | cons e S =>
        obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hnew
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨P ++ S, .inside rfl rfl, hcur.append hi⟩
        | var | deref | bot | cycle | field _ | ifThenElse =>
            simp [Value.childAt] at hc
  · exact (htarget (hw.notCycleTarget_of_nonempty hS)).elim

theorem Value.ClosedCycles.wrap {root out cur : Value} {P : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hc : root.ClosedCycles) (hcur : Read root P cur)
    (hwrite : Write root P (.shrLoan vis ℓ α cur) out) : out.ClosedCycles := by
  have hchild : (Value.shrLoan vis ℓ α cur).childAt .loan = some cur := rfl
  constructor
  · intro R vis' ℓ' Α_c α' τ_f τs hr
    obtain ⟨Q, hQ, hrQ⟩ := Write.wrap_origin hcur hwrite (by simp) hr
    obtain ⟨Q_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := hc.1 hrQ
    obtain ⟨R_b, w', hRb, hrb, hw'⟩ := Write.wrap_forward hcur hwrite hchild hb
    have hR := hQ
    refine ⟨R_b, β, τ_p_0, τ_p, τ_c_0, τ_c, ?_⟩
    rcases hw' with rfl | ⟨S, hS, hwS⟩
    · exact ⟨v_c, hrb, NestedPath.snoc_prefix hRb hR hpre⟩
    · obtain ⟨v_c', rfl⟩ := Write.cyclicMutBorrow_source hS hwS
      exact ⟨v_c', hrb, NestedPath.snoc_prefix hRb hR hpre⟩
  · intro R ℓ' Α_c β₀ β τ_f₀ τ_f τ_p τs hr
    obtain ⟨Q, hQ, hrQ⟩ := Write.wrap_origin hcur hwrite (by simp) hr
    obtain ⟨Q_l, vis_l, β_l, τ_l, τ_l_s, v_c, hl, hpre⟩ := hc.2 hrQ
    obtain ⟨R_l, w', hRl, hrl, hw'⟩ := Write.wrap_forward hcur hwrite hchild hl
    refine ⟨R_l, vis_l, β_l, τ_l, τ_l_s, ?_⟩
    rcases hw' with rfl | ⟨S, hS, hwS⟩
    · exact ⟨v_c, hrl, NestedPath.snoc_prefix hRl hQ hpre⟩
    · obtain ⟨v_c', rfl⟩ := Write.cyclicResLoan_source hS hwS
      exact ⟨v_c', hrl, NestedPath.snoc_prefix hRl hQ hpre⟩

/-- Wrapping the value stored at `π` in a shared loan preserves closed cycles. -/
theorem Env.ClosedCycles.wrap {Ω Ω' : Env} {π : Path} {cur : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hclosed : Ω.ClosedCycles) (hr : EnvRead Ω π cur)
    (hw : EnvWrite Ω π (.shrLoan vis ℓ α cur) Ω') : Ω'.ClosedCycles := by
  cases hw with
  | @base root out hlook hwrite he =>
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          rw [hlook] at hlook'
          cases hlook'
          apply Env.ClosedCycles.of_roots
          intro i v hl
          by_cases hi : i = π.pos
          · subst hi
            rw [Env.lookup_update_self hlook] at hl
            cases hl
            exact (hclosed.root hlook).wrap hread hwrite
          · rw [Env.lookup_update_ne (Ne.symm hi)] at hl
            exact hclosed.root hl

end BorrowCheck.LLBCA

end
